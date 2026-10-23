(*
 * FiberusEscape - Escape analysis for stack allocation optimization
 *
 * Determines which local variables holding newly allocated objects can be
 * stack-allocated instead of heap-allocated: a local initialized by `new C`
 * where C passes can_stack_alloc_class (no super, no GC-pointer fields, no
 * destructor) and every use of the local is known-safe (analyze_escapes).
 *
 * Stack-allocated objects:
 * - Don't need gc_alloc (allocated on C stack)
 * - Need no GC root: they hold no GC pointers, and roots are precise (the
 *   collector never scans C stacks), so nothing may point at them either
 * - Are automatically freed when the function returns
 *)

open Ast
open Type

(* -D FIBERUS_ESCAPE_STATS: why each `new` site is (not) stack-allocated.
 * analyze_escapes records one reason per TNew position; the source writer
 * wraps every heap `X_new(...)` in FIB_ESC_HIT(reason) and the stack path
 * counts reason 0, so the exit report weights the reasons by runtime hits. *)
let stats_enabled = ref false

let stats_reasons = [|
  "stack";                   (* 0: stack-allocated *)
  "class:has-super";         (* 1 *)
  "class:gc-fields";         (* 2 *)
  "class:destructor";        (* 3 *)
  "class:extern/interface";  (* 4 *)
  "var:dynamic-typed";       (* 5 *)
  "var->call-arg";           (* 6: bound to a local that is then passed to a call *)
  "var->ctor-arg";           (* 7 *)
  "var->field-store";        (* 8 *)
  "var->array-store";        (* 9 *)
  "var->return";             (* 10 *)
  "var->throw";              (* 11 *)
  "var->closure-capture";    (* 12 *)
  "direct:call-arg";         (* 13: f(new X()) *)
  "direct:ctor-arg";         (* 14 *)
  "direct:field-store";      (* 15 *)
  "direct:array-store";      (* 16 *)
  "direct:return";           (* 17 *)
  "direct:throw";            (* 18 *)
  "direct:other";            (* 19: any other non-local binding *)
  "unanalyzed";              (* 20: no analyzed function saw the site *)
  "analyzed-stack-but-heap"; (* 21: analysis said stack, codegen emitted X_new *)
  "class:ctor-leaks-this";   (* 22: the constructor stores/passes `this` *)
  "var->method-leaks-this";  (* 23: a method called on the var leaks `this` *)
  "var->other-use";          (* 24: alias, ternary arm, array literal, method value... *)
|]

let r_stack = 0 and r_super = 1 and r_gc_fields = 2 and r_destruct = 3
and r_extern = 4 and r_dynamic = 5 and r_unanalyzed = 20 and r_stack_but_heap = 21

(* var escape reason r (6..12) -> the same context hit directly (13..18) *)
let direct_of r = r + 7
let r_call = 6 and r_ctor = 7 and r_field = 8 and r_array = 9
and r_return = 10 and r_throw = 11 and r_capture = 12 and r_direct_other = 19
and r_ctor_this = 22 and r_method_this = 23 and r_other = 24

let site_reasons : (string * int * int, int) Hashtbl.t = Hashtbl.create 1024

let site_key (p : Globals.pos) = (p.pfile, p.pmin, p.pmax)

let site_reason (p : Globals.pos) : int =
  match Hashtbl.find_opt site_reasons (site_key p) with
  | Some r when r = r_stack -> r_stack_but_heap
  | Some r -> r
  | None -> r_unanalyzed

(* Static summary: unique `new` sites per reason. *)
let stats_summary () : string =
  let counts = Array.make (Array.length stats_reasons) 0 in
  Hashtbl.iter (fun _ r -> counts.(r) <- counts.(r) + 1) site_reasons;
  let total = Hashtbl.length site_reasons in
  let b = Buffer.create 512 in
  Printf.bprintf b "[escape-stats] %d analyzed `new` sites (static, unique positions)\n" total;
  Array.iteri (fun i n ->
    if n > 0 then
      Printf.bprintf b "  %-26s %6d  %5.1f%%\n" stats_reasons.(i) n
        (100.0 *. float_of_int n /. float_of_int (max 1 total))
  ) counts;
  Buffer.contents b

(* Why a class can't be stack-allocated (None = it can); mirrors
   can_stack_alloc_class below. *)
let class_block_reason (c : tclass) : int option =
  if has_class_flag c CExtern || has_class_flag c CInterface then Some r_extern
  else if c.cl_super <> None then Some r_super
  else if FiberusGenClass.needs_mark_function c then Some r_gc_fields
  else if Meta.has (Meta.Custom ":fiberusDestruct") c.cl_meta then Some r_destruct
  else None

(* Check if a class is suitable for stack allocation (simple value-like class) *)
let can_stack_alloc_class (c : tclass) : bool =
  (* Must not have a custom destructor/mark function that needs special handling *)
  not (has_class_flag c CExtern) &&
  (* Must not be an interface *)
  not (has_class_flag c CInterface) &&
  (* Must not extend another class (so it has _obj directly, not _parent) *)
  (match c.cl_super with
  | None -> true
  | Some _ -> false) &&
  (* Must not have GC-pointer fields. Stack-allocated containers are invisible
     to the GC root walker (no GCFrame slot, not in any nursery superblock), so
     any nursery pointer they hold can be reclaimed on the next minor collect —
     leaving a dangling field. Route such classes through normal heap allocation
     instead, where the marker dispatches markFunc transparently.
     Ported from fiberus-gc-rework-4 commit 2d2e2302d. *)
  not (FiberusGenClass.needs_mark_function c) &&
  (* Must not own C memory freed by a GC finalizer: a stack object sits in no
     GC block, so gc_register_finalizable is a no-op and the side buffer leaks
     (StringBuf, 2026-09-25). *)
  not (Meta.has (Meta.Custom ":fiberusDestruct") c.cl_meta)

(* Does a method keep `this` inside the object? True iff every `this` in its
   body is a field read/write target, an ==/!= operand, or the receiver of a
   call to a method that is itself this-safe. A `this` anywhere else (an
   argument, a store, an alias, a closure) leaks the receiver. A cycle is
   assumed safe (co-inductive). Memoized per class field. *)
let this_safe_memo : (string, bool) Hashtbl.t = Hashtbl.create 256

let rec method_this_safe (c : tclass) (cf : tclass_field) : bool =
  let key = Globals.s_type_path c.cl_path ^ "." ^ cf.cf_name in
  match Hashtbl.find_opt this_safe_memo key with
  | Some b -> b
  | None ->
      Hashtbl.replace this_safe_memo key true;
      let safe = ref true in
      let rec strip e = match e.eexpr with
        | TParenthesis e1 | TMeta (_, e1) | TCast (e1, None) -> strip e1
        | _ -> e
      in
      let is_this e = (match (strip e).eexpr with TConst TThis -> true | _ -> false) in
      let rec walk e =
        match e.eexpr with
        | TConst TThis -> safe := false
        | TFunction _ -> Type.iter (fun e -> if is_this e then safe := false) e; scan_closure e
        | TField (obj, FInstance (_, _, f)) when is_this obj ->
            (match f.cf_kind with Var _ -> () | Method _ -> safe := false)
        | TCall ({ eexpr = TField (obj, FInstance (c', _, m)) }, args) when is_this obj ->
            (match m.cf_kind with
             | Method _ -> if not (method_this_safe c' m) then safe := false
             | Var _ -> safe := false);
            List.iter walk args
        | TBinop ((OpEq | OpNotEq), a, b) ->
            if not (is_this a) then walk a;
            if not (is_this b) then walk b
        | _ -> Type.iter walk e
      (* inside a closure any `this` is a capture *)
      and scan_closure e =
        match e.eexpr with
        | TConst TThis -> safe := false
        | _ -> Type.iter scan_closure e
      in
      (match cf.cf_expr with
       | Some { eexpr = TFunction tf } -> walk tf.tf_expr
       | _ -> safe := false);
      Hashtbl.replace this_safe_memo key !safe;
      !safe

(* Analyze a function and return a set of variable IDs that can be stack-allocated.

   Sound by construction: a candidate (a local initialized by `new C(...)` of a
   stack-allocatable class) stays on the stack only if EVERY use is known-safe:
   - a field read/write target (v.x, v.x = e, v.x += e) of a var field
   - an == / != operand
   - the receiver of a call to a method that keeps `this` (method_this_safe)
   - re-initialization `v = new C(...)` (same class)
   Anything else — call/ctor argument, store, return, throw, alias
   (`var b = v`, `c ? v : w`), array literal, method value, any use from a
   closure nested deeper than the declaration — is an escape. The constructor
   itself must be this-safe. *)
let analyze_escapes (f : tfunc) : (int, tclass) Hashtbl.t =
  let stack_vars = Hashtbl.create 16 in
  let candidates = Hashtbl.create 16 in   (* v_id -> class *)
  let cand_depth = Hashtbl.create 16 in   (* v_id -> closure depth of its declaration *)
  (* FIBERUS_ESCAPE_STATS bookkeeping: `new` sites bound to each var, and the
     first reason the var escaped. *)
  let var_sites = Hashtbl.create 16 in
  let var_escape = Hashtbl.create 16 in
  let note_site p r =
    if !stats_enabled && not (Hashtbl.mem site_reasons (site_key p)) then
      Hashtbl.replace site_reasons (site_key p) r
  in
  let note_var_site v_id p =
    if !stats_enabled then Hashtbl.add var_sites v_id p
  in
  let rec strip e = match e.eexpr with
    | TParenthesis e1 | TMeta (_, e1) | TCast (e1, None) -> strip e1
    | _ -> e
  in
  let candidate e =
    match (strip e).eexpr with
    | TLocal v when Hashtbl.mem candidates v.v_id -> Some v
    | _ -> None
  in
  let mark_escaped reason v_id =
    if not (Hashtbl.mem var_escape v_id) then Hashtbl.replace var_escape v_id reason;
    Hashtbl.remove stack_vars v_id
  in
  (* Why a `new C` can't bind a stack candidate (None = it can). *)
  let new_block_reason c =
    match class_block_reason c with
    | Some r -> Some r
    | None ->
        (match c.cl_constructor with
         | Some ctor when not (method_this_safe c ctor) -> Some r_ctor_this
         | _ -> None)
  in
  (* A value flows into an escaping context. *)
  let escapes reason e =
    match (strip e).eexpr with
    | TLocal v when Hashtbl.mem candidates v.v_id -> mark_escaped reason v.v_id
    | TNew (c, _, _) ->
        note_site (strip e).epos (match new_block_reason c with Some r -> r | None -> direct_of reason)
    | _ -> ()
  in

  (* depth = closure nesting (0 = the function itself). A closure body is a
     frame of its own: its locals can live there, but a use from a deeper
     closure than the declaration is a capture. *)
  let rec walk depth e =
    let walk_e = walk depth in
    let captured v = Hashtbl.find cand_depth v.v_id <> depth in
    let safe_use v = if captured v then mark_escaped r_capture v.v_id in
    match e.eexpr with
    | TVar (v, Some ({ eexpr = TNew (c, _, args) } as enew)) ->
        let v_tc = FiberusTypeUtils.tc_type_of (follow v.v_type) in
        (match new_block_reason c with
         | Some r -> note_site enew.epos r
         | None when v_tc = FiberusAst.TCFibDynamic -> note_site enew.epos r_dynamic
         | None ->
             Hashtbl.replace candidates v.v_id c;
             Hashtbl.replace cand_depth v.v_id depth;
             Hashtbl.replace stack_vars v.v_id c;
             note_var_site v.v_id enew.epos);
        List.iter (fun a -> escapes r_ctor a; walk_e a) args

    | TBinop (OpAssign, lhs, rhs) when candidate lhs <> None ->
        let v = Option.get (candidate lhs) in
        (match (strip rhs).eexpr with
         | TNew (c, _, args) when Hashtbl.find candidates v.v_id == c && not (captured v) ->
             note_var_site v.v_id (strip rhs).epos;
             List.iter (fun a -> escapes r_ctor a; walk_e a) args
         | _ ->
             mark_escaped r_other v.v_id;
             walk_e rhs)

    | TBinop (OpAssign, { eexpr = TField (obj, _) }, rhs) ->
        escapes r_field rhs;
        walk_e obj;
        walk_e rhs

    | TBinop (OpAssign, { eexpr = TArray (arr, idx) }, rhs) ->
        escapes r_array rhs;
        walk_e arr; walk_e idx; walk_e rhs

    | TBinop ((OpEq | OpNotEq), a, b) ->
        List.iter (fun x -> match candidate x with Some v -> safe_use v | None -> walk_e x) [a; b]

    | TField (obj, FInstance (_, _, cf)) when candidate obj <> None ->
        let v = Option.get (candidate obj) in
        (match cf.cf_kind with
         | Var _ -> safe_use v
         | Method _ -> mark_escaped r_other v.v_id)   (* bound method value *)

    | TCall ({ eexpr = TField (obj, FInstance (c, _, cf)) }, args) when candidate obj <> None ->
        let v = Option.get (candidate obj) in
        (match cf.cf_kind with
         | Method _ when method_this_safe c cf -> safe_use v
         | Method _ -> mark_escaped r_method_this v.v_id
         | Var _ -> safe_use v);   (* calling a function stored in a field *)
        List.iter (fun a -> escapes r_call a; walk_e a) args

    | TCall (func, args) ->
        walk_e func;
        List.iter (fun a -> escapes r_call a; walk_e a) args

    | TNew (c, _, args) ->
        note_site e.epos (match new_block_reason c with Some r -> r | None -> r_direct_other);
        List.iter (fun a -> escapes r_ctor a; walk_e a) args

    | TArrayDecl items ->
        List.iter (fun a -> escapes r_array a; walk_e a) items

    | TReturn (Some e1) -> escapes r_return e1; walk_e e1
    | TThrow e1 -> escapes r_throw e1; walk_e e1

    | TFunction tf -> walk (depth + 1) tf.tf_expr

    (* any other occurrence: alias, ternary arm, switch subject, ... *)
    | TLocal v when Hashtbl.mem candidates v.v_id -> mark_escaped r_other v.v_id

    | _ -> Type.iter walk_e e
  in
  walk 0 f.tf_expr;

  (* Each var-bound site: stack if its var stayed tracked, else the var's
     first escape reason. *)
  if !stats_enabled then
    Hashtbl.iter (fun v_id p ->
      note_site p (if Hashtbl.mem stack_vars v_id then r_stack
                   else match Hashtbl.find_opt var_escape v_id with
                     | Some r -> r
                     | None -> r_direct_other)
    ) var_sites;

  stack_vars

(* Check if a variable can be stack allocated based on escape analysis results *)
let is_stack_allocatable (stack_vars : (int, tclass) Hashtbl.t) (v : tvar) : bool =
  Hashtbl.mem stack_vars v.v_id

(* Get the class for a stack-allocatable variable *)
let get_stack_alloc_class (stack_vars : (int, tclass) Hashtbl.t) (v : tvar) : tclass option =
  try Some (Hashtbl.find stack_vars v.v_id)
  with Not_found -> None

(* Filter void-typed arguments from a function argument list *)
let filter_void_args args =
  let is_void_type t =
    match follow t with
    | TAbstract ({ a_path = ([], "Void") }, []) -> true
    | _ -> false
  in
  List.filter (fun (v, _) -> not (is_void_type v.v_type)) args

(* Extract parameter-to-field mapping from a simple constructor body.
   Returns a list of (param_var_id, field_name) pairs.
   
   This is used to optimize constructors that simply assign parameters to fields,
   allowing direct initialization instead of separate assignment statements. *)
let extract_param_field_mapping (f : tfunc) : (int * string) list =
  let mappings = ref [] in
  let filtered_args = filter_void_args f.tf_args in
  let param_ids = List.map (fun (v, _) -> v.v_id) filtered_args in
  let rec find_mapping e =
    match e.eexpr with
    | TBlock el -> List.iter find_mapping el
    | TBinop (OpAssign, { eexpr = TField ({ eexpr = TConst TThis }, FInstance (_, _, cf)) }, 
              { eexpr = TLocal param_v })
    | TParenthesis { eexpr = TBinop (OpAssign, 
              { eexpr = TField ({ eexpr = TConst TThis }, FInstance (_, _, cf)) }, 
              { eexpr = TLocal param_v }) } ->
        (* Found: this.field = param *)
        if List.mem param_v.v_id param_ids then
          mappings := (param_v.v_id, cf.cf_name) :: !mappings
    | _ -> ()
  in
  find_mapping f.tf_expr;
  !mappings

(* Relax the this-alias transitive-sharing sink below. Default ON; -D
 * FIBERUS_YOUNG_ESCAPE_OFF opts back into the old force-mature rule. Set once
 * from the define in genfiberus.ml (same pattern as FiberusGcRoot.enabled). *)
let young_escape = ref false

(* ============================================================================
 * Fiber-Capture Analysis: Mature Allocation for Cross-Thread Safety
 * ============================================================================
 *
 * Identifies variables whose allocations must go to mature space because they
 * are captured by Fiber.spawn* closures and will be accessed from other threads.
 *
 * Thread-local minor GC can evacuate nursery objects without stopping other
 * threads. If a fiber on Thread 1 holds a pointer to a nursery object on
 * Thread 0, and Thread 0's minor GC evacuates it, Thread 1 gets a dangling
 * pointer. Allocating in mature space avoids this entirely.
 *
 * This is a single-pass dataflow analysis over the function body:
 * 1. Track all local variables initialized from allocations (TNew, TCall)
 * 2. When a Fiber.spawn* call is found, check which tracked variables
 *    are referenced inside the closure argument
 * 3. Those variables are marked as needing mature allocation
 *)

(* Check if a callee expression is a Fiber.spawn/spawnAny/spawnOn/spawnWithStack call *)
let is_fiber_spawn_call callee =
  match callee.eexpr with
  | TField (_, FStatic ({ cl_path = ([], "Fiber") }, { cf_name = ("spawn"|"spawnAny"|"spawnOn"|"spawnWithStack") }))
  | TField (_, FStatic ({ cl_path = (["fiberus"], "Fiber") }, { cf_name = ("spawn"|"spawnAny"|"spawnOn"|"spawnWithStack") })) ->
      true
  | _ -> false

(* Analyze which variables need mature allocation due to fiber-spawn capture.
 * Returns (fiber_mature_vars, this_needs_mature):
 * - fiber_mature_vars: set of var_ids whose allocation sites need gc_force_mature brackets
 * - this_needs_mature: true if `this` (via _gthis alias) is fiber-captured, meaning
 *   the _new() function should use gc_alloc_mature_object_with_class *)
let analyze_fiber_captures (f : tfunc) : (int, unit) Hashtbl.t * bool =
  let alloc_vars = Hashtbl.create 16 in      (* var_id -> unit: vars initialized from allocations *)
  let this_aliases = Hashtbl.create 4 in     (* var_id -> unit: vars initialized from TConst TThis *)
  let fiber_mature = Hashtbl.create 16 in    (* result: vars needing mature allocation *)
  let this_needs_mature = ref false in

  (* Check if expression is a shared container (static field, this.field, or
     fiber_mature var). Recursively checks nested chains like _gthis.sharedPool.
     Ported from fiberus-gc-rework-4. *)
  let rec is_shared_container e =
    match e.eexpr with
    | TField (_, FStatic (_, cf)) ->
        (match cf.cf_kind with Var _ -> true | _ -> false)
    | TField (base, FInstance _) -> is_shared_container base
    | TConst TThis -> true
    | TLocal v ->
        Hashtbl.mem this_aliases v.v_id || Hashtbl.mem fiber_mature v.v_id
    | TCast (inner, _) | TParenthesis inner -> is_shared_container inner
    | _ -> false
  in

  let rec scan e =
    match e.eexpr with
    (* Track variable initialized from an allocation *)
    | TVar (v, Some init) ->
        (match init.eexpr with
        | TNew _ ->
            Hashtbl.replace alloc_vars v.v_id ()
        | TCall _ ->
            Hashtbl.replace alloc_vars v.v_id ()
        | TArrayDecl _ ->
            Hashtbl.replace alloc_vars v.v_id ()
        | TObjectDecl _ ->
            Hashtbl.replace alloc_vars v.v_id ()
        | TConst TThis ->
            Hashtbl.replace alloc_vars v.v_id ();
            Hashtbl.replace this_aliases v.v_id ()
        | TLocal src when Hashtbl.mem fiber_mature src.v_id ->
            (* Propagate: var assigned from a shared variable inherits shared status *)
            Hashtbl.replace alloc_vars v.v_id ();
            Hashtbl.replace fiber_mature v.v_id ()
        | TField ({ eexpr = TLocal obj }, _) when Hashtbl.mem fiber_mature obj.v_id ->
            (* Propagate: var read from a field of a shared object is shared *)
            Hashtbl.replace alloc_vars v.v_id ();
            Hashtbl.replace fiber_mature v.v_id ()
        | _ -> ());
        scan init

    (* Detect Fiber.spawn*(function(...) { body }) calls *)
    | TCall (callee, args) when is_fiber_spawn_call callee ->
        (* Check which alloc_vars are referenced inside the closure arguments *)
        List.iter (fun arg ->
          match arg.eexpr with
          | TFunction tf ->
              let rec find_refs e =
                match e.eexpr with
                | TLocal v when Hashtbl.mem alloc_vars v.v_id ->
                    Hashtbl.replace fiber_mature v.v_id ();
                    (* If this is a this-alias, flag this_needs_mature *)
                    if Hashtbl.mem this_aliases v.v_id then
                      this_needs_mature := true
                | _ -> Type.iter find_refs e
              in
              find_refs tf.tf_expr
          | _ -> ()
        ) args;
        (* Also recurse into callee and args normally *)
        scan callee;
        List.iter scan args

    (* Detect shared container store pattern: sharedMap.set(key, value) — the
       value var becomes shared. Covers StaticClass.map.set, this.cache.set,
       _gthis.pool.set, etc. Ported from fiberus-gc-rework-4. *)
    | TCall ({ eexpr = TField (map_expr, FInstance (_, _, { cf_name = "set" })) }, [_key; value])
      when is_shared_container map_expr ->
        (match value.eexpr with
        | TLocal v when Hashtbl.mem alloc_vars v.v_id ->
            Hashtbl.replace fiber_mature v.v_id ()
        | _ -> ());
        Type.iter scan e

    (* Detect transitive sharing: method call on an already-shared variable.
       Any alloc_var argument becomes mature too (e.g., pool.send(newObj)).

       With young_escape (default ON), this-alias (_gthis) receivers are NOT
       sharing sinks: _gthis is spawn-captured in every fiber closure that
       touches instance state, so treating it as one force-matures the
       arguments of EVERY instance-method call in fiber closure bodies —
       benchs/mandelbrot allocated all ~140M loop temps in mature space
       (this.complexAdd(this.complexSquare(val), offset)), 7.5x slower than
       hxcpp. GC-graph-wise the relaxation is covered: pointer-field stores
       emit FIBRIX_WRITE_BARRIER (mature->young remset, cross-thread via
       owningNursery) and the strict-STW minor scans every fiber's GCFrame
       chain on all carriers (scheduler_gc_scan_all_fibers).

       Default flipped ON 2026-07-28: the task#35 residual that made the
       relaxation crash (tecdoc gate A/B 2026-07-27: relaxed 14/16 vs 16/16)
       was fixed by the round-3 STW fixes (global gc_disable vs STW minor,
       FD.hx stale-receiver barriers, json gc_disable brackets,
       suspended_fibers UAF) — verified by 2 consecutive relaxed 16x8 gates
       on the final tree (128 clean runs; see fiberus 455de39 for why the
       later "residual" sightings were a detector epoch-wrap artifact).
       -D FIBERUS_YOUNG_ESCAPE_OFF restores the old force-mature rule. *)
    | TCall ({ eexpr = TField ({ eexpr = TLocal obj_var }, _) }, args)
      when Hashtbl.mem fiber_mature obj_var.v_id
           && not (!young_escape && Hashtbl.mem this_aliases obj_var.v_id) ->
        List.iter (fun arg ->
          let rec mark_locals e =
            match e.eexpr with
            | TLocal v when Hashtbl.mem alloc_vars v.v_id ->
                Hashtbl.replace fiber_mature v.v_id ()
            | _ -> Type.iter mark_locals e
          in
          mark_locals arg
        ) args;
        Type.iter scan e

    (* Detect: sharedObj.field = value — value becomes mature *)
    | TBinop (OpAssign, { eexpr = TField ({ eexpr = TLocal obj_var }, _) }, value)
      when Hashtbl.mem fiber_mature obj_var.v_id ->
        (match value.eexpr with
        | TLocal v when Hashtbl.mem alloc_vars v.v_id ->
            Hashtbl.replace fiber_mature v.v_id ()
        | TArray ({ eexpr = TLocal arr_var }, _) when Hashtbl.mem alloc_vars arr_var.v_id ->
            Hashtbl.replace fiber_mature arr_var.v_id ()
        | _ -> ());
        Type.iter scan e

    (* Default: recurse into sub-expressions *)
    | _ -> Type.iter scan e
  in
  scan f.tf_expr;

  (* Pass 2: arrays whose elements were marked mature in pass 1 also need
     their `.push(value)` arguments marked mature. Two-pass because the array
     must be known fiber_mature before we can propagate to its pushes. *)
  let rec scan2 e =
    match e.eexpr with
    | TCall ({ eexpr = TField ({ eexpr = TLocal arr_var }, FInstance (_, _, { cf_name = "push" })) }, [value])
      when Hashtbl.mem fiber_mature arr_var.v_id ->
        let rec mark_locals e =
          match e.eexpr with
          | TLocal v when Hashtbl.mem alloc_vars v.v_id ->
              Hashtbl.replace fiber_mature v.v_id ()
          | _ -> Type.iter mark_locals e
        in
        mark_locals value;
        Type.iter scan2 e
    | _ -> Type.iter scan2 e
  in
  scan2 f.tf_expr;

  (fiber_mature, !this_needs_mature)

(* Result type for escape analysis of a function *)
type escape_result = {
  stack_allocatable : (int, tclass) Hashtbl.t;  (* var_id -> class that can be stack allocated *)
  param_field_map : (int * string) list;        (* param_id -> field_name for constructor optimization *)
  fiber_mature_vars : (int, unit) Hashtbl.t;    (* var_id set: must allocate in mature space *)
  this_needs_mature : bool;                     (* constructor's this must be mature-allocated *)
}

(* Perform full escape analysis on a function *)
let analyze_function (f : tfunc) : escape_result =
  let (fiber_mature, this_mature) = analyze_fiber_captures f in
  {
    stack_allocatable = analyze_escapes f;
    param_field_map = extract_param_field_mapping f;
    fiber_mature_vars = fiber_mature;
    this_needs_mature = this_mature;
  }

(* ============================================================================
 * Control Flow Analysis
 * ============================================================================ *)

(* Check if an expression ends with a return statement.
 * Used to avoid generating redundant cleanup code after returns,
 * since return statements already handle their own cleanup. *)
let rec ends_with_return e =
  match e.eexpr with
  | TReturn _ -> true
  | TBlock el when el <> [] -> ends_with_return (List.hd (List.rev el))
  | TIf (_, then_e, Some else_e) -> ends_with_return then_e && ends_with_return else_e
  | TSwitch sw ->
      (* All cases must end with return, including default *)
      let cases_return = List.for_all (fun c -> ends_with_return c.case_expr) sw.switch_cases in
      let default_returns = match sw.switch_default with
        | Some d -> ends_with_return d
        | None -> false
      in
      cases_return && default_returns
  | TTry (try_e, catches) ->
      ends_with_return try_e && List.for_all (fun (_, e) -> ends_with_return e) catches
  | TWhile (_, body, DoWhile) -> ends_with_return body  (* do-while might fall through *)
  | _ -> false
