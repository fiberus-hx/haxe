(*
 * FiberusEscape - Escape analysis for stack allocation optimization
 *
 * Determines which local variables holding newly allocated objects can be
 * stack-allocated instead of heap-allocated. A variable can be stack-allocated if:
 * 1. It's assigned directly from a TNew expression
 * 2. It has no super-class
 * 3. The object never "escapes" - i.e., it's never:
 *    - Stored in a field of another object
 *    - Stored in an array
 *    - Passed to a function call (except for field access on 'this')
 *    - Returned from the function
 *    - Captured by a closure
 *    - Thrown as an exception
 *
 * Stack-allocated objects:
 * - Don't need gc_alloc (allocated on C stack)
 * - Don't need gc_push_temp_root (stack is scanned conservatively)
 * - Are automatically freed when the function returns
 *)

open Ast
open Type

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

(* Analyze a function and return a set of variable IDs that can be stack-allocated *)
let analyze_escapes (f : tfunc) : (int, tclass) Hashtbl.t =
  let stack_vars = Hashtbl.create 16 in
  let escaped_vars = Hashtbl.create 16 in
  
  (* Mark a variable as escaped *)
  let mark_escaped v_id =
    Hashtbl.replace escaped_vars v_id true;
    Hashtbl.remove stack_vars v_id
  in
  
  (* Check if an expression references a tracked variable *)
  let rec get_local_var_id e =
    match e.eexpr with
    | TLocal v -> Some v.v_id
    | TParenthesis e -> get_local_var_id e
    | _ -> None
  in
  
  (* Mark variable as escaped if it's a tracked allocation *)
  let mark_if_tracked e =
    match get_local_var_id e with
    | Some v_id when Hashtbl.mem stack_vars v_id -> mark_escaped v_id
    | _ -> ()
  in
  
  (* Recursively analyze an expression for escapes *)
  let rec analyze e =
    match e.eexpr with
    (* Track new allocations assigned to local variables *)
    | TVar (v, Some { eexpr = TNew (c, _, args) }) when can_stack_alloc_class c ->
        (* Only track if not already escaped, and only if the variable's declared
           type is compatible with concrete class access. Variables typed as Dynamic
           will be used with dynamic dispatch (fib_dynamic_get_field etc.) which
           requires FibDynamic boxing, not a concrete class pointer. *)
        let v_tc = FiberusTypeUtils.tc_type_of (follow v.v_type) in
        if not (Hashtbl.mem escaped_vars v.v_id) && v_tc <> FiberusAst.TCFibDynamic then
          Hashtbl.replace stack_vars v.v_id c;
        (* Constructor arguments escape - they're stored in the new object's fields *)
        List.iter (fun arg ->
          mark_if_tracked arg;
          analyze arg
        ) args
    
    (* Reassignment to a tracked variable - the NEW value might escape *)
    | TBinop (OpAssign, { eexpr = TLocal v }, ({ eexpr = TNew (c, _, args) })) 
        when can_stack_alloc_class c ->
        (* If reassigning, keep tracking if it's still a direct TNew *)
        let v_tc = FiberusTypeUtils.tc_type_of (follow v.v_type) in
        if not (Hashtbl.mem escaped_vars v.v_id) && v_tc <> FiberusAst.TCFibDynamic then
          Hashtbl.replace stack_vars v.v_id c;
        (* Constructor arguments escape - they're stored in the new object's fields *)
        List.iter (fun arg ->
          mark_if_tracked arg;
          analyze arg
        ) args
    
    (* Assignment to field - RHS escapes *)
    | TBinop (OpAssign, { eexpr = TField _ }, rhs) ->
        mark_if_tracked rhs;
        analyze rhs
    
    (* Assignment to array - RHS escapes *)
    | TBinop (OpAssign, { eexpr = TArray _ }, rhs) ->
        mark_if_tracked rhs;
        analyze rhs
    
    (* Return - value escapes *)
    | TReturn (Some e) ->
        mark_if_tracked e;
        analyze e
    
    (* Throw - value escapes *)
    | TThrow e ->
        mark_if_tracked e;
        analyze e
    
    (* Function call - all arguments escape (conservative) *)
    (* Exception: field access on tracked var is OK (e.g., val.i) *)
    | TCall (func, args) ->
        (* The function itself might be a tracked var (if it's a closure field) *)
        analyze func;
        (* All arguments escape *)
        List.iter (fun arg ->
          mark_if_tracked arg;
          analyze arg
        ) args
    
    (* Closure/function expression - captured variables escape *)
    | TFunction tf ->
        (* Any variable used in the closure body that's from outer scope escapes *)
        let rec find_captures e =
          match e.eexpr with
          | TLocal v ->
              (* If this variable is tracked, it's being captured - mark escaped *)
              if Hashtbl.mem stack_vars v.v_id then
                mark_escaped v.v_id
          | _ -> Type.iter find_captures e
        in
        find_captures tf.tf_expr
    
    (* Field access is OK - we're just reading from the object *)
    | TField (obj, _) ->
        analyze obj
    
    (* Array access is OK for reading *)
    | TArray (arr, idx) ->
        analyze arr;
        analyze idx
    
    (* Constructor call in other contexts - arguments escape *)
    | TNew (_, _, args) ->
        List.iter (fun arg ->
          mark_if_tracked arg;
          analyze arg
        ) args
    
    (* Default: recurse into sub-expressions *)
    | _ ->
        Type.iter analyze e
  in
  
  (* Analyze the function body *)
  analyze f.tf_expr;
  
  (* Return only non-escaped variables *)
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
