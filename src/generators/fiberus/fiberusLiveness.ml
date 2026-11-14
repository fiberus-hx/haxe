(*
 * FiberusLiveness - backward liveness analysis over the TCS statement body
 *
 * Part of the liveness-at-safepoint GC-rooting rework
 * (plan: serialized-strolling-truffle.md). Computes, for each SAFEPOINT
 * (TCSGCSafePoint, TCSYieldPoint, and every allocating temp-binding produced by
 * FiberusNormalize), the set of managed (needs_gc_tracking) value names that are
 * LIVE ACROSS it - exactly the set fiberusGcRoot must place in GCFrame slots.
 *
 * Design (Phase 2):
 *   - Lattice: sets of managed value names; join = union; bottom = empty.
 *   - Backward transfer: live_in = use(s) U (live_out(s) \ def(s)).
 *   - Structured CFG (no general lowering needed): TCSIf = use(cond) U both
 *     branches; TCSSwitch = use(sw) U all arms; TCSReturn = use(e).
 *   - Loops (TCSWhile/TCSFor): fixpoint for the back-edge (monotone over the
 *     finite name set => terminates in ~2 rounds).
 *   - TCSGoto/TCSLabel: if any goto exists in the function, conservatively root
 *     all managed names read anywhere in it (sound, rare).
 *   - TCSRaw: opaque => treat as a safepoint that gens all in-scope managed names.
 *)

open FiberusAst

module StringSet = Set.Make (String)

let needs_gc_root_tc = FiberusTypeUtils.needs_gc_root

(* ------------------------------------------------------------------ *)
(* Managed-name registry: tracks the declared type of every managed     *)
(* local (TCSVar + function params).  Filled by a pre-pass; used both   *)
(* to filter "use" sets (only managed names matter for rooting) and by  *)
(* GcRoot to look up the type when calling gc_frame_add_slot.           *)
(* ------------------------------------------------------------------ *)

let managed_types : (string, tc_type) Hashtbl.t ref = ref (Hashtbl.create 0)

let register name typ =
  if needs_gc_root_tc typ && not (Hashtbl.mem !managed_types name) then
    Hashtbl.replace !managed_types name typ

let is_managed name = Hashtbl.mem !managed_types name

(* ------------------------------------------------------------------ *)
(* USE: collect MANAGED locals read by an expression.                   *)
(* DEF: a TCSVar binds its name; a TCSGCFrameAssign / direct TCEAssign  *)
(* to TCELocal x re-defines x (kills its incoming live).                *)
(* ------------------------------------------------------------------ *)

let add_use acc name =
  if is_managed name then StringSet.add name acc else acc

let rec use_expr (acc : StringSet.t) (e : tc_expr) : StringSet.t =
  (* Walk into pending_stmts and nested expressions. *)
  let acc = List.fold_left use_stmt acc e.pending_stmts in
  match e.cexpr with
  | TCELocal name -> add_use acc name
  | TCEInt _ | TCEInt64 _ | TCEFloat _ | TCEString _ | TCERawString _
  | TCEBool _ | TCENull | TCEThis | TCESizeOf _
  | TCEStatic _ | TCEEnumConst _ | TCERaw _
  | TCEAllocCtx _ | TCEStackAlloc _ -> acc
  | TCEClosureCreate cc ->
      (* Captures are pre-rendered C expressions; a bare-identifier capture IS
       * a read of that local at the creation site. Without counting it, a
       * local whose only remaining use is being captured is never live-across
       * → never slotted → the closure captures a stale (moved) pointer
       * (2026-07-22 V2 root-cause: unhealed captures under burst). Non-bare
       * capture_exprs ("_gc.x", literals) don't match is_managed and fall out. *)
      List.fold_left (fun a (cap_expr, _vn, _t) -> add_use a cap_expr)
        acc cc.cc_captures
  | TCEAlloc (_, None) -> acc
  | TCEAlloc (_, Some sz) -> use_expr acc sz
  | TCEField (sub, _) | TCEArrow (sub, _) | TCEDot (sub, _) ->
      use_expr acc sub
  | TCEParentField (sub, _, _) -> use_expr acc sub
  | TCEDeref sub | TCEAddrOf sub -> use_expr acc sub
  | TCEBinop (_, a, b) -> use_expr (use_expr acc a) b
  | TCEUnop (_, sub) -> use_expr acc sub
  | TCEAssign (lhs, rhs) ->
      (* For "x = rhs" we DO read x only if lhs is not a bare local.
       * The DEF side of a bare TCELocal is handled by use_stmt below. *)
      let acc = match lhs.cexpr with
        | TCELocal _ -> acc           (* pure def, not a use *)
        | _ -> use_expr acc lhs       (* sub-expr (e.g. a.b = ...) *)
      in
      use_expr acc rhs
  | TCEAssignOp (_, lhs, rhs) ->
      (* "x += rhs" reads AND writes x; safest is to count it as a use. *)
      use_expr (use_expr acc lhs) rhs
  | TCECast (_, sub) -> use_expr acc sub
  | TCETernary (c, t, f) -> use_expr (use_expr (use_expr acc c) t) f
  | TCEComma es -> List.fold_left use_expr acc es
  | TCECall (target, args) ->
      let acc = match target with
        | TCTFuncPtr fp -> use_expr acc fp
        | _ -> acc
      in
      List.fold_left use_expr acc args
  | TCEVtableCall r ->
      let acc = use_expr acc r.obj in
      List.fold_left use_expr acc r.args
  | TCEClosureCall r ->
      let acc = use_expr acc r.closure in
      List.fold_left use_expr acc r.args
  | TCEDynamicCall r ->
      let acc = use_expr acc r.closure in
      List.fold_left use_expr acc r.args
  | TCEMethodClosure r ->
      (match r.mc_obj with Some o -> use_expr acc o | None -> acc)
  | TCEArrayGet acc' -> use_expr (use_expr acc acc'.arr) acc'.idx
  | TCEArraySet (acc', v) ->
      use_expr (use_expr (use_expr acc acc'.arr) acc'.idx) v
  | TCEArrayDecl (es, _) -> List.fold_left use_expr acc es
  | TCEArrayLength (sub, _) -> use_expr acc sub
  | TCEArrayFromValues r -> List.fold_left use_expr acc r.afv_values
  | TCEBox (sub, _) | TCEUnbox (sub, _) -> use_expr acc sub
  | TCEEnumIndex sub -> use_expr acc sub
  | TCEEnumParam (sub, _) -> use_expr acc sub
  | TCEEnumConstruct (_, _, args) -> List.fold_left use_expr acc args
  | TCENew (_, args) -> List.fold_left use_expr acc args
  | TCEInstanceOf (sub, _) -> use_expr acc sub
  | TCEAnonObject (fields, _) ->
      List.fold_left (fun a (_, ve) -> use_expr a ve) acc fields
  | TCEStringConcat (a, b) | TCEStringEq (a, b) | TCEStringCompare (a, b) ->
      use_expr (use_expr acc a) b
  | TCEStringLength sub -> use_expr acc sub
  | TCEBlock (stmts, eopt) ->
      let acc = List.fold_left use_stmt acc stmts in
      (match eopt with Some r -> use_expr acc r | None -> acc)

(* Conservative top-level "uses" of a statement (ignoring control-flow joins —
 * those are handled in [transfer] below). *)
and use_stmt (acc : StringSet.t) (s : tc_stmt) : StringSet.t =
  match s with
  | TCSExpr e | TCSThrow e -> use_expr acc e
  | TCSVar { vd_init = Some e; _ } -> use_expr acc e
  | TCSVar _ -> acc
  | TCSReturn (Some e) -> use_expr acc e
  | TCSReturn None -> acc
  | TCSIf (c, _, _) -> use_expr acc c
  | TCSWhile (c, _, _) -> use_expr acc c
  | TCSFor (init, condo, incro, _) ->
      let acc = match init with
        | TCForVar { vd_init = Some e; _ } -> use_expr acc e
        | TCForExpr (Some e) -> use_expr acc e
        | _ -> acc
      in
      let acc = match condo with Some e -> use_expr acc e | None -> acc in
      (match incro with Some e -> use_expr acc e | None -> acc)
  | TCSSwitch sw ->
      let acc = use_expr acc sw.sw_expr in
      let acc = List.fold_left (fun a (vals, body) ->
        let a = List.fold_left use_expr a vals in
        List.fold_left use_stmt a body
      ) acc sw.sw_cases in
      (match sw.sw_default with
       | Some body -> List.fold_left use_stmt acc body
       | None -> acc)
  | TCSBlock stmts -> List.fold_left use_stmt acc stmts
  | TCSTry t ->
      let acc = List.fold_left use_stmt acc t.try_body in
      List.fold_left (fun a c -> List.fold_left use_stmt a c.catch_body) acc t.try_catches
  | TCSGCPush e -> use_expr acc e
  | TCSGCFrameAssign (_, _, e) -> use_expr acc e
  | TCSForceMature inner -> use_stmt acc inner
  | TCSEmpty | TCSBreak | TCSContinue | TCSGoto _ | TCSLabel _
  | TCSGCPop _ | TCSGCCtx | TCSGCSafePoint | TCSGCRootCheck _
  | TCSGCFrameDecl _ | TCSGCFramePop _ | TCSYieldPoint
  | TCSStackFrame _ | TCSLine _ | TCSRaw _ | TCSComment _ -> acc

(* ------------------------------------------------------------------ *)
(* Allocating-call test (mirrors FiberusConvert.is_allocating_expr).    *)
(* Used to recognise TCSVar / TCSGCFrameAssign whose init is an alloc   *)
(* triggering a GC safepoint.                                           *)
(* ------------------------------------------------------------------ *)

let rec is_allocating (e : tc_expr) : bool =
  match e.cexpr with
  | TCEStringConcat _ -> true
  | TCECall (TCTFunc fname, _) ->
      (match fname with
       | "fib_string_new" | "fib_string_new_len" | "fib_string_from_int"
       | "fib_string_from_float" | "fib_string_from_int64" | "fib_string_format"
       | "fib_string_substring" | "fib_string_substr" | "fib_string_from_char_code"
       | "fib_dynamic_to_string" | "fib_dynamic_extract_string"
       | "fib_array_new" | "fib_anon_new" -> true
       | _ -> false)
  | TCENew _ -> true
  | TCEAnonObject _ -> true
  | TCEArrayDecl _ -> true
  | TCEClosureCreate _ -> true
  | TCECall _ when needs_gc_root_tc e.ctype -> true
  | TCEVtableCall _ when needs_gc_root_tc e.ctype -> true
  | TCEDynamicCall _ -> true
  | TCEClosureCall _ -> true
  | TCEBox (sub, _) -> is_allocating sub
  | TCETernary (_, t, f) -> is_allocating t || is_allocating f
  | TCEBlock (_, Some result) -> is_allocating result
  | TCECast (_, sub) -> is_allocating sub
  (* TCEUnbox materializes a runtime call (unbox_from_dynamic).  When the
   * target is TCFibString the unbox is `fib_dynamic_coerce_string` which CAN
   * allocate; for other managed targets the result is still a managed pointer
   * that needs slotting if held across a safepoint. *)
  | TCEUnbox (sub, t) -> needs_gc_root_tc t || is_allocating sub
  | _ -> false

(* A statement is a SAFEPOINT if a GC may run between its "in" and "out"
 * program point.  These are exactly the points the FRAME_GAP detector
 * cares about.
 *
 * NOTE: any TCECall/TCEVtableCall/TCEDynamicCall/TCEClosureCall is a safepoint
 * even when its return type is void — the callee may allocate or yield.  The
 * [is_allocating] check above only catches CALLS that RETURN a managed value;
 * void-returning user/vtable calls are equally a GC hazard for ANY managed
 * local held across them. *)
let rec expr_contains_call (e : tc_expr) : bool =
  match e.cexpr with
  | TCECall (t, args) when no_safepoint_call t -> List.exists expr_contains_call args
  | TCECall _ | TCEVtableCall _ | TCEDynamicCall _ | TCEClosureCall _ -> true
  | TCENew _ -> true                          (* triggers allocator → GC *)
  | TCEStringConcat _ -> true                 (* allocator call *)
  | TCEAnonObject _ -> true                   (* allocator call *)
  | TCEArrayDecl _ -> true                    (* allocator call *)
  | TCEClosureCreate _ -> true                (* allocator call *)
  | TCEBox (sub, _) | TCEUnbox (sub, _) -> expr_contains_call sub
  | TCECast (_, sub) -> expr_contains_call sub
  | TCEDot (sub, _) | TCEArrow (sub, _) | TCEParentField (sub, _, _) ->
      expr_contains_call sub
  | TCEArrayGet { arr; idx; _ } -> expr_contains_call arr || expr_contains_call idx
  | TCETernary (c, t, f) ->
      expr_contains_call c || expr_contains_call t || expr_contains_call f
  | TCEBinop (_, a, b) -> expr_contains_call a || expr_contains_call b
  | TCEUnop (_, sub) -> expr_contains_call sub
  | TCEAssign (lhs, rhs) | TCEAssignOp (_, lhs, rhs) ->
      expr_contains_call lhs || expr_contains_call rhs
  | TCEComma es -> List.exists expr_contains_call es
  | TCEBlock (_, Some r) -> expr_contains_call r
  | _ -> false

(* STRICT test: true only when [e] certainly has no safepoint. Every node kind
 * listed here prints as a plain C operator or memory access (and the barrier
 * macros of [no_safepoint_call]); every other kind counts as a safepoint.
 * [expr_contains_call] above has the opposite default, so a pass that removes
 * a check must use this one. *)
let rec expr_no_safepoint (e : tc_expr) : bool =
  e.pending_stmts = [] &&
  match e.cexpr with
  | TCEInt _ | TCEInt64 _ | TCEFloat _ | TCEString _ | TCERawString _ | TCEBool _
  | TCENull | TCEThis | TCESizeOf _ | TCELocal _ | TCEStatic _ | TCEEnumConst _ -> true
  | TCEField (s, _) | TCEArrow (s, _) | TCEDot (s, _) | TCEParentField (s, _, _)
  | TCEDeref s | TCEUnop (_, s) | TCECast (_, s) | TCEEnumIndex s | TCEEnumParam (s, _) ->
      expr_no_safepoint s
  | TCEBinop (_, a, b) | TCEAssign (a, b) | TCEAssignOp (_, a, b) ->
      expr_no_safepoint a && expr_no_safepoint b
  | TCETernary (c, t, f) -> expr_no_safepoint c && expr_no_safepoint t && expr_no_safepoint f
  | TCEComma es -> List.for_all expr_no_safepoint es
  | TCECall (t, args) when no_safepoint_call t -> List.for_all expr_no_safepoint args
  | _ -> false

let stmt_is_safepoint (s : tc_stmt) : bool =
  match s with
  | TCSGCSafePoint | TCSYieldPoint -> true
  | TCSRaw _ -> true               (* opaque: conservatively a safepoint *)
  | TCSVar { vd_init = Some e; _ } -> is_allocating e || expr_contains_call e
  | TCSGCFrameAssign (_, _, e) -> is_allocating e || expr_contains_call e
  | TCSExpr e -> is_allocating e || expr_contains_call e
  | TCSReturn (Some e) -> is_allocating e || expr_contains_call e
  | TCSThrow e -> is_allocating e || expr_contains_call e
  | _ -> false

(* ------------------------------------------------------------------ *)
(* Backward dataflow.                                                   *)
(*                                                                      *)
(* analyze stmts : returns the UNION of live_in across every safepoint  *)
(* statement encountered (this is exactly the set of names that need a  *)
(* GCFrame slot - we don't care WHICH safepoint, just the union).       *)
(* ------------------------------------------------------------------ *)

(* Live-across accumulator (mutable, threaded through the recursion to
 * avoid passing it as a return value everywhere). *)
let live_across : StringSet.t ref = ref StringSet.empty

let record_live_across set = live_across := StringSet.union !live_across set

(* def(s): the set of MANAGED local names this statement REDEFINES.  Only
 * bare local assignments / TCSVar decls / TCSGCFrameAssign count.  Field
 * stores etc. don't redefine the name's value pointer. *)
let def_of_stmt (s : tc_stmt) : StringSet.t =
  match s with
  | TCSVar vd when is_managed vd.vd_name -> StringSet.singleton vd.vd_name
  | TCSExpr { cexpr = TCEAssign ({ cexpr = TCELocal n; _ }, _); _ } when is_managed n ->
      StringSet.singleton n
  | TCSGCFrameAssign (_, slot, _) when is_managed slot -> StringSet.singleton slot
  | _ -> StringSet.empty

(* Conservative "in-scope managed names" used by TCSRaw and TCSGoto fallbacks. *)
let all_managed_in (stmts : tc_stmt list) : StringSet.t =
  Hashtbl.fold (fun k _ acc -> StringSet.add k acc) !managed_types StringSet.empty
  |> (fun s -> ignore stmts; s)

(* transfer_list: process a list of stmts BACKWARD, threading live_out from
 * the tail to the head.  Records live_across at every safepoint. *)
let rec transfer_list (stmts : tc_stmt list) (live_out : StringSet.t) : StringSet.t =
  List.fold_right (fun s acc -> transfer_stmt s acc) stmts live_out

and transfer_stmt (s : tc_stmt) (live_out : StringSet.t) : StringSet.t =
  (* If THIS statement is a safepoint, anything live AFTER it is live ACROSS
   * it - record now, before subtracting defs / adding uses. *)
  if stmt_is_safepoint s then record_live_across live_out;
  match s with
  | TCSEmpty | TCSBreak | TCSContinue | TCSGoto _ | TCSLabel _
  | TCSGCPop _ | TCSGCCtx | TCSGCSafePoint | TCSGCRootCheck _
  | TCSGCFrameDecl _ | TCSGCFramePop _ | TCSYieldPoint
  | TCSStackFrame _ | TCSLine _ | TCSComment _ -> live_out
  | TCSRaw _ ->
      (* Opaque: conservatively gen ALL managed names currently in scope. *)
      let all = all_managed_in [] in
      StringSet.union all live_out
  | TCSExpr _ | TCSThrow _ ->
      let uses = use_stmt StringSet.empty s in
      StringSet.union uses live_out
  | TCSReturn _ ->
      use_stmt StringSet.empty s        (* return: live_out below is empty *)
  | TCSGCPush e ->
      StringSet.union (use_expr StringSet.empty e) live_out
  | TCSVar vd ->
      let defs = def_of_stmt s in
      let uses = match vd.vd_init with
        | Some e -> use_expr StringSet.empty e
        | None -> StringSet.empty
      in
      StringSet.union uses (StringSet.diff live_out defs)
  | TCSGCFrameAssign (_, _, e) ->
      let defs = def_of_stmt s in
      let uses = use_expr StringSet.empty e in
      StringSet.union uses (StringSet.diff live_out defs)
  | TCSBlock stmts -> transfer_list stmts live_out
  | TCSForceMature inner -> transfer_stmt inner live_out
  | TCSIf (c, t_body, e_body) ->
      let live_then = transfer_list t_body live_out in
      let live_else = match e_body with
        | Some b -> transfer_list b live_out
        | None -> live_out
      in
      let merged = StringSet.union live_then live_else in
      let result = StringSet.union (use_expr StringSet.empty c) merged in
      (* Condition-embedded calls are safepoints; stmt_is_safepoint never sees
       * compound statements, so record here or a name live ONLY across the
       * condition call is never slotted (2026-07-22 V2 gap). Over-approximate
       * with everything live at the condition point — sound. *)
      if expr_contains_call c then record_live_across result;
      result
  | TCSWhile (c, body, _) ->
      (* Fixpoint: body may flow back to itself.  Monotone over finite name
       * set; ~2 iterations suffice. *)
      let cond_use = use_expr StringSet.empty c in
      let iterate cur =
        let in_body = transfer_list body (StringSet.union cur cond_use) in
        StringSet.union in_body cond_use
      in
      let l1 = iterate live_out in
      let l2 = iterate (StringSet.union l1 live_out) in
      let result = StringSet.union l2 live_out in
      (* The condition call re-runs every iteration: everything live at the
       * loop head crosses it (see TCSIf note). *)
      if expr_contains_call c then record_live_across result;
      result
  | TCSFor (init, condo, incro, body) ->
      let cond_use = match condo with
        | Some e -> use_expr StringSet.empty e
        | None -> StringSet.empty
      in
      let incr_use = match incro with
        | Some e -> use_expr StringSet.empty e
        | None -> StringSet.empty
      in
      let iterate cur =
        let body_out = StringSet.union (StringSet.union cur cond_use) incr_use in
        let in_body = transfer_list body body_out in
        StringSet.union (StringSet.union in_body cond_use) incr_use
      in
      let l1 = iterate live_out in
      let l2 = iterate (StringSet.union l1 live_out) in
      let init_use = match init with
        | TCForVar { vd_init = Some e; _ } -> use_expr StringSet.empty e
        | TCForExpr (Some e) -> use_expr StringSet.empty e
        | _ -> StringSet.empty
      in
      let result = StringSet.union init_use (StringSet.union l2 live_out) in
      (* init/cond/incr calls are safepoints outside any safepoint STATEMENT
       * (see TCSIf note). *)
      let init_has_call = match init with
        | TCForVar { vd_init = Some e; _ } -> expr_contains_call e
        | TCForExpr (Some e) -> expr_contains_call e
        | _ -> false
      in
      let cond_has_call = match condo with Some e -> expr_contains_call e | None -> false in
      let incr_has_call = match incro with Some e -> expr_contains_call e | None -> false in
      if init_has_call || cond_has_call || incr_has_call then record_live_across result;
      result
  | TCSSwitch sw ->
      let scrut = use_expr StringSet.empty sw.sw_expr in
      let arms = List.fold_left (fun acc (_, body) ->
        StringSet.union acc (transfer_list body live_out)
      ) StringSet.empty sw.sw_cases in
      let dflt = match sw.sw_default with
        | Some b -> transfer_list b live_out
        | None -> live_out
      in
      let result = StringSet.union scrut (StringSet.union arms dflt) in
      (* Scrutinee-embedded calls are safepoints (see TCSIf note). *)
      if expr_contains_call sw.sw_expr then record_live_across result;
      result
  | TCSTry t ->
      (* Conservatively: a catch may resume at any safepoint in try_body, so
       * treat the catch's live_in as flowing back into try_body's live_out. *)
      let catch_live = List.fold_left (fun acc c ->
        StringSet.union acc (transfer_list c.catch_body live_out)
      ) StringSet.empty t.try_catches in
      let body_out = StringSet.union live_out catch_live in
      transfer_list t.try_body body_out

(* Does the body contain a TCSGoto anywhere? (break/continue inside try emit
 * gotos — fiberusConvert.ml:4028/7471). *)
let stmts_have_goto (stmts : tc_stmt list) : bool =
  stmts_exist (function TCSGoto _ -> true | _ -> false) stmts

(* Public entry: returns the set of MANAGED names that are live across any
 * safepoint in the body.  Caller is responsible for populating managed_types
 * via [register_all_managed] BEFORE calling. *)
let analyze (stmts : tc_stmt list) : StringSet.t =
  live_across := StringSet.empty;
  let _ = transfer_list stmts StringSet.empty in
  (* Goto fallback, as documented in the header: the backward analysis models
   * goto as fall-through, which UNDER-approximates liveness at the jump (names
   * live at the label may be missed). Rare (break/continue inside try), so be
   * maximally conservative: root every registered managed name — V1-equivalent
   * behavior for just these functions. Previously documented but NOT
   * implemented (2026-07-22 V2 gap). *)
  if stmts_have_goto stmts then record_live_across (all_managed_in stmts);
  !live_across

(* Walk stmts to register every TCSVar's name+type into managed_types.  Caller
 * passes params via [register name typ] separately before calling analyze. *)
let rec register_all_managed (stmts : tc_stmt list) : unit =
  List.iter register_managed_stmt stmts

and register_managed_stmt (s : tc_stmt) : unit =
  match s with
  | TCSVar vd -> register vd.vd_name vd.vd_type
  | TCSBlock stmts | TCSWhile (_, stmts, _) -> register_all_managed stmts
  | TCSIf (_, t, eo) ->
      register_all_managed t;
      (match eo with Some b -> register_all_managed b | None -> ())
  | TCSFor (init, _, _, body) ->
      (match init with
       | TCForVar vd -> register vd.vd_name vd.vd_type
       | _ -> ());
      register_all_managed body
  | TCSSwitch sw ->
      List.iter (fun (_, body) -> register_all_managed body) sw.sw_cases;
      (match sw.sw_default with Some b -> register_all_managed b | None -> ())
  | TCSTry t ->
      register_all_managed t.try_body;
      List.iter (fun c ->
        register c.catch_var c.catch_type;
        register_all_managed c.catch_body
      ) t.try_catches
  | TCSForceMature inner -> register_managed_stmt inner
  | _ -> ()

(* Reset the registry between functions (codegen is single-threaded). *)
let reset () =
  managed_types := Hashtbl.create 32;
  live_across := StringSet.empty
