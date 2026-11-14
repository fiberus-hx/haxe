(*
 * FiberusNormalize - managed-only ANF (the fiberus "mem2reg")
 *
 * Part of the liveness-at-safepoint GC-rooting rework
 * (plan: serialized-strolling-truffle.md). Runs over the converted body BEFORE
 * frame finalization (convert_func hook, after peephole_bytes_alloc_fill).
 *
 * GOAL: bind every *managed* (needs_gc_root) *allocating* (is_allocating)
 * sub-expression that appears in an operand position to a named TCSVar temp,
 * lifting left-to-right. Afterwards a managed allocating value can only appear
 * inside a C-expression tree as a LEAF (TCELocal / _gc.slot / literal), never
 * nested under another expression that might trigger a collection between its
 * production and its use. This structurally eliminates the `h(f(), g())` class
 * (LLVM gcroot's canonical leak) for all operand positions at once, replacing
 * the ad-hoc per-pattern extraction with a uniform pass.
 *
 * Phase 1 only RESTRUCTURES (parity): the lifted temps are plain C locals, not
 * yet GCFrame slots. FiberusGcRoot (Phase 2) slots the live-across subset. So
 * by itself this pass is correctness-neutral (a register-resident value and a
 * bare stack local are equally unrooted under the precise-roots-only GC) — its
 * job is to give every hazard a *nameable home* the liveness pass can root.
 *
 * INVARIANTS (the guards the prior "auto-slot every result" attempt lacked):
 *  1. Idempotent: only `needs_gc_root && is_allocating` values are lifted, and
 *     is_allocating is FALSE for leaves (TCELocal, _gc.slot via TCEDot, literals
 *     except string). After a lift the position holds a TCELocal leaf, so a
 *     re-run is a no-op. Already-extracted ad-hoc temps are leaves => skipped.
 *  2. Eval order preserved: operands lifted left-to-right; preludes are NEVER
 *     hoisted out of a conditionally-evaluated position (RHS of &&/||, ternary
 *     arms) — those subtrees are left verbatim. A *whole* managed ternary in
 *     operand position is still lifted by value, closing the arm gap at the
 *     result without risky if-conversion.
 *  3. pending_stmts preserved on every rebuild ({ e with cexpr = ... }); the
 *     source writer flushes them at the expr's emission point, so lifting an
 *     expr into a TCSVar init keeps its preludes correctly ordered.
 *
 * is_allocating below MIRRORS fiberusConvert.is_allocating_expr (553). It is
 * duplicated rather than shared because fiberusConvert depends on this module
 * (the hook calls FiberusNormalize), so the dependency cannot point back. Keep
 * the two in sync if either changes.
 *)

open FiberusAst

let needs_gc_root_tc = FiberusTypeUtils.needs_gc_root

(* Unique temp names. Distinct `_anf` prefix so they never collide with the
 * ad-hoc extractor's `_gc_tmp%d` (which keeps running in Phase 1). *)
let anf_counter = ref 0
let gen_anf_name () =
  let n = !anf_counter in
  anf_counter := n + 1;
  Printf.sprintf "_anf%d" n

(* Mirror of fiberusConvert.is_allocating_expr (553) — see header note. *)
let rec is_allocating (e : tc_expr) : bool =
  match e.cexpr with
  | TCEStringConcat _ -> true
  | TCECall (TCTFunc "fib_string_new", _) -> true
  | TCECall (TCTFunc "fib_string_new_len", _) -> true
  | TCECall (TCTFunc "fib_string_from_int", _) -> true
  | TCECall (TCTFunc "fib_string_from_float", _) -> true
  | TCECall (TCTFunc "fib_string_from_int64", _) -> true
  | TCECall (TCTFunc "fib_string_format", _) -> true
  | TCECall (TCTFunc "fib_string_substring", _) -> true
  | TCECall (TCTFunc "fib_string_substr", _) -> true
  | TCECall (TCTFunc "fib_string_from_char_code", _) -> true
  | TCECall (TCTFunc "fib_dynamic_to_string", _) -> true
  | TCECall (TCTFunc "fib_dynamic_extract_string", _) -> true
  | TCENew _ -> true
  | TCECall (TCTFunc "fib_array_new", _) -> true
  | TCECall (TCTFunc "fib_anon_new", _) -> true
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
  | TCEString _ -> false  (* FIB_STRING_STATIC: static storage, never moves *)
  | TCELocal _ | TCEInt _ | TCEInt64 _ | TCEFloat _ | TCEBool _ | TCENull -> false
  | TCEUnop _ | TCEBinop _ -> false
  | TCEEnumIndex _ | TCEEnumParam _ | TCEEnumConst _ -> false
  | TCEStringEq _ | TCEStringCompare _ | TCEStringLength _ -> false
  | TCEInstanceOf _ -> false
  | TCEDot (sub, _) | TCEArrow (sub, _) -> is_allocating sub
  | TCEArrayGet { arr; idx; _ } -> is_allocating arr || is_allocating idx
  | TCECast (_, sub) -> is_allocating sub
  (* TCEUnbox materializes a runtime call (unbox_from_dynamic).  When the
   * target is TCFibString the unbox is `fib_dynamic_coerce_string` which CAN
   * allocate (creates a new FibString when the source is non-string).  Even
   * the non-allocating unboxes return a managed pointer extracted from a
   * FibDynamic, which is itself a value that may have come from a moved
   * object — slotting the result is the correct discipline. *)
  | TCEUnbox (sub, t) -> needs_gc_root_tc t || is_allocating sub
  | _ -> false

(* A managed allocating value that is not already a leaf: the lift target. *)
let should_lift (e : tc_expr) : bool =
  needs_gc_root_tc e.ctype && is_allocating e

(* Does evaluating [e] run a safepoint (a call/allocation that may collect)?
 * Local mirror of FiberusLiveness.expr_contains_call (208) — kept here rather
 * than depended-on, same convention as is_allocating above (keep in sync). *)
let rec expr_has_call (e : tc_expr) : bool =
  match e.cexpr with
  | TCECall _ | TCEVtableCall _ | TCEDynamicCall _ | TCEClosureCall _ -> true
  | TCENew _ | TCEStringConcat _ | TCEAnonObject _ | TCEArrayDecl _
  | TCEClosureCreate _ -> true
  | TCEBox (sub, _) | TCEUnbox (sub, _) | TCECast (_, sub) -> expr_has_call sub
  | TCEDot (sub, _) | TCEArrow (sub, _) | TCEParentField (sub, _, _) -> expr_has_call sub
  | TCEArrayGet { arr; idx; _ } -> expr_has_call arr || expr_has_call idx
  | TCETernary (c, t, f) -> expr_has_call c || expr_has_call t || expr_has_call f
  | TCEBinop (_, a, b) -> expr_has_call a || expr_has_call b
  | TCEUnop (_, sub) -> expr_has_call sub
  | TCEAssign (l, r) | TCEAssignOp (_, l, r) -> expr_has_call l || expr_has_call r
  | TCEComma es -> List.exists expr_has_call es
  | TCEBlock (_, Some r) -> expr_has_call r
  | _ -> false

(* A field store through a MANAGED (movable) receiver pointer: obj->f / obj.f
 * where obj is GC-managed. The receiver is materialized via the load barrier
 * (fib_null_check/fib_follow_forward); if a safepoint in the RHS moves obj, a
 * receiver cached in a callee-saved register goes stale -> the store lands on
 * the dead pre-move copy. (Array-element stores and method receivers share this
 * hazard but compile to runtime-helper calls where it is an arg-ordering issue;
 * not observed in the K=8 cores, so not handled here.) *)
let managed_receiver_store (lhs : tc_expr) : bool =
  match lhs.cexpr with
  | TCEArrow (sub, _) | TCEField (sub, _) -> needs_gc_root_tc sub.ctype
  | _ -> false

let mk_local name ctype cpos =
  { cexpr = TCELocal name; ctype; cpos; gc_roots = 0; pending_stmts = [] }

let mk_temp_decl name ctype (init : tc_expr) =
  TCSVar { vd_name = name; vd_type = ctype; vd_init = Some init;
           vd_static = false; vd_const = false; vd_volatile = false }

(* A GCFrame slot read: _gc.name (matches fiberusConvert.gc_frame_ref). *)
let mk_slot_ref frame name ctype cpos =
  let frame_local = { cexpr = TCELocal frame; ctype = TCVoid; cpos; gc_roots = 0; pending_stmts = [] } in
  { cexpr = TCEDot (frame_local, name); ctype; cpos; gc_roots = 0; pending_stmts = [] }

(* Current function's frame name + accumulated (name, type) slots, set by `run`.
 * The lift mirrors each managed temp into a GCFrame slot; `run` hands the slot
 * list back to the caller (convert) to register via gc_frame_add_slot — convert
 * owns conv_ctx, so Normalize cannot call gc_frame_add_slot itself. *)
let cur_frame = ref "_gc"
let lifted_slots : (string * tc_type) list ref = ref []

(* Take the first n elements (the n most-recently prepended _anf slots). *)
let rec take n l = if n <= 0 then [] else match l with [] -> [] | x :: r -> x :: take (n - 1) r

(* Clear-after-last-use: null each given slot so a dead _anf temp stops being a
 * dangling GC root (a stale slot can alias a freed+recycled block under the
 * multi-core GC -> off-by-header markId smear). _anf temps are SINGLE-USE (lifted
 * into exactly one operand position; norm_children drops duplicate pending), and
 * lifts only happen in straight-line statement positions (conditions are left
 * verbatim), so clearing right after the statement that consumed them follows the
 * single use on every path -> sound by construction, NO liveness needed. mk_null
 * is type-aware (NULL for pointer slots, fib_dynamic_null() for FibDynamic); same
 * clear convert emits for its block-local temps at fiberusConvert.ml:6881. *)
let clears_for (slots : (string * tc_type) list) : tc_stmt list =
  List.map (fun (name, typ) -> TCSGCFrameAssign (!cur_frame, name, mk_null typ)) slots

(* Argument-list safepoint serialization (task#30, 2026-06-12): C argument
 * evaluation order is unspecified, and by-value managed siblings (FibDynamic /
 * pointer slot reads) are materialized into the outgoing argument area — which
 * is NOT a GC root. If another argument's evaluation embeds an allocating
 * call, the already-materialized sibling copy goes stale when a minor moves
 * the object (measured: ArticleRecordUtils criteria anon field "rawValue"
 * holding a husk pointer; EVAC_LEFT_FWDSTUB detector; FIBERUS_NONMOVING=1
 * suppressing all crashes confirms the moving window). Managed-RESULT call
 * args are already slot-lifted by norm_operand (is_allocating's managed-call
 * catch-all); what remains are non-managed-result expressions — e.g. bool
 * &&-chains with embedded to_string/parseInt, boxed to FibDynamic only at
 * emission — whose calls stay inline in the argument list. Rule: in any call
 * with 2+ arguments where any argument still contains a call, lift EVERY
 * call-containing argument into a sequenced prelude temp so the final call's
 * argument materialization runs with zero safepoints. Plain temps suffice:
 * the lifted results are non-managed by construction. Argument evaluation is
 * unconditional in C, so the hoist is semantics-preserving (unlike &&-RHS). *)
let serialize_args ((pre, args) : tc_stmt list * tc_expr list) : tc_stmt list * tc_expr list =
  if List.length args >= 2 && List.exists expr_has_call args then
    List.fold_left (fun (p, outs) a ->
      if expr_has_call a && a.ctype <> TCVoid then
        let name = gen_anf_name () in
        let decl = mk_temp_decl name a.ctype a in
        (p @ [decl], outs @ [mk_local name a.ctype a.cpos])
      else (p, outs @ [a])) (pre, []) args
  else (pre, args)

(* ---- the transform: mutually recursive over stmts / exprs ---- *)

let rec normalize_body (stmts : tc_stmt list) : tc_stmt list =
  List.concat_map normalize_stmt stmts

(* Lift each managed-allocating expr in a list of UNCONDITIONALLY-evaluated
 * operand positions, left-to-right; concat preludes in source order. *)
and norm_operands (es : tc_expr list) : tc_stmt list * tc_expr list =
  List.fold_left (fun (pre, outs) e ->
    let (p, e') = norm_operand e in (pre @ p, outs @ [e'])) ([], []) es

(* OPERAND position: normalize children, then lift the expr itself if it is a
 * managed allocating non-leaf. Returns (preludes, leaf-or-expr). *)
and norm_operand (e : tc_expr) : tc_stmt list * tc_expr =
  let (pre, e') = norm_children e in
  if should_lift e' then
    let name = gen_anf_name () in
    let typ = e'.ctype in
    (* Slot-backed lift. Local holds the fresh allocation (e' keeps its
     * pending_stmts; the writer flushes them at the decl init); the mirror
     * publishes it into the GCFrame slot so it is rooted across later
     * safepoints; the leaf is a slot read (_gc.name), GC-relocation-correct.
     * Local+mirror (NOT a direct slot assign) is required: the alloc is a
     * safepoint, and the slot must never be the live destination of the
     * allocating call (GC would scan its stale prior value mid-alloc). *)
    lifted_slots := (name, typ) :: !lifted_slots;
    let decl = mk_temp_decl name typ e' in
    let mirror = TCSGCFrameAssign (!cur_frame, name, mk_local name typ e'.cpos) in
    (pre @ [decl; mirror], mk_slot_ref !cur_frame name typ e'.cpos)
  else
    (pre, e')

(* Normalize the CHILDREN of an expression. The node itself is NOT lifted here
 * (that is norm_operand's job); pending_stmts/gc_roots/ctype/cpos preserved via
 * record update. Returns (preludes-for-unconditional-children, rebuilt_expr). *)
and norm_children (e0 : tc_expr) : tc_stmt list * tc_expr =
  (* Drop this expr's pending_stmts. convert COPIES nested preludes UP the tree,
   * so a sub-expr's pending is a duplicate of an ancestor's; the baseline writer
   * flushes only the statement-TOP expr's pending (inline sub-exprs never get
   * their own flush). norm_top hoists that authoritative top set once; dropping
   * the nested copies here is what avoids re-declaring the same _gc_tmp. *)
  let e = { e0 with pending_stmts = [] } in
  let rebuild kind = { e with cexpr = kind } in
  match e.cexpr with
  (* Leaves / opaque — no tc_expr children to normalize. *)
  | TCEInt _ | TCEInt64 _ | TCEFloat _ | TCEString _ | TCERawString _
  | TCEBool _ | TCENull | TCEThis | TCESizeOf _
  | TCELocal _ | TCEStatic _ | TCEEnumConst _ | TCERaw _
  | TCEAllocCtx _ | TCEStackAlloc _ | TCEClosureCreate _ -> ([], e)
  | TCEAlloc (_, None) -> ([], e)
  | TCEAlloc (name, Some sz) ->
      let (p, sz') = norm_operand sz in (p, rebuild (TCEAlloc (name, Some sz')))

  (* Field / pointer access — receiver is unconditional. *)
  | TCEField (sub, f) -> let (p, s') = norm_operand sub in (p, rebuild (TCEField (s', f)))
  | TCEArrow (sub, f) -> let (p, s') = norm_operand sub in (p, rebuild (TCEArrow (s', f)))
  | TCEDot (sub, f) -> let (p, s') = norm_operand sub in (p, rebuild (TCEDot (s', f)))
  | TCEParentField (sub, t, f) ->
      let (p, s') = norm_operand sub in (p, rebuild (TCEParentField (s', t, f)))
  | TCEDeref sub -> let (p, s') = norm_operand sub in (p, rebuild (TCEDeref s'))
  (* &x must keep addressability: do not lift the operand (would take &temp). *)
  | TCEAddrOf sub -> let (p, s') = norm_children sub in (p, rebuild (TCEAddrOf s'))

  (* Operators. *)
  | TCEBinop ((TCOpBoolAnd | TCOpBoolOr) as op, a, b) ->
      (* RHS conditionally evaluated: leave verbatim (no hoist). *)
      let (pa, a') = norm_operand a in (pa, rebuild (TCEBinop (op, a', b)))
  | TCEBinop (op, a, b) ->
      let (pa, a') = norm_operand a in
      let (pb, b') = norm_operand b in
      (* Same C operand-evaluation-order hazard as call argument lists (see
       * serialize_args): a managed slot read compiled beside a call-containing
       * sibling operand can be loaded BEFORE the sibling's safepoint runs a
       * collection -> stale pointer (2026-07-21: fib_string_concat/_gc-read
       * beside an Int-returning call read a swept large string). Managed
       * call-containing operands are already slot-lifted by norm_operand;
       * serialize_args lifts the remaining (non-managed) ones. *)
      (match serialize_args (pa @ pb, [a'; b']) with
       | (p, [a''; b'']) -> (p, rebuild (TCEBinop (op, a'', b'')))
       | _ -> (pa @ pb, rebuild (TCEBinop (op, a', b'))))
  (* Unop operand is never a managed value (and inc/dec need an lvalue): only
   * normalize inside it, never lift it. *)
  | TCEUnop (op, sub) -> let (p, s') = norm_children sub in (p, rebuild (TCEUnop (op, s')))
  | TCEAssign (lhs, rhs) ->
      let (pl, lhs') = norm_children lhs in   (* lvalue: normalize inner, don't lift *)
      let (pr, rhs') = norm_operand rhs in
      (* Moving-GC sequencing hazard (measured @ sqlite3_ResultSet_init:120, two
       * K=8 cores): the RHS is a safepoint call whose result is NON-managed, so
       * should_lift was false and it stayed inline as `recv->field = call(...)`.
       * GCC may compute the managed receiver (load barrier) BEFORE the call and
       * hold it in a callee-saved reg across it; a minor GC then evacuates the
       * (fresh, young) receiver object + updates its root slot, leaving the
       * cached register stale -> the store lands on the dead pre-evac copy.
       * Lift the RHS to a prelude temp so the store's receiver is re-derived
       * from its (updated) slot AFTER the call. The temp is a plain local: its
       * value is non-managed (managed results are already lifted by norm_operand
       * above) and it is not live across any safepoint, so GcRoot leaves it be.
       * The fix is the statement boundary (eval order), not rooting. *)
      if managed_receiver_store lhs' && expr_has_call rhs' then
        let name = gen_anf_name () in
        let typ = rhs'.ctype in
        let decl = mk_temp_decl name typ rhs' in
        (pl @ pr @ [decl], rebuild (TCEAssign (lhs', mk_local name typ rhs'.cpos)))
      else
        (pl @ pr, rebuild (TCEAssign (lhs', rhs')))
  | TCEAssignOp (op, lhs, rhs) ->
      let (pl, lhs') = norm_children lhs in
      let (pr, rhs') = norm_operand rhs in
      (pl @ pr, rebuild (TCEAssignOp (op, lhs', rhs')))
  | TCECast (t, sub) -> let (p, s') = norm_operand sub in (p, rebuild (TCECast (t, s')))
  | TCETernary (c, t, f) ->
      (* Arms conditionally evaluated: leave verbatim. A managed ternary used as
       * an operand is lifted whole by norm_operand. *)
      let (pc, c') = norm_operand c in (pc, rebuild (TCETernary (c', t, f)))
  | TCEComma es -> let (p, es') = norm_operands es in (p, rebuild (TCEComma es'))

  (* Calls — receiver/args unconditional. serialize_args closes the C
   * argument-evaluation-order hazard (see its header). *)
  | TCECall (target, args) ->
      let (pt, target') = match target with
        | TCTFuncPtr fp -> let (p, fp') = norm_operand fp in (p, TCTFuncPtr fp')
        | TCTFunc _ | TCTMethod _ | TCTMacro _ -> ([], target) in
      let (pa, args') = serialize_args (norm_operands args) in
      (pt @ pa, rebuild (TCECall (target', args')))
  | TCEVtableCall r ->
      let (po, obj') = norm_operand r.obj in
      let (pa, args') = serialize_args (norm_operands r.args) in
      (po @ pa, rebuild (TCEVtableCall { r with obj = obj'; args = args' }))
  | TCEClosureCall r ->
      let (pc, clo') = norm_operand r.closure in
      let (pa, args') = serialize_args (norm_operands r.args) in
      (pc @ pa, rebuild (TCEClosureCall { r with closure = clo'; args = args' }))
  | TCEDynamicCall r ->
      (* The dynamic-call receiver is emitted as a by-value FibDynamic, but its
       * ctype is the logical TCFibClosure — a typed temp would mismatch
       * (FibClosure* vs FibDynamic). Normalize inside it, never self-lift it. *)
      let (pc, clo') = norm_children r.closure in
      let (pa, args') = serialize_args (norm_operands r.args) in
      (pc @ pa, rebuild (TCEDynamicCall { r with closure = clo'; args = args' }))
  | TCEMethodClosure r ->
      (match r.mc_obj with
       | Some o -> let (p, o') = norm_operand o in (p, rebuild (TCEMethodClosure { r with mc_obj = Some o' }))
       | None -> ([], e))

  (* Arrays. *)
  | TCEArrayGet acc ->
      let (pa, arr') = norm_operand acc.arr in
      let (pi, idx') = norm_operand acc.idx in
      (* arr[call()] emits fib_array_get(<managed arr read>, <call>) — same
       * unsequenced-operand hazard as TCEBinop above. *)
      (match serialize_args (pa @ pi, [arr'; idx']) with
       | (p, [arr''; idx'']) -> (p, rebuild (TCEArrayGet { acc with arr = arr''; idx = idx'' }))
       | _ -> (pa @ pi, rebuild (TCEArrayGet { acc with arr = arr'; idx = idx' })))
  | TCEArraySet (acc, v) ->
      let (pa, arr') = norm_operand acc.arr in
      let (pi, idx') = norm_operand acc.idx in
      let (pv, v') = norm_operand v in
      (* arr[i] = call() emits fib_array_set(<managed arr read>, i, <call>) —
       * the array-receiver variant of the TCEAssign managed-receiver fix. *)
      (match serialize_args (pa @ pi @ pv, [arr'; idx'; v']) with
       | (p, [arr''; idx''; v'']) ->
           (p, rebuild (TCEArraySet ({ acc with arr = arr''; idx = idx'' }, v'')))
       | _ -> (pa @ pi @ pv, rebuild (TCEArraySet ({ acc with arr = arr'; idx = idx' }, v'))))
  | TCEArrayDecl (es, t) ->
      (* Elements materialize as fib_array_from_values(...) arguments — same C
       * evaluation-order hazard as call args. *)
      let (p, es') = serialize_args (norm_operands es) in
      (p, rebuild (TCEArrayDecl (es', t)))
  | TCEArrayLength (sub, k) -> let (p, s') = norm_operand sub in (p, rebuild (TCEArrayLength (s', k)))
  | TCEArrayFromValues r ->
      let (p, vs') = norm_operands r.afv_values in (p, rebuild (TCEArrayFromValues { r with afv_values = vs' }))

  (* Boxing. *)
  | TCEBox (sub, k) -> let (p, s') = norm_operand sub in (p, rebuild (TCEBox (s', k)))
  | TCEUnbox (sub, t) -> let (p, s') = norm_operand sub in (p, rebuild (TCEUnbox (s', t)))

  (* Enums. *)
  | TCEEnumIndex sub -> let (p, s') = norm_operand sub in (p, rebuild (TCEEnumIndex s'))
  | TCEEnumParam (sub, i) -> let (p, s') = norm_operand sub in (p, rebuild (TCEEnumParam (s', i)))
  | TCEEnumConstruct (en, c, args) ->
      let (p, args') = serialize_args (norm_operands args) in
      (p, rebuild (TCEEnumConstruct (en, c, args')))

  (* Objects. *)
  | TCENew (n, args) ->
      let (p, args') = serialize_args (norm_operands args) in
      (p, rebuild (TCENew (n, args')))
  | TCEInstanceOf (sub, s) -> let (p, s') = norm_operand sub in (p, rebuild (TCEInstanceOf (s', s)))
  | TCEAnonObject (fields, heap) ->
      let (p, fields') = List.fold_left (fun (pre, acc) (n, ve) ->
        let (pp, ve') = norm_operand ve in (pre @ pp, acc @ [(n, ve')])) ([], []) fields in
      (* Field values materialize as FIB_ANON_HEAP_N macro arguments — same C
       * evaluation-order hazard as call args (the measured "rawValue" kill). *)
      let (p, vals') = serialize_args (p, List.map snd fields') in
      let fields'' = List.map2 (fun (n, _) v -> (n, v)) fields' vals' in
      (p, rebuild (TCEAnonObject (fields'', heap)))

  (* Strings. All three emit ONE C call with both operands — same unsequenced
   * operand hazard as TCEBinop above (2026-07-21: `<managed> + <Int call>`
   * concats read swept large strings under burst; the Int-returning call is
   * not slot-lifted by norm_operand, so it stayed inline). *)
  | TCEStringConcat (a, b) ->
      let (pa, a') = norm_operand a in let (pb, b') = norm_operand b in
      (match serialize_args (pa @ pb, [a'; b']) with
       | (p, [a''; b'']) -> (p, rebuild (TCEStringConcat (a'', b'')))
       | _ -> (pa @ pb, rebuild (TCEStringConcat (a', b'))))
  | TCEStringEq (a, b) ->
      let (pa, a') = norm_operand a in let (pb, b') = norm_operand b in
      (match serialize_args (pa @ pb, [a'; b']) with
       | (p, [a''; b'']) -> (p, rebuild (TCEStringEq (a'', b'')))
       | _ -> (pa @ pb, rebuild (TCEStringEq (a', b'))))
  | TCEStringCompare (a, b) ->
      let (pa, a') = norm_operand a in let (pb, b') = norm_operand b in
      (match serialize_args (pa @ pb, [a'; b']) with
       | (p, [a''; b'']) -> (p, rebuild (TCEStringCompare (a'', b'')))
       | _ -> (pa @ pb, rebuild (TCEStringCompare (a', b'))))
  | TCEStringLength sub -> let (p, s') = norm_operand sub in (p, rebuild (TCEStringLength s'))

  (* Block / statement-expression: normalize its statements; the result expr's
   * preludes go INSIDE the block (correct scope), not hoisted out. *)
  | TCEBlock (stmts, eopt) ->
      let stmts' = normalize_body stmts in
      (match eopt with
       | Some r -> let (rp, r') = norm_children r in ([], rebuild (TCEBlock (stmts' @ rp, Some r')))
       | None -> ([], rebuild (TCEBlock (stmts', None))))

(* Statement-level expr position: hoist this expr's authoritative (bubbled)
 * pending_stmts as real preludes, then normalize the now-pending-free expr.
 * Mirrors the baseline writer, which flushes pending only at statement level. *)
and norm_top (e : tc_expr) : tc_stmt list * tc_expr * (string * tc_type) list =
  let p = normalize_body e.pending_stmts in
  (* Snapshot AFTER pending: pending lifts are cleared by their own recursion
   * (each pending leaf stmt clears below), so exclude them from this statement's
   * delta. The remaining `added` slots are this statement's _anf lifts. *)
  let before = List.length !lifted_slots in
  let (pre, e') = norm_children { e with pending_stmts = [] } in
  let added = List.length !lifted_slots - before in
  (p @ pre, e', take added !lifted_slots)

and normalize_stmt (s : tc_stmt) : tc_stmt list =
  match s with
  | TCSExpr e -> let (pre, e', sl) = norm_top e in pre @ [TCSExpr e'] @ clears_for sl
  | TCSVar ({ vd_init = Some e; _ } as vd) ->
      let (pre, e', sl) = norm_top e in pre @ [TCSVar { vd with vd_init = Some e' }] @ clears_for sl
  | TCSVar _ -> [s]
  (* return / throw EXIT (or unwind to a catch): the lifted value is the
   * returned/thrown object (must survive) or dies at GC_FRAME_POP with no later
   * safepoint -> no clear (a post-stmt clear would also be unreachable). *)
  | TCSReturn (Some e) -> let (pre, e', _) = norm_top e in pre @ [TCSReturn (Some e')]
  | TCSReturn None -> [s]
  | TCSThrow e -> let (pre, e', _) = norm_top e in pre @ [TCSThrow e']
  | TCSGCFrameAssign (f, slot, e) ->
      let (pre, e', sl) = norm_top e in pre @ [TCSGCFrameAssign (f, slot, e')] @ clears_for sl
  (* An `if` condition is evaluated exactly once, before both branches, so it
   * is normalized like a statement expression: its preludes go above the `if`.
   * Left verbatim it kept the C operand-order hazard (2026-11-14, utest
   * testAnonWalkWhileObjectMoves: `if (Std.string(obj) != <slot>)` emitted
   * fib_string_eq(<allocating call>, <slot read>); the slot was loaded first,
   * a minor in the call moved the string, the compare read the old copy). *)
  | TCSIf (c, t, eo) ->
      let (pre, c', sl) = norm_top c in
      pre @ [TCSIf (c', normalize_body t, Option.map normalize_body eo)] @ clears_for sl
  (* Loop conditions and switch scrutinees are left VERBATIM (their pending
   * flush exactly as baseline): a loop condition is re-evaluated, lifting out
   * of it would hoist it above the loop. *)
  | TCSWhile (c, body, dw) -> [TCSWhile (c, normalize_body body, dw)]
  | TCSFor (init, cond, incr, body) -> [TCSFor (init, cond, incr, normalize_body body)]
  | TCSSwitch sw ->
      let cases = List.map (fun (vals, body) -> (vals, normalize_body body)) sw.sw_cases in
      [TCSSwitch { sw with sw_cases = cases; sw_default = Option.map normalize_body sw.sw_default }]
  | TCSBlock stmts -> [TCSBlock (normalize_body stmts)]
  | TCSTry t ->
      let catches = List.map (fun c -> { c with catch_body = normalize_body c.catch_body }) t.try_catches in
      [TCSTry { try_body = normalize_body t.try_body; try_catches = catches }]
  | TCSForceMature inner ->
      (match normalize_stmt inner with
       | [one] -> [TCSForceMature one]
       | many -> [TCSForceMature (TCSBlock many)])
  (* No normalizable expr, or must stay verbatim (TCSGCPush takes &expr). *)
  | TCSEmpty | TCSBreak | TCSContinue | TCSGoto _ | TCSLabel _
  | TCSGCPush _ | TCSGCPop _ | TCSGCCtx | TCSGCSafePoint | TCSGCRootCheck _
  | TCSGCFrameDecl _ | TCSGCFramePop _ | TCSYieldPoint
  | TCSStackFrame _ | TCSLine _ | TCSRaw _ | TCSComment _ -> [s]

(* Public entry: normalize a function body and return the (name, type) slots the
 * lift added, for convert to register via gc_frame_add_slot before the frame is
 * finalized. cur_frame/lifted_slots are reset here (codegen is single-threaded;
 * normalize_body recurses without resetting, so nested-block lifts accumulate). *)
let run (frame_name : string) (stmts : tc_stmt list) : tc_stmt list * (string * tc_type) list =
  cur_frame := frame_name;
  lifted_slots := [];
  let result = normalize_body stmts in
  (result, !lifted_slots)
