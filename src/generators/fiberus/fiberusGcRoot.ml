(*
 * FiberusGcRoot - liveness-driven GCFrame rooting transform
 *
 * Part of the liveness-at-safepoint GC-rooting rework
 * (plan: serialized-strolling-truffle.md). Given the per-safepoint live-across
 * managed-name sets from FiberusLiveness, ensures every such name occupies a
 * GCFrame slot.  Three responsibilities:
 *
 *   (a) Register a slot in conv_ctx.gc_frame_slots for every live-across name
 *       (so the prologue emits it in the _gc struct).
 *   (b) Rewrite reads of TCELocal n -> TCEDot (_gc, n) for those names (the
 *       TLocal->TCELocal conversion already happened in FiberusConvert, BEFORE
 *       this pass; the post-rewrite is what makes the slot actually used).
 *   (c) After every TCSVar / bare-local assignment that defines such a name,
 *       publish into the slot via TCSGCFrameAssign so subsequent reads (now
 *       routed through _gc.name) see the fresh value.
 *
 * Values dead after a safepoint are NEVER slotted => exactly-live rooting,
 * the payoff of liveness over "slot everything".
 *
 * Param rooting: convert.ml already slots every needs_gc_root function param
 * (lines ~7376-7416), so no additional work is needed here for params.  This
 * pass merely INCLUDES them in [managed_types] (via [register_all_managed] +
 * the explicit registration loop in [root_at_safepoints]) so that uses of a
 * param are counted as managed reads for liveness.
 *)

open FiberusAst

module L = FiberusLiveness
module SS = L.StringSet

(* FIBERUS_GCROOT_V2 flag, set once from the compiler context at codegen start
 * (genfiberus.ml ~line 1985). *)
let enabled = ref false

(* Debug-only compile-time completeness assertion.  When enabled, a failwith
 * is raised if a managed local is used after a safepoint without being slotted.
 * Off by default - this is a development crutch, not a runtime cost. *)
let debug_assertions = ref false

(* ------------------------------------------------------------------ *)
(* Read rewrite.  Walks an expression and replaces TCELocal n with     *)
(* TCEDot(_gc, n) for every name in [to_rewrite].                      *)
(* ------------------------------------------------------------------ *)

let rec rewrite_expr (frame : string) (to_rewrite : SS.t) (e : tc_expr) : tc_expr =
  let pending = List.map (rewrite_stmt frame to_rewrite) e.pending_stmts in
  let e = { e with pending_stmts = pending } in
  let r = rewrite_expr frame to_rewrite in
  let kind = match e.cexpr with
    | TCELocal name when SS.mem name to_rewrite ->
        let frame_local = { cexpr = TCELocal frame; ctype = TCVoid;
                            cpos = e.cpos; gc_roots = 0; pending_stmts = [] } in
        TCEDot (frame_local, name)
    | TCELocal _ | TCEInt _ | TCEInt64 _ | TCEFloat _ | TCEString _ | TCERawString _
    | TCEBool _ | TCENull | TCEThis | TCESizeOf _
    | TCEStatic _ | TCEEnumConst _ | TCERaw _
    | TCEAllocCtx _ | TCEStackAlloc _ -> e.cexpr
    | TCEClosureCreate cc ->
        (* Captures are pre-rendered C strings (may already be "_gc.x" when
         * convert-time rooting baked them). A bare-identifier capture of a
         * name we just slotted must read the SLOT, not the bare local — the
         * local is not healed across safepoints between its last def and the
         * closure creation (2026-07-22 V2 stale-capture fix; pairs with the
         * liveness use_expr change that makes such captures count as uses). *)
        TCEClosureCreate { cc with cc_captures =
          List.map (fun (cap, vn, t) ->
            if SS.mem cap to_rewrite then (frame ^ "." ^ cap, vn, t)
            else (cap, vn, t)
          ) cc.cc_captures }
    | TCEAlloc (n, None) -> TCEAlloc (n, None)
    | TCEAlloc (n, Some sz) -> TCEAlloc (n, Some (r sz))
    | TCEField (s, f) -> TCEField (r s, f)
    | TCEArrow (s, f) -> TCEArrow (r s, f)
    | TCEDot (s, f) -> TCEDot (r s, f)
    | TCEParentField (s, t, f) -> TCEParentField (r s, t, f)
    | TCEDeref s -> TCEDeref (r s)
    | TCEAddrOf s ->
        (* &x: NEVER rewrite for pointer-typed locals — &_gc.x is still a valid
         * lvalue but it destroys the rooting invariant for callees that expect
         * a pointer into a non-GC location.  Leave the child verbatim.
         * EXCEPTION — enum-struct locals (hole C): the frame slot IS the
         * variable's storage-of-record (reads route through _gc.x, the GC
         * heals params in the slot), so &x on a slotted enum must yield
         * &_gc.x — the bare local is a stale write-staging copy. No AST path
         * emits TCEAddrOf(enum local) today; this keeps a future one correct. *)
        (match s.cexpr, s.ctype with
         | TCELocal name, TCFibEnum _ when SS.mem name to_rewrite -> TCEAddrOf (r s)
         | _ -> TCEAddrOf s)
    | TCEBinop (op, a, b) -> TCEBinop (op, r a, r b)
    | TCEUnop (op, s) -> TCEUnop (op, r s)
    | TCEAssign (lhs, rhs) ->
        (* Do NOT rewrite a slotted-local assignment TARGET: the local must be
         * written so the trailing publish (_gc.x = x in expand_stmt) mirrors the
         * fresh value into the slot. Rewriting the target to `_gc.x = rhs` leaves
         * the C local unassigned, and the publish then clobbers the correct slot
         * value with the uninitialized local (task #150 SwaggerUI escapeJs
         * regression: specUrl read back as stack garbage). The RHS and any
         * non-direct-local lvalue (field/arrow/deref) are still rewritten. *)
        let lhs' = match lhs.cexpr with
          | TCELocal name when SS.mem name to_rewrite -> lhs
          | _ -> r lhs
        in
        TCEAssign (lhs', r rhs)
    | TCEAssignOp (op, lhs, rhs) -> TCEAssignOp (op, r lhs, r rhs)
    | TCECast (t, s) -> TCECast (t, r s)
    | TCETernary (c, t, f) -> TCETernary (r c, r t, r f)
    | TCEComma es -> TCEComma (List.map r es)
    | TCECall (target, args) ->
        let target' = match target with
          | TCTFuncPtr fp -> TCTFuncPtr (r fp)
          | other -> other
        in
        TCECall (target', List.map r args)
    | TCEVtableCall vc ->
        TCEVtableCall { vc with obj = r vc.obj; args = List.map r vc.args }
    | TCEClosureCall cc ->
        TCEClosureCall { cc with closure = r cc.closure; args = List.map r cc.args }
    | TCEDynamicCall dc ->
        TCEDynamicCall { dc with closure = r dc.closure; args = List.map r dc.args }
    | TCEMethodClosure mc ->
        TCEMethodClosure { mc with mc_obj = Option.map r mc.mc_obj }
    | TCEArrayGet acc ->
        TCEArrayGet { acc with arr = r acc.arr; idx = r acc.idx }
    | TCEArraySet (acc, v) ->
        TCEArraySet ({ acc with arr = r acc.arr; idx = r acc.idx }, r v)
    | TCEArrayDecl (es, t) -> TCEArrayDecl (List.map r es, t)
    | TCEArrayLength (s, k) -> TCEArrayLength (r s, k)
    | TCEArrayFromValues fv ->
        TCEArrayFromValues { fv with afv_values = List.map r fv.afv_values }
    | TCEBox (s, k) -> TCEBox (r s, k)
    | TCEUnbox (s, t) -> TCEUnbox (r s, t)
    | TCEEnumIndex s -> TCEEnumIndex (r s)
    | TCEEnumParam (s, i) -> TCEEnumParam (r s, i)
    | TCEEnumConstruct (en, c, args) -> TCEEnumConstruct (en, c, List.map r args)
    | TCENew (n, args) -> TCENew (n, List.map r args)
    | TCEInstanceOf (s, name) -> TCEInstanceOf (r s, name)
    | TCEAnonObject (fields, h) ->
        TCEAnonObject (List.map (fun (n, ve) -> (n, r ve)) fields, h)
    | TCEStringConcat (a, b) -> TCEStringConcat (r a, r b)
    | TCEStringEq (a, b) -> TCEStringEq (r a, r b)
    | TCEStringCompare (a, b) -> TCEStringCompare (r a, r b)
    | TCEStringLength s -> TCEStringLength (r s)
    | TCEBlock (stmts, eopt) ->
        let stmts' = List.map (rewrite_stmt frame to_rewrite) stmts in
        TCEBlock (stmts', Option.map r eopt)
  in
  { e with cexpr = kind }

(* Statement-level rewrite, including the slot-publish insertions.  We pass
 * [to_rewrite] in so reads inside the statement get rerouted, AND wrap each
 * defining statement with a TCSGCFrameAssign that publishes the fresh value
 * into the slot.
 *
 * Returns a tc_stmt list so we can EXPAND one stmt into "decl; publish;". *)
and rewrite_stmt (frame : string) (to_rewrite : SS.t) (s : tc_stmt) : tc_stmt =
  match s with
  | TCSBlock stmts ->
      TCSBlock (List.concat_map (expand_stmt frame to_rewrite) stmts)
  | TCSIf (c, t, eo) ->
      TCSIf (rewrite_expr frame to_rewrite c,
             List.concat_map (expand_stmt frame to_rewrite) t,
             Option.map (List.concat_map (expand_stmt frame to_rewrite)) eo)
  | TCSWhile (c, body, dw) ->
      TCSWhile (rewrite_expr frame to_rewrite c,
                List.concat_map (expand_stmt frame to_rewrite) body, dw)
  | TCSFor (init, condo, incro, body) ->
      let init' = match init with
        | TCForVar vd ->
            TCForVar { vd with vd_init = Option.map (rewrite_expr frame to_rewrite) vd.vd_init }
        | TCForExpr eo ->
            TCForExpr (Option.map (rewrite_expr frame to_rewrite) eo)
      in
      TCSFor (init',
              Option.map (rewrite_expr frame to_rewrite) condo,
              Option.map (rewrite_expr frame to_rewrite) incro,
              List.concat_map (expand_stmt frame to_rewrite) body)
  | TCSSwitch sw ->
      let cases = List.map (fun (vals, body) ->
        (List.map (rewrite_expr frame to_rewrite) vals,
         List.concat_map (expand_stmt frame to_rewrite) body)
      ) sw.sw_cases in
      let dflt = Option.map (List.concat_map (expand_stmt frame to_rewrite)) sw.sw_default in
      TCSSwitch { sw with
        sw_expr = rewrite_expr frame to_rewrite sw.sw_expr;
        sw_cases = cases;
        sw_default = dflt }
  | TCSTry t ->
      TCSTry {
        try_body = List.concat_map (expand_stmt frame to_rewrite) t.try_body;
        try_catches = List.map (fun c ->
          let body = List.concat_map (expand_stmt frame to_rewrite) c.catch_body in
          (* The catch var is bound to a bare C local by the source writer
           * (`<var> = _fib_caught_exc;`), NOT via a TCSVar — so expand_stmt's
           * post-def publish never fires for it.  When its reads are routed to
           * _gc.<var> (it's in to_rewrite), the slot stays zero-initialised =>
           * caught exception reads back NULL.  Publish the bare local into the
           * slot at catch entry, mirroring make_publish for TCSVar. *)
          let body =
            if SS.mem c.catch_var to_rewrite then
              let local = { cexpr = TCELocal c.catch_var; ctype = c.catch_type;
                            cpos = Globals.null_pos; gc_roots = 0; pending_stmts = [] } in
              TCSGCFrameAssign (frame, c.catch_var, local) :: body
            else body
          in
          { c with catch_body = body }
        ) t.try_catches;
      }
  | TCSForceMature inner ->
      TCSForceMature (rewrite_stmt frame to_rewrite inner)
  | TCSExpr e -> TCSExpr (rewrite_expr frame to_rewrite e)
  | TCSReturn (Some e) -> TCSReturn (Some (rewrite_expr frame to_rewrite e))
  | TCSReturn None -> s
  | TCSThrow e -> TCSThrow (rewrite_expr frame to_rewrite e)
  | TCSVar vd ->
      TCSVar { vd with vd_init = Option.map (rewrite_expr frame to_rewrite) vd.vd_init }
  | TCSGCFrameAssign (f, slot, e) ->
      TCSGCFrameAssign (f, slot, rewrite_expr frame to_rewrite e)
  | TCSGCPush e -> TCSGCPush (rewrite_expr frame to_rewrite e)
  | _ -> s

(* Expand one stmt into (possibly several) stmts.  After a defining statement
 * for a name in [to_rewrite], publish the value into the GCFrame slot so
 * later reads (now routed via _gc.name) see it. *)
and expand_stmt (frame : string) (to_rewrite : SS.t) (s : tc_stmt) : tc_stmt list =
  let make_publish name typ =
    let local = { cexpr = TCELocal name; ctype = typ; cpos = Globals.null_pos;
                  gc_roots = 0; pending_stmts = [] } in
    TCSGCFrameAssign (frame, name, local)
  in
  let s' = rewrite_stmt frame to_rewrite s in
  match s with
  | TCSVar vd when SS.mem vd.vd_name to_rewrite && vd.vd_init <> None ->
      (* The bare C local holds the init expression's (possibly allocating)
       * value; mirror it into the slot immediately after. Subsequent reads of
       * [vd.vd_name] are already rewritten to _gc.name.
       * ONLY when there IS an initializer: a no-init decl (e.g. an if/else
       * result temp assigned later in both branches) has nothing to publish
       * yet — publishing the uninitialized local would write stack garbage into
       * a live GC root slot across the next safepoint (task #150). Its real
       * value is published by the later assignment (TCEAssign case below). *)
      [s'; make_publish vd.vd_name vd.vd_type]
  | TCSExpr ({ cexpr = TCEAssign ({ cexpr = TCELocal n; ctype = t; _ }, _); _ })
      when SS.mem n to_rewrite ->
      [s'; make_publish n t]
  | TCSFor (TCForVar vd, _, _, _) when SS.mem vd.vd_name to_rewrite && vd.vd_init <> None ->
      (* A for-init def is NOT a statement, so the TCSVar publish above never
       * fires for it: reads (rewritten to _gc.name) would see a stale slot
       * forever (2026-07-22 V2 gap). Hoist the decl+publish before the loop;
       * names are unique so the widened C scope is harmless. *)
      (match s' with
       | TCSFor (TCForVar vd', condo', incro', body') ->
           [TCSVar vd'; make_publish vd.vd_name vd.vd_type;
            TCSFor (TCForExpr None, condo', incro', body')]
       | other -> [other])
  | TCSFor (TCForExpr (Some { cexpr = TCEAssign ({ cexpr = TCELocal n; ctype = t; _ }, _); _ }), _, _, _)
      when SS.mem n to_rewrite ->
      (* Same for an assignment-form init. *)
      (match s' with
       | TCSFor (TCForExpr (Some init_e), condo', incro', body') ->
           [TCSExpr init_e; make_publish n t;
            TCSFor (TCForExpr None, condo', incro', body')]
       | other -> [other])
  | _ -> [s']

(* ------------------------------------------------------------------ *)
(* Public entry.                                                         *)
(* ------------------------------------------------------------------ *)

(* Register every function parameter's name+type into the liveness registry. *)
let register_params (params : (string * tc_type) list) : unit =
  List.iter (fun (n, t) -> L.register n t) params

(* Main transform.  Caller passes the body conv_ctx as [add_slot] (a closure
 * that wraps [gc_frame_add_slot]) and as [rooted_vars] (its
 * gc_frame_rooted_vars table), avoiding a hard dependency from this module
 * on fiberusConvert.  [params] = (name, type) of function parameters
 * (passed by the caller because Normalize/Liveness don't see the function
 * signature).  Returns the rewritten body. *)
let root_at_safepoints
    ~(frame_name : string)
    ~(rooted_vars : (string, unit) Hashtbl.t)
    ~(add_slot : string -> tc_type -> unit)
    (params : (string * tc_type) list)
    (stmts : tc_stmt list) : tc_stmt list =
  if not !enabled then stmts
  else begin
    (* Before the analysis: its temps are bare managed locals like any other. *)
    let stmts = FiberusForward.run ~frame_name stmts in
    L.reset ();
    register_params params;
    L.register_all_managed stmts;
    let live = L.analyze stmts in
    (* A forwarded temp never crosses a safepoint by construction. One that
     * does shows a defect in the region rules of FiberusForward (the slot it
     * gets below keeps the generated code correct). *)
    if !debug_assertions then
      SS.iter (fun n ->
        if is_fwd_temp n then
          failwith (Printf.sprintf
            "FiberusForward: temp %S is live across a safepoint" n)
      ) live;
    (* Filter out names that are ALREADY in the GCFrame (params, ANF temps
     * already slotted by Normalize, etc.) so we don't double-slot them. *)
    let to_slot = SS.filter (fun n ->
      not (Hashtbl.mem rooted_vars n)
    ) live in
    (* Register slots in the body_ctx so the prologue emits them. *)
    SS.iter (fun name ->
      match Hashtbl.find_opt !L.managed_types name with
      | Some typ -> add_slot name typ
      | None -> ()    (* not a known local; skip (shouldn't happen) *)
    ) to_slot;
    (* Names whose reads need TCELocal -> TCEDot rewriting = the names we
     * just added to the frame.  Params + Normalize-lifted temps were
     * already routed during convert / Normalize and need no rewrite here. *)
    let to_rewrite = to_slot in
    let rewritten = List.concat_map (expand_stmt frame_name to_rewrite) stmts in
    if !debug_assertions then begin
      (* Re-run liveness on the rewritten body and assert that every
       * managed name live across a safepoint is now slotted. *)
      L.reset ();
      register_params params;
      L.register_all_managed rewritten;
      let live2 = L.analyze rewritten in
      SS.iter (fun n ->
        if not (Hashtbl.mem rooted_vars n) then
          failwith (Printf.sprintf
            "FiberusGcRoot: name %S live across safepoint but not slotted" n)
      ) live2
    end;
    rewritten
  end
