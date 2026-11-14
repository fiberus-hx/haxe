(* FiberusForward - one load barrier per pointer and safepoint-free region.
 *
 * The writer prints the moving-GC load barrier (fib_follow_forward) at every
 * field access and at every call argument. An object can only be forwarded by
 * a minor collection, and a minor only runs while the fiber is at a safepoint.
 * So between two safepoints one barrier per pointer is enough.
 *
 * A REGION is a run of consecutive statements of one statement list that each
 * pass FiberusLiveness.expr_no_safepoint and write no frame slot, optionally
 * closed by one TAIL statement: a frame-slot assignment, or a single call
 * whose operands are all such expressions (they are evaluated before the
 * call can collect). For a class-typed slot that a region reads two or more
 * times the pass emits
 *     T* _fib_fwN = _gc.S;        (the writer prints the barrier here)
 * before the region and replaces the reads with the bare local. The writer
 * then prints a null check without a barrier at field accesses through it,
 * and no barrier where it is a call argument.
 *
 * Runs first in FiberusGcRoot.root_at_safepoints, so a temp is an ordinary
 * bare managed local for the liveness analysis: should one ever be live
 * across a safepoint it gets a frame slot like every other local, and its
 * reads print today's full check again.
 *)

open FiberusAst

module L = FiberusLiveness

(* -D FIBERUS_FWD_OFF *)
let enabled = ref true

(* -D FIBERUS_LEAF_OFF *)
let leaf_enabled = ref true

let is_slot (frame : string) (e : tc_expr) : bool =
  match e.cexpr with
  | TCEDot ({ cexpr = TCELocal f; _ }, _) -> f = frame
  | _ -> false

(* Is [e] a frame slot or a part of one (a FibDynamic slot's member)? *)
let rec slot_rooted (frame : string) (e : tc_expr) : bool =
  is_slot frame e ||
  (match e.cexpr with TCEDot (s, _) -> slot_rooted frame s | _ -> false)

(* Does [e] (an expr_no_safepoint expression) assign to a frame slot? *)
let rec writes_slot (frame : string) (e : tc_expr) : bool =
  let w = writes_slot frame in
  match e.cexpr with
  | TCEAssign (l, r) | TCEAssignOp (_, l, r) -> slot_rooted frame l || w l || w r
  | TCEUnop ((TCUPreInc | TCUPreDec | TCUPostInc | TCUPostDec), s) -> slot_rooted frame s || w s
  | TCEUnop (_, s) | TCEField (s, _) | TCEArrow (s, _) | TCEDot (s, _)
  | TCEParentField (s, _, _) | TCEDeref s | TCECast (_, s)
  | TCEEnumIndex s | TCEEnumParam (s, _) -> w s
  | TCEBinop (_, a, b) -> w a || w b
  | TCETernary (c, t, f) -> w c || w t || w f
  | TCEComma es | TCECall (_, es) -> List.exists w es
  | _ -> false

let pure (frame : string) (e : tc_expr) : bool =
  L.expr_no_safepoint e && not (writes_slot frame e)

(* A single call (casts allowed around it) whose operands are all pure. *)
let rec call_with_pure_operands (frame : string) (e : tc_expr) : bool =
  let p = pure frame in
  e.pending_stmts = [] &&
  match e.cexpr with
  | TCECast (_, s) -> call_with_pure_operands frame s
  | TCECall (TCTFuncPtr fp, args) -> p fp && List.for_all p args
  | TCECall (_, args) | TCENew (_, args) -> List.for_all p args
  | TCEVtableCall vc -> p vc.obj && List.for_all p vc.args
  | _ -> false

type stmt_kind = Pure | Tail | Other

let classify (frame : string) (s : tc_stmt) : stmt_kind =
  match s with
  | TCSEmpty | TCSLine _ | TCSComment _ | TCSVar { vd_init = None; _ } -> Pure
  | TCSExpr { cexpr = TCEAssign ({ cexpr = TCELocal _; _ }, rhs); pending_stmts = []; _ }
    when call_with_pure_operands frame rhs -> Tail
  | TCSExpr e | TCSVar { vd_init = Some e; _ } | TCSReturn (Some e) ->
      if pure frame e then Pure
      else if call_with_pure_operands frame e then Tail
      else Other
  | TCSGCFrameAssign (_, _, e) ->
      if pure frame e || call_with_pure_operands frame e then Tail else Other
  | _ -> Other

(* Map the slot reads of [e]; [f slot typ] gives the replacement, if any.
 * Only the node kinds a Pure / Tail statement can hold have children here. *)
let rec map_slot_reads (frame : string) (f : string -> tc_type -> tc_expr_kind option)
    (e : tc_expr) : tc_expr =
  let r = map_slot_reads frame f in
  let kind = match e.cexpr with
    | TCEDot ({ cexpr = TCELocal fr; _ }, slot) when fr = frame ->
        (match f slot e.ctype with Some k -> k | None -> e.cexpr)
    | TCEField (s, n) -> TCEField (r s, n)
    | TCEArrow (s, n) -> TCEArrow (r s, n)
    | TCEDot (s, n) -> TCEDot (r s, n)
    | TCEParentField (s, t, n) -> TCEParentField (r s, t, n)
    | TCEDeref s -> TCEDeref (r s)
    | TCEUnop (op, s) -> TCEUnop (op, r s)
    | TCECast (t, s) -> TCECast (t, r s)
    | TCEEnumIndex s -> TCEEnumIndex (r s)
    | TCEEnumParam (s, i) -> TCEEnumParam (r s, i)
    | TCEBinop (op, a, b) -> TCEBinop (op, r a, r b)
    | TCEAssign (a, b) -> TCEAssign (r a, r b)
    | TCEAssignOp (op, a, b) -> TCEAssignOp (op, r a, r b)
    | TCETernary (c, t, el) -> TCETernary (r c, r t, r el)
    | TCEComma es -> TCEComma (List.map r es)
    | TCECall (TCTFuncPtr fp, args) -> TCECall (TCTFuncPtr (r fp), List.map r args)
    | TCECall (t, args) -> TCECall (t, List.map r args)
    | TCENew (n, args) -> TCENew (n, List.map r args)
    | TCEVtableCall vc ->
        (* The writer prints the receiver twice (dispatch read, this argument):
         * visit it twice so a single virtual call already counts two reads. *)
        ignore (r vc.obj);
        TCEVtableCall { vc with obj = r vc.obj; args = List.map r vc.args }
    | k -> k
  in
  { e with cexpr = kind }

let map_stmt_exprs (g : tc_expr -> tc_expr) (s : tc_stmt) : tc_stmt =
  match s with
  | TCSExpr e -> TCSExpr (g e)
  | TCSVar ({ vd_init = Some e; _ } as vd) -> TCSVar { vd with vd_init = Some (g e) }
  | TCSReturn (Some e) -> TCSReturn (Some (g e))
  | TCSGCFrameAssign (fr, slot, e) -> TCSGCFrameAssign (fr, slot, g e)
  | s -> s

(* One region (statements in order): temps for the class slots it reads twice
 * or more, then the statements with those reads replaced. *)
let rewrite_region (frame : string) (counter : int ref) (region : tc_stmt list) : tc_stmt list =
  let reads : (string, tc_type * int) Hashtbl.t = Hashtbl.create 8 in
  let count slot typ =
    (match typ, Hashtbl.find_opt reads slot with
     | TCFibClass _, None -> Hashtbl.replace reads slot (typ, 1)
     | TCFibClass _, Some (t, n) when t = typ -> Hashtbl.replace reads slot (t, n + 1)
     | _ -> ());
    None
  in
  List.iter (fun s -> ignore (map_stmt_exprs (map_slot_reads frame count) s)) region;
  let temps : (string, string * tc_type) Hashtbl.t = Hashtbl.create 8 in
  let decls = Hashtbl.fold (fun slot (typ, n) acc ->
    if n < 2 then acc else begin
      let name = Printf.sprintf "%s%d" fwd_temp_prefix !counter in
      incr counter;
      Hashtbl.replace temps slot (name, typ);
      (slot, name, typ) :: acc
    end
  ) reads [] in
  if decls = [] then region
  else begin
    let decls = List.sort compare decls in
    let decl_stmts = List.map (fun (slot, name, typ) ->
      let slot_read = mk_expr (TCEDot (mk_expr (TCELocal frame) TCVoid, slot)) typ in
      TCSVar { vd_name = name; vd_type = typ; vd_init = Some slot_read;
               vd_static = false; vd_const = false; vd_volatile = false }
    ) decls in
    let use slot typ =
      match Hashtbl.find_opt temps slot with
      | Some (name, t) when t = typ -> Some (TCELocal name)
      | _ -> None
    in
    decl_stmts @ List.map (map_stmt_exprs (map_slot_reads frame use)) region
  end

let rec run_list (frame : string) (counter : int ref) (stmts : tc_stmt list) : tc_stmt list =
  (* [region] and [out] are in reverse order. *)
  let flush region out =
    if region = [] then out
    else List.rev_append (rewrite_region frame counter (List.rev region)) out
  in
  let rec go region out = function
    | [] -> List.rev (flush region out)
    | s :: rest ->
        (match classify frame s with
         | Pure -> go (s :: region) out rest
         | Tail -> go [] (flush (s :: region) out) rest
         | Other -> go [] (descend frame counter s :: flush region out) rest)
  in
  go [] [] stmts

and descend (frame : string) (counter : int ref) (s : tc_stmt) : tc_stmt =
  let r = run_list frame counter in
  match s with
  | TCSBlock b -> TCSBlock (r b)
  | TCSIf (c, t, eo) -> TCSIf (c, r t, Option.map r eo)
  | TCSWhile (c, b, dw) -> TCSWhile (c, r b, dw)
  | TCSFor (i, c, inc, b) -> TCSFor (i, c, inc, r b)
  | TCSSwitch sw ->
      TCSSwitch { sw with
        sw_cases = List.map (fun (vals, b) -> (vals, r b)) sw.sw_cases;
        sw_default = Option.map r sw.sw_default }
  | TCSTry t ->
      TCSTry { try_body = r t.try_body;
               try_catches = List.map (fun c -> { c with catch_body = r c.catch_body }) t.try_catches }
  | TCSForceMature inner -> TCSForceMature (descend frame counter inner)
  | s -> s

(* Entry: the body of one C function. Raw C and goto are opaque to the
 * liveness analysis (it then keeps every managed local live), so a function
 * that has them is left as it is. *)
let run ~(frame_name : string) (stmts : tc_stmt list) : tc_stmt list =
  if not !enabled
     || stmts_exist (function TCSRaw _ | TCSGoto _ | TCSLabel _ -> true | _ -> false) stmts
  then stmts
  else run_list frame_name (ref 0) stmts

(* ------------------------------------------------------------------ *)
(* Leaf functions.                                                      *)
(*                                                                      *)
(* A body with no safepoint at all (every expression passes             *)
(* expr_no_safepoint; no loop, try, throw or call) cannot see a          *)
(* collection between its entry and its exit. It then needs no GCFrame, *)
(* no FIB_GC_CTX and no entry safe point, and reads its parameters as   *)
(* bare C variables. Only when every frame slot is a parameter copied   *)
(* in as it is: a bare parameter is in scope everywhere in the body.    *)
(* ------------------------------------------------------------------ *)

let rec leaf_stmt (s : tc_stmt) : bool =
  let all = List.for_all leaf_stmt in
  match s with
  | TCSEmpty | TCSLine _ | TCSComment _ | TCSGCFramePop _
  | TCSVar { vd_init = None; _ } | TCSReturn None -> true
  | TCSExpr e | TCSVar { vd_init = Some e; _ } | TCSReturn (Some e)
  | TCSGCFrameAssign (_, _, e) -> L.expr_no_safepoint e
  | TCSBlock b -> all b
  | TCSIf (c, t, eo) ->
      L.expr_no_safepoint c && all t && (match eo with Some b -> all b | None -> true)
  | _ -> false

(* The frameless body of a leaf function, or None when [stmts] (the body
 * after root_at_safepoints) is not one. *)
let leaf_body (frame : gc_frame_info) (stmts : tc_stmt list) : tc_stmt list option =
  let is_param (slot : gc_frame_slot) =
    match slot.gfs_init with
    | Some { cexpr = TCELocal n; _ } -> n = slot.gfs_name
    | _ -> false
  in
  if not !leaf_enabled
     || not (List.for_all is_param frame.gfi_slots)
     || not (List.for_all leaf_stmt stmts)
  then None
  else begin
    let bare = map_slot_reads frame.gfi_name (fun slot _ -> Some (TCELocal slot)) in
    let rec strip (s : tc_stmt) : tc_stmt =
      match s with
      | TCSGCFramePop _ -> TCSEmpty
      | TCSGCFrameAssign (_, slot, { cexpr = TCELocal n; _ }) when n = slot -> TCSEmpty
      | TCSGCFrameAssign (_, slot, e) ->
          let e = bare e in
          TCSExpr (mk_expr (TCEAssign (mk_expr (TCELocal slot) e.ctype, e)) e.ctype)
      | TCSBlock b -> TCSBlock (List.map strip b)
      | TCSIf (c, t, eo) -> TCSIf (bare c, List.map strip t, Option.map (List.map strip) eo)
      | s -> map_stmt_exprs bare s
    in
    Some (List.map strip stmts)
  end
