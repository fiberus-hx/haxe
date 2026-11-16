(*
 * FiberusSourceWriter - C code emission from C-AST
 *
 * This module converts C-AST (FiberusAst) to actual C source code.
 * It handles:
 * - Type emission
 * - Expression emission
 * - Statement emission
 * - Declaration emission
 * - Proper indentation and formatting
 *)

open FiberusAst
open FiberusTypeUtils
open FiberusStrings

(* ============================================================================
 * Writer State
 * ============================================================================ *)

type writer = {
  buf: Buffer.t;
  mutable indent: int;
  mutable at_line_start: bool;
}

(* Create a new writer *)
let create () : writer = {
  buf = Buffer.create 4096;
  indent = 0;
  at_line_start = true;
}

(* Get the buffer contents *)
let contents (w : writer) : string =
  Buffer.contents w.buf

(* Clear the buffer *)
let clear (w : writer) : unit =
  Buffer.clear w.buf;
  w.indent <- 0;
  w.at_line_start <- true

(* ============================================================================
 * Basic Output Primitives
 * ============================================================================ *)

(* Write indentation if at line start *)
let write_indent (w : writer) : unit =
  if w.at_line_start then begin
    for _ = 1 to w.indent do
      Buffer.add_char w.buf '\t'
    done;
    w.at_line_start <- false
  end

(* Write a string *)
let write (w : writer) (s : string) : unit =
  write_indent w;
  Buffer.add_string w.buf s

(* Write a formatted string *)
let writef (w : writer) fmt =
  Printf.ksprintf (write w) fmt

(* Write a newline *)
let newline (w : writer) : unit =
  Buffer.add_char w.buf '\n';
  w.at_line_start <- true

(* Increase indentation *)
let indent (w : writer) : unit =
  w.indent <- w.indent + 1

(* Decrease indentation *)
let dedent (w : writer) : unit =
  w.indent <- max 0 (w.indent - 1)

(* Write with block (handles { } and indentation) *)
let with_block (w : writer) (f : unit -> unit) : unit =
  write w "{";
  newline w;
  indent w;
  f ();
  dedent w;
  write w "}"

(* Write raw string directly to buffer (no indentation, used for pre-formatted blocks) *)
let write_raw (w : writer) (s : string) : unit =
  Buffer.add_string w.buf s

(* ============================================================================
 * Type Emission
 * ============================================================================ *)

(* Write a type *)
let write_type (w : writer) (t : tc_type) : unit =
  write w (tc_type_to_string t)

(* Write a type with a name (for declarations) *)
let write_type_with_name (w : writer) (t : tc_type) (name : string) : unit =
  write w (tc_type_with_name t name)

(* ============================================================================
 * Operator Emission
 * ============================================================================ *)

(* Check if unboxing needs a cast (for object types) *)
let unbox_needs_cast (t : tc_type) : bool =
  match t with
  | TCInt32 | TCInt64 | TCFloat32 | TCFloat64 | TCBool | TCFibString -> false
  | TCFibDynamic -> false
  | _ -> true  (* Object types need cast from FibObject* *)

let binop_to_string = function
  | TCOpAdd -> "+"
  | TCOpSub -> "-"
  | TCOpMul -> "*"
  | TCOpDiv -> "/"
  | TCOpMod -> "%"
  | TCOpEq -> "=="
  | TCOpNeq -> "!="
  | TCOpLt -> "<"
  | TCOpLte -> "<="
  | TCOpGt -> ">"
  | TCOpGte -> ">="
  | TCOpAnd -> "&"
  | TCOpOr -> "|"
  | TCOpXor -> "^"
  | TCOpShl -> "<<"
  | TCOpShr -> ">>"
  | TCOpUShr -> ">>"  (* Note: unsigned shift needs special handling *)
  | TCOpBoolAnd -> "&&"
  | TCOpBoolOr -> "||"

let unop_to_string = function
  | TCUNeg -> "-"
  | TCUNot -> "!"
  | TCUBitNot -> "~"
  | TCUPreInc -> "++"
  | TCUPreDec -> "--"
  | TCUPostInc -> "++"
  | TCUPostDec -> "--"

let is_postfix_unop = function
  | TCUPostInc | TCUPostDec -> true
  | _ -> false

(* ============================================================================
 * Expression Emission
 * ============================================================================ *)

(* Forward declaration for mutual recursion *)
(* A raw-written box of a native C value gave C type errors (no Haxe position)
   or, in a FibDynamic[] initializer, brace-elided garbage *)
let check_boxable (e : tc_expr) : unit =
  if is_native_c_type e.ctype then
    FiberusError.error (FiberusError.UnsupportedFeature (Printf.sprintf
      "conversion of native C type %s to Dynamic" (tc_type_to_string e.ctype))) e.cpos

(* A forwarded temp of FiberusForward (casts allowed around it): the load
 * barrier ran when the temp was set, so a use needs none. *)
let rec is_fwd_expr (e : tc_expr) : bool =
  match e.cexpr with
  | TCELocal name -> is_fwd_temp name
  | TCECast (_, s) -> is_fwd_expr s
  | _ -> false

(* The check at a field access: null check plus load barrier, or the null
 * check alone for a forwarded temp. *)
let deref_check (obj : tc_expr) : string =
  if is_fwd_expr obj then "fib_nn" else "fib_null_check"

let rec write_expr (w : writer) (e : tc_expr) : unit =
  match e.cexpr with
  | TCENew _ when !FiberusEscape.stats_enabled ->
      writef w "(FIB_ESC_HIT(%d), " (FiberusEscape.site_reason e.cpos);
      write_expr_kind w e.cexpr e.ctype;
      write w ")"
  | _ -> write_expr_kind w e.cexpr e.ctype

and write_expr_kind (w : writer) (ek : tc_expr_kind) (t : tc_type) : unit =
  match ek with
  (* Literals *)
  | TCEInt i -> writef w "%ld" i
  | TCEInt64 i -> writef w "%LdLL" i
  | TCEFloat s -> write w s
  | TCEString s ->
      (* Static string (function-scope static via a statement expression):
       * no allocation, no copy, hash computed once. sizeof() in the macro
       * gives the true length, embedded NULs included. *)
      writef w "FIB_STRING_STATIC(\"%s\")" (escape_string s)
  | TCERawString s ->
      if String.contains s '\000' then
        writef w "\"%s\"" (escape_string s)
      else
        writef w "\"%s\"" (escape_string s)
  | TCEBool b -> write w (if b then "true" else "false")
  | TCENull ->
      (* Null depends on type - enum structs use sentinel, others use NULL *)
      (match t with
       | TCFibEnum name -> writef w "(%s){ ._meta = NULL, .index = -1 }" name
       | TCFibDynamic -> write w "fib_dynamic_null()"
       (* null of a primitive abstract (static targets: Int64 null == 0) *)
       | t when is_primitive t && t <> TCVoid -> write w "0"
       | _ -> write w "NULL")
  | TCEThis -> write w "this"
  | TCESizeOf typ -> write w "sizeof("; write_type w typ; write w ")"
  
  (* Variables & Fields *)
  | TCELocal name -> write w name
  | TCEStatic (cls, field) -> writef w "%s_%s" cls field
  | TCEField (obj, field) | TCEArrow (obj, field) ->
      write w (deref_check obj); write w "("; write_expr w obj; writef w ")->%s" field
  | TCEDot (obj, field) -> write_expr w obj; writef w ".%s" field
  | TCEDeref e -> write w "(*"; write_expr w e; write w ")"
  | TCEAddrOf e -> write w "(&"; write_expr w e; write w ")"
  | TCEParentField (obj, parent_type, field) ->
      writef w "((%s*)%s(" parent_type (deref_check obj);
      write_expr w obj;
      writef w "))->%s" field
  
  (* Operations *)
  | TCEBinop (op, lhs, rhs) ->
      (match op with
      | TCOpUShr ->
          (* Unsigned right shift: cast LHS to unsigned before shifting.
             The converter handles Int64 vs Int32 by emitting the appropriate
             TCECast to uint64_t or uint32_t, so the writer just applies >> *)
          write w "(";
          write_expr w lhs;
          write w " >> ";
          write_expr w rhs;
          write w ")"
      | (TCOpEq | TCOpNeq) when (match lhs.ctype, rhs.ctype with
                                 | TCFibClass a, TCFibClass b -> a <> b
                                 | TCFibClass _, TCFibObject | TCFibObject, TCFibClass _ -> true
                                 | TCFibArray a, TCFibArray b -> a <> b
                                 | _ -> false) ->
          (* Identity compare across class types (interface vs impl) or array kinds. *)
          write w "((void*)";
          write_expr w lhs;
          writef w " %s (void*)" (binop_to_string op);
          write_expr w rhs;
          write w ")"
      | _ ->
          write w "(";
          write_expr w lhs;
          writef w " %s " (binop_to_string op);
          write_expr w rhs;
          write w ")")
  | TCEUnop (op, e) ->
      if is_postfix_unop op then begin
        write w "(";
        write_expr w e;
        write w (unop_to_string op);
        write w ")"
      end else begin
        write w "(";
        write w (unop_to_string op);
        (* Wrap inner expression in parens to prevent operator merging, e.g. -(- 1) not --1 *)
        write w "(";
        write_expr w e;
        write w "))"
      end
  | TCEAssign ({ cexpr = TCELocal a; _ }, ({ cexpr = TCEUnop ((TCUPreInc | TCUPreDec), { cexpr = TCELocal b; _ }); _ } as rhs))
    when a = b ->
      (* `x = ++x` (Int32 abstract inline): the two unsequenced writes are UB
         in C. `++x` alone has the same value and effect. *)
      write_expr w rhs
  | TCEAssign (lhs, rhs) ->
      write w "(";
      write_expr w lhs;
      write w " = ";
      write_expr w rhs;
      write w ")"
  | TCEAssignOp (op, lhs, rhs) ->
      write w "(";
      write_expr w lhs;
      writef w " %s= " (binop_to_string op);
      write_expr w rhs;
      write w ")"
  | TCECast (typ, e) ->
      write w "((";
      write_type w typ;
      write w ")";
      (* Pointer -> narrow int: go through intptr_t (defined, no warning). *)
      (match typ, e.ctype with
       | (TCInt8 | TCInt16 | TCInt32 | TCUInt8 | TCUInt16 | TCUInt32),
         (TCFibString | TCFibClass _ | TCFibObject | TCFibClosure | TCFibArray _ | TCPointer _ | TCConstPointer _) ->
           write w "(intptr_t)"
       | _ -> ());
      write_expr w e;
      write w ")"
  | TCETernary (cond, then_e, else_e) ->
      write w "(";
      write_expr w cond;
      write w " ? ";
      write_expr w then_e;
      write w " : ";
      write_expr w else_e;
      write w ")"
  | TCEComma exprs ->
      write w "(";
      List.iteri (fun i e ->
        if i > 0 then write w ", ";
        write_expr w e
      ) exprs;
      write w ")"
  
  (* Calls *)
  | TCECall (target, args) ->
      write_call_target w target;
      write w "(";
      List.iteri (fun i arg ->
        if i > 0 then write w ", ";
        (* Load-barrier wrap heap-object-pointer args so callees see the
           canonical post-evacuation address even if the caller's GCFrame
           slot still holds a pre-evac (forwarded) value. Mirrors the
           receiver wrap in TCEVtableCall. Safe on NULL + idempotent. *)
        let needs_wrap = match arg.ctype with
          | TCFibString | TCFibClosure | TCFibObject | TCFiber | TCFibClass _
          | TCFibArray _ | TCFibIntMap | TCFibStringMap | TCFibInt64Map
          | TCFibObjectMap | TCFibWeakMap | TCFibBytesData -> true
          | _ -> false
        in
        (* A string literal is a FIB_STRING_STATIC: static storage, never
           moves — no barrier (it also read the static's bytes at obj-4). *)
        let rec is_literal e = match e.cexpr with
          | TCEString _ -> true
          | TCECast (_, e') -> is_literal e'
          | _ -> false
        in
        if needs_wrap && not (is_literal arg) && not (is_fwd_expr arg) then begin
          write w "((";
          write_type w arg.ctype;
          write w ")fib_follow_forward((void*)(";
          write_expr w arg;
          write w ")))"
        end else
          write_expr w arg
      ) args;
      write w ")"
  | TCEVtableCall { obj; slot; this_type; ret_type; cast_arg_types; args; is_interface } ->
      (* Task #95 H-J: load-barrier wrap heap-object-pointer return values.
         Critical for vtable methods that yield internally; caller's C-local
         would otherwise hold pre-evacuation address. Bisect 2026-05-26
         confirmed: H-J is NET BENEFICIAL — without it the same stale-ptr
         class manifests as server-hang (silent corruption) instead of
         SIGSEGV. Keep H-J; fix producer side separately. *)
      let needs_ret_wrap = match ret_type with
        | TCFibString | TCFibClosure | TCFibObject | TCFiber | TCFibClass _
        | TCFibArray _ | TCFibIntMap | TCFibStringMap | TCFibInt64Map
        | TCFibObjectMap | TCFibWeakMap | TCFibBytesData -> true
        | _ -> false
      in
      if needs_ret_wrap then begin
        write w "((";
        write_type w ret_type;
        write w ")fib_follow_forward((void*)("
      end;
      write w "((";
      write_type w ret_type;
      write w " (*)(";
      write_type w this_type;
      List.iter (fun cat ->
        write w ", ";
        write_type w cat
      ) cast_arg_types;
      (* Interface calls use ivtable (FibDynamic-returning wrappers) when available,
         falling back to vtable for runtime classes that already return FibDynamic.
         The dispatch read goes through fib_null_check (load barrier + a
         catchable "Null Object Reference" on a null receiver, as for field
         access) so it lands on the canonical mature copy even if the local
         slot still holds a stale pre-evacuation address. *)
      (* A forwarded temp as receiver needs no further barrier. *)
      let fwd = if is_fwd_expr obj then "" else "fib_follow_forward" in
      if is_interface then begin
        writef w "))({ void** _ivt = ((FibObject*)%s((void*)(" (deref_check obj);
        write_expr w obj;
        writef w ")))->clazz->ivtable; _ivt ? _ivt[%d] : ((FibObject*)%s((void*)(" slot fwd;
        write_expr w obj;
        writef w ")))->clazz->vtable[%d]; }))(" slot
      end else begin
        writef w "))((FibObject*)%s((void*)(" (deref_check obj);
        write_expr w obj;
        writef w ")))->clazz->vtable[%d])(" slot
      end;
      write w "((";
      write_type w this_type;
      writef w ")%s((void*)(" fwd;
      write_expr w obj;
      write w ")))";
      List.iter (fun arg ->
        write w ", ";
        write_expr w arg
      ) args;
      write w ")";
      if needs_ret_wrap then write w ")))"
  | TCEClosureCall { closure; arg_types; ret_type; args } ->
      let use_dynamic = ret_type = TCFibDynamic in
      let call_arg_types =
        if use_dynamic then List.map (fun _ -> TCFibDynamic) arg_types else arg_types
      in
      let cast = tc_func_ptr_cast (if use_dynamic then TCFibDynamic else ret_type) call_arg_types in
      let write_arg =
        if use_dynamic then (fun arg arg_type ->
          match arg_type with
          | TCFibDynamic -> write_expr w arg
          | _ ->
              (match box_kind_of_type arg_type with
              | TCBoxEnum enum_name ->
                  (* Enums box by address+size — same addressable-temp emission
                     as TCEBox below (missed here when the signature changed). *)
                  writef w "({ %s _enum_tmp = (" enum_name;
                  write_expr w arg;
                  writef w "); _enum_tmp.index == -1 ? fib_dynamic_null() : fib_dynamic_enum(&_enum_tmp, sizeof(%s)); })" enum_name
              | kind ->
                  let box_func = box_func_name kind in
                  if box_func = "" then begin
                    check_boxable arg;
                    write_expr w arg
                  end
                  else begin
                    writef w "%s(" box_func;
                    write_expr w arg;
                    write w ")"
                  end)
        ) else (fun arg _arg_type -> write_expr w arg)
      in
      (* Check if closure is a simple expression that can be safely evaluated twice *)
      let is_simple = match closure.cexpr with
        | TCELocal _ | TCEStatic _ | TCEThis -> true
        | _ -> false
      in
      (* Task #95 H-J: load-barrier wrap heap-object-pointer return values
         for closures returning a FibArray/FibString/etc. (re-applied after
         bisect confirmed H-J is net beneficial). *)
      let needs_ret_wrap = match ret_type with
        | TCFibString | TCFibClosure | TCFibObject | TCFiber | TCFibClass _
        | TCFibArray _ | TCFibIntMap | TCFibStringMap | TCFibInt64Map
        | TCFibObjectMap | TCFibWeakMap | TCFibBytesData -> true
        | _ -> false
      in
      if needs_ret_wrap then begin
        write w "((";
        write_type w ret_type;
        write w ")fib_follow_forward((void*)("
      end;
      if is_simple then begin
        (* Simple case: emit the closure expression twice (no side effects).
           Add null check to avoid SIGSEGV on null function calls. *)
        write w "({ FibClosure* _fc = (FibClosure*)(";
        write_expr w closure;
        write w "); if (__builtin_expect(!_fc, 0)) { fib_exception_begin(); fib_throw(fib_dynamic_string(fib_string_new(\"Cannot call null function\"))); }";
        writef w " ((%s_fc->%s)(_fc" cast (if use_dynamic then "fn_dynamic" else "fn");
        List.iter2 (fun arg arg_type ->
          write w ", ";
          write_arg arg arg_type
        ) args arg_types;
        write w ")); })"
      end else begin
        (* Complex case: closure expression has side effects, use GCC statement
           expression to evaluate once and store in a temp.
           Add null check to avoid SIGSEGV on null function calls. *)
        write w "({ FibClosure* _fc = (FibClosure*)(";
        write_expr w closure;
        write w "); if (__builtin_expect(!_fc, 0)) { fib_exception_begin(); fib_throw(fib_dynamic_string(fib_string_new(\"Cannot call null function\"))); }";
        writef w " ((%s_fc->%s)(_fc" cast (if use_dynamic then "fn_dynamic" else "fn");
        List.iter2 (fun arg arg_type ->
          write w ", ";
          write_arg arg arg_type
        ) args arg_types;
        write w ")); })"
      end;
      if needs_ret_wrap then write w ")))"
  | TCEDynamicCall { closure = { cexpr = TCECall (TCTFunc ("fib_dynamic_get_field" | "fib_field_get"), [obj; name]) }; args } ->
      (* obj.name(args) on Dynamic: call the method without allocating the
         bound-method closure fib_dynamic_get_field would build (reflect.h);
         fib_field_get differs only for anon objects, where both read the field *)
      write w "fib_dynamic_call_method(";
      write_expr w obj;
      write w ", ";
      write_expr w name;
      if args = [] then write w ", NULL, 0)"
      else begin
        write w ", (FibDynamic[]){";
        List.iteri (fun i arg ->
          if i > 0 then write w ", ";
          write_expr w arg
        ) args;
        writef w "}, %d)" (List.length args)
      end
  | TCEDynamicCall { closure; args } ->
      (* Use helper functions instead of GCC statement expressions *)
      let n = List.length args in
      writef w "_fib_dyn_call_%d(" n;
      write_expr w closure;
      List.iter (fun arg ->
        write w ", ";
        write_expr w arg
      ) args;
      write w ")"
  
  (* Memory *)
  | TCEAlloc (cls, size_opt) ->
      (match size_opt with
      | Some size ->
          writef w "gc_alloc(\"%s\", " cls;
          write_expr w size;
          write w ")"
      | None ->
          writef w "gc_alloc(\"%s\", sizeof(%s))" cls cls)
  | TCEAllocCtx cls ->
      writef w "gc_alloc_ctx(FIB_CTX, \"%s\", sizeof(%s))" cls cls
  | TCEStackAlloc (name, typ) ->
      (* Stack allocation should be lifted to statement level via pending_stmts.
       * This macro provides a fallback.
       * Macro: FIB_STACK_ALLOC(type, name) returns pointer to zeroed stack var *)
      writef w "FIB_STACK_ALLOC(%s, %s)"
        (tc_type_to_string typ) name
  
  (* Arrays *)
  | TCEArrayGet { arr; idx; arr_kind; elem_type = _ } ->
      let prefix = array_kind_prefix arr_kind in
      writef w "%sget(" prefix;
      write_expr w arr;
      write w ", ";
      write_expr w idx;
      write w ")"
  | TCEArraySet ({ arr; idx; arr_kind; elem_type = _ }, value) ->
      let prefix = array_kind_prefix arr_kind in
      writef w "%sset(" prefix;
      write_expr w arr;
      write w ", ";
      write_expr w idx;
      write w ", ";
      write_expr w value;
      write w ")"
  | TCEArrayDecl (elems, _elem_type) ->
      write w "(";
      write_type w t;
      write w "){";
      List.iteri (fun i e ->
        if i > 0 then write w ", ";
        write_expr w e
      ) elems;
      write w "}"
  | TCEArrayLength (arr, arr_kind) ->
      let prefix = array_kind_prefix arr_kind in
      writef w "(int32_t)%slength(" prefix;
      write_expr w arr;
      write w ")"
  | TCEArrayFromValues { afv_kind; afv_c_type; afv_values } ->
      let prefix = array_kind_prefix afv_kind in
      writef w "%sfrom_values((%s[]){" prefix afv_c_type;
      List.iteri (fun i v ->
        if i > 0 then write w ", ";
        write_expr w v
      ) afv_values;
      writef w "}, %d)" (List.length afv_values)
  
  (* Boxing/Unboxing *)
  | TCEBox (e, kind) ->
      let func = box_func_name kind in
      if func = "" then begin
        check_boxable e;
        write_expr w e  (* Already dynamic *)
      end
      else begin
        (match kind with
        | TCBoxEnum enum_name ->
            (* Use a GCC statement expression to create an addressable temp.
               We avoid fib_dynamic_enum_val macro because compound literals with commas
               inside braces confuse the preprocessor's argument splitting.
               Check for null sentinel (index == -1) to preserve nullability through
               the unbox-rebox round-trip that occurs when Null<EnumType> is passed
               to a generic Dynamic parameter. *)
            writef w "({ %s _enum_tmp = (" enum_name;
            write_expr w e;
            writef w "); _enum_tmp.index == -1 ? fib_dynamic_null() : fib_dynamic_enum(&_enum_tmp, sizeof(%s)); })" enum_name
        | _ ->
            writef w "%s(" func;
            (match kind with
            | TCBoxObject | TCBoxClosure ->
                write w "(FibObject*)";
                write_expr w e
            | TCBoxArray ->
                write w "(FibArray*)";
                write_expr w e
            | _ ->
                write_expr w e);
            write w ")")
      end
  | TCEUnbox (e, target_type) ->
      let func = unbox_func_name target_type in
      if func = "" then
        write_expr w e  (* Already the right type *)
      else if unbox_is_enum target_type then begin
        (* Enum unboxing with null check.
           Use a statement-expression to evaluate e once, avoiding double
           evaluation when e has side effects like iterator.next(). *)
        let enum_name = match target_type with TCFibEnum n -> n | _ -> "UNKNOWN" in
        writef w "({ FibDynamic _unbox_tmp = ";
        write_expr w e;
        writef w "; fib_dynamic_is_null(_unbox_tmp) ? (%s){ ._meta = NULL, .index = -1 } : (*(%s*)fib_dynamic_to_ptr(_unbox_tmp)); })" enum_name enum_name
      end else begin
        if unbox_needs_cast target_type then begin
          write w "((";
          write_type w target_type;
          write w ")"
        end;
        writef w "%s(" func;
        write_expr w e;
        write w ")";
        if unbox_needs_cast target_type then
          write w ")"
      end
  
  (* Enum operations *)
  | TCEEnumIndex e ->
      write_expr w e;
      write w ".index"
  | TCEEnumParam (e, idx) ->
      write_expr w e;
      writef w ".params[%d]" idx
  | TCEEnumConstruct (enum_name, constr, args) ->
      writef w "%s_%s(" enum_name constr;
      List.iteri (fun i arg ->
        if i > 0 then write w ", ";
        write_expr w arg
      ) args;
      write w ")"
  | TCEEnumConst (enum_name, constr) ->
      writef w "%s_%s" enum_name constr
  
  (* Object operations *)
  | TCENew (cls, args) ->
      writef w "%s_new(" cls;
      List.iteri (fun i arg ->
        if i > 0 then write w ", ";
        write_expr w arg
      ) args;
      write w ")"
  | TCEInstanceOf (e, cls) ->
      writef w "fib_is_instance(";
      write_expr w e;
      writef w ", &%s_class)" cls
  | TCEAnonObject (fields, heap_alloc) ->
      let n = List.length fields in
      if heap_alloc then begin
        (* Heap literal: parallel compound-literal arrays into fib_anon_from_values,
           one runtime entry for every field count. The per-arity FIB_ANON_HEAP_N
           macros capped literals at 16 fields (a 17th was a C "invalid initializer")
           and only rooted 16 values across the alloc. The runtime roots the values
           itself, like fib_array_from_values. *)
        if n = 0 then
          write w "fib_anon_new()"
        else begin
          write w "fib_anon_from_values((const char* const[]){";
          List.iteri (fun i (name, _) ->
            if i > 0 then write w ", ";
            writef w "\"%s\"" (FiberusStrings.escape_string name)
          ) fields;
          write w "}, (FibDynamic[]){";
          List.iteri (fun i (_, value) ->
            if i > 0 then write w ", ";
            write_expr w value
          ) fields;
          writef w "}, %d)" n
        end
      end else begin
        (* FIB_ANON_NEW_N uses stack-allocated compound literals (temporary use only). *)
        if n = 0 then
          write w "FIB_ANON_NEW_0()"
        else begin
          writef w "FIB_ANON_NEW_%d(" n;
          let first = ref true in
          List.iter (fun (name, value) ->
            if not !first then write w ", ";
            first := false;
            writef w "\"%s\", " (FiberusStrings.escape_string name);
            (* Parenthesize the value: FIB_ANON_NEW_N is a macro, so a value that
               renders with a top-level comma — e.g. a boxed class-ref FibDynamic
               compound literal `(FibDynamic){ .type = .., .data = .. }` — would
               otherwise be split into extra macro args ("passed N+1 arguments,
               but takes just N"). Parens protect the internal commas. *)
            write w "(";
            write_expr w value;
            write w ")"
          ) fields;
          write w ")"
        end
      end
  
  (* String operations *)
  | TCEStringConcat (lhs, rhs) ->
      write w "fib_string_concat(";
      write_expr w lhs;
      write w ", ";
      write_expr w rhs;
      write w ")"
  | TCEStringEq (lhs, rhs) ->
      write w "fib_string_eq(";
      write_expr w lhs;
      write w ", ";
      write_expr w rhs;
      write w ")"
  | TCEStringCompare (lhs, rhs) ->
      write w "fib_string_compare(";
      write_expr w lhs;
      write w ", ";
      write_expr w rhs;
      write w ")"
  | TCEStringLength str ->
      (* Cast to int32_t: fib_string_length returns size_t (unsigned) but Haxe
         String.length is Int (signed).  Without the cast, comparisons with
         int32_t variables trigger -Wsign-compare.  Matches TCEArrayLength. *)
      write w "(int32_t)fib_string_length(";
      write_expr w str;
      write w ")"
  
  (* Compound expressions - TCEBlock should now be rare; we use pending_stmts instead.
   * If we still encounter a block, emit it as standard C (not GCC extension).
   * This can only work if the block is in statement context. *)
  | TCEBlock (stmts, result) ->
      (* DEPRECATED: TCEBlock as expression should be avoided.
       * The new model uses pending_stmts on expressions instead.
       * This is here for backwards compatibility only. *)
      (match result with
      | Some e when stmts = [] ->
          (* Just the result expression *)
          write_expr w e
      | Some e ->
          (* Block with result - emit as comma expression if simple, else error *)
          write w "(";
          List.iter (fun s ->
            (* Can only handle TCSExpr as comma operands *)
            match s with
            | TCSExpr stmt_e -> 
                write_expr w stmt_e;
                write w ", "
            | _ -> 
                (* Complex statement in expression block - emit placeholder *)
                write w "/* complex stmt in block expr */ 0, "
          ) stmts;
          write_expr w e;
          write w ")"
      | None ->
          (* Block without result - shouldn't be in expression context *)
          write w "/* void block in expr context */ ((void)0)")
  
  (* Closure creation - emitted as a simple call when no captures, 
   * or with comma operator for captures (avoiding GCC statement expressions).
   * Complex closures should be lifted to statement level via pending_stmts. *)
  | TCEClosureCreate cc ->
      if cc.cc_captures = [] then begin
        (* No captures - simple call *)
        if cc.cc_for_fiber then
          write w "fib_closure_create_for_fiber"
        else
          write w "fib_closure_create";
        writef w "((void*)%s, (void*)%s, 0, %d)" 
          cc.cc_impl_name cc.cc_name cc.cc_arg_count
      end else begin
        (* With captures - this should ideally be in pending_stmts.
         * For now, emit a helper macro call that handles the creation.
         * The macro is: FIB_CLOSURE_CREATE(impl, thunk, n_caps, n_args, cap0, cap1, ...)
         * The runtime has _fib_closure_capN helpers up to 16; more captures are
         * written inline with the same order (allocate first, then the
         * captures, which are pure reads of GC-frame slots). *)
        let n_caps = List.length cc.cc_captures in
        let inline_caps = n_caps > 16 in
        if inline_caps then
          writef w "({ FibClosure* _fib_cc = %s((void*)%s, (void*)%s, %d, %d); "
            (if cc.cc_for_fiber then "fib_closure_create_for_fiber" else "fib_closure_create")
            cc.cc_impl_name cc.cc_name n_caps cc.cc_arg_count
        else begin
        if cc.cc_for_fiber then
          write w "FIB_CLOSURE_CREATE_FOR_FIBER("
        else
          write w "FIB_CLOSURE_CREATE(";
        writef w "(void*)%s, (void*)%s, %d, %d" 
          cc.cc_impl_name cc.cc_name n_caps cc.cc_arg_count
        end;
        (* Emit capture values — use capture_expr (which may be _gc.name) *)
        List.iteri (fun i (capture_expr, _var_name, var_type) ->
          if inline_caps then writef w "_fib_cc->captures[%d] = " i else write w ", ";
          (* Box the captured value appropriately *)
          (match var_type with
          | TCInt32 -> writef w "fib_dynamic_int(%s)" capture_expr
          | TCInt64 -> writef w "fib_dynamic_int64(%s)" capture_expr
          | TCFloat64 -> writef w "fib_dynamic_float(%s)" capture_expr
          | TCBool -> writef w "fib_dynamic_bool(%s)" capture_expr
          | TCFibString -> writef w "fib_dynamic_string(%s)" capture_expr
          | TCFibDynamic -> write w capture_expr
          (* Enum structs must heap-box (a 144B struct cannot live in a 16B
             FibDynamic capture slot; the old `_` fallthrough emitted an
             aggregate-to-pointer cast = C compile error on first use). *)
          | TCFibEnum name -> writef w "fib_dynamic_enum_val(%s, %s)" name capture_expr
          (* Use fib_dynamic_object() instead of a compound literal to avoid
             -Wclobbered when the closure creation sits inside a setjmp scope
             (try/catch).  Compound literals have automatic storage that GCC
             warns may be clobbered by longjmp. *)
          | _ -> writef w "fib_dynamic_object((FibObject*)%s)" capture_expr);
          if inline_caps then write w "; "
        ) cc.cc_captures;
        if inline_caps then
          writef w "%s(_fib_cc); })"
            (if cc.cc_for_fiber then "fib_closure_apply_write_barriers" else "fib_closure_born_mature_barriers")
        else
          write w ")"
      end
  
  (* Method closure - create FibClosure from method reference *)
  | TCEMethodClosure mc ->
      if mc.mc_is_static then begin
        (* Static method - no captures *)
        writef w "fib_closure_method(fib_closure_create((void*)%s, (void*)%s, 0, %d), \"%s\")"
          mc.mc_thunk_name mc.mc_dyn_thunk_name mc.mc_arg_count mc.mc_method
      end else begin
        (* Instance method - capture 'this' in captures[0].
         * Determine the correct FibDynamic boxing for the 'this' pointer based on its type. *)
        let obj_is_string = match mc.mc_obj with
          | Some obj -> obj.ctype = TCFibString
          | None -> false
        in
        if obj_is_string then begin
          (* String methods: capture as FibDynamic string, not FibObject *)
          writef w "_fib_closure_cap1(fib_closure_method(fib_closure_create((void*)%s, (void*)%s, 1, %d), \"%s\"), fib_dynamic_string("
            mc.mc_thunk_name mc.mc_dyn_thunk_name mc.mc_arg_count mc.mc_method;
          (match mc.mc_obj with
           | Some obj -> write_expr w obj
           | None -> write w "NULL");
          write w "))"
        end else begin
          (* Object methods: use FIB_METHOD_CLOSURE macro (wraps with fib_dynamic_object) *)
          write w "FIB_METHOD_CLOSURE(";
          writef w "(void*)%s, (void*)%s, %d, \"%s\", (FibObject*)"
            mc.mc_thunk_name mc.mc_dyn_thunk_name mc.mc_arg_count mc.mc_method;
          (match mc.mc_obj with
           | Some obj -> write_expr w obj
           | None -> write w "NULL");
          write w ")"
        end
      end
  
  | TCERaw s ->
      write w s

and write_call_target (w : writer) (target : tc_call_target) : unit =
  match target with
  | TCTFunc name -> write w name
  | TCTFuncPtr e -> write w "(*"; write_expr w e; write w ")"
  | TCTMethod (cls, method_name) -> writef w "%s_%s" cls method_name
  | TCTMacro name -> write w name

(* ============================================================================
 * Statement Emission
 * ============================================================================ *)

(* Emit any pending statements from an expression.
 * This handles the lifting of sub-expressions to statement level. *)
and emit_pending_stmts (w : writer) (e : tc_expr) : unit =
  List.iter (write_stmt w) e.pending_stmts

and write_stmt (w : writer) (s : tc_stmt) : unit =
  match s with
  | TCSExpr e ->
      (* Emit pending statements first (lifted from sub-expressions) *)
      emit_pending_stmts w e;
      (* Cast non-void expression-statements to (void) to suppress
       * -Wunused-value for results used only for side effects *)
      (match e.cexpr with
      | TCECall _ | TCEAssign _ | TCEUnop _ -> write_expr w e
      (* A Void-typed Haxe expr can still be a plain value read in C: a
       * generic call with T = Void "unboxes" its FibDynamic slot to Void
       * (withConnection(() -> {...})). Cast those too. *)
      | TCELocal _ | TCEField _ | TCEArrow _ | TCEDot _ | TCEUnbox _ -> write w "(void)"; write_expr w e
      | _ when e.ctype = TCVoid -> write_expr w e
      | TCERaw s when String.length s > 0 && s.[0] = '{' -> write_expr w e  (* Compound block statement — no (void) cast *)
      | _ -> write w "(void)"; write_expr w e);
      write w ";";
      newline w
  | TCSVar vd ->
      (* Emit pending statements from initializer first *)
      (match vd.vd_init with
      | Some init_e -> emit_pending_stmts w init_e
      | None -> ());
      write_var_decl w vd;
      write w ";";
      newline w
  | TCSBlock stmts ->
      with_block w (fun () ->
        List.iter (write_stmt w) stmts
      );
      newline w
  | TCSEmpty ->
      write w ";";
      newline w
  
  (* Control flow *)
  | TCSIf (cond, then_stmts, else_stmts) ->
      (* Emit pending statements from condition first *)
      emit_pending_stmts w cond;
      write w "if (";
      write_expr w cond;
      write w ") ";
      with_block w (fun () ->
        List.iter (write_stmt w) then_stmts
      );
      (match else_stmts with
      | Some stmts when stmts <> [] ->
          write w " else ";
          with_block w (fun () ->
            List.iter (write_stmt w) stmts
          )
      | _ -> ());
      newline w
  | TCSWhile (cond, body, is_do_while) ->
      (* A condition with pending statements (lifted temps, e.g. materialized
       * call arguments) must re-evaluate them on EVERY iteration. Emitting
       * them before the loop evaluates the condition exactly once — the
       * while(call()) hoist miscompile — and for do-while placed statements
       * between '}' and 'while', which is not valid C. Wrap pending stmts +
       * condition in a GNU statement expression so they run on each test;
       * this also preserves break/continue semantics for both loop forms.
       * (Runtime C is GCC/Clang-only, statement expressions are available.) *)
      let write_cond () =
        if cond.pending_stmts = [] then write_expr w cond
        else begin
          write w "({";
          newline w;
          indent w;
          List.iter (write_stmt w) cond.pending_stmts;
          write_expr w cond;
          write w ";";
          newline w;
          dedent w;
          write w "})"
        end
      in
      if is_do_while then begin
        write w "do ";
        with_block w (fun () ->
          List.iter (write_stmt w) body
        );
        write w " while (";
        write_cond ();
        write w ");";
        newline w
      end else begin
        write w "while (";
        write_cond ();
        write w ") ";
        with_block w (fun () ->
          List.iter (write_stmt w) body
        );
        newline w
      end
  | TCSFor (init, cond, incr, body) ->
      write w "for (";
      (match init with
      | TCForVar vd -> write_var_decl w vd
      | TCForExpr (Some e) -> write_expr w e
      | TCForExpr None -> ());
      write w "; ";
      (match cond with Some e -> write_expr w e | None -> ());
      write w "; ";
      (match incr with Some e -> write_expr w e | None -> ());
      write w ") ";
      with_block w (fun () ->
        List.iter (write_stmt w) body
      );
      newline w
  | TCSSwitch sw ->
      (* Emit pending statements from switch expression *)
      emit_pending_stmts w sw.sw_expr;
      write w "switch (";
      write_expr w sw.sw_expr;
      write w ") ";
      with_block w (fun () ->
        List.iter (fun (values, stmts) ->
          List.iter (fun v ->
            write w "case ";
            write_expr w v;
            write w ":";
            newline w
          ) values;
          indent w;
          List.iter (write_stmt w) stmts;
          write w "break;";
          newline w;
          dedent w
        ) sw.sw_cases;
        (match sw.sw_default with
        | Some stmts ->
            write w "default:";
            newline w;
            indent w;
            List.iter (write_stmt w) stmts;
            dedent w
        | None -> ())
      );
      newline w
  | TCSReturn (Some e) ->
      (* Emit pending statements first (lifted from sub-expressions) *)
      emit_pending_stmts w e;
      write w "return ";
      write_expr w e;
      write w ";";
      newline w
  | TCSReturn None ->
      write w "return;";
      newline w
  | TCSBreak ->
      write w "break;";
      newline w
  | TCSContinue ->
      write w "continue;";
      newline w
  | TCSGoto label ->
      writef w "goto %s;" label;
      newline w
  | TCSLabel label ->
      dedent w;
      writef w "%s:" label;
      newline w;
      indent w
  
  (* Exception handling *)
  | TCSTry tr ->
      write w "FIB_TRY";
      newline w;
      with_block w (fun () ->
        List.iter (write_stmt w) tr.try_body
      );
      write w "FIB_CATCH_BEGIN";
      newline w;
      indent w;
      let first = ref true in
      List.iter (fun catch ->
        let cond_prefix = if !first then (first := false; "if") else "else if" in
        (* Generate type check condition *)
        (match catch.catch_kind with
        | TCCatchDynamic ->
            (* Dynamic catches everything *)
            if cond_prefix = "if" then
              write w "/* catch Dynamic */"
            else
              write w "else"
        | TCCatchInt ->
            writef w "%s (_fib_caught_exc.type == FIB_TYPE_INT)" cond_prefix
        | TCCatchFloat ->
            writef w "%s (_fib_caught_exc.type == FIB_TYPE_FLOAT)" cond_prefix
        | TCCatchBool ->
            writef w "%s (_fib_caught_exc.type == FIB_TYPE_BOOL)" cond_prefix
        | TCCatchString ->
            writef w "%s (_fib_caught_exc.type == FIB_TYPE_STRING)" cond_prefix
        | TCCatchObject class_name ->
            writef w "%s (_fib_caught_exc.type == FIB_TYPE_OBJECT && fib_object_instanceof(_fib_caught_exc.data.objectVal, &%s_class))" cond_prefix class_name
        | TCCatchEnum enum_name ->
            writef w "%s (_fib_caught_exc.type == FIB_TYPE_ENUM && fib_enum_meta(_fib_caught_exc) == &%s_meta)" cond_prefix enum_name);
        newline w;
        with_block w (fun () ->
          (* Declare catch variable with proper type extraction *)
          write_type w catch.catch_type;
          writef w " %s = " catch.catch_var;
          (match catch.catch_kind with
          | TCCatchDynamic ->
              write w "_fib_caught_exc"
          | TCCatchInt ->
              write w "fib_dynamic_to_int(_fib_caught_exc)"
          | TCCatchFloat ->
              write w "fib_dynamic_to_float(_fib_caught_exc)"
          | TCCatchBool ->
              write w "_fib_caught_exc.data.boolVal"
          | TCCatchString ->
              write w "fib_dynamic_to_string(_fib_caught_exc)"
          | TCCatchObject _ ->
              write w "(";
              write_type w catch.catch_type;
              write w ")_fib_caught_exc.data.objectVal"
          | TCCatchEnum _ ->
              write w "*(";
              write_type w catch.catch_type;
              write w "*)fib_dynamic_to_ptr(_fib_caught_exc)");
          write w ";";
          newline w;
          (* Suppress -Wunused-variable when catch var is only used for type matching *)
          writef w "(void)%s;" catch.catch_var;
          newline w;
          List.iter (write_stmt w) catch.catch_body
        )
      ) tr.try_catches;
      dedent w;
      write w "FIB_END_TRY";
      newline w
  | TCSThrow e ->
      (* Emit pending statements from thrown expression *)
      emit_pending_stmts w e;
      (* Exception throw: begin unwinding, then throw boxed FibDynamic *)
      write w "fib_exception_begin(); fib_throw(";
      write_expr w e;
      write w ");";
      newline w
  
  (* GC integration *)
  | TCSGCPush _ ->
      () (* Legacy temp root push — no longer emitted. All roots tracked via GCFrame. *)
  | TCSGCPop _ ->
      () (* Legacy temp root pop — no longer emitted. *)
  | TCSGCCtx ->
      write w "FIB_GC_CTX;";
      newline w;
      write w "(void)FIB_CTX;";
      newline w
  | TCSGCSafePoint ->
      write w "GC_SAFE_POINT();";
      newline w
  | TCSGCRootCheck _ ->
      () (* Legacy temp root count check — no longer emitted. All roots tracked via GCFrame. *)
  
  (* GCFrame-based shadow stack *)
  | TCSGCFrameDecl info ->
      (* Emit: struct { GCFrame _hdr; Type1 slot1; Type2 slot2; ... } _gc = {
       *     { FIB_CTX ? FIB_CTX->topFrame : NULL, N }, init1, init2, ...
       * };
       * GC_FRAME_PUSH(FIB_CTX, _gc); *)
      (* Count in pointer-sized words, not logical slots.
         FibDynamic is 16 bytes (2 pointer-sized words on x86_64); all other
         GC-rooted types are pointer-sized (8 bytes).  The GC scanner walks
         the frame as (void** )(frame+1) for `count` entries, so we must
         account for the wider FibDynamic fields. *)
      (* Typed-root layout (GC Root #1 fix): group pure-pointer slots first, then the
         FibDynamic boxes, and record dyn_count in the header. The GC then walks the
         leading pointer slots directly and scans each trailing FibDynamic's managed
         value union by type (fib_dynamic_gc_ptr) — NEVER its {type,pad} word-0, which
         the old flat scan fed to the evacuator/marker as a pointer (the (X<<32)|tag
         torn-slot crash). `n` stays the total pointer-word count (FibDynamic = 2). *)
      (* Enum-struct region (enum-GC hole C, 2026-08-14): enum locals/params are
         {_meta, index, FibDynamic params[N]} structs whose params hold payload
         heap refs. They live BEYOND the `count` words as size-prefixed entries
         { size_t _esz_<name>; EnumType <name>; } — the compile-time sizeof in
         the initializer gives the walker its stride even before the local is
         first assigned; enum_count goes in the header (walker: params visited
         like dyn slots). All entries 8-aligned, no padding between. *)
      let ptr_slots = List.filter (fun s -> not (is_fib_dynamic s.gfs_type) && not (is_enum_struct s.gfs_type)) info.gfi_slots in
      let dyn_slots = List.filter (fun s -> is_fib_dynamic s.gfs_type) info.gfi_slots in
      let enum_slots = List.filter (fun s -> is_enum_struct s.gfs_type) info.gfi_slots in
      let ordered = ptr_slots @ dyn_slots in
      let dyn_count = List.length dyn_slots in
      let enum_count = List.length enum_slots in
      let n = List.length ptr_slots + 2 * dyn_count in
      if n > 0 || enum_count > 0 then begin
        writef w "struct { GCFrame _hdr;";
        List.iter (fun slot ->
          write w " ";
          write_type w slot.gfs_type;
          writef w " %s;" slot.gfs_name
        ) ordered;
        List.iter (fun slot ->
          writef w " size_t _esz_%s;" slot.gfs_name;
          write w " ";
          write_type w slot.gfs_type;
          writef w " %s;" slot.gfs_name
        ) enum_slots;
        writef w " } %s = { { FIB_CTX ? FIB_CTX->topFrame : NULL, %d, %d, %d }" info.gfi_name n dyn_count enum_count;
        List.iter (fun slot ->
          write w ", ";
          (match slot.gfs_init with
          | Some e -> write_expr w e
          | None ->
            (* Emit type-appropriate zero initializer *)
            if is_fib_dynamic slot.gfs_type then
              write w "(FibDynamic){0}"
            else
              write w "NULL")
        ) ordered;
        List.iter (fun slot ->
          write w ", sizeof(";
          write_type w slot.gfs_type;
          write w "), ";
          (match slot.gfs_init with
          | Some e -> write_expr w e
          | None ->
            write w "(";
            write_type w slot.gfs_type;
            write w "){ ._meta = NULL, .index = -1 }")
        ) enum_slots;
        write w " };";
        newline w;
        writef w "GC_FRAME_PUSH(FIB_CTX, %s);" info.gfi_name;
        newline w
      end
  | TCSGCFramePop frame_name ->
      writef w "GC_FRAME_POP(FIB_CTX, %s);" frame_name;
      newline w
  | TCSGCFrameAssign (frame_name, slot_name, value) ->
      writef w "%s.%s = " frame_name slot_name;
      write_expr w value;
      write w ";";
      newline w
  
  (* Fiber integration *)
  | TCSYieldPoint ->
      write w "FIBER_LOOP_POLL(_fib_yc);";
      newline w
  | TCSForceMature inner ->
      write w "gc_force_mature_begin();";
      newline w;
      write_stmt w inner;
      write w "gc_force_mature_end();";
      newline w
  
  (* Debug/profiling *)
  | TCSStackFrame sf ->
      writef w "FIB_LOCAL_STACK_FRAME(_fib_pos_%s_%s, \"%s\", \"%s\", \"%s.%s\", \"%s\", %d);"
        sf.sf_class sf.sf_func sf.sf_class sf.sf_func sf.sf_class sf.sf_func sf.sf_file sf.sf_line;
      newline w;
      writef w "FIB_STACKFRAME(&_fib_pos_%s_%s);" sf.sf_class sf.sf_func;
      newline w
  | TCSLine n ->
      writef w "FIBLINE(%d);" n;
      newline w
  
  (* Raw C *)
  | TCSRaw s ->
      write w s;
      newline w
  | TCSComment s ->
      writef w "/* %s */" s;
      newline w

and write_var_decl (w : writer) (vd : tc_var_decl) : unit =
  if vd.vd_static then write w "static ";
  if vd.vd_const then write w "const ";
  if vd.vd_volatile then write w "volatile ";
  write_type_with_name w vd.vd_type vd.vd_name;
  (* `_` is Haxe's "unused" name (for (_ in 0...n)): keep C quiet too. *)
  if vd.vd_name = "_" then write w " __attribute__((unused))";
  match vd.vd_init with
  | Some e ->
      write w " = ";
      (* Class pointer into an interface/base-typed local: C needs the cast. *)
      (match vd.vd_type, e.ctype with
       | TCFibClass t, TCFibClass c when t <> c ->
           write w "("; write_type w vd.vd_type; write w ")"
       | _ -> ());
      if is_fwd_temp vd.vd_name then begin
        (* The one load barrier of the temp's region (FiberusForward). *)
        write w "("; write_type w vd.vd_type; write w ")fib_follow_forward((void*)(";
        write_expr w e;
        write w "))"
      end else
        write_expr w e
  | None -> ()

(* A non-void body whose every path returns inside nested blocks (exhaustive
 * enum switch, throw) still ends in C with trailing slot clears, and C cannot
 * prove that end unreachable (-Wreturn-type). Haxe rejects a missing return,
 * so the end is dead: trap there (loud, never a garbage return value). *)
let write_unreachable_end (w : writer) (ret : tc_type) (body : tc_stmt list) : unit =
  let rec last = function [] -> None | [x] -> Some x | _ :: t -> last t in
  let ends_in_return = match last body with Some (TCSReturn _) -> true | _ -> false in
  if ret <> TCVoid && not ends_in_return
     && stmts_exist (function TCSReturn _ -> true | _ -> false) body then begin
    write w "__builtin_trap();";
    newline w
  end

(* ============================================================================
 * Declaration Emission
 * ============================================================================ *)

(* FibFieldDesc / FibStaticFieldDesc type tag (+ ctype when the C storage is not
   the tag's default): how reflection boxes/unboxes the field's C storage *)
let field_desc_tag (t : tc_type) : string =
  match t with
  | TCBool -> "FIB_TYPE_BOOL"
  | TCInt32 -> "FIB_TYPE_INT"
  | TCInt8 -> "FIB_TYPE_INT, FIB_CT_I8"
  | TCInt16 -> "FIB_TYPE_INT, FIB_CT_I16"
  | TCUInt8 -> "FIB_TYPE_INT, FIB_CT_U8"
  | TCUInt16 -> "FIB_TYPE_INT, FIB_CT_U16"
  | TCChar -> "FIB_TYPE_INT, FIB_CT_CHAR"
  | TCInt64 -> "FIB_TYPE_INT64"
  | TCUInt32 -> "FIB_TYPE_INT64, FIB_CT_U32"
  | TCUInt64 -> "FIB_TYPE_INT64, FIB_CT_U64"
  | TCSizeT -> "FIB_TYPE_INT64, FIB_CT_SIZET"
  | TCFloat64 -> "FIB_TYPE_FLOAT"
  | TCFloat32 -> "FIB_TYPE_FLOAT, FIB_CT_F32"
  | TCFibString -> "FIB_TYPE_STRING"
  | TCFibArray k ->
      "FIB_TYPE_ARRAY, " ^ (match k with
        | TCArrGeneric -> "FIB_ARR_GENERIC"
        | TCArrInt -> "FIB_ARR_INT"
        | TCArrFloat -> "FIB_ARR_FLOAT"
        | TCArrBool -> "FIB_ARR_BOOL"
        | TCArrUInt8 -> "FIB_ARR_UINT8"
        | TCArrInt64 -> "FIB_ARR_INT64"
        | TCArrUInt64 -> "FIB_ARR_UINT64"
        | TCArrFloat32 -> "FIB_ARR_FLOAT32")
  | TCFibEnum name -> "FIB_TYPE_ENUM, FIB_ENUM_CAP(" ^ name ^ ")"  (* enum value struct, not a pointer *)
  | TCFibDynamic -> "FIB_TYPE_NULL"  (* Sentinel: field IS a FibDynamic, copy directly *)
  (* pointers to GC objects/closures (TCPointer: dynamic-method closure slots) *)
  | TCFibObject | TCFibClass _ | TCFibClosure | TCFibIntMap | TCFibStringMap | TCFibInt64Map
  | TCFibObjectMap | TCFibWeakMap | TCFibBytesData | TCFiber | TCPointer _ -> "FIB_TYPE_OBJECT"
  | tc when is_map_iterator_type tc -> "FIB_TYPE_OBJECT"
  | _ -> "FIB_FD_OPAQUE"  (* native C value or pointer (@:native / @:structAccess): not boxable *)

(* The back-edge counter of FIBER_LOOP_POLL (TCSYieldPoint). Every function body
 * declares it: a loop can also sit in an expression block, which a statement
 * scan does not see; the C compiler drops it where no loop uses it. Volatile
 * in a function with try: it changes between setjmp and longjmp. *)
let write_loop_poll_counter (w : writer) (body : tc_stmt list) : unit =
  if stmts_exist (function TCSTry _ -> true | _ -> false) body then write w "volatile ";
  write w "__attribute__((unused)) uint32_t _fib_yc = 0;";
  newline w

let write_decl (w : writer) (d : tc_decl) : unit =
  match d with
  | TCDStruct sd ->
      writef w "struct %s " sd.sd_name;
      with_block w (fun () ->
        (match sd.sd_parent with
        | Some parent -> writef w "%s _parent;" parent; newline w
        | None -> ());
        List.iter (fun sf ->
          write_type_with_name w sf.sf_type sf.sf_name;
          write w ";";
          (match sf.sf_comment with
          | Some c -> writef w " /* %s */" c
          | None -> ());
          newline w
        ) sd.sd_fields
      );
      write w ";";
      newline w;
      newline w
  | TCDEnum ed ->
      writef w "typedef struct %s " ed.ed_name;
      with_block w (fun () ->
        write w "const FibEnumMeta* _meta;";
        newline w;
        write w "int index;";
        newline w;
        if ed.ed_max_params > 0 then begin
          writef w "FibDynamic params[%d];" ed.ed_max_params;
          newline w
        end
      );
      writef w " %s;" ed.ed_name;
      newline w;
      newline w;
      (* Constructor functions *)
      List.iter (fun ec ->
        writef w "static inline %s %s_%s(" ed.ed_name ed.ed_name ec.ec_name;
        List.iteri (fun i (name, typ) ->
          if i > 0 then write w ", ";
          write_type_with_name w typ name
        ) ec.ec_params;
        if ec.ec_params = [] then write w "void";
        write w ") ";
        with_block w (fun () ->
          writef w "%s _e = { ._meta = &%s_meta, .index = %d };" ed.ed_name ed.ed_name ec.ec_index;
          newline w;
          List.iteri (fun i (name, _) ->
            writef w "_e.params[%d] = %s;" i name;
            newline w
          ) ec.ec_params;
          write w "return _e;";
          newline w
        );
        newline w;
        newline w
      ) ed.ed_constrs
  | TCDFunc fd ->
      if fd.fd_static then write w "static ";
      if fd.fd_inline then write w "inline ";
      List.iter (fun attr -> writef w "__attribute__((%s)) " attr) fd.fd_attrs;
      write_type w fd.fd_ret;
      writef w " %s(" fd.fd_name;
      (* FIB_TRY is setjmp: a scalar param changed inside a try is
         indeterminate after the longjmp unless volatile (same rule as
         mark_volatile_for_try for locals; GC params read through _gc). The
         qualifier on a definition's param does not change the fn type.
         Primitives only: on a pointer it would qualify the pointee. *)
      let has_try = stmts_exist (function TCSTry _ -> true | _ -> false) fd.fd_body in
      List.iteri (fun i arg ->
        if i > 0 then write w ", ";
        if has_try && is_primitive arg.fa_type && arg.fa_type <> TCAtomicInt then
          write w "volatile ";
        write_type_with_name w arg.fa_type arg.fa_name
      ) fd.fd_args;
      if fd.fd_args = [] then write w "void";
      write w ") ";
      with_block w (fun () ->
        write_loop_poll_counter w fd.fd_body;
        List.iter (write_stmt w) fd.fd_body;
        write_unreachable_end w fd.fd_ret fd.fd_body
      );
      newline w;
      newline w
  | TCDVar vd ->
      write_var_decl w vd;
      write w ";";
      newline w
  | TCDTypedef (name, typ) ->
      write w "typedef ";
      write_type_with_name w typ name;
      write w ";";
      newline w
  | TCDForwardStruct name ->
      writef w "struct %s;" name;
      newline w
  | TCDForwardFunc fs ->
      write_type w fs.fs_ret;
      writef w " %s(" fs.fs_name;
      if fs.fs_args = [] then
        write w "void"
      else
        List.iteri (fun i typ ->
          if i > 0 then write w ", ";
          write_type w typ
        ) fs.fs_args;
      write w ");";
      newline w
  | TCDExtern vd ->
      write w "extern ";
      write_var_decl w vd;
      write w ";";
      newline w
  | TCDInclude (file, is_system) ->
      if is_system then
        writef w "#include <%s>" file
      else
        writef w "#include \"%s\"" file;
      newline w
  | TCDDefine (name, value) ->
      (match value with
      | Some v -> writef w "#define %s %s" name v
      | None -> writef w "#define %s" name);
      newline w
  | TCDRaw s ->
      write w s;
      newline w
  | TCDVtable vt ->
      writef w "static void* %s[%d] = " vt.vt_name vt.vt_size;
      with_block w (fun () ->
        (* Build slot-indexed array: fill from entries, gaps become NULL *)
        let slot_array = Array.make vt.vt_size None in
        List.iter (fun entry ->
          if entry.ve_slot >= 0 && entry.ve_slot < vt.vt_size then
            slot_array.(entry.ve_slot) <- Some entry
        ) vt.vt_entries;
        for i = 0 to vt.vt_size - 1 do
          (match slot_array.(i) with
          | Some entry ->
              writef w "(void*)%s" entry.ve_impl_name
          | None ->
              write w "NULL");
          if i < vt.vt_size - 1 then write w ",";
          writef w " /* slot %d */" i;
          newline w
        done
      );
      write w ";";
      newline w;
      newline w
  | TCDClassMeta cm ->
      (* Emit field descriptor array if this class has instance fields *)
      (if cm.cm_fields <> [] then begin
        writef w "static const FibFieldDesc %s_fields[] = " cm.cm_var_name;
        with_block w (fun () ->
          List.iter (fun (name, tc_t) ->
            (* Use ident-ified field name for offsetof *)
            let c_field_name = FiberusStrings.ident name in
            writef w "{ \"%s\", offsetof(%s, %s), %s }," name cm.cm_var_name c_field_name (field_desc_tag tc_t);
            newline w
          ) cm.cm_fields
        );
        write w ";";
        newline w;
        newline w
      end);
      (* Emit method descriptor array for dynamic dispatch (fib_dynamic_get_field) *)
      (if cm.cm_methods <> [] then begin
        writef w "static const FibMethodDesc %s_methods[] = " cm.cm_var_name;
        with_block w (fun () ->
          List.iter (fun md ->
            writef w "{ \"%s\", (void*)%s, (void*)%s, %d },"
              md.md_name md.md_thunk_name md.md_dyn_thunk_name md.md_arg_count;
            newline w
          ) cm.cm_methods
        );
        write w ";";
        newline w;
        newline w
      end);
      (* Emit static field descriptor array for Type.getClassFields / Reflect.field on Class *)
      (if cm.cm_static_fields <> [] then begin
        writef w "static const FibStaticFieldDesc %s_static_fields[] = " cm.cm_var_name;
        with_block w (fun () ->
          List.iter (fun (name, tc_t) ->
            let c_field_name = FiberusStrings.ident name in
            writef w "{ \"%s\", (void*)&%s_%s, %s }," name cm.cm_var_name c_field_name (field_desc_tag tc_t);
            newline w
          ) cm.cm_static_fields
        );
        write w ";";
        newline w;
        newline w
      end);
      (* Emit static method descriptor array for class-as-value dispatch *)
      (if cm.cm_static_methods <> [] then begin
        writef w "static const FibMethodDesc %s_static_methods[] = " cm.cm_var_name;
        with_block w (fun () ->
          List.iter (fun md ->
            writef w "{ \"%s\", (void*)%s, (void*)%s, %d, \"%s.%s\" },"
              md.md_name md.md_thunk_name md.md_dyn_thunk_name md.md_arg_count cm.cm_var_name md.md_name;
            newline w
          ) cm.cm_static_methods
        );
        write w ";";
        newline w;
        newline w
      end);
      (* Emit constructor descriptor for Type.createInstance *)
      (match cm.cm_ctor with
      | Some ctor ->
        writef w "static const FibMethodDesc %s_ctor_desc = " cm.cm_var_name;
        writef w "{ \"%s\", (void*)%s, (void*)%s, %d };"
          ctor.md_name ctor.md_thunk_name ctor.md_dyn_thunk_name ctor.md_arg_count;
        newline w;
        newline w
      | None -> ());
      (* Emit interface table for Std.isOfType / instanceof checks *)
      (if cm.cm_interfaces <> [] then begin
        writef w "static FibClass* %s_interfaces[] = " cm.cm_var_name;
        with_block w (fun () ->
          List.iter (fun iface_name ->
            writef w "&%s_class," iface_name;
            newline w
          ) cm.cm_interfaces
        );
        write w ";";
        newline w;
        newline w
      end);
      (* @:fiberusDestruct owner: free the raw C pointer. Runs from the GC
         finalizer (possibly on the bgfin thread) — pure C free only. *)
      (match cm.cm_destruct with
      | Some (owner, field, fn) when owner = cm.cm_var_name ->
        writef w "void %s_destruct(FibObject* o) { %s* s = (%s*)o; if (s->%s) { %s(s->%s); s->%s = NULL; } }"
          owner owner owner field fn field field;
        newline w;
        newline w
      | _ -> ());
      writef w "FibClass %s_class = " cm.cm_var_name;
      with_block w (fun () ->
        writef w ".name = \"%s\"," cm.cm_name;
        newline w;
        writef w ".classId = %d," cm.cm_class_id;
        newline w;
        writef w ".instanceSize = %s," cm.cm_instance_size;
        newline w;
        (match cm.cm_super with
        | Some parent -> writef w ".super = &%s_class," parent
        | None -> write w ".super = NULL,");
        newline w;
        (match cm.cm_mark_func with
        | Some func -> writef w ".markFunc = %s," func
        | None -> write w ".markFunc = NULL,");
        newline w;
        (match cm.cm_gc_layout with
        | Some l -> writef w ".gcLayout = %s," l; newline w
        | None -> ());
        write w ".construct = NULL,";
        newline w;
        (match cm.cm_destruct with
        | Some (owner, _, _) -> writef w ".destruct = %s_destruct," owner
        | None -> write w ".destruct = NULL,");
        newline w;
        write w ".staticFields = NULL,";
        newline w;
        (if cm.cm_fields <> [] then
          writef w ".fields = %s_fields," cm.cm_var_name
        else
          write w ".fields = NULL,");
        newline w;
        writef w ".fieldCount = %d," (List.length cm.cm_fields);
        newline w;
        (match cm.cm_tostring_func with
        | Some func -> writef w ".toStringFunc = (FibToStringFunc)%s," func
        | None -> write w ".toStringFunc = NULL,");
        newline w;
        (match cm.cm_vtable_name with
        | Some vt -> writef w ".vtable = %s," vt
        | None -> write w ".vtable = NULL,");
        newline w;
        writef w ".vtableSize = %d," cm.cm_vtable_size;
        newline w;
        (match cm.cm_ivtable_name with
        | Some ivt -> writef w ".ivtable = %s," ivt
        | None -> write w ".ivtable = NULL,");
        newline w;
        (if cm.cm_methods <> [] then
          writef w ".methods = %s_methods," cm.cm_var_name
        else
          write w ".methods = NULL,");
        newline w;
        writef w ".methodCount = %d," (List.length cm.cm_methods);
        newline w;
        (if cm.cm_static_methods <> [] then
          writef w ".staticMethods = %s_static_methods," cm.cm_var_name
        else
          write w ".staticMethods = NULL,");
        newline w;
        writef w ".staticMethodCount = %d," (List.length cm.cm_static_methods);
        newline w;
        (match cm.cm_ctor with
        | Some _ -> writef w ".ctor = &%s_ctor_desc," cm.cm_var_name
        | None -> write w ".ctor = NULL,");
        newline w;
        (if cm.cm_interfaces <> [] then
          writef w ".interfaces = %s_interfaces," cm.cm_var_name
        else
          write w ".interfaces = NULL,");
        newline w;
        writef w ".interfaceCount = %d," (List.length cm.cm_interfaces);
        newline w;
        (if cm.cm_static_fields <> [] then
          writef w ".staticFieldDescs = %s_static_fields," cm.cm_var_name
        else
          write w ".staticFieldDescs = NULL,");
        newline w;
        writef w ".staticFieldDescCount = %d" (List.length cm.cm_static_fields);
        newline w
      );
      write w ";";
      newline w;
      newline w

(* ============================================================================
 * Closure Implementation Generation
 * ============================================================================ *)

(* Helper: get C string for extracting capture from FibDynamic based on type *)
let capture_extract_expr (cap : tc_capture) : string =
  let idx = cap.cap_index in
  match cap.cap_type with
  | TCInt32 -> Printf.sprintf "_closure->captures[%d].data.intVal" idx
  | TCInt64 -> Printf.sprintf "_closure->captures[%d].data.int64Val" idx
  | TCFloat64 -> Printf.sprintf "_closure->captures[%d].data.floatVal" idx
  | TCBool -> Printf.sprintf "_closure->captures[%d].data.boolVal" idx
  | TCFibString -> Printf.sprintf "_closure->captures[%d].data.stringVal" idx
  | TCFibClosure -> Printf.sprintf "(FibClosure*)_closure->captures[%d].data.ptrVal" idx
  | TCFibDynamic -> Printf.sprintf "_closure->captures[%d]" idx
  | TCFibArray _ -> Printf.sprintf "(%s)_closure->captures[%d].data.arrayVal" (tc_type_to_string cap.cap_type) idx
  (* Enum capture = heap box (see the TCEClosureCreate packing arm): unbox by
     deref-copying the boxed struct, null-sentinel on a null capture. *)
  | TCFibEnum name -> Printf.sprintf
      "((_closure->captures[%d].type == FIB_TYPE_NULL) ? (%s){ ._meta = NULL, .index = -1 } : (*(%s*)fib_dynamic_to_ptr(_closure->captures[%d])))"
      idx name name idx
  | t -> Printf.sprintf "(%s)_closure->captures[%d].data.ptrVal" (tc_type_to_string t) idx

(* Helper: get C expression for boxing value to FibDynamic based on type *)
let box_to_dynamic (c_expr : string) (t : tc_type) : string =
  (* The TCEBox emission, so a wrapper's return boxes like any expression (a
     Float32 / UInt8 / ... return was cast to FibObject*: a C error). Types
     without a box kind keep the object cast. *)
  match box_kind_of_type t with
  | TCBoxDynamic when t <> TCFibDynamic -> Printf.sprintf "fib_dynamic_object((FibObject*)%s)" c_expr
  | kind ->
    let w = create () in
    write_expr w (mk_expr (TCEBox (mk_expr (TCERaw c_expr) t, kind)) TCFibDynamic);
    contents w

(* Helper: get C expression for unboxing FibDynamic to typed value *)
let unbox_from_dynamic (arg_name : string) (t : tc_type) : string =
  match t with
  | TCInt32 -> Printf.sprintf "fib_dynamic_to_int(%s)" arg_name
  | TCInt8 | TCInt16 | TCUInt8 | TCUInt16 ->
    Printf.sprintf "(%s)fib_dynamic_to_int(%s)" (tc_type_to_string t) arg_name
  | TCInt64 -> Printf.sprintf "fib_dynamic_to_int64(%s)" arg_name
  | TCUInt32 | TCUInt64 | TCSizeT ->
    Printf.sprintf "(%s)fib_dynamic_to_int64(%s)" (tc_type_to_string t) arg_name
  | TCFloat64 -> Printf.sprintf "fib_dynamic_to_float(%s)" arg_name
  | TCFloat32 -> Printf.sprintf "(float)fib_dynamic_to_float(%s)" arg_name
  | TCBool -> Printf.sprintf "fib_dynamic_to_bool(%s)" arg_name
  | TCFibString -> Printf.sprintf "fib_dynamic_coerce_string(%s)" arg_name
  | TCFibClosure -> Printf.sprintf "(FibClosure*)fib_dynamic_to_object(%s)" arg_name
  | TCFibDynamic -> arg_name  (* Pass through unchanged *)
  | TCFibEnum name -> enum_unbox_dynamic name arg_name
  (* Typed array params: convert (in place, identity kept); a cast made the
     callee read FibDynamic cells as raw scalars. *)
  | TCFibArray TCArrInt -> Printf.sprintf "fib_array_to_int_array((FibArray*)fib_dynamic_to_array(%s))" arg_name
  | TCFibArray TCArrFloat -> Printf.sprintf "fib_array_to_float_array((FibArray*)fib_dynamic_to_array(%s))" arg_name
  | TCFibArray TCArrBool -> Printf.sprintf "fib_array_to_bool_array((FibArray*)fib_dynamic_to_array(%s))" arg_name
  | TCFibArray TCArrUInt8 -> Printf.sprintf "fib_array_to_uint8_array((FibArray*)fib_dynamic_to_array(%s))" arg_name
  | TCFibArray TCArrInt64 -> Printf.sprintf "fib_array_to_int64_array((FibArray*)fib_dynamic_to_array(%s))" arg_name
  | TCFibArray TCArrUInt64 -> Printf.sprintf "fib_array_to_uint64_array((FibArray*)fib_dynamic_to_array(%s))" arg_name
  | TCFibArray TCArrFloat32 -> Printf.sprintf "fib_array_to_float32_array((FibArray*)fib_dynamic_to_array(%s))" arg_name
  | TCFibArray _ -> Printf.sprintf "(FibArray*)fib_dynamic_to_array(%s)" arg_name
  | TCPointer _ | TCConstPointer _ | TCRaw _ | TCFibClass _ | TCFibObject _ ->
    Printf.sprintf "(%s)fib_dynamic_to_object(%s)" (tc_type_to_string t) arg_name
  | t -> Printf.sprintf "(%s)fib_dynamic_to_object(%s)" (tc_type_to_string t) arg_name

(* Generate forward declarations for a closure *)
let write_closure_forward_decls (w : writer) (cl : tc_closure) : unit =
  (* Forward declaration for typed impl function *)
  write w "static FIB_USED ";
  write_type w cl.cl_ret;
  writef w " %s(FibClosure* _closure" cl.cl_impl_name;
  List.iter (fun arg ->
    write w ", ";
    write_type_with_name w arg.fa_type arg.fa_name
  ) cl.cl_args;
  write w ");";
  newline w;
  
  (* Forward declaration for dynamic thunk *)
  writef w "static FIB_USED FibDynamic %s(FibClosure* _closure" cl.cl_name;
  List.iteri (fun i _ ->
    writef w ", FibDynamic _arg%d" i
  ) cl.cl_args;
  write w ");";
  newline w

(* Generate the typed implementation function for a closure.
 * The closure body (cl_body) already contains the complete GCFrame lifecycle:
 * - FIB_GC_CTX
 * - TCSGCFrameDecl (frame struct declaration + push)
 * - (void)_closure or capture extraction + TCSGCFrameAssign
 * - body statements (with TCSGCFramePop before returns)
 * - trailing TCSGCFramePop for void closures
 * So we just emit the function signature, debug frame, and the body directly. *)
let write_closure_impl (w : writer) (cl : tc_closure) ~(debug_level : int) : unit =
  (* Function signature *)
  write w "static FIB_USED ";
  write_type w cl.cl_ret;
  writef w " %s(FibClosure* _closure" cl.cl_impl_name;
  List.iter (fun arg ->
    write w ", ";
    write_type_with_name w arg.fa_type arg.fa_name
  ) cl.cl_args;
  write w ") {";
  newline w;
  indent w;
  (* Params may go unused (e.g. spawnMany's index): same (void) as fns. *)
  List.iter (fun arg -> writef w "(void)%s;" arg.fa_name; newline w) cl.cl_args;
  
  (* Debug stack frame *)
  if debug_level > 0 then begin
    writef w "FIB_LOCAL_STACK_FRAME(_fib_pos_%s, \"<closure>\", \"%s\", \"<closure>.%s\", \"generated\", 0);"
      cl.cl_impl_name cl.cl_name cl.cl_name;
    newline w;
    writef w "FIB_STACKFRAME(&_fib_pos_%s);" cl.cl_impl_name;
    newline w
  end;
  
  write_loop_poll_counter w cl.cl_body;
  (* Body already contains GCFrame prologue, statements, and epilogue *)
  List.iter (write_stmt w) cl.cl_body;
  write_unreachable_end w cl.cl_ret cl.cl_body;
  
  dedent w;
  write w "}";
  newline w;
  newline w

(* Emit a tiny GCFrame that slots every managed _typedN arg before the inner
 * call.  Without it the wrapper's stack frame holds a bare managed pointer
 * across the impl call — under -O3 gcc spills these into the wrapper's stack
 * slots, so when GC runs inside the impl and forwards the object the wrapper's
 * stack slot keeps the OLD address (the impl's GCFrame slot for the same
 * value is updated, but the wrapper's bare local is not).  Even though the
 * value is dead at the source level after the impl call, the FRAME_GAP
 * detector flags it because the stack word is not in ANY GCFrame slot of the
 * CURRENT fiber (the impl's frame is popped by the time the next allocator
 * scan happens for the wrapper itself).
 *
 * managed_args returns indices+names of args that need GC slotting. *)
let wrapper_managed_args (args : tc_type list) : (int * string * tc_type) list =
  List.mapi (fun i t -> (i, Printf.sprintf "_typed%d" i, t)) args
  |> List.filter (fun (_, _, t) -> needs_gc_root t)

(* Emit the GCFrame struct decl + GC_FRAME_PUSH + per-arg slot publishes.
 * Returns true if a frame was emitted.
 *
 * The header contract (fibrix.h GCFrame): count = pointer WORDS (a FibDynamic
 * slot is 2 words), dyn_count = number of FibDynamic slots, and the walker
 * assumes pure-pointer slots FIRST, then FibDynamics. The original emission
 * passed the MEMBER count with dyn_count zero-filled and members in arg
 * order — the GC then flat-scanned FibDynamic {type,pad} words as pointers
 * (feeding the precise-root-trust evacuation garbage) and never visited the
 * words beyond the short count at all (tail members unrooted → reap of live
 * objects; the 2026-08-14 ui_demo ComputedStyle_update crash family). *)
let write_wrapper_gcframe_prologue (w : writer) (managed : (int * string * tc_type) list) : bool =
  if managed = [] then false
  else begin
    (* Partition once; decls and initializers MUST iterate the same lists.
     * Enum-struct args form the size-prefixed region beyond the counted
     * words (same layout as TCSGCFrameDecl's enum region). *)
    let ptr_args = List.filter (fun (_, _, t) -> not (is_fib_dynamic t) && not (is_enum_struct t)) managed in
    let dyn_args = List.filter (fun (_, _, t) -> is_fib_dynamic t) managed in
    let enum_args = List.filter (fun (_, _, t) -> is_enum_struct t) managed in
    let ordered = ptr_args @ dyn_args in
    let n_words = List.length ptr_args + 2 * List.length dyn_args in
    let n_dyn = List.length dyn_args in
    let n_enum = List.length enum_args in
    write w "FIB_GC_CTX;";
    newline w;
    write w "(void)FIB_CTX;";
    newline w;
    write w "struct { GCFrame _hdr;";
    List.iter (fun (_, name, typ) ->
      write w " ";
      write_type w typ;
      writef w " %s;" name
    ) ordered;
    List.iter (fun (_, name, typ) ->
      writef w " size_t _esz_%s;" name;
      write w " ";
      write_type w typ;
      writef w " %s;" name
    ) enum_args;
    write w " } _wgc = { { FIB_CTX ? FIB_CTX->topFrame : NULL, ";
    writef w "%d, %d, %d }" n_words n_dyn n_enum;
    List.iter (fun (_, _, typ) ->
      match typ with
      | TCFibDynamic -> write w ", (FibDynamic){0}"
      | _ -> write w ", NULL"
    ) ordered;
    List.iter (fun (_, _, typ) ->
      write w ", sizeof(";
      write_type w typ;
      write w "), (";
      write_type w typ;
      write w "){ ._meta = NULL, .index = -1 }"
    ) enum_args;
    write w " };";
    newline w;
    write w "GC_FRAME_PUSH(FIB_CTX, _wgc);";
    newline w;
    true
  end

let write_wrapper_gcframe_publish (w : writer) (managed : (int * string * tc_type) list) : unit =
  List.iter (fun (_, name, _) ->
    writef w "_wgc.%s = %s;" name name;
    newline w
  ) managed

(* Dynamic wrapper prologue (a closure's / method's thunk_dyn): one GCFrame
 * roots the closure and every raw FibDynamic argument BEFORE the first
 * coercion, and each managed coerced value as it is produced. A coercion
 * allocates (Int -> String), and the minor it triggers moved a young closure /
 * receiver / later argument held only in this C frame — the callee read the
 * old copy (Null Object Reference under FIBERUS_SCRIBBLE_FROMSPACE).
 * `coerce i src` is the C rvalue turning slot `src` into arg i's type.
 * Returns the C expressions to call with: closure, then the args. *)
let write_dyn_wrapper_prologue (w : writer) (cname : string) (arg_types : tc_type list)
    (coerce : int -> string -> string) : string * string list =
  let args = List.mapi (fun i t -> (i, t)) arg_types in
  let typed_slot (_, t) = not (is_fib_dynamic t) && needs_gc_root t in
  let ptr_typed = List.filter (fun a -> typed_slot a && not (is_enum_struct (snd a))) args in
  let enum_typed = List.filter (fun a -> typed_slot a && is_enum_struct (snd a)) args in
  let n_args = List.length args in
  write w "FIB_GC_CTX;";
  newline w;
  write w "(void)FIB_CTX;";
  newline w;
  writef w "struct { GCFrame _hdr; FibClosure* %s;" cname;
  List.iter (fun (i, t) -> write w " "; write_type w t; writef w " _typed%d;" i) ptr_typed;
  List.iter (fun (i, _) -> writef w " FibDynamic _arg%d;" i) args;
  List.iter (fun (i, t) -> writef w " size_t _esz__typed%d; " i; write_type w t; writef w " _typed%d;" i) enum_typed;
  writef w " } _wgc = { { FIB_CTX ? FIB_CTX->topFrame : NULL, %d, %d, %d }, %s"
    (1 + List.length ptr_typed + 2 * n_args) n_args (List.length enum_typed) cname;
  List.iter (fun _ -> write w ", NULL") ptr_typed;
  List.iter (fun (i, _) -> writef w ", _arg%d" i) args;
  List.iter (fun (_, t) ->
    write w ", sizeof("; write_type w t; write w "), ("; write_type w t; write w "){ ._meta = NULL, .index = -1 }"
  ) enum_typed;
  write w " };";
  newline w;
  write w "GC_FRAME_PUSH(FIB_CTX, _wgc);";
  newline w;
  let call_args = List.map (fun ((i, t) as a) ->
    let src = Printf.sprintf "_wgc._arg%d" i in
    if is_fib_dynamic t then src
    else begin
      write_type w t;
      writef w " _typed%d = %s;" i (coerce i src);
      newline w;
      if typed_slot a then begin
        writef w "_wgc._typed%d = _typed%d;" i i;
        newline w;
        Printf.sprintf "_wgc._typed%d" i
      end else Printf.sprintf "_typed%d" i
    end
  ) args in
  (Printf.sprintf "_wgc.%s" cname, call_args)

(* Generate the dynamic thunk for a closure *)
let write_closure_thunk (w : writer) (cl : tc_closure) : unit =
  (* Function signature *)
  writef w "static FIB_USED FibDynamic %s(FibClosure* _closure" cl.cl_name;
  List.iteri (fun i _ ->
    writef w ", FibDynamic _arg%d" i
  ) cl.cl_args;
  write w ") {";
  newline w;
  indent w;

  (* Root the closure and the raw args, then convert each to its type, with
     default substitution for null *)
  let defaults = cl.cl_defaults in
  let coerce i src =
    let arg = List.nth cl.cl_args i in
    let unboxed = unbox_from_dynamic src arg.fa_type in
    match (if i < List.length defaults then List.nth defaults i else None) with
    | Some default_expr ->
        (* Primitive arg with a default: check for null and substitute *)
        let dw = create () in
        write_expr dw default_expr;
        Printf.sprintf "(%s.type == FIB_TYPE_NULL) ? %s : %s" src (contents dw) unboxed
    | None -> unboxed
  in
  let (closure, args) =
    write_dyn_wrapper_prologue w "_closure" (List.map (fun a -> a.fa_type) cl.cl_args) coerce in
  let call = Printf.sprintf "%s(%s)" cl.cl_impl_name (String.concat ", " (closure :: args)) in
  if cl.cl_ret = TCVoid then begin
    writef w "%s;" call;
    newline w;
    write w "GC_FRAME_POP(FIB_CTX, _wgc);";
    newline w;
    write w "return fib_dynamic_null();";
    newline w
  end else begin
    writef w "FibDynamic _wret = %s;" (box_to_dynamic call cl.cl_ret);
    newline w;
    write w "GC_FRAME_POP(FIB_CTX, _wgc);";
    newline w;
    write w "return _wret;";
    newline w
  end;

  dedent w;
  write w "}";
  newline w;
  newline w

(* Generate all code for a closure (forward decls + impl + thunk) *)
let write_closure (w : writer) (cl : tc_closure) ~(debug_level : int) : unit =
  write_closure_impl w cl ~debug_level;
  write_closure_thunk w cl

(* Generate forward declarations for multiple closures *)
let write_closures_forward_decls (w : writer) (closures : tc_closure list) : unit =
  if closures <> [] then begin
    write w "/* Closure forward declarations */";
    newline w;
    List.iter (write_closure_forward_decls w) closures;
    newline w
  end

(* Generate implementations for multiple closures *)
let write_closures (w : writer) (closures : tc_closure list) ~(debug_level : int) : unit =
  if closures <> [] then begin
    write w "/* Closure implementations */";
    newline w;
    List.iter (fun cl -> write_closure w cl ~debug_level) closures
  end

(* ============================================================================
 * Method Thunk Generation (for FClosure / method-as-value)
 * ============================================================================ *)

(* Thunk parameter name in the generated C: anonymous args get _argN, named
 * ones go through local_ident so a user name can't collide with the thunk's
 * own _c/_wgc/_wret declarations (e.g. a Haxe param named _c). *)
let thunk_param_name i name =
  if name = "" then Printf.sprintf "_arg%d" i else local_ident name

(* Generate forward declarations for a method thunk *)
let write_method_thunk_forward_decl (w : writer) (thunk : tc_method_thunk) : unit =
  (* Typed thunk forward declaration *)
  write w "static ";
  write_type w thunk.mth_ret_type;
  writef w " %s(FibClosure* _c" thunk.mth_thunk_name;
  List.iteri (fun i (name, typ) ->
    write w ", ";
    write_type_with_name w typ (thunk_param_name i name)
  ) thunk.mth_args;
  write w ");";
  newline w;
  (* Dynamic thunk forward declaration *)
  writef w "static FibDynamic %s(FibClosure* _c" thunk.mth_dyn_thunk_name;
  List.iteri (fun i _ ->
    writef w ", FibDynamic _arg%d" i
  ) thunk.mth_args;
  write w ");";
  newline w

(* Generate the typed thunk function *)
let write_method_thunk_typed (w : writer) (thunk : tc_method_thunk) : unit =
  write w "static ";
  write_type w thunk.mth_ret_type;
  writef w " %s(FibClosure* _c" thunk.mth_thunk_name;
  List.iteri (fun i (name, typ) ->
    write w ", ";
    write_type_with_name w typ (thunk_param_name i name)
  ) thunk.mth_args;
  write w ") {";
  newline w;
  indent w;
  (* Suppress -Wunused-parameter for _c in static thunks *)
  if thunk.mth_is_static then begin
    write w "(void)_c;";
    newline w
  end;
  (* Slot every managed parameter in a tiny GCFrame so the thunk's stack
   * frame does not hold a bare managed pointer across the inner method call.
   * Names follow the actual parameter name (or _argN if anonymous). *)
  let managed = List.mapi (fun i (name, typ) ->
    (i, thunk_param_name i name, typ)
  ) thunk.mth_args |> List.filter (fun (_, _, t) -> needs_gc_root t) in
  let frame_pushed = write_wrapper_gcframe_prologue w managed in
  write_wrapper_gcframe_publish w managed;
  (* Call the actual method.  Wrap non-void return in a temp to allow the
   * GC_FRAME_POP to run before returning the (now-stable, post-call) value. *)
  let need_ret_tmp = frame_pushed && thunk.mth_ret_type <> TCVoid in
  (match thunk.mth_vtable_slot with
  | Some slot ->
    (* Interface vtable dispatch: extract this, then call through vtable *)
    write w "FibObject* _this = (FibObject*)fib_dynamic_to_object(_c->captures[0]);";
    newline w;
    if thunk.mth_ret_type <> TCVoid then begin
      if need_ret_tmp then begin
        write_type w thunk.mth_ret_type;
        write w " _wret = "
      end else
        write w "return "
    end;
    (* Build function pointer cast: ret_type function-ptr with FibObject and arg types *)
    write w "((";
    write_type w thunk.mth_ret_type;
    write w " (*)(FibObject*";
    List.iter (fun (_, typ) ->
      write w ", ";
      write_type w typ
    ) thunk.mth_args;
    writef w "))_this->clazz->vtable[%d])(_this" slot;
    List.iteri (fun i (name, _) ->
      write w ", ";
      write w (thunk_param_name i name)
    ) thunk.mth_args;
    write w ");"
  | None ->
    if thunk.mth_ret_type <> TCVoid then begin
      if need_ret_tmp then begin
        write_type w thunk.mth_ret_type;
        write w " _wret = "
      end else
        write w "return "
    end;
    (match thunk.mth_c_func with
     | Some func_name -> writef w "%s(" func_name
     | None -> writef w "%s_%s(" thunk.mth_class_name thunk.mth_method_name);
    (* For instance methods, extract 'this' from captures[0] *)
    if not thunk.mth_is_static then begin
      (match thunk.mth_this_expr with
       | Some this_expr -> write w this_expr
       | None -> writef w "(%s*)fib_dynamic_to_object(_c->captures[0])" thunk.mth_class_name);
      if thunk.mth_args <> [] then write w ", "
    end;
    List.iteri (fun i (name, _) ->
      if i > 0 then write w ", ";
      write w (thunk_param_name i name)
    ) thunk.mth_args;
    write w ");"
  );
  newline w;
  if frame_pushed then begin
    write w "GC_FRAME_POP(FIB_CTX, _wgc);";
    newline w;
    if need_ret_tmp then begin
      write w "return _wret;";
      newline w
    end
  end;
  dedent w;
  write w "}";
  newline w

(* Generate the dynamic thunk function *)
let write_method_thunk_dynamic (w : writer) (thunk : tc_method_thunk) : unit =
  writef w "static FibDynamic %s(FibClosure* _c" thunk.mth_dyn_thunk_name;
  List.iteri (fun i _ ->
    writef w ", FibDynamic _arg%d" i
  ) thunk.mth_args;
  write w ") {";
  newline w;
  indent w;
  (* Root the closure and the raw args, then convert each to its type, with
     null-to-default substitution *)
  let defaults = thunk.mth_defaults in
  let coerce i src =
    let typ = snd (List.nth thunk.mth_args i) in
    match typ with
    | TCFibEnum enum_name ->
        Printf.sprintf "(%s.type == FIB_TYPE_NULL) ? (%s){ ._meta = NULL, .index = -1 } : (*(%s*)fib_dynamic_to_ptr(%s))"
          src enum_name enum_name src
    | _ ->
      (match (try List.nth defaults i with _ -> None) with
       | Some default_lit when typ <> TCFibDynamic ->
         Printf.sprintf "(%s.type == FIB_TYPE_NULL) ? %s : %s" src default_lit (unbox_from_dynamic src typ)
       | _ -> unbox_from_dynamic src typ)
  in
  let (closure, args) = write_dyn_wrapper_prologue w "_c" (List.map snd thunk.mth_args) coerce in
  let call = Printf.sprintf "%s(%s)" thunk.mth_thunk_name (String.concat ", " (closure :: args)) in
  if thunk.mth_ret_type = TCVoid then begin
    writef w "%s;" call;
    newline w;
    write w "GC_FRAME_POP(FIB_CTX, _wgc);";
    newline w;
    write w "return fib_dynamic_null();";
    newline w
  end else begin
    writef w "FibDynamic _wret = %s;" (box_to_dynamic call thunk.mth_ret_type);
    newline w;
    write w "GC_FRAME_POP(FIB_CTX, _wgc);";
    newline w;
    write w "return _wret;";
    newline w
  end;
  dedent w;
  write w "}";
  newline w

(* Generate a complete method thunk (typed + dynamic) *)
let write_method_thunk (w : writer) (thunk : tc_method_thunk) : unit =
  write_method_thunk_typed w thunk;
  write_method_thunk_dynamic w thunk;
  newline w

(* Generate forward declarations for multiple method thunks *)
let write_method_thunks_forward_decls (w : writer) (thunks : tc_method_thunk list) : unit =
  if thunks <> [] then begin
    write w "/* Method thunk forward declarations */";
    newline w;
    List.iter (write_method_thunk_forward_decl w) thunks;
    newline w
  end

(* Generate implementations for multiple method thunks *)
let write_method_thunks (w : writer) (thunks : tc_method_thunk list) : unit =
  if thunks <> [] then begin
    write w "/* Method thunks for closure wrapping */";
    newline w;
    List.iter (write_method_thunk w) thunks
  end

(* ============================================================================
 * Compilation Unit Emission
 * ============================================================================ *)

let write_unit (w : writer) (u : tc_unit) : unit =
  (* Includes *)
  List.iter (fun inc ->
    writef w "#include \"%s\"" inc;
    newline w
  ) u.tu_includes;
  if u.tu_includes <> [] then newline w;
  
  (* Declarations *)
  List.iter (write_decl w) u.tu_decls

(* Convenience function to generate C code from a compilation unit *)
let generate (u : tc_unit) : string =
  let w = create () in
  write_unit w u;
  contents w
