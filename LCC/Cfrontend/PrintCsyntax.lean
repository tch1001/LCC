/-
  LCC — Lean C Compiler
  Port of `cfrontend/PrintCsyntax.ml` (OCaml, unverified diagnostic glue).

  CompCert's printer uses Format break hints and a few mutable C2C atom
  tables.  This port keeps the C syntax, precedence, and declaration rules,
  while returning deterministic strings and making those atom facts explicit
  in `PrintConfig`.
-/
import LCC.Cfrontend.Csyntax
import LCC.Cfrontend.Cop
import LCC.Common.Values
import LCC.Backend.PrintAST
import LCC.Backend.PrintAsmaux

namespace LCC
namespace PrintCsyntax

open Csyntax Ctypes Cop

inductive LiteralKind where
  | No_literal
  | String_literal
  deriving DecidableEq, Repr

structure PrintConfig where
  atom : Ident → String
  atom_is_static : Ident → Bool := fun _ => false
  atom_literal : Ident → LiteralKind := fun _ => .No_literal

private def quote (s : String) : String := "\"" ++ s ++ "\""

private def attrText (a : Ctypes.attr) : String :=
  let volatile := if a.attr_volatile then " volatile" else ""
  match a.attr_alignas with
  | none => volatile
  | some n => " _Alignas(" ++ toString ((2 : Int) ^ n) ++ ")" ++ volatile

private def attrSpace (a : Ctypes.attr) : String :=
  let s := attrText a
  if s.isEmpty then "" else s ++ " "

private def nameOptId (id : String) : String :=
  if id.isEmpty then "" else " " ++ id

private def intTypeName : intsize → signedness → String
  | .I8, .Signed => "signed char"
  | .I8, .Unsigned => "unsigned char"
  | .I16, .Signed => "short"
  | .I16, .Unsigned => "unsigned short"
  | .I32, .Signed => "int"
  | .I32, .Unsigned => "unsigned int"
  | .IBool, _ => "_Bool"

private def floatTypeName : floatsize → String
  | .F32 => "float"
  | .F64 => "double"

private def longTypeName : signedness → String
  | .Signed => "long long"
  | .Unsigned => "unsigned long long"

/-- C declarator rendering, including pointers, arrays, functions and attrs. -/
partial def name_cdecl (atom : Ident → String) (id : String) : Ctypes.type → String
  | .Tvoid => "void" ++ nameOptId id
  | .Tint sz sg a => intTypeName sz sg ++ attrText a ++ nameOptId id
  | .Tfloat sz a => floatTypeName sz ++ attrText a ++ nameOptId id
  | .Tlong sg a => longTypeName sg ++ attrText a ++ nameOptId id
  | .Tpointer t a =>
      let id' := match t with
        | .Tfunction .. | .Tarray .. => "(*" ++ attrSpace a ++ id ++ ")"
        | _ => "*" ++ attrSpace a ++ id
      name_cdecl atom id' t
  | .Tarray t n _ => name_cdecl atom (id ++ "[" ++ toString n ++ "]") t
  | .Tfunction args res cc =>
      let head := if id.isEmpty then "(*)" else id
      let argText :=
        if cc.cc_unproto then ""
        else match args with
          | [] => if cc.cc_vararg.isSome then "..." else "void"
          | _ =>
              let base := String.intercalate ", " (args.map (name_cdecl atom ""))
              if cc.cc_vararg.isSome then base ++ ", ..." else base
      name_cdecl atom (head ++ "(" ++ argText ++ ")") res
  | .Tstruct name a => "struct " ++ atom name ++ attrText a ++ nameOptId id
  | .Tunion name a => "union " ++ atom name ++ attrText a ++ nameOptId id

def name_type (atom : Ident → String) (ty : Ctypes.type) : String :=
  name_cdecl atom "" ty

private def name_unop : unary_operation → String
  | .Onotbool => "!"
  | .Onotint => "~"
  | .Oneg => "-"
  | .Oabsfloat => "__builtin_fabs"

private def name_binop : binary_operation → String
  | .Oadd => "+"
  | .Osub => "-"
  | .Omul => "*"
  | .Odiv => "/"
  | .Omod => "%"
  | .Oand => "&"
  | .Oor => "|"
  | .Oxor => "^"
  | .Oshl => "<<"
  | .Oshr => ">>"
  | .Oeq => "=="
  | .One => "!="
  | .Olt => "<"
  | .Ogt => ">"
  | .Ole => "<="
  | .Oge => ">="

private inductive Associativity where
  | LtoR | RtoL | NA
  deriving Inhabited

private partial def precedence : expr → Nat × Associativity
  | .Eloc .. | .Evar .. | .Eval .. => (16, .NA)
  | .Evalof l _ => precedence l
  | .Ederef .. => (15, .RtoL)
  | .Efield .. => (16, .LtoR)
  | .Esizeof .. | .Ealignof .. => (15, .RtoL)
  | .Ecall .. | .Ebuiltin .. | .Epostincr .. => (16, .LtoR)
  | .Eunop .. | .Eaddrof .. => (15, .RtoL)
  | .Ecast .. => (14, .RtoL)
  | .Ebinop op _ _ _ =>
      match op with
      | .Omul | .Odiv | .Omod => (13, .LtoR)
      | .Oadd | .Osub => (12, .LtoR)
      | .Oshl | .Oshr => (11, .LtoR)
      | .Olt | .Ogt | .Ole | .Oge => (10, .LtoR)
      | .Oeq | .One => (9, .LtoR)
      | .Oand => (8, .LtoR)
      | .Oxor => (7, .LtoR)
      | .Oor => (6, .LtoR)
  | .Eseqand .. => (5, .LtoR)
  | .Eseqor .. => (4, .LtoR)
  | .Econdition .. => (3, .RtoL)
  | .Eassign .. | .Eassignop .. => (2, .RtoL)
  | .Ecomma .. => (1, .LtoR)
  | .Eparen .. => (14, .RtoL)

private def print_typed_value (pointer : (Block × Ptrofs) → String)
    (v : Val) (ty : Ctypes.type) : String :=
  match v, ty with
  | .Vint n, .Tint .I32 .Unsigned _ => PrintAsmaux.uint32_dec n ++ "U"
  | .Vint n, _ => PrintAsmaux.coqint n
  | .Vfloat f, _ => PrintAsmaux.float_F15 f
  | .Vsingle f, _ => PrintAsmaux.single_F15 f ++ "f"
  | .Vlong n, .Tlong .Unsigned _ => PrintAsmaux.uint64_dec n ++ "LLU"
  | .Vlong n, _ => PrintAsmaux.coqint64 n ++ "LL"
  | .Vptr b ofs, _ => "<ptr" ++ pointer (b, ofs) ++ ">"
  | .Vundef, _ => "<undef>"

private def exprlistToList : Csyntax.exprlist → List expr
  | .Enil => []
  | .Econs e rest => e :: exprlistToList rest

mutual
  partial def renderExprList (atom : Ident → String)
      (pointer : (Block × Ptrofs) → String) (xs : Csyntax.exprlist) : String :=
    String.intercalate ", " ((exprlistToList xs).map (fun e => renderExpr atom pointer 2 e))

  partial def extendedAsm (atom : Ident → String)
      (pointer : (Block × Ptrofs) → String) (text : String)
      (result : Option expr) (args : Csyntax.exprlist) (clobbers : List String) : String :=
    let resultText := match result with
      | none => ""
      | some e => " \"=r\"(" ++ renderExpr atom pointer 0 e ++ ")"
    let argList := (exprlistToList args).map
      (fun e => "\"r\"(" ++ renderExpr atom pointer 0 e ++ ")")
    let argsText := if argList.isEmpty then "" else " " ++ String.intercalate ", " argList
    let clobberText := if clobbers.isEmpty then ""
      else " : " ++ String.intercalate ", " (clobbers.map quote)
    "asm volatile (" ++ quote text ++ " :" ++ resultText ++
      " :" ++ argsText ++ clobberText ++ ")"

  partial def renderExpr (atom : Ident → String)
      (pointer : (Block × Ptrofs) → String) (parent : Nat) : expr → String
    | e =>
      let (prec, assoc) := precedence e
      let (leftPrec, rightPrec) := match assoc with
        | .LtoR => (prec, prec + 1)
        | .RtoL => (prec + 1, prec)
        | .NA => (prec, prec)
      let body := match e with
        | .Eloc b ofs _ _ => "<loc" ++ pointer (b, ofs) ++ ">"
        | .Evar id _ => atom id
        | .Ederef a _ => "*" ++ renderExpr atom pointer prec a
        | .Efield a f _ => renderExpr atom pointer prec a ++ "." ++ atom f
        | .Evalof l _ => renderExpr atom pointer parent l
        | .Eval v ty => print_typed_value pointer v ty
        | .Esizeof ty _ => "sizeof(" ++ name_type atom ty ++ ")"
        | .Ealignof ty _ => "__alignof__(" ++ name_type atom ty ++ ")"
        | .Eunop .Oabsfloat a _ => "__builtin_fabs(" ++ renderExpr atom pointer 2 a ++ ")"
        | .Eunop op a _ => name_unop op ++ renderExpr atom pointer prec a
        | .Eaddrof a _ => "&" ++ renderExpr atom pointer prec a
        | .Epostincr id a _ => renderExpr atom pointer prec a ++
            match id with | .Incr => "++" | .Decr => "--"
        | .Ebinop op a1 a2 _ =>
            renderExpr atom pointer leftPrec a1 ++ " " ++ name_binop op ++ " " ++
              renderExpr atom pointer rightPrec a2
        | .Ecast a ty => "(" ++ name_type atom ty ++ ") " ++ renderExpr atom pointer prec a
        | .Eassign res (.Ebuiltin (.EF_inline_asm txt _ clob) _ args _) _ =>
            extendedAsm atom pointer txt (some res) args clob
        | .Eassign a1 a2 _ =>
            renderExpr atom pointer leftPrec a1 ++ " = " ++ renderExpr atom pointer rightPrec a2
        | .Eassignop op a1 a2 _ _ =>
            renderExpr atom pointer leftPrec a1 ++ " " ++ name_binop op ++ "= " ++
              renderExpr atom pointer rightPrec a2
        | .Eseqand a1 a2 _ => renderExpr atom pointer leftPrec a1 ++ " && " ++
            renderExpr atom pointer rightPrec a2
        | .Eseqor a1 a2 _ => renderExpr atom pointer leftPrec a1 ++ " || " ++
            renderExpr atom pointer rightPrec a2
        | .Econdition a1 a2 a3 _ => renderExpr atom pointer 4 a1 ++ " ? " ++
            renderExpr atom pointer 4 a2 ++ " : " ++ renderExpr atom pointer 4 a3
        | .Ecomma a1 a2 _ => renderExpr atom pointer leftPrec a1 ++ ", " ++
            renderExpr atom pointer rightPrec a2
        | .Ecall fn args _ => renderExpr atom pointer prec fn ++ "(" ++
            renderExprList atom pointer args ++ ")"
        | .Ebuiltin (.EF_memcpy sz al) _ args _ =>
            "__builtin_memcpy_aligned(" ++ toString sz ++ ", " ++ toString al ++ ", " ++
              renderExprList atom pointer args ++ ")"
        | .Ebuiltin (.EF_annot _ txt _) _ args _ =>
            "__builtin_annot(" ++ quote txt ++
              (if (exprlistToList args).isEmpty then "" else ", " ++ renderExprList atom pointer args) ++ ")"
        | .Ebuiltin (.EF_annot_val _ txt _) _ args _ =>
            "__builtin_annot_intval(" ++ quote txt ++
              (if (exprlistToList args).isEmpty then "" else ", " ++ renderExprList atom pointer args) ++ ")"
        | .Ebuiltin (.EF_external name _) _ args _ => name ++ "(" ++ renderExprList atom pointer args ++ ")"
        | .Ebuiltin (.EF_runtime name _) _ args _ => name ++ "(" ++ renderExprList atom pointer args ++ ")"
        | .Ebuiltin (.EF_inline_asm txt _ clob) _ args _ =>
            extendedAsm atom pointer txt none args clob
        | .Ebuiltin (.EF_debug kind txt _) _ args _ =>
            "__builtin_debug(" ++ toString kind.toNat ++ "," ++ quote (atom txt) ++
              (if (exprlistToList args).isEmpty then "" else ", " ++ renderExprList atom pointer args) ++ ")"
        | .Ebuiltin (.EF_builtin name _) _ args _ => name ++ "(" ++ renderExprList atom pointer args ++ ")"
        | .Ebuiltin _ _ args _ => "<unknown builtin>(" ++ renderExprList atom pointer args ++ ")"
        | .Eparen a tycast _ => "(" ++ name_type atom tycast ++ ") " ++
            renderExpr atom pointer prec a
        if prec < parent then "(" ++ body ++ ")" else body
end

def print_expr (atom : Ident → String) (e : expr) : String :=
  renderExpr atom (fun _ => "") 0 e

private def print_expr_with (atom : Ident → String)
    (pointer : (Block × Ptrofs) → String) (e : expr) : String :=
  renderExpr atom pointer 0 e

private def caseLabel : Option Int → String
  | none => "default"
  | some n => "case " ++ toString n

mutual
  partial def print_stmt_for (atom : Ident → String)
      (pointer : (Block × Ptrofs) → String) : statement → String
    | .Sskip => "/*nothing*/"
    | .Sdo e => print_expr_with atom pointer e
    | .Ssequence s1 s2 => print_stmt_for atom pointer s1 ++ ", " ++
        print_stmt_for atom pointer s2
    | s => "({ " ++ print_stmt atom pointer s ++ " })"

  partial def printCases (atom : Ident → String)
      (pointer : (Block × Ptrofs) → String) : labeled_statements → String
    | .LSnil => ""
    | .LScons lbl .Sskip rest => caseLabel lbl ++ ": " ++ printCases atom pointer rest
    | .LScons lbl body rest => caseLabel lbl ++ ": " ++ print_stmt atom pointer body ++ " " ++
        printCases atom pointer rest

  partial def print_stmt (atom : Ident → String)
      (pointer : (Block × Ptrofs) → String) : statement → String
    | .Sskip => "/*skip*/;"
    | .Sdo e => print_expr_with atom pointer e ++ ";"
    | .Ssequence s1 s2 => print_stmt atom pointer s1 ++ " " ++ print_stmt atom pointer s2
    | .Sifthenelse e s1 .Sskip =>
        "if (" ++ print_expr_with atom pointer e ++ ") { " ++ print_stmt atom pointer s1 ++ " }"
    | .Sifthenelse e s1 s2 =>
        "if (" ++ print_expr_with atom pointer e ++ ") { " ++ print_stmt atom pointer s1 ++
          " } else { " ++ print_stmt atom pointer s2 ++ " }"
    | .Swhile e s => "while (" ++ print_expr_with atom pointer e ++ ") { " ++
        print_stmt atom pointer s ++ " }"
    | .Sdowhile e s => "do { " ++ print_stmt atom pointer s ++ " } while(" ++
        print_expr_with atom pointer e ++ ");"
    | .Sfor init e iter body => "for (" ++ print_stmt_for atom pointer init ++ "; " ++
        print_expr_with atom pointer e ++ "; " ++ print_stmt_for atom pointer iter ++ ") { " ++
        print_stmt atom pointer body ++ " }"
    | .Sbreak => "break;"
    | .Scontinue => "continue;"
    | .Sswitch e cases => "switch (" ++ print_expr_with atom pointer e ++ ") { " ++
        printCases atom pointer cases ++ " }"
    | .Sreturn none => "return;"
    | .Sreturn (some e) => "return " ++ print_expr_with atom pointer e ++ ";"
    | .Slabel lbl s => atom lbl ++ ": " ++ print_stmt atom pointer s
    | .Sgoto lbl => "goto " ++ atom lbl ++ ";"
end

def name_function_parameters (atom : Ident → String) (funName : String)
    (params : List (Ident × Ctypes.type)) (cc : CallingConvention) : String :=
  let paramText := match params with
    | [] => if cc.cc_vararg.isSome then "..." else "void"
    | _ =>
        let base := String.intercalate ", " (params.map (fun (id, ty) => name_cdecl atom (atom id) ty))
        if cc.cc_vararg.isSome then base ++ ",..." else base
  funName ++ "(" ++ (if cc.cc_unproto then "" else paramText) ++ ")"

def print_function (atom : Ident → String) (id : Ident) (f : Csyntax.function) : String :=
  let header := name_cdecl atom
      (name_function_parameters atom (atom id) f.fn_params f.fn_callconv) f.fn_return
  let vars := String.intercalate " " (f.fn_vars.map (fun (id, ty) => name_cdecl atom (atom id) ty ++ ";"))
  let body := print_stmt atom (fun _ => "") f.fn_body
  header ++ " { " ++ (if vars.isEmpty then "" else vars ++ " ") ++ body ++ " }"

private def octal3 (n : Nat) : String :=
  let digits := Nat.toDigits 8 n
  "\\" ++ String.ofList (List.replicate (3 - min 3 digits.length) '0' ++ digits)

private def stringChar (n : Int32) : String :=
  let value := (I32.unsigned n).toNat
  if value ≥ 32 && value ≤ 126 && value != Char.toNat '"' && value != Char.toNat '\\' then
    String.ofList [Char.ofNat value]
  else
    octal3 value

private def chopLastNul (xs : List InitData) : List InitData :=
  match xs.reverse with
  | .Init_int8 n :: rest => if I32.eq n I32.zero then rest.reverse else xs
  | _ => xs

private def stringOfInit : List InitData → Option String
  | [] => some ""
  | .Init_int8 n :: rest => (stringOfInit rest).map (fun tail => stringChar n ++ tail)
  | _ => none

/-- Render an initialization list as a C string literal payload when all
    elements are byte initializers; a trailing NUL is omitted. -/
def string_of_init (xs : List InitData) : Option String :=
  stringOfInit (chopLastNul xs)

private def printInit (atom : Ident → String) : InitData → String
  | .Init_int8 n => PrintAsmaux.coqint n
  | .Init_int16 n => PrintAsmaux.coqint n
  | .Init_int32 n => PrintAsmaux.coqint n
  | .Init_int64 n => PrintAsmaux.coqint64 n ++ "LL"
  | .Init_float32 n => PrintAsmaux.single_F15 n
  | .Init_float64 n => PrintAsmaux.float_F15 n
  | .Init_space n => "/* skip " ++ toString n ++ " */"
  | .Init_addrof id ofs =>
      let off := I64.signed ofs
      if off = 0 then "&" ++ atom id
      else "(void *)((char *)&" ++ atom id ++ " + " ++ toString off ++ ")"

private def printCompositeInit (atom : Ident → String) (xs : List InitData) : String :=
  "{" ++ String.intercalate ", " (xs.map (printInit atom)) ++ "}"

private def printGlobvar (config : PrintConfig) (id : Ident) (v : Globvar Ctypes.type) : String :=
  let name := config.atom id
  let name := if v.gvar_readonly then "const " ++ name else name
  match v.gvar_init with
  | [] => "extern " ++ name_cdecl config.atom name v.gvar_info ++ ";"
  | [.Init_space _] => name_cdecl config.atom name v.gvar_info ++ ";"
  | init =>
      let rhs := match v.gvar_info, init with
        | .Tint .., [i] | .Tlong .., [i] | .Tfloat .., [i]
        | .Tpointer .., [i] | .Tfunction .., [i] =>
            printInit config.atom i
        | _, xs =>
            match config.atom_literal id with
            | .String_literal =>
                match stringOfInit (chopLastNul xs) with
                | some text => quote text
                | none => printCompositeInit config.atom xs
            | .No_literal => printCompositeInit config.atom xs
      name_cdecl config.atom name v.gvar_info ++ " = " ++ rhs ++ ";"

private def printGlobdecl (config : PrintConfig)
    (entry : Ident × Globdef (Ctypes.fundef Csyntax.function) Ctypes.type) : String :=
  let (id, gd) := entry
  match gd with
  | .Gfun (.Internal f) =>
      (if config.atom_is_static id then "static " else "extern ") ++
        name_cdecl config.atom (config.atom id) (Csyntax.type_of_function f) ++ ";"
  | .Gfun (.External ..) | .Gvar _ => ""

private def printGlobdef (config : PrintConfig)
    (entry : Ident × Globdef (Ctypes.fundef Csyntax.function) Ctypes.type) : String :=
  let (id, gd) := entry
  match gd with
  | .Gfun (.External ef args res cc) =>
      match ef with
      | .EF_external _ _ | .EF_runtime _ _ | .EF_malloc | .EF_free =>
          "extern " ++ name_cdecl config.atom (config.atom id) (.Tfunction args res cc) ++ ";"
      | _ => ""
  | .Gfun (.Internal f) => print_function config.atom id f
  | .Gvar v => printGlobvar config id v

private def structOrUnion : struct_or_union → String
  | .Struct => "struct"
  | .Union => "union"

private def declareComposite (atom : Ident → String) : composite_definition → String
  | .Composite id su _ _ => structOrUnion su ++ " " ++ atom id ++ ";"

private def printMember (atom : Ident → String) : member → String
  | .Member_plain id ty => name_cdecl atom (atom id) ty ++ ";"
  | .Member_bitfield id sz sg a width _ =>
      name_cdecl atom (atom id) (.Tint sz sg a) ++ " : " ++ toString width ++ ";"

private def defineComposite (atom : Ident → String) : composite_definition → String
  | .Composite id su members a =>
      structOrUnion su ++ " " ++ atom id ++ attrText a ++ " { " ++
        String.intercalate " " (members.map (printMember atom)) ++ " };"

def print_program_with (config : PrintConfig) (prog : Csyntax.program) : String :=
  let declarations := prog.prog_types.map (declareComposite config.atom)
  let definitions := prog.prog_types.map (defineComposite config.atom)
  let globdecls := prog.prog_defs.map (printGlobdecl config)
    |>.filter (fun s => !s.isEmpty)
  let globdefs := prog.prog_defs.map (printGlobdef config)
    |>.filter (fun s => !s.isEmpty)
  String.intercalate "\n" (declarations ++ definitions ++ globdecls ++ globdefs) ++ "\n"

def print_program (atom : Ident → String) (prog : Csyntax.program) : String :=
  print_program_with { atom := atom } prog

def print_if (destination : Option String) (prog : Csyntax.program) :
    Option (String × String) :=
  destination.map (fun file => (file, print_program (fun id => "$" ++ toString id.toNat) prog))

end PrintCsyntax
end LCC
