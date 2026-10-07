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

private def quoteLiteralPayload (s : String) : String := "\"" ++ s ++ "\""

private def decimal3 (n : Nat) : String :=
  let digits := Nat.toDigits 10 n
  String.ofList (List.replicate (3 - digits.length) '0' ++ digits)

/-- Quote arbitrary text as a C byte-string, matching OCaml `Format.%S` over
    the UTF-8 bytes of a Lean string.  String-literal globals already contain
    C escapes and use `quoteLiteralPayload` instead. -/
def quoteCString (s : String) : String :=
  let body := s.toUTF8.toList.foldl (fun (acc : String) byte =>
    let n := byte.toNat
    acc ++
      if n = '"'.toNat then "\\\""
      else if n = '\\'.toNat then "\\\\"
      else if n = '\n'.toNat then "\\n"
      else if n = '\t'.toNat then "\\t"
      else if n = '\r'.toNat then "\\r"
      else if n = 8 then "\\b"
      else if 0x20 ≤ n ∧ n ≤ 0x7e then (Char.ofNat n).toString
      else "\\" ++ decimal3 n) ""
  "\"" ++ body ++ "\""

private def prefixOperator (op operand : String) : String :=
  let merges :=
    (op.endsWith "+" && operand.startsWith "+") ||
    (op.endsWith "-" && operand.startsWith "-") ||
    (op.endsWith "&" && operand.startsWith "&")
  op ++ (if merges then " " else "") ++ operand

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

mutual
  private def typeFuel : Ctypes.type → Nat
    | .Tvoid | .Tint .. | .Tfloat .. | .Tlong .. | .Tstruct .. | .Tunion .. => 1
    | .Tpointer t _ | .Tarray t _ _ => typeFuel t + 1
    | .Tfunction args res _ => max (typeFuelList args) (typeFuel res) + 1

  private def typeFuelList : List Ctypes.type → Nat
    | [] => 1
    | ty :: rest => max (typeFuel ty) (typeFuelList rest) + 1
end

private def name_cdecl_fuel (fuel : Nat) (atom : Ident → String) (id : String)
    (ty : Ctypes.type) : String :=
  match fuel with
  | 0 => "<?>"
  | fuel + 1 =>
      match ty with
      | .Tvoid => "void" ++ nameOptId id
      | .Tint sz sg a => intTypeName sz sg ++ attrText a ++ nameOptId id
      | .Tfloat sz a => floatTypeName sz ++ attrText a ++ nameOptId id
      | .Tlong sg a => longTypeName sg ++ attrText a ++ nameOptId id
      | .Tpointer t a =>
          let id' := match t with
            | .Tfunction .. | .Tarray .. => "(*" ++ attrSpace a ++ id ++ ")"
            | _ => "*" ++ attrSpace a ++ id
          name_cdecl_fuel fuel atom id' t
      | .Tarray t n _ => name_cdecl_fuel fuel atom (id ++ "[" ++ toString n ++ "]") t
      | .Tfunction args res cc =>
          let head := if id.isEmpty then "(*)" else id
          let argText :=
            if cc.cc_unproto then ""
            else match args with
              | [] => if cc.cc_vararg.isSome then "..." else "void"
              | _ =>
                  let base := String.intercalate ", "
                    (args.map (name_cdecl_fuel fuel atom ""))
                  if cc.cc_vararg.isSome then base ++ ", ..." else base
          name_cdecl_fuel fuel atom (head ++ "(" ++ argText ++ ")") res
      | .Tstruct name a => "struct " ++ atom name ++ attrText a ++ nameOptId id
      | .Tunion name a => "union " ++ atom name ++ attrText a ++ nameOptId id

/-- C declarator rendering, including pointers, arrays, functions and attrs. -/
def name_cdecl (atom : Ident → String) (id : String) (ty : Ctypes.type) : String :=
  name_cdecl_fuel (typeFuel ty) atom id ty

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

private def precedence : expr → Nat × Associativity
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
  private def exprFuel : expr → Nat
    | .Eval .. | .Evar .. | .Esizeof .. | .Ealignof .. | .Eloc .. => 1
    | .Efield a _ _ | .Evalof a _ | .Ederef a _ | .Eaddrof a _
    | .Eunop _ a _ | .Epostincr _ a _ | .Eparen a _ _ | .Ecast a _ => exprFuel a + 1
    | .Ebinop _ a₁ a₂ _ | .Eassign a₁ a₂ _ | .Eassignop _ a₁ a₂ _ _
    | .Eseqand a₁ a₂ _ | .Eseqor a₁ a₂ _ | .Ecomma a₁ a₂ _ =>
        max (exprFuel a₁) (exprFuel a₂) + 1
    | .Econdition a₁ a₂ a₃ _ =>
        max (exprFuel a₁) (max (exprFuel a₂) (exprFuel a₃)) + 1
    | .Ecall fn args _ => max (exprFuel fn) (exprlistFuel args) + 1
    | .Ebuiltin _ _ args _ => exprlistFuel args + 1

  private def exprlistFuel : Csyntax.exprlist → Nat
    | .Enil => 1
    | .Econs e rest => max (exprFuel e) (exprlistFuel rest) + 1
end

mutual
  private def renderExprFuel (fuel : Nat) (atom : Ident → String)
      (pointer : (Block × Ptrofs) → String) (parent : Nat) (e : expr) : String :=
    match fuel with
    | 0 => "<?>"
    | fuel + 1 =>
        let (prec, assoc) := precedence e
        let (leftPrec, rightPrec) := match assoc with
          | .LtoR => (prec, prec + 1)
          | .RtoL => (prec + 1, prec)
          | .NA => (prec, prec)
        let body := match e with
          | .Eloc b ofs _ _ => "<loc" ++ pointer (b, ofs) ++ ">"
          | .Evar id _ => atom id
          | .Ederef a _ => "*" ++ renderExprFuel fuel atom pointer prec a
          | .Efield a f _ => renderExprFuel fuel atom pointer prec a ++ "." ++ atom f
          | .Evalof l _ => renderExprFuel fuel atom pointer parent l
          | .Eval v ty => print_typed_value pointer v ty
          | .Esizeof ty _ => "sizeof(" ++ name_type atom ty ++ ")"
          | .Ealignof ty _ => "__alignof__(" ++ name_type atom ty ++ ")"
          | .Eunop .Oabsfloat a _ => "__builtin_fabs(" ++
              renderExprFuel fuel atom pointer 2 a ++ ")"
          | .Eunop op a _ => prefixOperator (name_unop op)
              (renderExprFuel fuel atom pointer prec a)
          | .Eaddrof a _ => prefixOperator "&" (renderExprFuel fuel atom pointer prec a)
          | .Epostincr id a _ => renderExprFuel fuel atom pointer prec a ++
              match id with | .Incr => "++" | .Decr => "--"
          | .Ebinop op a₁ a₂ _ =>
              renderExprFuel fuel atom pointer leftPrec a₁ ++ " " ++ name_binop op ++ " " ++
                renderExprFuel fuel atom pointer rightPrec a₂
          | .Ecast a ty => "(" ++ name_type atom ty ++ ") " ++
              renderExprFuel fuel atom pointer prec a
          | .Eassign res (.Ebuiltin (.EF_inline_asm txt _ clob) _ args _) _ =>
              let resultText := " \"=r\"(" ++
                renderExprFuel fuel atom pointer 0 res ++ ")"
              let argList := (exprlistToList args).map
                (fun arg => "\"r\"(" ++ renderExprFuel fuel atom pointer 0 arg ++ ")")
              let argsText := if argList.isEmpty then "" else " " ++ String.intercalate ", " argList
              let clobberText := if clob.isEmpty then ""
                else " : " ++ String.intercalate ", " (clob.map quoteCString)
              "asm volatile (" ++ quoteCString txt ++ " :" ++ resultText ++
                " :" ++ argsText ++ clobberText ++ ")"
          | .Eassign a₁ a₂ _ =>
              renderExprFuel fuel atom pointer leftPrec a₁ ++ " = " ++
                renderExprFuel fuel atom pointer rightPrec a₂
          | .Eassignop op a₁ a₂ _ _ =>
              renderExprFuel fuel atom pointer leftPrec a₁ ++ " " ++ name_binop op ++ "= " ++
                renderExprFuel fuel atom pointer rightPrec a₂
          | .Eseqand a₁ a₂ _ => renderExprFuel fuel atom pointer leftPrec a₁ ++ " && " ++
              renderExprFuel fuel atom pointer rightPrec a₂
          | .Eseqor a₁ a₂ _ => renderExprFuel fuel atom pointer leftPrec a₁ ++ " || " ++
              renderExprFuel fuel atom pointer rightPrec a₂
          | .Econdition a₁ a₂ a₃ _ => renderExprFuel fuel atom pointer 4 a₁ ++ " ? " ++
              renderExprFuel fuel atom pointer 4 a₂ ++ " : " ++
              renderExprFuel fuel atom pointer 4 a₃
          | .Ecomma a₁ a₂ _ => renderExprFuel fuel atom pointer leftPrec a₁ ++ ", " ++
              renderExprFuel fuel atom pointer rightPrec a₂
          | .Ecall fn args _ => renderExprFuel fuel atom pointer prec fn ++ "(" ++
              renderExprListFuel fuel atom pointer args ++ ")"
          | .Ebuiltin (.EF_memcpy sz al) _ args _ =>
              "__builtin_memcpy_aligned(" ++ toString sz ++ ", " ++ toString al ++ ", " ++
                renderExprListFuel fuel atom pointer args ++ ")"
          | .Ebuiltin (.EF_annot _ txt _) _ args _ =>
              "__builtin_annot(" ++ quoteCString txt ++
                (if (exprlistToList args).isEmpty then "" else ", " ++
                  renderExprListFuel fuel atom pointer args) ++ ")"
          | .Ebuiltin (.EF_annot_val _ txt _) _ args _ =>
              "__builtin_annot_intval(" ++ quoteCString txt ++
                (if (exprlistToList args).isEmpty then "" else ", " ++
                  renderExprListFuel fuel atom pointer args) ++ ")"
          | .Ebuiltin (.EF_external name _) _ args _ => name ++ "(" ++
              renderExprListFuel fuel atom pointer args ++ ")"
          | .Ebuiltin (.EF_runtime name _) _ args _ => name ++ "(" ++
              renderExprListFuel fuel atom pointer args ++ ")"
          | .Ebuiltin (.EF_inline_asm txt _ clob) _ args _ =>
              let argList := (exprlistToList args).map
                (fun arg => "\"r\"(" ++ renderExprFuel fuel atom pointer 0 arg ++ ")")
              let argsText := if argList.isEmpty then "" else " " ++ String.intercalate ", " argList
              let clobberText := if clob.isEmpty then ""
                else " : " ++ String.intercalate ", " (clob.map quoteCString)
              "asm volatile (" ++ quoteCString txt ++ " : :" ++ argsText ++ clobberText ++ ")"
          | .Ebuiltin (.EF_debug kind txt _) _ args _ =>
              "__builtin_debug(" ++ toString kind.toNat ++ "," ++ quoteCString (atom txt) ++
                (if (exprlistToList args).isEmpty then "" else ", " ++
                  renderExprListFuel fuel atom pointer args) ++ ")"
          | .Ebuiltin (.EF_builtin name _) _ args _ => name ++ "(" ++
              renderExprListFuel fuel atom pointer args ++ ")"
          | .Ebuiltin _ _ args _ => "<unknown builtin>(" ++
              renderExprListFuel fuel atom pointer args ++ ")"
          | .Eparen a tycast _ => "(" ++ name_type atom tycast ++ ") " ++
              renderExprFuel fuel atom pointer prec a
        if prec < parent then "(" ++ body ++ ")" else body

  private def renderExprListFuel (fuel : Nat) (atom : Ident → String)
      (pointer : (Block × Ptrofs) → String) (xs : Csyntax.exprlist) : String :=
    match fuel with
    | 0 => ""
    | fuel + 1 =>
        match xs with
        | .Enil => ""
        | .Econs e .Enil => renderExprFuel fuel atom pointer 2 e
        | .Econs e rest => renderExprFuel fuel atom pointer 2 e ++ ", " ++
            renderExprListFuel fuel atom pointer rest
end

def renderExpr (atom : Ident → String)
    (pointer : (Block × Ptrofs) → String) (parent : Nat) (e : expr) : String :=
  renderExprFuel (exprFuel e) atom pointer parent e

def renderExprList (atom : Ident → String)
    (pointer : (Block × Ptrofs) → String) (xs : Csyntax.exprlist) : String :=
  String.intercalate ", " ((exprlistToList xs).map (fun e => renderExpr atom pointer 2 e))

def extendedAsm (atom : Ident → String)
    (pointer : (Block × Ptrofs) → String) (text : String)
    (result : Option expr) (args : Csyntax.exprlist) (clobbers : List String) : String :=
  let resultText := match result with
    | none => ""
    | some e => " \"=r\"(" ++ renderExpr atom pointer 0 e ++ ")"
  let argList := (exprlistToList args).map
    (fun e => "\"r\"(" ++ renderExpr atom pointer 0 e ++ ")")
  let argsText := if argList.isEmpty then "" else " " ++ String.intercalate ", " argList
  let clobberText := if clobbers.isEmpty then ""
    else " : " ++ String.intercalate ", " (clobbers.map quoteCString)
  "asm volatile (" ++ quoteCString text ++ " :" ++ resultText ++
    " :" ++ argsText ++ clobberText ++ ")"

def print_expr (atom : Ident → String) (e : expr) : String :=
  renderExpr atom (fun _ => "") 0 e

private def print_expr_with (atom : Ident → String)
    (pointer : (Block × Ptrofs) → String) (e : expr) : String :=
  renderExpr atom pointer 0 e

private def caseLabel : Option Int → String
  | none => "default"
  | some n => "case " ++ toString n

mutual
  private def stmtFuel : statement → Nat
    | .Sskip | .Sbreak | .Scontinue | .Sgoto _ => 1
    | .Sdo e => exprFuel e + 1
    | .Ssequence first second => max (stmtFuel first) (stmtFuel second) + 1
    | .Sifthenelse cond ifso ifnot =>
        max (exprFuel cond) (max (stmtFuel ifso) (stmtFuel ifnot)) + 1
    | .Swhile cond body | .Sdowhile cond body =>
        max (exprFuel cond) (stmtFuel body) + 1
    | .Sfor init cond iter body =>
        max (stmtFuel init) (max (exprFuel cond) (max (stmtFuel iter) (stmtFuel body))) + 1
    | .Sreturn none => 1
    | .Sreturn (some result) => exprFuel result + 1
    | .Sswitch arg cases => max (exprFuel arg) (casesFuel cases) + 1
    | .Slabel _ body => stmtFuel body + 1

  private def casesFuel : labeled_statements → Nat
    | .LSnil => 1
    | .LScons _ body tail => max (stmtFuel body) (casesFuel tail) + 1
end

mutual
  private def print_stmt_for_fuel (fuel : Nat) (atom : Ident → String)
      (pointer : (Block × Ptrofs) → String) (s : statement) : String :=
    match fuel with
    | 0 => "/*nothing*/"
    | fuel + 1 =>
        match s with
        | .Sskip => "/*nothing*/"
        | .Sdo e => print_expr_with atom pointer e
        | .Ssequence s1 s2 => print_stmt_for_fuel fuel atom pointer s1 ++ ", " ++
            print_stmt_for_fuel fuel atom pointer s2
        | s => "({ " ++ print_stmt_fuel fuel atom pointer s ++ " })"

  private def printCases_fuel (fuel : Nat) (atom : Ident → String)
      (pointer : (Block × Ptrofs) → String) (cases : labeled_statements) : String :=
    match fuel with
    | 0 => ""
    | fuel + 1 =>
        match cases with
        | .LSnil => ""
        | .LScons lbl .Sskip rest => caseLabel lbl ++ ": " ++
            printCases_fuel fuel atom pointer rest
        | .LScons lbl body rest => caseLabel lbl ++ ": " ++
            print_stmt_fuel fuel atom pointer body ++ " " ++
            printCases_fuel fuel atom pointer rest

  private def print_stmt_fuel (fuel : Nat) (atom : Ident → String)
      (pointer : (Block × Ptrofs) → String) (s : statement) : String :=
    match fuel with
    | 0 => "/*skip*/;"
    | fuel + 1 =>
        match s with
        | .Sskip => "/*skip*/;"
        | .Sdo e => print_expr_with atom pointer e ++ ";"
        | .Ssequence s1 s2 => print_stmt_fuel fuel atom pointer s1 ++ " " ++
            print_stmt_fuel fuel atom pointer s2
        | .Sifthenelse e s1 .Sskip =>
            "if (" ++ print_expr_with atom pointer e ++ ") { " ++
              print_stmt_fuel fuel atom pointer s1 ++ " }"
        | .Sifthenelse e s1 s2 =>
            "if (" ++ print_expr_with atom pointer e ++ ") { " ++
              print_stmt_fuel fuel atom pointer s1 ++ " } else { " ++
              print_stmt_fuel fuel atom pointer s2 ++ " }"
        | .Swhile e s => "while (" ++ print_expr_with atom pointer e ++ ") { " ++
            print_stmt_fuel fuel atom pointer s ++ " }"
        | .Sdowhile e s => "do { " ++ print_stmt_fuel fuel atom pointer s ++ " } while(" ++
            print_expr_with atom pointer e ++ ");"
        | .Sfor init e iter body => "for (" ++ print_stmt_for_fuel fuel atom pointer init ++ "; " ++
            print_expr_with atom pointer e ++ "; " ++
            print_stmt_for_fuel fuel atom pointer iter ++ ") { " ++
            print_stmt_fuel fuel atom pointer body ++ " }"
        | .Sbreak => "break;"
        | .Scontinue => "continue;"
        | .Sswitch e cases => "switch (" ++ print_expr_with atom pointer e ++ ") { " ++
            printCases_fuel fuel atom pointer cases ++ " }"
        | .Sreturn none => "return;"
        | .Sreturn (some e) => "return " ++ print_expr_with atom pointer e ++ ";"
        | .Slabel lbl s => atom lbl ++ ": " ++ print_stmt_fuel fuel atom pointer s
        | .Sgoto lbl => "goto " ++ atom lbl ++ ";"
end

def print_stmt_for (atom : Ident → String)
    (pointer : (Block × Ptrofs) → String) (s : statement) : String :=
  print_stmt_for_fuel (stmtFuel s) atom pointer s

def printCases (atom : Ident → String)
    (pointer : (Block × Ptrofs) → String) (cases : labeled_statements) : String :=
  printCases_fuel (casesFuel cases) atom pointer cases

def print_stmt (atom : Ident → String)
    (pointer : (Block × Ptrofs) → String) (s : statement) : String :=
  print_stmt_fuel (stmtFuel s) atom pointer s

def name_function_parameters (atom : Ident → String) (funName : String)
    (params : List (Ident × Ctypes.type)) (cc : CallingConvention) : String :=
  let paramText := match params with
    | [] => if cc.cc_vararg.isSome then "..." else "void"
    | _ =>
        let base := String.intercalate ", " (params.map (fun (id, ty) => name_cdecl atom (atom id) ty))
        if cc.cc_vararg.isSome then base ++ ",..." else base
  funName ++ "(" ++ paramText ++ ")"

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

private def stringOfInitAux : List InitData → String → Option String
  | [], text => some text
  | .Init_int8 value :: rest, text => stringOfInitAux rest (text ++ stringChar value)
  | _, _ => none

private def stringOfInit (data : List InitData) : Option String :=
  stringOfInitAux data ""

/-- OCaml `PrintCsyntax.string_of_init`: render an initialization list as a
    string literal payload when all elements are byte initializers.

    Every byte is rendered, the trailing NUL included: `chop_last_nul` is
    applied by `print_globvar` alone, where the `"…"` of the emitted C
    source supplies the terminator itself.  `PrintAsm.print_init_data`,
    the other caller, emits `.ascii "…"`, which does *not*, so dropping the
    NUL here truncated every string literal in the generated assembly by one
    byte (`docs/progress/Frontend-e2e.md`). -/
def string_of_init (xs : List InitData) : Option String :=
  stringOfInit xs

/-- Render the payload of a C string initializer.  The source-level literal
    supplies one terminating NUL, so one final byte-zero initializer is
    removed before escaping. -/
def string_literal_of_init (xs : List InitData) : Option String :=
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
  let printItem (init : InitData) : String :=
    printInit atom init ++ match init with
      | .Init_space _ => " "
      | _ => ", "
  "{ " ++ String.join (xs.map printItem) ++ "}"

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
                match string_literal_of_init xs with
                | some text => quoteLiteralPayload text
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
  -- `cfrontend/PrintCsyntax.ml:515` (`print_globvardecl`): every `Gvar`
  -- gets a forward declaration too, `const`-prefixed when the variable is
  -- read-only and `static`/`extern` according to `C2C.atom_is_static`.
  | .Gvar v =>
      let name := config.atom id
      let name := if v.gvar_readonly then "const " ++ name else name
      (if config.atom_is_static id then "static " else "extern ") ++
        name_cdecl config.atom name v.gvar_info ++ ";"
  | .Gfun (.External ..) => ""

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

/-! Focused parity guards for source-sensitive rendering. -/

#guard quoteCString "line\n\"quoted\"\\tail\x01" =
  "\"line\\n\\\"quoted\\\"\\\\tail\\001\""

#guard string_of_init [] = some ""
#guard string_of_init
    ([65, 0, 34, 92, 255, 66, 0].map (fun value => .Init_int8 (I32.repr value))) =
  some "A\\000\\042\\134\\377B\\000"
#guard string_literal_of_init
    ([65, 0, 66, 0].map (fun value => .Init_int8 (I32.repr value))) =
  some "A\\000B"
#guard string_of_init [.Init_int8 I32.one, .Init_int16 I32.zero] = none

private def unaryGuardId : Ident := Pos.ofNat 31
private def unaryGuardExpr : expr :=
  .Eunop .Oneg (.Eunop .Oneg (.Evar unaryGuardId type_int32s) type_int32s) type_int32s

#guard print_expr (fun _ => "x") unaryGuardExpr = "- -x"

#guard extendedAsm (fun _ => "x") (fun _ => "") "line\n\"q\"\\tail"
    none .Enil ["cc\n\"x\""] =
  "asm volatile (\"line\\n\\\"q\\\"\\\\tail\" : : : \"cc\\n\\\"x\\\"\")"

#guard printCompositeInit (fun _ => "unused")
    [.Init_int8 I32.one, .Init_space 3, .Init_int16 (I32.repr 2)] =
  "{ 1, /* skip 3 */ 2, }"

#guard name_function_parameters (fun id => "$" ++ toString id.toNat) "f"
    [(Pos.ofNat 1, type_int32s)]
    { cc_default with cc_unproto := true } =
  "f(int $1)"

end PrintCsyntax
end LCC
