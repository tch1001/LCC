/-
  LCC — Lean C Compiler
  Port of `cfrontend/PrintClight.ml` (OCaml, unverified diagnostic glue).

  This printer shares C declarator rules with PrintCsyntax, but keeps the
  Clight-specific temporary naming, expression forms, and structured loops.
-/
import LCC.Cfrontend.Clight
import LCC.Cfrontend.PrintCsyntax
import LCC.Backend.PrintAST
import LCC.Backend.PrintAsmaux

namespace LCC
namespace PrintClight

open Clight Ctypes Cop

inductive ClightVersion where
  | Clight1
  | Clight2
  deriving DecidableEq, Repr

structure PrintConfig where
  atom : Ident → String
  temp : Ident → String := fun id => "$" ++ toString id.toNat
  atom_is_static : Ident → Bool := fun _ => false
  atom_literal : Ident → PrintCsyntax.LiteralKind := fun _ => .No_literal

private def quoteLiteralPayload (s : String) : String := "\"" ++ s ++ "\""

private def prefixOperator (op operand : String) : String :=
  let merges :=
    (op.endsWith "+" && operand.startsWith "+") ||
    (op.endsWith "-" && operand.startsWith "-") ||
    (op.endsWith "&" && operand.startsWith "&")
  op ++ (if merges then " " else "") ++ operand

private def tempName (cfg : PrintConfig) (id : Ident) : String := cfg.temp id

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
  | .Evar .. | .Etempvar .. | .Econst_int .. | .Econst_float ..
  | .Econst_single .. | .Econst_long .. => (16, .NA)
  | .Ederef .. | .Esizeof .. | .Ealignof .. | .Eunop .. | .Eaddrof .. => (15, .RtoL)
  | .Efield .. => (16, .LtoR)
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

private def typedValue (v : Val) (ty : Ctypes.type) : String :=
  match v, ty with
  | .Vint n, .Tint .I32 .Unsigned _ => PrintAsmaux.uint32_dec n ++ "U"
  | .Vint n, _ => PrintAsmaux.coqint n
  | .Vfloat f, _ => PrintAsmaux.float_g18 f
  | .Vsingle f, _ => PrintAsmaux.single_g18 f ++ "f"
  | .Vlong n, .Tlong .Unsigned _ => PrintAsmaux.uint64_dec n ++ "LLU"
  | .Vlong n, _ => PrintAsmaux.coqint64 n ++ "LL"
  | .Vptr b ofs, _ => "<ptr" ++ toString b.toNat ++ "+" ++ toString (I64.signed ofs) ++ ">"
  | .Vundef, _ => "<undef>"

private def exprFuel : expr → Nat
  | .Econst_int .. | .Econst_float .. | .Econst_single .. | .Econst_long ..
  | .Evar .. | .Etempvar .. | .Esizeof .. | .Ealignof .. => 1
  | .Ederef a _ | .Eaddrof a _ | .Eunop _ a _ | .Ecast a _ | .Efield a _ _ =>
      exprFuel a + 1
  | .Ebinop _ a₁ a₂ _ => max (exprFuel a₁) (exprFuel a₂) + 1

private def renderExprFuel (fuel : Nat) (cfg : PrintConfig) (parent : Nat) (e : expr) : String :=
  match fuel with
  | 0 => "<?>"
  | fuel + 1 =>
      let (prec, assoc) := precedence e
      let (leftPrec, rightPrec) := match assoc with
        | .LtoR => (prec, prec + 1)
        | .RtoL => (prec + 1, prec)
        | .NA => (prec, prec)
      let body := match e with
        | .Evar id _ => cfg.atom id
        | .Etempvar id _ => tempName cfg id
        | .Ederef a _ => "*" ++ renderExprFuel fuel cfg prec a
        | .Efield a f _ => renderExprFuel fuel cfg prec a ++ "." ++ cfg.atom f
        | .Econst_int n (.Tint .I32 .Unsigned _) => PrintAsmaux.uint32_dec n ++ "U"
        | .Econst_int n _ => PrintAsmaux.coqint n
        | .Econst_float f _ => PrintAsmaux.float_g18 f
        | .Econst_single f _ => PrintAsmaux.single_g18 f ++ "f"
        | .Econst_long n (.Tlong .Unsigned _) => PrintAsmaux.uint64_dec n ++ "LLU"
        | .Econst_long n _ => PrintAsmaux.coqint64 n ++ "LL"
        | .Esizeof ty _ => "sizeof(" ++ PrintCsyntax.name_type cfg.atom ty ++ ")"
        | .Ealignof ty _ => "__alignof__(" ++ PrintCsyntax.name_type cfg.atom ty ++ ")"
        | .Eunop .Oabsfloat a _ => "__builtin_fabs(" ++ renderExprFuel fuel cfg 2 a ++ ")"
        | .Eunop op a _ => prefixOperator (name_unop op) (renderExprFuel fuel cfg prec a)
        | .Eaddrof a _ => prefixOperator "&" (renderExprFuel fuel cfg prec a)
        | .Ebinop op a₁ a₂ _ => renderExprFuel fuel cfg leftPrec a₁ ++ " " ++ name_binop op ++ " " ++
            renderExprFuel fuel cfg rightPrec a₂
        | .Ecast a ty => "(" ++ PrintCsyntax.name_type cfg.atom ty ++ ") " ++
            renderExprFuel fuel cfg prec a
      if prec < parent then "(" ++ body ++ ")" else body

def renderExpr (cfg : PrintConfig) (parent : Nat) (e : expr) : String :=
  renderExprFuel (exprFuel e) cfg parent e

def renderExprList (cfg : PrintConfig) : List expr → String
  | [] => ""
  | [e] => renderExpr cfg 2 e
  | e :: rest => renderExpr cfg 2 e ++ ", " ++ renderExprList cfg rest

def extendedAsm (cfg : PrintConfig) (text : String)
    (result : Option expr) (args : List expr) (clobbers : List String) : String :=
  let resultText := match result with
    | none => ""
    | some e => " \"=r\"(" ++ renderExpr cfg 0 e ++ ")"
  let inputs := args.map (fun e => "\"r\"(" ++ renderExpr cfg 0 e ++ ")")
  let inputText := if inputs.isEmpty then "" else " " ++ String.intercalate ", " inputs
  let clobberText := if clobbers.isEmpty then ""
    else " : " ++ String.intercalate ", " (clobbers.map PrintCsyntax.quoteCString)
  "asm volatile (" ++ PrintCsyntax.quoteCString text ++ " :" ++ resultText ++ " :" ++ inputText ++
    clobberText ++ ")"

def print_expr (cfg : PrintConfig) (e : expr) : String := renderExpr cfg 0 e

private def caseLabel : Option Int → String
  | none => "default"
  | some n => "case " ++ toString n

mutual
  private def stmtFuel : statement → Nat
    | .Sskip | .Sbreak | .Scontinue | .Sgoto _ => 1
    | .Sassign lhs rhs => max (exprFuel lhs) (exprFuel rhs) + 1
    | .Sset _ rhs => exprFuel rhs + 1
    | .Scall _ fn _ => exprFuel fn + 1
    | .Sbuiltin _ _ _ _ => 1
    | .Ssequence first second => max (stmtFuel first) (stmtFuel second) + 1
    | .Sifthenelse cond ifso ifnot =>
        max (exprFuel cond) (max (stmtFuel ifso) (stmtFuel ifnot)) + 1
    | .Sloop body iter => max (stmtFuel body) (stmtFuel iter) + 1
    | .Sreturn none => 1
    | .Sreturn (some result) => exprFuel result + 1
    | .Sswitch arg cases => max (exprFuel arg) (casesFuel cases) + 1
    | .Slabel _ body => stmtFuel body + 1

  private def casesFuel : Clight.labeled_statements → Nat
    | .LSnil => 1
    | .LScons _ body tail => max (stmtFuel body) (casesFuel tail) + 1

  private def print_stmt_for_fuel (fuel : Nat) (cfg : PrintConfig) : statement → String
    | s =>
        match fuel with
        | 0 => "(void)0"
        | fuel + 1 =>
            match s with
            | .Sskip => "(void)0"
            | .Sset id e => tempName cfg id ++ " = " ++ print_expr cfg e
            | .Sassign e1 e2 => print_expr cfg e1 ++ " = " ++ print_expr cfg e2
            | .Ssequence .Sskip s2 => print_stmt_for_fuel fuel cfg s2
            | .Ssequence s1 s2 => print_stmt_for_fuel fuel cfg s1 ++ ", " ++
                print_stmt_for_fuel fuel cfg s2
            | .Scall none fn args => renderExpr cfg 15 fn ++ "(" ++ renderExprList cfg args ++ ")"
            | .Scall (some id) fn args => tempName cfg id ++ " = " ++ renderExpr cfg 15 fn ++
                "(" ++ renderExprList cfg args ++ ")"
            | .Sbuiltin none ef _ args => "builtin " ++ PrintAST.name_of_external cfg.atom ef ++
                "(" ++ renderExprList cfg args ++ ");"
            | .Sbuiltin (some id) ef _ args => tempName cfg id ++ " = builtin " ++
                PrintAST.name_of_external cfg.atom ef ++ "(" ++ renderExprList cfg args ++ ");"
            | s => "({ " ++ print_stmt_fuel fuel cfg s ++ " })"

  private def printCases_fuel (fuel : Nat) (cfg : PrintConfig) :
      Clight.labeled_statements → String
    | cases =>
        match fuel with
        | 0 => ""
        | fuel + 1 =>
            match cases with
            | .LSnil => ""
            | .LScons key .Sskip rest => caseLabel key ++ ": " ++
                printCases_fuel fuel cfg rest
            | .LScons key body rest => caseLabel key ++ ": " ++
                print_stmt_fuel fuel cfg body ++ " " ++ printCases_fuel fuel cfg rest

  private def print_stmt_fuel (fuel : Nat) (cfg : PrintConfig) : statement → String
    | s =>
        match fuel with
        | 0 => "/*skip*/;"
        | fuel + 1 =>
            match s with
            | .Sskip => "/*skip*/;"
            | .Sassign e1 e2 => print_expr cfg e1 ++ " = " ++ print_expr cfg e2 ++ ";"
            | .Sset id e => tempName cfg id ++ " = " ++ print_expr cfg e ++ ";"
            | .Scall none fn args => renderExpr cfg 15 fn ++ "(" ++ renderExprList cfg args ++ ");"
            | .Scall (some id) fn args => tempName cfg id ++ " = " ++ renderExpr cfg 15 fn ++
                "(" ++ renderExprList cfg args ++ ");"
            | .Sbuiltin none ef _ args => "builtin " ++ PrintAST.name_of_external cfg.atom ef ++
                "(" ++ renderExprList cfg args ++ ");"
            | .Sbuiltin (some id) ef _ args => tempName cfg id ++ " = builtin " ++
                PrintAST.name_of_external cfg.atom ef ++ "(" ++ renderExprList cfg args ++ ");"
            | .Ssequence .Sskip s2 => print_stmt_fuel fuel cfg s2
            | .Ssequence s1 .Sskip => print_stmt_fuel fuel cfg s1
            | .Ssequence s1 s2 => print_stmt_fuel fuel cfg s1 ++ " " ++
                print_stmt_fuel fuel cfg s2
            | .Sifthenelse e s1 .Sskip => "if (" ++ print_expr cfg e ++ ") { " ++
                print_stmt_fuel fuel cfg s1 ++ " }"
            | .Sifthenelse e .Sskip s2 => "if (! " ++ renderExpr cfg 15 e ++ ") { " ++
                print_stmt_fuel fuel cfg s2 ++ " }"
            | .Sifthenelse e s1 s2 => "if (" ++ print_expr cfg e ++ ") { " ++
                print_stmt_fuel fuel cfg s1 ++ " } else { " ++
                print_stmt_fuel fuel cfg s2 ++ " }"
            | .Sloop body .Sskip => "while (1) { " ++ print_stmt_fuel fuel cfg body ++ " }"
            | .Sloop body iter => "for (; 1; " ++ print_stmt_for_fuel fuel cfg iter ++
                ") { " ++ print_stmt_fuel fuel cfg body ++ " }"
            | .Sbreak => "break;"
            | .Scontinue => "continue;"
            | .Sswitch e cases => "switch (" ++ print_expr cfg e ++ ") { " ++
                printCases_fuel fuel cfg cases ++ " }"
            | .Sreturn none => "return;"
            | .Sreturn (some e) => "return " ++ print_expr cfg e ++ ";"
            | .Slabel lbl s => cfg.atom lbl ++ ": " ++ print_stmt_fuel fuel cfg s
            | .Sgoto lbl => "goto " ++ cfg.atom lbl ++ ";"
end

def print_stmt_for (cfg : PrintConfig) (s : statement) : String :=
  print_stmt_for_fuel (stmtFuel s) cfg s

def printCases (cfg : PrintConfig) (cases : Clight.labeled_statements) : String :=
  printCases_fuel (casesFuel cases) cfg cases

def print_stmt (cfg : PrintConfig) (s : statement) : String :=
  print_stmt_fuel (stmtFuel s) cfg s

private def nameParam (cfg : PrintConfig) : ClightVersion → Ident → String
  | .Clight1 => cfg.atom
  | .Clight2 => cfg.temp

private def paramsText (cfg : PrintConfig) (version : ClightVersion)
    (name : String) (params : List (Ident × Ctypes.type)) (cc : CallingConvention) : String :=
  let ps := match params with
    | [] => if cc.cc_vararg.isSome then "..." else "void"
    | _ =>
        let base := String.intercalate ", " (params.map (fun (id, ty) =>
          PrintCsyntax.name_cdecl cfg.atom (nameParam cfg version id) ty))
        if cc.cc_vararg.isSome then base ++ ",..." else base
  name ++ "(" ++ ps ++ ")"

def print_function (cfg : PrintConfig) (version : ClightVersion)
    (id : Ident) (f : Clight.function) : String :=
  let header := PrintCsyntax.name_cdecl cfg.atom
    (paramsText cfg version (cfg.atom id) f.fn_params f.fn_callconv) f.fn_return
  let vars := f.fn_vars.map (fun (id, ty) => PrintCsyntax.name_cdecl cfg.atom (cfg.atom id) ty ++ ";")
  let temps := f.fn_temps.map (fun (id, ty) =>
    "register " ++ PrintCsyntax.name_cdecl cfg.atom (tempName cfg id) ty ++ ";")
  let declarations := String.intercalate " " (vars ++ temps)
  header ++ " { " ++ (if declarations.isEmpty then "" else declarations ++ " ") ++
    print_stmt cfg f.fn_body ++ " }"

private def printInit (cfg : PrintConfig) : InitData → String
  | .Init_int8 n | .Init_int16 n | .Init_int32 n => PrintAsmaux.coqint n
  | .Init_int64 n => PrintAsmaux.coqint64 n ++ "LL"
  | .Init_float32 n => PrintAsmaux.single_F15 n
  | .Init_float64 n => PrintAsmaux.float_F15 n
  | .Init_space n => "/* skip " ++ toString n ++ " */"
  | .Init_addrof id ofs =>
      let off := I64.signed ofs
      if off = 0 then "&" ++ cfg.atom id
      else "(void *)((char *)&" ++ cfg.atom id ++ " + " ++ toString off ++ ")"

private def printCompositeInit (cfg : PrintConfig) (xs : List InitData) : String :=
  let printItem (init : InitData) : String :=
    printInit cfg init ++ match init with
      | .Init_space _ => " "
      | _ => ", "
  "{ " ++ String.join (xs.map printItem) ++ "}"

private def printGlobvar (cfg : PrintConfig) (id : Ident) (v : Globvar Ctypes.type) : String :=
  let name := if v.gvar_readonly then "const " ++ cfg.atom id else cfg.atom id
  match v.gvar_init with
  | [] => "extern " ++ PrintCsyntax.name_cdecl cfg.atom name v.gvar_info ++ ";"
  | [.Init_space _] => PrintCsyntax.name_cdecl cfg.atom name v.gvar_info ++ ";"
  | xs =>
      let rhs := match v.gvar_info, xs with
        | .Tint .., [init] | .Tlong .., [init] | .Tfloat .., [init]
        | .Tpointer .., [init] | .Tfunction .., [init] => printInit cfg init
        | _, init => match cfg.atom_literal id with
          | .String_literal =>
              match PrintCsyntax.string_literal_of_init init with
              | some text => quoteLiteralPayload text
              | none => printCompositeInit cfg init
          | .No_literal => printCompositeInit cfg init
      PrintCsyntax.name_cdecl cfg.atom name v.gvar_info ++ " = " ++ rhs ++ ";"

private def structOrUnion : Ctypes.struct_or_union → String
  | .Struct => "struct"
  | .Union => "union"

private def printCompositeDecl (cfg : PrintConfig) : Ctypes.composite_definition → String
  | .Composite id su _ _ => structOrUnion su ++ " " ++ cfg.atom id ++ ";"

private def printCompositeDef (cfg : PrintConfig) : Ctypes.composite_definition → String
  | .Composite id su members a =>
      let header := match su with
        | .Struct => PrintCsyntax.name_type cfg.atom (.Tstruct id a)
        | .Union => PrintCsyntax.name_type cfg.atom (.Tunion id a)
      header ++ " { " ++ String.intercalate " " (members.map (fun m =>
          match m with
          | .Member_plain mid ty => PrintCsyntax.name_cdecl cfg.atom (cfg.atom mid) ty ++ ";"
          | .Member_bitfield mid sz sg aattr width _ =>
              PrintCsyntax.name_cdecl cfg.atom (cfg.atom mid) (.Tint sz sg aattr) ++ " : " ++ toString width ++ ";")) ++ " };"

private def printGlobdef (cfg : PrintConfig) (version : ClightVersion)
    (entry : Ident × Globdef (Ctypes.fundef Clight.function) Ctypes.type) : String :=
  let (id, gd) := entry
  match gd with
  | .Gfun (.Internal f) => print_function cfg version id f
  | .Gfun (.External _ _ _ _) => ""
  | .Gvar v => printGlobvar cfg id v

private def printGlobdecl (cfg : PrintConfig)
    (entry : Ident × Globdef (Ctypes.fundef Clight.function) Ctypes.type) : String :=
  let (id, gd) := entry
  match gd with
  | .Gfun (.External ef args res cc) =>
      match ef with
      | .EF_external _ _ | .EF_runtime _ _ | .EF_malloc | .EF_free =>
          "extern " ++ PrintCsyntax.name_cdecl cfg.atom (cfg.atom id) (.Tfunction args res cc) ++ ";"
      | _ => ""
  | .Gfun (.Internal f) =>
      PrintCsyntax.name_cdecl cfg.atom (cfg.atom id) (Clight.type_of_function f) ++ ";"
  | .Gvar _ => ""

def print_program_with (cfg : PrintConfig) (version : ClightVersion)
    (prog : Clight.program) : String :=
  let decls := prog.prog_types.map (printCompositeDecl cfg)
  let defs := prog.prog_types.map (printCompositeDef cfg)
  let globdecls := (prog.prog_defs.map (printGlobdecl cfg)).filter (fun s => !s.isEmpty)
  let globdefs := (prog.prog_defs.map (printGlobdef cfg version)).filter (fun s => !s.isEmpty)
  String.intercalate "\n" (decls ++ defs ++ globdecls ++ globdefs) ++ "\n"

def print_program (atom : Ident → String) (version : ClightVersion)
    (prog : Clight.program) : String :=
  print_program_with { atom := atom } version prog

def print_if (destination : Option String) (prog : Clight.program) :
    Option (String × String) :=
  destination.map (fun file =>
    (file, print_program (fun id => "$" ++ toString id.toNat) .Clight1 prog))

def print_if_2 (destination : Option String) (prog : Clight.program) :
    Option (String × String) :=
  destination.map (fun file =>
    (file, print_program (fun id => "$" ++ toString id.toNat) .Clight2 prog))

/-! Focused guards for per-global literal classification. -/

private def ordinaryLiteralGuardId : Ident := Pos.ofNat 1
private def stringLiteralGuardId : Ident := Pos.ofNat 2

private def literalGuardVar : Globvar Ctypes.type :=
  { gvar_info := .Tarray (.Tint .I8 .Unsigned noattr) 2 noattr
    gvar_init := [.Init_int8 (I32.repr 65), .Init_int8 I32.zero]
    gvar_readonly := true
    gvar_volatile := false }

private def literalGuardConfig : PrintConfig :=
  { atom := fun id =>
      if id == ordinaryLiteralGuardId then "ordinary" else "stringlit"
    atom_literal := fun id =>
      if id == stringLiteralGuardId then .String_literal else .No_literal }

#guard printGlobvar literalGuardConfig ordinaryLiteralGuardId literalGuardVar =
  "unsigned char const ordinary[2] = { 65, 0, };"

#guard printGlobvar literalGuardConfig stringLiteralGuardId literalGuardVar =
  "unsigned char const stringlit[2] = \"A\";"

#guard printGlobvar
    { atom := fun _ => "default_literal_mode" }
    stringLiteralGuardId literalGuardVar =
  "unsigned char const default_literal_mode[2] = { 65, 0, };"

#guard printCompositeInit { atom := fun _ => "unused" }
    [.Init_int8 I32.one, .Init_space 3, .Init_int16 (I32.repr 2)] =
  "{ 1, /* skip 3 */ 2, }"

private def printerGuardFunction : Clight.function :=
  { fn_return := type_int32s
    fn_callconv := cc_default
    fn_params := []
    fn_vars := []
    fn_temps := []
    fn_body := .Sreturn (some (.Econst_int I32.zero type_int32s)) }

#guard printGlobdecl { atom := fun _ => "helper" }
    (Pos.ofNat 17, .Gfun (.Internal printerGuardFunction)) =
  "int helper(void);"

private def unaryGuardExpr : expr :=
  .Eunop .Oneg (.Eunop .Oneg (.Evar (Pos.ofNat 18) type_int32s) type_int32s) type_int32s

#guard print_expr { atom := fun _ => "x" } unaryGuardExpr = "- -x"

#guard extendedAsm { atom := fun _ => "x" } "line\n\"q\"\\tail"
    none [] ["cc\n\"x\""] =
  "asm volatile (\"line\\n\\\"q\\\"\\\\tail\" : : : \"cc\\n\\\"x\\\"\")"

end PrintClight
end LCC
