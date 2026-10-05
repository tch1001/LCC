/-
  LCC — Lean C Compiler
  Port of CompCert `export/ExportClight.ml`.

  Clight export is a pure serializer.  Temporary names that were kept in an
  OCaml hash table are supplied through the same explicit atom function as
  source identifiers.
-/
import LCC.Cfrontend.Clight
import LCC.Export.Clightdefs
import LCC.Export.ExportBase
import LCC.Export.ExportCtypes

namespace LCC
namespace ExportClight

open Ctypes Cop Clight
open ExportBase ExportCtypes

def nameUnop : unary_operation → String
  | .Onotbool => "Onotbool"
  | .Onotint => "Onotint"
  | .Oneg => "Oneg"
  | .Oabsfloat => "Oabsfloat"

def nameBinop : binary_operation → String
  | .Oadd => "Oadd"
  | .Osub => "Osub"
  | .Omul => "Omul"
  | .Odiv => "Odiv"
  | .Omod => "Omod"
  | .Oand => "Oand"
  | .Oor => "Oor"
  | .Oxor => "Oxor"
  | .Oshl => "Oshl"
  | .Oshr => "Oshr"
  | .Oeq => "Oeq"
  | .One => "One"
  | .Olt => "Olt"
  | .Ogt => "Ogt"
  | .Ole => "Ole"
  | .Oge => "Oge"

mutual
  private def exprSize : Clight.expr → Nat
    | .Econst_int .. | .Econst_float .. | .Econst_single .. | .Econst_long ..
    | .Evar .. | .Etempvar .. | .Esizeof .. | .Ealignof .. => 1
    | .Ederef e _ | .Eaddrof e _ | .Eunop _ e _ | .Ecast e _ => 1 + exprSize e
    | .Ebinop _ e₁ e₂ _ => 1 + exprSize e₁ + exprSize e₂
    | .Efield e _ _ => 1 + exprSize e

  private def exprListSize : List Clight.expr → Nat
    | [] => 1
    | e :: rest => 1 + exprSize e + exprListSize rest

  private def stmtSize : Clight.statement → Nat
    | .Sskip | .Sbreak | .Scontinue | .Sgoto _ => 1
    | .Sassign e₁ e₂ => 1 + exprSize e₁ + exprSize e₂
    | .Sset _ e => 1 + exprSize e
    | .Scall _ e es => 1 + exprSize e + exprListSize es
    | .Sbuiltin _ _ _ es => 1 + exprListSize es
    | .Ssequence s₁ s₂ | .Sloop s₁ s₂ => 1 + stmtSize s₁ + stmtSize s₂
    | .Sifthenelse e s₁ s₂ => 1 + exprSize e + stmtSize s₁ + stmtSize s₂
    | .Sswitch e labels => 1 + exprSize e + lblstmtsSize labels
    | .Sreturn none => 1
    | .Sreturn (some e) => 1 + exprSize e
    | .Slabel _ s => 1 + stmtSize s

  private def lblstmtsSize : Clight.labeled_statements → Nat
    | .LSnil => 1
    | .LScons _ s rest => 1 + stmtSize s + lblstmtsSize rest
end

mutual
  private def exprFuel (fuel : Nat) (atom : Ident → String)
      (printIdent : Ident → String) (e : Clight.expr) : String :=
    match fuel with
    | 0 => "<clight-expression-depth-exhausted>"
    | fuel + 1 =>
        match e with
        | .Evar id t => "(Evar " ++ printIdent id ++ " " ++ typ atom t ++ ")"
        | .Etempvar id t => "(Etempvar " ++ printIdent id ++ " " ++ typ atom t ++ ")"
        | .Ederef a t => "(Ederef " ++ exprFuel fuel atom printIdent a ++ " " ++ typ atom t ++ ")"
        | .Efield a f t => "(Efield " ++ exprFuel fuel atom printIdent a ++ " " ++ printIdent f ++ " " ++ typ atom t ++ ")"
        | .Econst_int n t => "(Econst_int " ++ coqint n ++ " " ++ typ atom t ++ ")"
        | .Econst_float n t => "(Econst_float " ++ coqfloat n ++ " " ++ typ atom t ++ ")"
        | .Econst_long n t => "(Econst_long " ++ coqint64 n ++ " " ++ typ atom t ++ ")"
        | .Econst_single n t => "(Econst_single " ++ coqsingle n ++ " " ++ typ atom t ++ ")"
        | .Eunop op a t => "(Eunop " ++ nameUnop op ++ " " ++ exprFuel fuel atom printIdent a ++ " " ++ typ atom t ++ ")"
        | .Eaddrof a t => "(Eaddrof " ++ exprFuel fuel atom printIdent a ++ " " ++ typ atom t ++ ")"
        | .Ebinop op a1 a2 t =>
            "(Ebinop " ++ nameBinop op ++ " " ++ exprFuel fuel atom printIdent a1 ++ " " ++ exprFuel fuel atom printIdent a2 ++
              " " ++ typ atom t ++ ")"
        | .Ecast a t => "(Ecast " ++ exprFuel fuel atom printIdent a ++ " " ++ typ atom t ++ ")"
        | .Esizeof t1 t => "(Esizeof " ++ typ atom t1 ++ " " ++ typ atom t ++ ")"
        | .Ealignof t1 t => "(Ealignof " ++ typ atom t1 ++ " " ++ typ atom t ++ ")"

  private def exprListFuel (fuel : Nat) (atom : Ident → String)
      (printIdent : Ident → String) : List Clight.expr → String
    | [] => "nil"
    | es => "(" ++ join " :: " (es.map (exprFuel fuel atom printIdent)) ++ " :: nil)"

  private def stmtFuel (fuel : Nat) (atom : Ident → String)
      (printIdent : Ident → String) (s : Clight.statement) : String :=
    match fuel with
    | 0 => "<clight-statement-depth-exhausted>"
    | fuel + 1 =>
        match s with
        | .Sskip => "Sskip"
        | .Sassign e1 e2 => "(Sassign " ++ exprFuel fuel atom printIdent e1 ++ " " ++ exprFuel fuel atom printIdent e2 ++ ")"
        | .Sset id e => "(Sset " ++ printIdent id ++ " " ++ exprFuel fuel atom printIdent e ++ ")"
        | .Scall id e args =>
            "(Scall " ++ printOption printIdent id ++ " " ++ exprFuel fuel atom printIdent e ++ " " ++
              exprListFuel fuel atom printIdent args ++ ")"
        | .Sbuiltin id ef tys args =>
            "(Sbuiltin " ++ printOption printIdent id ++ " " ++ externalFunction ef ++ " " ++
              typlist atom tys ++ " " ++ exprListFuel fuel atom printIdent args ++ ")"
        | .Ssequence .Sskip s2 => stmtFuel fuel atom printIdent s2
        | .Ssequence s1 .Sskip => stmtFuel fuel atom printIdent s1
        | .Ssequence s1 s2 => "(Ssequence " ++ stmtFuel fuel atom printIdent s1 ++ " " ++ stmtFuel fuel atom printIdent s2 ++ ")"
        | .Sifthenelse e s1 s2 =>
            "(Sifthenelse " ++ exprFuel fuel atom printIdent e ++ " " ++ stmtFuel fuel atom printIdent s1 ++ " " ++ stmtFuel fuel atom printIdent s2 ++ ")"
        | .Sloop (.Ssequence (.Sifthenelse e .Sskip .Sbreak) s) .Sskip =>
            "(Swhile " ++ exprFuel fuel atom printIdent e ++ " " ++ stmtFuel fuel atom printIdent s ++ ")"
        | .Sloop (.Ssequence (.Ssequence .Sskip (.Sifthenelse e .Sskip .Sbreak)) s) .Sskip =>
            "(Swhile " ++ exprFuel fuel atom printIdent e ++ " " ++ stmtFuel fuel atom printIdent s ++ ")"
        | .Sloop s1 s2 => "(Sloop " ++ stmtFuel fuel atom printIdent s1 ++ " " ++ stmtFuel fuel atom printIdent s2 ++ ")"
        | .Sbreak => "Sbreak"
        | .Scontinue => "Scontinue"
        | .Sswitch e cases => "(Sswitch " ++ exprFuel fuel atom printIdent e ++ " " ++ lblstmtsFuel fuel atom printIdent cases ++ ")"
        | .Sreturn e => "(Sreturn " ++ printOption (exprFuel fuel atom printIdent) e ++ ")"
        | .Slabel lbl s => "(Slabel " ++ printIdent lbl ++ " " ++ stmtFuel fuel atom printIdent s ++ ")"
        | .Sgoto lbl => "(Sgoto " ++ printIdent lbl ++ ")"

  private def lblstmtsFuel (fuel : Nat) (atom : Ident → String)
      (printIdent : Ident → String) :
      Clight.labeled_statements → String
    | .LSnil => "LSnil"
    | .LScons lbl s rest =>
        "(LScons " ++ printOption coqZ lbl ++ " " ++ stmtFuel fuel atom printIdent s ++ " " ++
          lblstmtsFuel fuel atom printIdent rest ++ ")"
end

def expr (atom : Ident → String) (e : Clight.expr) : String :=
  exprFuel (exprSize e + 1) atom (ident atom) e

def exprWithTemporaries (atom : Ident → String) (temporaries : TemporaryNames)
    (e : Clight.expr) : String :=
  exprFuel (exprSize e + 1) atom (identWithTemporaries atom temporaries) e

def exprList (atom : Ident → String) (es : List Clight.expr) : String :=
  exprListFuel (exprListSize es + 1) atom (ident atom) es

def stmt (atom : Ident → String) (s : Clight.statement) : String :=
  stmtFuel (stmtSize s + 1) atom (ident atom) s

def stmtWithTemporaries (atom : Ident → String) (temporaries : TemporaryNames)
    (s : Clight.statement) : String :=
  stmtFuel (stmtSize s + 1) atom (identWithTemporaries atom temporaries) s

def lblstmts (atom : Ident → String) (s : Clight.labeled_statements) : String :=
  lblstmtsFuel (lblstmtsSize s + 1) atom (ident atom) s

/-! ## Naming compiler-generated temporaries -/

def nameExpr (sourceIdentifiers : List Ident) (firstUnused : Ident)
    (temporaries : TemporaryNames) : Clight.expr → TemporaryNames
  | .Evar .. | .Econst_int .. | .Econst_float .. | .Econst_long ..
  | .Econst_single .. | .Esizeof .. | .Ealignof .. => temporaries
  | .Etempvar id _ => nameTemporary sourceIdentifiers firstUnused id temporaries
  | .Ederef e _ | .Eaddrof e _ | .Eunop _ e _ | .Ecast e _ =>
      nameExpr sourceIdentifiers firstUnused temporaries e
  | .Ebinop _ left right _ =>
      nameExpr sourceIdentifiers firstUnused
        (nameExpr sourceIdentifiers firstUnused temporaries left) right
  | .Efield e _ _ => nameExpr sourceIdentifiers firstUnused temporaries e

def nameExprList (sourceIdentifiers : List Ident) (firstUnused : Ident) :
    TemporaryNames → List Clight.expr → TemporaryNames
  | temporaries, [] => temporaries
  | temporaries, e :: rest =>
      nameExprList sourceIdentifiers firstUnused
        (nameExpr sourceIdentifiers firstUnused temporaries e) rest

mutual
  def nameStmt (sourceIdentifiers : List Ident) (firstUnused : Ident)
      (temporaries : TemporaryNames) : Clight.statement → TemporaryNames
    | .Sskip | .Sbreak | .Scontinue | .Sgoto _ => temporaries
    | .Sassign left right =>
        nameExpr sourceIdentifiers firstUnused
          (nameExpr sourceIdentifiers firstUnused temporaries left) right
    | .Sset id e =>
        nameExpr sourceIdentifiers firstUnused
          (nameTemporary sourceIdentifiers firstUnused id temporaries) e
    | .Scall result fn args =>
        nameExprList sourceIdentifiers firstUnused
          (nameExpr sourceIdentifiers firstUnused
            (nameOptionalTemporary sourceIdentifiers firstUnused temporaries result) fn) args
    | .Sbuiltin result _ _ args =>
        nameExprList sourceIdentifiers firstUnused
          (nameOptionalTemporary sourceIdentifiers firstUnused temporaries result) args
    | .Ssequence first second | .Sloop first second =>
        nameStmt sourceIdentifiers firstUnused
          (nameStmt sourceIdentifiers firstUnused temporaries first) second
    | .Sifthenelse condition yes no =>
        nameStmt sourceIdentifiers firstUnused
          (nameStmt sourceIdentifiers firstUnused
            (nameExpr sourceIdentifiers firstUnused temporaries condition) yes) no
    | .Sswitch e cases =>
        nameLblstmts sourceIdentifiers firstUnused
          (nameExpr sourceIdentifiers firstUnused temporaries e) cases
    | .Sreturn none => temporaries
    | .Sreturn (some e) => nameExpr sourceIdentifiers firstUnused temporaries e
    | .Slabel _ body => nameStmt sourceIdentifiers firstUnused temporaries body

  def nameLblstmts (sourceIdentifiers : List Ident) (firstUnused : Ident)
      (temporaries : TemporaryNames) : Clight.labeled_statements → TemporaryNames
    | .LSnil => temporaries
    | .LScons _ body rest =>
        nameLblstmts sourceIdentifiers firstUnused
          (nameStmt sourceIdentifiers firstUnused temporaries body) rest
end

def nameFunction (sourceIdentifiers : List Ident) (firstUnused : Ident)
    (temporaries : TemporaryNames) (f : Clight.function) : TemporaryNames :=
  let temporaries := f.fn_temps.foldl (fun names entry =>
    nameTemporary sourceIdentifiers firstUnused entry.1 names) temporaries
  nameStmt sourceIdentifiers firstUnused temporaries f.fn_body

def nameGlobdef (sourceIdentifiers : List Ident) (firstUnused : Ident)
    (temporaries : TemporaryNames) : Globdef Clight.fundef Ctypes.type → TemporaryNames
  | .Gfun (.Internal f) => nameFunction sourceIdentifiers firstUnused temporaries f
  | _ => temporaries

/-- Pure `ExportClight.name_program`, traversing definitions in source order. -/
def nameProgram (identifiers : List (Ident × String)) (firstUnused : Ident)
    (prog : Clight.program) : TemporaryNames :=
  let sourceIdentifiers := identifiers.map Prod.fst
  prog.prog_defs.foldl (fun names entry =>
    nameGlobdef sourceIdentifiers firstUnused names entry.2) []

/-! Source-name aliases retained for mechanical correspondence. -/

abbrev name_expr := nameExpr
abbrev name_stmt := nameStmt
abbrev name_lblstmts := nameLblstmts
abbrev name_function := nameFunction
abbrev name_globdef := nameGlobdef
abbrev name_program := nameProgram

private def printFunctionWithTemporaries (atom : Ident → String)
    (temporaries : TemporaryNames) (id : Ident) (f : Clight.function) : String :=
  let printIdent := identWithTemporaries atom temporaries
  "Definition f" ++ printIdent id ++ " := {|\n" ++
  "  fn_return := " ++ typ atom f.fn_return ++ ";\n" ++
  "  fn_callconv := " ++ callconv f.fn_callconv ++ ";\n" ++
  "  fn_params := " ++ printList (fun p => "(" ++ printIdent p.1 ++ ", " ++ typ atom p.2 ++ ")") f.fn_params ++ ";\n" ++
  "  fn_vars := " ++ printList (fun p => "(" ++ printIdent p.1 ++ ", " ++ typ atom p.2 ++ ")") f.fn_vars ++ ";\n" ++
  "  fn_temps := " ++ printList (fun p => "(" ++ printIdent p.1 ++ ", " ++ typ atom p.2 ++ ")") f.fn_temps ++ ";\n" ++
  "  fn_body := " ++ stmtWithTemporaries atom temporaries f.fn_body ++ "\n" ++
  "|}.\n\n"

def printFunction (atom : Ident → String) (id : Ident) (f : Clight.function) : String :=
  printFunctionWithTemporaries atom [] id f

private def printGlobdefWithTemporaries (atom : Ident → String)
    (temporaries : TemporaryNames)
    (id : Ident) : Globdef Clight.fundef Ctypes.type → String
  | .Gfun (.Internal f) => printFunctionWithTemporaries atom temporaries id f
  | .Gfun (.External _ _ _ _) => ""
  | .Gvar v => printVariable atom (typ atom) id v

def printGlobdef (atom : Ident → String)
    (id : Ident) (definition : Globdef Clight.fundef Ctypes.type) : String :=
  printGlobdefWithTemporaries atom [] id definition

private def printIdentGlobdefWithTemporaries (atom : Ident → String)
    (temporaries : TemporaryNames)
    : Ident × Globdef Clight.fundef Ctypes.type → String
  | (id, .Gfun (.Internal _)) =>
      let name := identWithTemporaries atom temporaries id
      "(" ++ name ++ ", Gfun(Internal f" ++ name ++ "))"
  | (id, .Gfun (.External ef args res cc)) =>
      "(" ++ identWithTemporaries atom temporaries id ++ ", Gfun(External " ++ externalFunction ef ++ " " ++
        typlist atom args ++ " " ++ typ atom res ++ " " ++ callconv cc ++ "))"
  | (id, .Gvar _) =>
      let name := identWithTemporaries atom temporaries id
      "(" ++ name ++ ", Gvar v" ++ name ++ ")"

def printIdentGlobdef (atom : Ident → String)
    (definition : Ident × Globdef Clight.fundef Ctypes.type) : String :=
  printIdentGlobdefWithTemporaries atom [] definition

def prologue : String :=
  "From Coq Require Import String List ZArith.\n" ++
  "From compcert Require Import Coqlib Integers Floats AST Ctypes Cop Clight Clightdefs.\n" ++
  "Import Clightdefs.ClightNotations.\n" ++
  "Local Open Scope Z_scope.\n" ++
  "Local Open Scope string_scope.\n" ++
  "Local Open Scope clight_scope.\n\n"

def printProgram (atom : Ident → String) (identifiers : List (Ident × String))
    (sourceFile : String) (normalized : Bool) (prog : Clight.program)
    (firstUnused : Option Ident := none) : String :=
  let temporaries := firstUnused.map (nameProgram identifiers · prog) |>.getD []
  let printIdent := identWithTemporaries atom temporaries
  prologue ++
  printGenInfo { sourceFile := sourceFile, normalized := some normalized } ++
  defineIdentifiersWithTemporaries atom identifiers temporaries ++
  (prog.prog_defs.map (fun (id, gd) =>
    printGlobdefWithTemporaries atom temporaries id gd)).foldl (· ++ ·) "" ++
  "Definition composites : list composite_definition :=\n" ++
    printList (printCompositeDefinition atom) prog.prog_types ++ ".\n\n" ++
  "Definition global_definitions : list (ident * globdef fundef type) :=\n" ++
    printList (printIdentGlobdefWithTemporaries atom temporaries) prog.prog_defs ++ ".\n\n" ++
  "Definition public_idents : list ident :=\n" ++
    printList printIdent prog.prog_public ++ ".\n\n" ++
  "Definition prog : Clight.program :=\n" ++
    "  mkprogram composites global_definitions public_idents " ++
    printIdent prog.prog_main ++ " Logic.I.\n"

/-! ## Focused contracts -/

#guard nameUnop .Oneg == "Oneg"
#guard stmt (fun _ => "x") .Sskip == "Sskip"
#guard expr (fun _ => "x") (.Econst_int (I32.repr 3) type_int32s) ==
  "(Econst_int (Int.repr 3) tint)"
#guard lblstmts (fun _ => "x") .LSnil == "LSnil"
private def temporaryGuardFunction : Clight.function :=
  { fn_return := type_int32s
    fn_callconv := cc_default
    fn_params := []
    fn_vars := []
    fn_temps := [(Pos.ofNat 128, type_int32s)]
    fn_body :=
      .Ssequence
        (.Sset (Pos.ofNat 129) (.Etempvar (Pos.ofNat 137) type_int32s))
        (.Sreturn (some (.Etempvar (Pos.ofNat 128) type_int32s))) }

private def temporaryGuardAtom (id : Ident) : String :=
  if id == Pos.ofNat 1 then "main" else "#"

#guard match Ctypes.make_program (F := Clight.function) []
    [(Pos.ofNat 1, .Gfun (.Internal temporaryGuardFunction))]
    [Pos.ofNat 1] (Pos.ofNat 1) with
  | .ok p =>
      let output := printProgram temporaryGuardAtom [(Pos.ofNat 1, "main")]
        "temps.c" false p (firstUnused := some (Pos.ofNat 128))
      output.contains
          ("Definition _t'1 : ident := 128%positive.\n" ++
           "Definition _t'10 : ident := 137%positive.\n" ++
           "Definition _t'2 : ident := 129%positive.\n") &&
        output.contains
          "fn_temps := ((_t'1, tint) :: nil);\n" &&
        output.contains
          "fn_body := (Ssequence (Sset _t'2 (Etempvar _t'10 tint)) (Sreturn (Some (Etempvar _t'1 tint))))"
  | .error _ => false

#guard match Ctypes.make_program (F := Clight.function) []
    [(Pos.ofNat 1, .Gfun (.Internal temporaryGuardFunction))]
    [Pos.ofNat 1] (Pos.ofNat 1) with
  | .ok p =>
      let output := printProgram temporaryGuardAtom [(Pos.ofNat 1, "main")]
        "temps.c" false p
      !output.contains "Definition _t'1" &&
        output.contains "fn_temps := ((128%positive, tint) :: nil);\n"
  | .error _ => false

#guard match Ctypes.make_program (F := Clight.function) [] [] [] (.xH) with
  | .ok p =>
      (printProgram (fun _ => "main") [] "unit.c" false p).endsWith
        "mkprogram composites global_definitions public_idents _main Logic.I.\n"
  | .error _ => false

end ExportClight
end LCC
