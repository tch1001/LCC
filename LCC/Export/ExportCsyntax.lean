/-
  LCC — Lean C Compiler
  Port of CompCert `export/ExportCsyntax.ml`.

  The exporter is intentionally a pure serializer: callers provide the atom
  naming function and receive the complete Coq source as a `String`.
-/
import LCC.Cfrontend.Csyntax
import LCC.Export.Csyntaxdefs
import LCC.Export.ExportBase
import LCC.Export.ExportCtypes

namespace LCC
namespace ExportCsyntax

open Ctypes Cop Csyntax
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

def nameIncrOrDecr : incr_or_decr → String
  | .Incr => "Incr"
  | .Decr => "Decr"

mutual
  private def exprSize : Csyntax.expr → Nat
    | .Eval _ _ | .Evar _ _ | .Esizeof _ _ | .Ealignof _ _ | .Eloc _ _ _ _ => 1
    | .Efield e _ _ | .Evalof e _ | .Ederef e _ | .Eaddrof e _
    | .Eunop _ e _ | .Ecast e _ | .Epostincr _ e _ | .Eparen e _ _ => 1 + exprSize e
    | .Ebinop _ e₁ e₂ _ | .Eseqand e₁ e₂ _ | .Eseqor e₁ e₂ _
    | .Eassign e₁ e₂ _ | .Eassignop _ e₁ e₂ _ _ | .Ecomma e₁ e₂ _ =>
        1 + exprSize e₁ + exprSize e₂
    | .Econdition e₁ e₂ e₃ _ => 1 + exprSize e₁ + exprSize e₂ + exprSize e₃
    | .Ecall e args _ => 1 + exprSize e + exprlistSize args
    | .Ebuiltin _ _ args _ => 1 + exprlistSize args

  private def exprlistSize : Csyntax.exprlist → Nat
    | .Enil => 1
    | .Econs e rest => 1 + exprSize e + exprlistSize rest

  private def statementSize : Csyntax.statement → Nat
    | .Sskip | .Sbreak | .Scontinue | .Sgoto _ => 1
    | .Sdo e | .Sreturn (some e) => 1 + exprSize e
    | .Sreturn none => 1
    | .Ssequence s₁ s₂ => 1 + statementSize s₁ + statementSize s₂
    | .Sifthenelse e s₁ s₂ => 1 + exprSize e + statementSize s₁ + statementSize s₂
    | .Swhile e s | .Sdowhile e s => 1 + exprSize e + statementSize s
    | .Sfor s₁ e s₂ s₃ => 1 + statementSize s₁ + exprSize e + statementSize s₂ + statementSize s₃
    | .Sswitch e cases => 1 + exprSize e + labeledStatementsSize cases
    | .Slabel _ s => 1 + statementSize s

  private def labeledStatementsSize : Csyntax.labeled_statements → Nat
    | .LSnil => 1
    | .LScons _ s rest => 1 + statementSize s + labeledStatementsSize rest
end

mutual
  private def exprFuel (fuel : Nat) (atom : Ident → String) (e : Csyntax.expr) : String :=
    match fuel with
    | 0 => "<csyntax-expression-depth-exhausted>"
    | fuel + 1 =>
        match e with
        | .Eval v t => "(Eval " ++ val v ++ " " ++ typ atom t ++ ")"
        | .Evar id t => "(Evar " ++ ident atom id ++ " " ++ typ atom t ++ ")"
        | .Efield a f t => "(Efield " ++ exprFuel fuel atom a ++ " " ++ ident atom f ++ " " ++ typ atom t ++ ")"
        | .Evalof l t => "(Evalof " ++ exprFuel fuel atom l ++ " " ++ typ atom t ++ ")"
        | .Ederef a t => "(Ederef " ++ exprFuel fuel atom a ++ " " ++ typ atom t ++ ")"
        | .Eaddrof a t => "(Eaddrof " ++ exprFuel fuel atom a ++ " " ++ typ atom t ++ ")"
        | .Eunop op a t => "(Eunop " ++ nameUnop op ++ " " ++ exprFuel fuel atom a ++ " " ++ typ atom t ++ ")"
        | .Ebinop op a1 a2 t =>
            "(Ebinop " ++ nameBinop op ++ " " ++ exprFuel fuel atom a1 ++ " " ++
              exprFuel fuel atom a2 ++ " " ++ typ atom t ++ ")"
        | .Ecast a t => "(Ecast " ++ exprFuel fuel atom a ++ " " ++ typ atom t ++ ")"
        | .Eseqand a1 a2 t => "(Eseqand " ++ exprFuel fuel atom a1 ++ " " ++ exprFuel fuel atom a2 ++ " " ++ typ atom t ++ ")"
        | .Eseqor a1 a2 t => "(Eseqor " ++ exprFuel fuel atom a1 ++ " " ++ exprFuel fuel atom a2 ++ " " ++ typ atom t ++ ")"
        | .Econdition a1 a2 a3 t =>
            "(Econdition " ++ exprFuel fuel atom a1 ++ " " ++ exprFuel fuel atom a2 ++ " " ++
              exprFuel fuel atom a3 ++ " " ++ typ atom t ++ ")"
        | .Esizeof t1 t => "(Esizeof " ++ typ atom t1 ++ " " ++ typ atom t ++ ")"
        | .Ealignof t1 t => "(Ealignof " ++ typ atom t1 ++ " " ++ typ atom t ++ ")"
        | .Eassign l r t => "(Eassign " ++ exprFuel fuel atom l ++ " " ++ exprFuel fuel atom r ++ " " ++ typ atom t ++ ")"
        | .Eassignop op l r tr t =>
            "(Eassignop " ++ nameBinop op ++ " " ++ exprFuel fuel atom l ++ " " ++
              exprFuel fuel atom r ++ " " ++ typ atom tr ++ " " ++ typ atom t ++ ")"
        | .Epostincr id l t => "(Epostincr " ++ nameIncrOrDecr id ++ " " ++ exprFuel fuel atom l ++ " " ++ typ atom t ++ ")"
        | .Ecomma a1 a2 t => "(Ecomma " ++ exprFuel fuel atom a1 ++ " " ++ exprFuel fuel atom a2 ++ " " ++ typ atom t ++ ")"
        | .Ecall r args t => "(Ecall " ++ exprFuel fuel atom r ++ " " ++ exprlistFuel fuel atom args ++ " " ++ typ atom t ++ ")"
        | .Ebuiltin ef tys args t =>
            "(Ebuiltin " ++ externalFunction ef ++ " " ++ typlist atom tys ++ " " ++
              exprlistFuel fuel atom args ++ " " ++ typ atom t ++ ")"
        | .Eloc b ofs bf t =>
            "(Eloc " ++ positive b ++ " " ++ coqptrofs ofs ++ " " ++ bitfield bf ++
              " " ++ typ atom t ++ ")"
        | .Eparen r tc t => "(Eparen " ++ exprFuel fuel atom r ++ " " ++ typ atom tc ++ " " ++ typ atom t ++ ")"

  private def exprlistFuel (fuel : Nat) (atom : Ident → String) : Csyntax.exprlist → String
    | .Enil => "Enil"
    | .Econs r rl => "(Econs " ++ exprFuel fuel atom r ++ " " ++ exprlistFuel fuel atom rl ++ ")"

  private def statementFuel (fuel : Nat) (atom : Ident → String) (s : Csyntax.statement) : String :=
    match fuel with
    | 0 => "<csyntax-statement-depth-exhausted>"
    | fuel + 1 =>
        match s with
        | .Sskip => "Sskip"
        | .Sdo e => "(Sdo " ++ exprFuel fuel atom e ++ ")"
        | .Ssequence s1 s2 => "(Ssequence " ++ statementFuel fuel atom s1 ++ " " ++ statementFuel fuel atom s2 ++ ")"
        | .Sifthenelse e s1 s2 =>
            "(Sifthenelse " ++ exprFuel fuel atom e ++ " " ++ statementFuel fuel atom s1 ++ " " ++ statementFuel fuel atom s2 ++ ")"
        | .Swhile e s => "(Swhile " ++ exprFuel fuel atom e ++ " " ++ statementFuel fuel atom s ++ ")"
        | .Sdowhile e s => "(Sdowhile " ++ exprFuel fuel atom e ++ " " ++ statementFuel fuel atom s ++ ")"
        | .Sfor s1 e s2 s3 =>
            "(Sfor " ++ statementFuel fuel atom s1 ++ " " ++ exprFuel fuel atom e ++ " " ++
              statementFuel fuel atom s2 ++ " " ++ statementFuel fuel atom s3 ++ ")"
        | .Sbreak => "Sbreak"
        | .Scontinue => "Scontinue"
        | .Sreturn e => "(Sreturn " ++ printOption (exprFuel fuel atom) e ++ ")"
        | .Sswitch e cases => "(Sswitch " ++ exprFuel fuel atom e ++ " " ++ labeledStatementsFuel fuel atom cases ++ ")"
        | .Slabel lbl s => "(Slabel " ++ ident atom lbl ++ " " ++ statementFuel fuel atom s ++ ")"
        | .Sgoto lbl => "(Sgoto " ++ ident atom lbl ++ ")"

  private def labeledStatementsFuel (fuel : Nat) (atom : Ident → String) :
      Csyntax.labeled_statements → String
    | .LSnil => "LSnil"
    | .LScons lbl s rest =>
        "(LScons " ++ printOption coqZ lbl ++ " " ++ statementFuel fuel atom s ++ " " ++
          labeledStatementsFuel fuel atom rest ++ ")"
end

def expr (atom : Ident → String) (e : Csyntax.expr) : String :=
  exprFuel (exprSize e + 1) atom e

def exprlist (atom : Ident → String) (e : Csyntax.exprlist) : String :=
  exprlistFuel (exprlistSize e + 1) atom e

def statement (atom : Ident → String) (s : Csyntax.statement) : String :=
  statementFuel (statementSize s + 1) atom s

def labeledStatements (atom : Ident → String) (s : Csyntax.labeled_statements) : String :=
  labeledStatementsFuel (labeledStatementsSize s + 1) atom s

def printFunction (atom : Ident → String) (id : Ident) (f : Csyntax.function) : String :=
  "Definition f" ++ ident atom id ++ " := {|\n" ++
  "  fn_return := " ++ typ atom f.fn_return ++ ";\n" ++
  "  fn_callconv := " ++ callconv f.fn_callconv ++ ";\n" ++
  "  fn_params := " ++ printList (fun p => "(" ++ ident atom p.1 ++ ", " ++ typ atom p.2 ++ ")") f.fn_params ++ ";\n" ++
  "  fn_vars := " ++ printList (fun p => "(" ++ ident atom p.1 ++ ", " ++ typ atom p.2 ++ ")") f.fn_vars ++ ";\n" ++
  "  fn_body := " ++ statement atom f.fn_body ++ "\n" ++
  "|}.\n\n"

def printGlobdef (atom : Ident → String)
    (id : Ident) : Globdef Csyntax.fundef Ctypes.type → String
  | .Gfun (.Internal f) => printFunction atom id f
  | .Gfun (.External _ _ _ _) => ""
  | .Gvar v => printVariable atom (typ atom) id v

def printIdentGlobdef (atom : Ident → String)
    : Ident × Globdef Csyntax.fundef Ctypes.type → String
  | (id, .Gfun (.Internal _)) => "(" ++ ident atom id ++ ", Gfun(Internal f" ++ ident atom id ++ "))"
  | (id, .Gfun (.External ef args res cc)) =>
      "(" ++ ident atom id ++ ", Gfun(External " ++ externalFunction ef ++ " " ++
        typlist atom args ++ " " ++ typ atom res ++ " " ++ callconv cc ++ "))"
  | (id, .Gvar _) => "(" ++ ident atom id ++ ", Gvar v" ++ ident atom id ++ ")"

def prologue : String :=
  "From Coq Require Import String List ZArith.\n" ++
  "From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Csyntax Csyntaxdefs.\n" ++
  "Import Csyntaxdefs.CsyntaxNotations.\n" ++
  "Local Open Scope Z_scope.\n" ++
  "Local Open Scope string_scope.\n" ++
  "Local Open Scope csyntax_scope.\n\n"

def printProgram (atom : Ident → String) (identifiers : List (Ident × String))
    (sourceFile : String) (prog : Csyntax.program) : String :=
  prologue ++
  printGenInfo { sourceFile := sourceFile } ++
  defineIdentifiers atom identifiers ++
  (prog.prog_defs.map (fun (id, gd) => printGlobdef atom id gd)).foldl (· ++ ·) "" ++
  "Definition composites : list composite_definition :=\n" ++
    printList (printCompositeDefinition atom) prog.prog_types ++ ".\n\n" ++
  "Definition global_definitions : list (ident * globdef fundef type) :=\n" ++
    printList (printIdentGlobdef atom) prog.prog_defs ++ ".\n\n" ++
  "Definition public_idents : list ident :=\n" ++
    (printList (ident atom) prog.prog_public) ++ ".\n\n" ++
  "Definition prog : Csyntax.program :=\n" ++
    "  mkprogram composites global_definitions public_idents " ++
    ident atom prog.prog_main ++ " Logic.I.\n"

/-! ## Focused contracts -/

#guard nameUnop .Oabsfloat == "Oabsfloat"
#guard nameBinop .One == "One"
#guard expr (fun _ => "x") (.Eval (.Vint (I32.repr 1)) type_int32s) ==
  "(Eval (Vint (Int.repr 1)) tint)"
#guard labeledStatements (fun _ => "x") .LSnil == "LSnil"
#guard match Ctypes.make_program (F := Csyntax.function) [] [] [] (.xH) with
  | .ok p =>
      (printProgram (fun _ => "main") [] "unit.c" p).endsWith
        "mkprogram composites global_definitions public_idents _main Logic.I.\n"
  | .error _ => false

end ExportCsyntax
end LCC
