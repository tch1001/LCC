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
  private def exprFuel (fuel : Nat) (atom : Ident → String) (e : Clight.expr) : String :=
    match fuel with
    | 0 => "<clight-expression-depth-exhausted>"
    | fuel + 1 =>
        match e with
        | .Evar id t => "(Evar " ++ ident atom id ++ " " ++ typ atom t ++ ")"
        | .Etempvar id t => "(Etempvar " ++ ident atom id ++ " " ++ typ atom t ++ ")"
        | .Ederef a t => "(Ederef " ++ exprFuel fuel atom a ++ " " ++ typ atom t ++ ")"
        | .Efield a f t => "(Efield " ++ exprFuel fuel atom a ++ " " ++ ident atom f ++ " " ++ typ atom t ++ ")"
        | .Econst_int n t => "(Econst_int " ++ coqint n ++ " " ++ typ atom t ++ ")"
        | .Econst_float n t => "(Econst_float " ++ coqfloat n ++ " " ++ typ atom t ++ ")"
        | .Econst_long n t => "(Econst_long " ++ coqint64 n ++ " " ++ typ atom t ++ ")"
        | .Econst_single n t => "(Econst_single " ++ coqsingle n ++ " " ++ typ atom t ++ ")"
        | .Eunop op a t => "(Eunop " ++ nameUnop op ++ " " ++ exprFuel fuel atom a ++ " " ++ typ atom t ++ ")"
        | .Eaddrof a t => "(Eaddrof " ++ exprFuel fuel atom a ++ " " ++ typ atom t ++ ")"
        | .Ebinop op a1 a2 t =>
            "(Ebinop " ++ nameBinop op ++ " " ++ exprFuel fuel atom a1 ++ " " ++ exprFuel fuel atom a2 ++
              " " ++ typ atom t ++ ")"
        | .Ecast a t => "(Ecast " ++ exprFuel fuel atom a ++ " " ++ typ atom t ++ ")"
        | .Esizeof t1 t => "(Esizeof " ++ typ atom t1 ++ " " ++ typ atom t ++ ")"
        | .Ealignof t1 t => "(Ealignof " ++ typ atom t1 ++ " " ++ typ atom t ++ ")"

  private def exprListFuel (fuel : Nat) (atom : Ident → String) : List Clight.expr → String
    | [] => "nil"
    | es => "(" ++ join " :: " (es.map (exprFuel fuel atom)) ++ " :: nil)"

  private def stmtFuel (fuel : Nat) (atom : Ident → String) (s : Clight.statement) : String :=
    match fuel with
    | 0 => "<clight-statement-depth-exhausted>"
    | fuel + 1 =>
        match s with
        | .Sskip => "Sskip"
        | .Sassign e1 e2 => "(Sassign " ++ exprFuel fuel atom e1 ++ " " ++ exprFuel fuel atom e2 ++ ")"
        | .Sset id e => "(Sset " ++ ident atom id ++ " " ++ exprFuel fuel atom e ++ ")"
        | .Scall id e args =>
            "(Scall " ++ printOption (ident atom) id ++ " " ++ exprFuel fuel atom e ++ " " ++
              exprListFuel fuel atom args ++ ")"
        | .Sbuiltin id ef tys args =>
            "(Sbuiltin " ++ printOption (ident atom) id ++ " " ++ externalFunction ef ++ " " ++
              typlist atom tys ++ " " ++ exprListFuel fuel atom args ++ ")"
        | .Ssequence .Sskip s2 => stmtFuel fuel atom s2
        | .Ssequence s1 .Sskip => stmtFuel fuel atom s1
        | .Ssequence s1 s2 => "(Ssequence " ++ stmtFuel fuel atom s1 ++ " " ++ stmtFuel fuel atom s2 ++ ")"
        | .Sifthenelse e s1 s2 =>
            "(Sifthenelse " ++ exprFuel fuel atom e ++ " " ++ stmtFuel fuel atom s1 ++ " " ++ stmtFuel fuel atom s2 ++ ")"
        | .Sloop (.Ssequence (.Sifthenelse e .Sskip .Sbreak) s) .Sskip =>
            "(Swhile " ++ exprFuel fuel atom e ++ " " ++ stmtFuel fuel atom s ++ ")"
        | .Sloop (.Ssequence (.Ssequence .Sskip (.Sifthenelse e .Sskip .Sbreak)) s) .Sskip =>
            "(Swhile " ++ exprFuel fuel atom e ++ " " ++ stmtFuel fuel atom s ++ ")"
        | .Sloop s1 s2 => "(Sloop " ++ stmtFuel fuel atom s1 ++ " " ++ stmtFuel fuel atom s2 ++ ")"
        | .Sbreak => "Sbreak"
        | .Scontinue => "Scontinue"
        | .Sswitch e cases => "(Sswitch " ++ exprFuel fuel atom e ++ " " ++ lblstmtsFuel fuel atom cases ++ ")"
        | .Sreturn e => "(Sreturn " ++ printOption (exprFuel fuel atom) e ++ ")"
        | .Slabel lbl s => "(Slabel " ++ ident atom lbl ++ " " ++ stmtFuel fuel atom s ++ ")"
        | .Sgoto lbl => "(Sgoto " ++ ident atom lbl ++ ")"

  private def lblstmtsFuel (fuel : Nat) (atom : Ident → String) :
      Clight.labeled_statements → String
    | .LSnil => "LSnil"
    | .LScons lbl s rest =>
        "(LScons " ++ printOption coqZ lbl ++ " " ++ stmtFuel fuel atom s ++ " " ++
          lblstmtsFuel fuel atom rest ++ ")"
end

def expr (atom : Ident → String) (e : Clight.expr) : String :=
  exprFuel (exprSize e + 1) atom e

def exprList (atom : Ident → String) (es : List Clight.expr) : String :=
  exprListFuel (exprListSize es + 1) atom es

def stmt (atom : Ident → String) (s : Clight.statement) : String :=
  stmtFuel (stmtSize s + 1) atom s

def lblstmts (atom : Ident → String) (s : Clight.labeled_statements) : String :=
  lblstmtsFuel (lblstmtsSize s + 1) atom s

def printFunction (atom : Ident → String) (id : Ident) (f : Clight.function) : String :=
  "Definition f" ++ ident atom id ++ " := {|\n" ++
  "  fn_return := " ++ typ atom f.fn_return ++ ";\n" ++
  "  fn_callconv := " ++ callconv f.fn_callconv ++ ";\n" ++
  "  fn_params := " ++ printList (fun p => "(" ++ ident atom p.1 ++ ", " ++ typ atom p.2 ++ ")") f.fn_params ++ ";\n" ++
  "  fn_vars := " ++ printList (fun p => "(" ++ ident atom p.1 ++ ", " ++ typ atom p.2 ++ ")") f.fn_vars ++ ";\n" ++
  "  fn_temps := " ++ printList (fun p => "(" ++ ident atom p.1 ++ ", " ++ typ atom p.2 ++ ")") f.fn_temps ++ ";\n" ++
  "  fn_body := " ++ stmt atom f.fn_body ++ "\n" ++
  "|}.\n\n"

def printGlobdef (atom : Ident → String)
    (id : Ident) : Globdef Clight.fundef Ctypes.type → String
  | .Gfun (.Internal f) => printFunction atom id f
  | .Gfun (.External _ _ _ _) => ""
  | .Gvar v => printVariable atom (typ atom) id v

def printIdentGlobdef (atom : Ident → String)
    : Ident × Globdef Clight.fundef Ctypes.type → String
  | (id, .Gfun (.Internal _)) => "(" ++ ident atom id ++ ", Gfun(Internal f" ++ ident atom id ++ "))"
  | (id, .Gfun (.External ef args res cc)) =>
      "(" ++ ident atom id ++ ", Gfun(External " ++ externalFunction ef ++ " " ++
        typlist atom args ++ " " ++ typ atom res ++ " " ++ callconv cc ++ "))"
  | (id, .Gvar _) => "(" ++ ident atom id ++ ", Gvar v" ++ ident atom id ++ ")"

def prologue : String :=
  "From Coq Require Import String List ZArith.\n" ++
  "From compcert Require Import Coqlib Integers Floats AST Ctypes Cop Clight Clightdefs.\n" ++
  "Import Clightdefs.ClightNotations.\n" ++
  "Local Open Scope Z_scope.\n" ++
  "Local Open Scope string_scope.\n" ++
  "Local Open Scope clight_scope.\n\n"

def printProgram (atom : Ident → String) (identifiers : List (Ident × String))
    (sourceFile : String) (normalized : Bool) (prog : Clight.program) : String :=
  prologue ++
  printGenInfo { sourceFile := sourceFile, normalized := some normalized } ++
  defineIdentifiers atom identifiers ++
  (prog.prog_defs.map (fun (id, gd) => printGlobdef atom id gd)).foldl (· ++ ·) "" ++
  "Definition composites : list composite_definition :=\n" ++
    printList (printCompositeDefinition atom) prog.prog_types ++ ".\n\n" ++
  "Definition global_definitions : list (ident * globdef fundef type) :=\n" ++
    printList (printIdentGlobdef atom) prog.prog_defs ++ ".\n\n" ++
  "Definition public_idents : list ident :=\n" ++
    printList (ident atom) prog.prog_public ++ ".\n\n" ++
  "Definition prog : Clight.program :=\n" ++
    "  mkprogram composites global_definitions public_idents " ++
    ident atom prog.prog_main ++ " Logic.I.\n"

/-! ## Focused contracts -/

#guard nameUnop .Oneg == "Oneg"
#guard stmt (fun _ => "x") .Sskip == "Sskip"
#guard expr (fun _ => "x") (.Econst_int (I32.repr 3) type_int32s) ==
  "(Econst_int (Int.repr 3) tint)"
#guard lblstmts (fun _ => "x") .LSnil == "LSnil"
#guard match Ctypes.make_program (F := Clight.function) [] [] [] (.xH) with
  | .ok p =>
      (printProgram (fun _ => "main") [] "unit.c" false p).endsWith
        "mkprogram composites global_definitions public_idents _main Logic.I.\n"
  | .error _ => false

end ExportClight
end LCC
