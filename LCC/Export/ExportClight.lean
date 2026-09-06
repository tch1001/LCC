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
  partial def expr (atom : Ident → String) : Clight.expr → String
    | .Evar id t => "(Evar " ++ ident atom id ++ " " ++ typ atom t ++ ")"
    | .Etempvar id t => "(Etempvar " ++ ident atom id ++ " " ++ typ atom t ++ ")"
    | .Ederef a t => "(Ederef " ++ expr atom a ++ " " ++ typ atom t ++ ")"
    | .Efield a f t => "(Efield " ++ expr atom a ++ " " ++ ident atom f ++ " " ++ typ atom t ++ ")"
    | .Econst_int n t => "(Econst_int " ++ coqint n ++ " " ++ typ atom t ++ ")"
    | .Econst_float n t => "(Econst_float " ++ coqfloat n ++ " " ++ typ atom t ++ ")"
    | .Econst_long n t => "(Econst_long " ++ coqint64 n ++ " " ++ typ atom t ++ ")"
    | .Econst_single n t => "(Econst_single " ++ coqsingle n ++ " " ++ typ atom t ++ ")"
    | .Eunop op a t => "(Eunop " ++ nameUnop op ++ " " ++ expr atom a ++ " " ++ typ atom t ++ ")"
    | .Eaddrof a t => "(Eaddrof " ++ expr atom a ++ " " ++ typ atom t ++ ")"
    | .Ebinop op a1 a2 t =>
        "(Ebinop " ++ nameBinop op ++ " " ++ expr atom a1 ++ " " ++ expr atom a2 ++
          " " ++ typ atom t ++ ")"
    | .Ecast a t => "(Ecast " ++ expr atom a ++ " " ++ typ atom t ++ ")"
    | .Esizeof t1 t => "(Esizeof " ++ typ atom t1 ++ " " ++ typ atom t ++ ")"
    | .Ealignof t1 t => "(Ealignof " ++ typ atom t1 ++ " " ++ typ atom t ++ ")"

  partial def exprList (atom : Ident → String) (es : List Clight.expr) : String :=
    printList (expr atom) es

  partial def stmt (atom : Ident → String) : Clight.statement → String
    | .Sskip => "Sskip"
    | .Sassign e1 e2 => "(Sassign " ++ expr atom e1 ++ " " ++ expr atom e2 ++ ")"
    | .Sset id e => "(Sset " ++ ident atom id ++ " " ++ expr atom e ++ ")"
    | .Scall id e args =>
        "(Scall " ++ printOption (ident atom) id ++ " " ++ expr atom e ++ " " ++
          exprList atom args ++ ")"
    | .Sbuiltin id ef tys args =>
        "(Sbuiltin " ++ printOption (ident atom) id ++ " " ++ externalFunction ef ++ " " ++
          typlist atom tys ++ " " ++ exprList atom args ++ ")"
    | .Ssequence .Sskip s2 => stmt atom s2
    | .Ssequence s1 .Sskip => stmt atom s1
    | .Ssequence s1 s2 => "(Ssequence " ++ stmt atom s1 ++ " " ++ stmt atom s2 ++ ")"
    | .Sifthenelse e s1 s2 =>
        "(Sifthenelse " ++ expr atom e ++ " " ++ stmt atom s1 ++ " " ++ stmt atom s2 ++ ")"
    | .Sloop (.Ssequence (.Sifthenelse e .Sskip .Sbreak) s) .Sskip =>
        "(Swhile " ++ expr atom e ++ " " ++ stmt atom s ++ ")"
    | .Sloop (.Ssequence (.Ssequence .Sskip (.Sifthenelse e .Sskip .Sbreak)) s) .Sskip =>
        "(Swhile " ++ expr atom e ++ " " ++ stmt atom s ++ ")"
    | .Sloop s1 s2 => "(Sloop " ++ stmt atom s1 ++ " " ++ stmt atom s2 ++ ")"
    | .Sbreak => "Sbreak"
    | .Scontinue => "Scontinue"
    | .Sswitch e cases => "(Sswitch " ++ expr atom e ++ " " ++ lblstmts atom cases ++ ")"
    | .Sreturn e => "(Sreturn " ++ printOption (expr atom) e ++ ")"
    | .Slabel lbl s => "(Slabel " ++ ident atom lbl ++ " " ++ stmt atom s ++ ")"
    | .Sgoto lbl => "(Sgoto " ++ ident atom lbl ++ ")"

  partial def lblstmts (atom : Ident → String) : Clight.labeled_statements → String
    | .LSnil => "LSnil"
    | .LScons lbl s rest =>
        "(LScons " ++ printOption coqZ lbl ++ " " ++ stmt atom s ++ " " ++
          lblstmts atom rest ++ ")"
end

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
    ident atom prog.prog_main ++ ".\n"

/-! ## Focused contracts -/

#guard nameUnop .Oneg == "Oneg"
#guard stmt (fun _ => "x") .Sskip == "Sskip"
#guard expr (fun _ => "x") (.Econst_int (I32.repr 3) type_int32s) ==
  "(Econst_int (Int.repr 3) tint)"
#guard lblstmts (fun _ => "x") .LSnil == "LSnil"

end ExportClight
end LCC
