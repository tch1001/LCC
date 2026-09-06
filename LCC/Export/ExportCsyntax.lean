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
  partial def expr (atom : Ident → String) : Csyntax.expr → String
    | .Eval v t => "(Eval " ++ val v ++ " " ++ typ atom t ++ ")"
    | .Evar id t => "(Evar " ++ ident atom id ++ " " ++ typ atom t ++ ")"
    | .Efield a f t => "(Efield " ++ expr atom a ++ " " ++ ident atom f ++ " " ++ typ atom t ++ ")"
    | .Evalof l t => "(Evalof " ++ expr atom l ++ " " ++ typ atom t ++ ")"
    | .Ederef a t => "(Ederef " ++ expr atom a ++ " " ++ typ atom t ++ ")"
    | .Eaddrof a t => "(Eaddrof " ++ expr atom a ++ " " ++ typ atom t ++ ")"
    | .Eunop op a t => "(Eunop " ++ nameUnop op ++ " " ++ expr atom a ++ " " ++ typ atom t ++ ")"
    | .Ebinop op a1 a2 t =>
        "(Ebinop " ++ nameBinop op ++ " " ++ expr atom a1 ++ " " ++
          expr atom a2 ++ " " ++ typ atom t ++ ")"
    | .Ecast a t => "(Ecast " ++ expr atom a ++ " " ++ typ atom t ++ ")"
    | .Eseqand a1 a2 t => "(Eseqand " ++ expr atom a1 ++ " " ++ expr atom a2 ++ " " ++ typ atom t ++ ")"
    | .Eseqor a1 a2 t => "(Eseqor " ++ expr atom a1 ++ " " ++ expr atom a2 ++ " " ++ typ atom t ++ ")"
    | .Econdition a1 a2 a3 t =>
        "(Econdition " ++ expr atom a1 ++ " " ++ expr atom a2 ++ " " ++
          expr atom a3 ++ " " ++ typ atom t ++ ")"
    | .Esizeof t1 t => "(Esizeof " ++ typ atom t1 ++ " " ++ typ atom t ++ ")"
    | .Ealignof t1 t => "(Ealignof " ++ typ atom t1 ++ " " ++ typ atom t ++ ")"
    | .Eassign l r t => "(Eassign " ++ expr atom l ++ " " ++ expr atom r ++ " " ++ typ atom t ++ ")"
    | .Eassignop op l r tr t =>
        "(Eassignop " ++ nameBinop op ++ " " ++ expr atom l ++ " " ++
          expr atom r ++ " " ++ typ atom tr ++ " " ++ typ atom t ++ ")"
    | .Epostincr id l t => "(Epostincr " ++ nameIncrOrDecr id ++ " " ++ expr atom l ++ " " ++ typ atom t ++ ")"
    | .Ecomma a1 a2 t => "(Ecomma " ++ expr atom a1 ++ " " ++ expr atom a2 ++ " " ++ typ atom t ++ ")"
    | .Ecall r args t => "(Ecall " ++ expr atom r ++ " " ++ exprlist atom args ++ " " ++ typ atom t ++ ")"
    | .Ebuiltin ef tys args t =>
        "(Ebuiltin " ++ externalFunction ef ++ " " ++ typlist atom tys ++ " " ++
          exprlist atom args ++ " " ++ typ atom t ++ ")"
    | .Eloc b ofs bf t =>
        "(Eloc " ++ positive b ++ " " ++ coqptrofs ofs ++ " " ++ bitfield bf ++
          " " ++ typ atom t ++ ")"
    | .Eparen r tc t => "(Eparen " ++ expr atom r ++ " " ++ typ atom tc ++ " " ++ typ atom t ++ ")"

  partial def exprlist (atom : Ident → String) : Csyntax.exprlist → String
    | .Enil => "Enil"
    | .Econs r rl => "(Econs " ++ expr atom r ++ " " ++ exprlist atom rl ++ ")"

  partial def statement (atom : Ident → String) : Csyntax.statement → String
    | .Sskip => "Sskip"
    | .Sdo e => "(Sdo " ++ expr atom e ++ ")"
    | .Ssequence s1 s2 => "(Ssequence " ++ statement atom s1 ++ " " ++ statement atom s2 ++ ")"
    | .Sifthenelse e s1 s2 =>
        "(Sifthenelse " ++ expr atom e ++ " " ++ statement atom s1 ++ " " ++ statement atom s2 ++ ")"
    | .Swhile e s => "(Swhile " ++ expr atom e ++ " " ++ statement atom s ++ ")"
    | .Sdowhile e s => "(Sdowhile " ++ expr atom e ++ " " ++ statement atom s ++ ")"
    | .Sfor s1 e s2 s3 =>
        "(Sfor " ++ statement atom s1 ++ " " ++ expr atom e ++ " " ++
          statement atom s2 ++ " " ++ statement atom s3 ++ ")"
    | .Sbreak => "Sbreak"
    | .Scontinue => "Scontinue"
    | .Sreturn e => "(Sreturn " ++ printOption (expr atom) e ++ ")"
    | .Sswitch e cases => "(Sswitch " ++ expr atom e ++ " " ++ labeledStatements atom cases ++ ")"
    | .Slabel lbl s => "(Slabel " ++ ident atom lbl ++ " " ++ statement atom s ++ ")"
    | .Sgoto lbl => "(Sgoto " ++ ident atom lbl ++ ")"

  partial def labeledStatements (atom : Ident → String) : Csyntax.labeled_statements → String
    | .LSnil => "LSnil"
    | .LScons lbl s rest =>
        "(LScons " ++ printOption coqZ lbl ++ " " ++ statement atom s ++ " " ++
          labeledStatements atom rest ++ ")"
end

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
    ident atom prog.prog_main ++ ".\n"

/-! ## Focused contracts -/

#guard nameUnop .Oabsfloat == "Oabsfloat"
#guard nameBinop .One == "One"
#guard expr (fun _ => "x") (.Eval (.Vint (I32.repr 1)) type_int32s) ==
  "(Eval (Vint (Int.repr 1)) tint)"
#guard labeledStatements (fun _ => "x") .LSnil == "LSnil"

end ExportCsyntax
end LCC
