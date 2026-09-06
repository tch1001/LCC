/-
  LCC — Lean C Compiler
  Port of CompCert `export/ExportCtypes.ml`.
-/
import LCC.Cfrontend.Ctypes
import LCC.Export.ExportBase

namespace LCC
namespace ExportCtypes

open Ctypes
open ExportBase

def printAttribute (a : Ctypes.attr) : String :=
  if a = noattr then "noattr"
  else "{| attr_volatile := " ++ toString a.attr_volatile ++
    "; attr_alignas := " ++ printOption coqN a.attr_alignas ++ " |}"

def intsize : Ctypes.intsize → String
  | .I8 => "I8"
  | .I16 => "I16"
  | .I32 => "I32"
  | .IBool => "IBool"

def signedness : Ctypes.signedness → String
  | .Signed => "Signed"
  | .Unsigned => "Unsigned"

mutual
  partial def typ (atom : Ident → String) (t : Ctypes.type) : String :=
    match attr_of_type t with
    | { attr_volatile := false, attr_alignas := none } => rtyp atom t
    | { attr_volatile := true, attr_alignas := none } => "(tvolatile " ++ rtyp atom t ++ ")"
    | { attr_volatile := false, attr_alignas := some n } =>
        "(talignas " ++ coqN n ++ " " ++ rtyp atom t ++ ")"
    | { attr_volatile := true, attr_alignas := some n } =>
        "(tvolatile_alignas " ++ coqN n ++ " " ++ rtyp atom t ++ ")"

  partial def rtyp (atom : Ident → String) : Ctypes.type → String
    | .Tvoid => "tvoid"
    | .Tint sz sg _ =>
        match sz, sg with
        | .I8, .Signed => "tschar"
        | .I8, .Unsigned => "tuchar"
        | .I16, .Signed => "tshort"
        | .I16, .Unsigned => "tushort"
        | .I32, .Signed => "tint"
        | .I32, .Unsigned => "tuint"
        | .IBool, _ => "tbool"
    | .Tlong sg _ => if sg = .Signed then "tlong" else "tulong"
    | .Tfloat sz _ => if sz = .F32 then "tfloat" else "tdouble"
    | .Tpointer t _ => "(tptr " ++ typ atom t ++ ")"
    | .Tarray t sz _ => "(tarray " ++ typ atom t ++ " " ++ coqZ sz ++ ")"
    | .Tfunction args res cc =>
        "(Tfunction " ++ typlist atom args ++ " " ++ typ atom res ++ " " ++
          callconv cc ++ ")"
    | .Tstruct id _ => "(Tstruct " ++ positive id ++ " noattr)"
    | .Tunion id _ => "(Tunion " ++ positive id ++ " noattr)"

  partial def typlist (atom : Ident → String) : List Ctypes.type → String
    | [] => "nil"
    | ts => printList (typ atom) ts
end

def bitfield : Ctypes.bitfield → String
  | .Full => "Full"
  | .Bits sz sg pos width =>
      "(Bits " ++ intsize sz ++ " " ++ signedness sg ++ " " ++
        coqZ pos ++ " " ++ coqZ width ++ ")"

def printMember (atom : Ident → String) : Ctypes.member → String
  | .Member_plain id ty => "(Member_plain " ++ positive id ++ " " ++ typ atom ty ++ ")"
  | .Member_bitfield id sz sg a width padding =>
      "(Member_bitfield " ++ positive id ++ " " ++ intsize sz ++ " " ++
        signedness sg ++ " " ++ printAttribute a ++ " " ++ coqZ width ++ " " ++
        toString padding ++ ")"

def printCompositeDefinition (atom : Ident → String)
    : Ctypes.composite_definition → String
  | .Composite id su members a =>
      "(Composite " ++ positive id ++ " " ++
        (match su with | .Struct => "Struct" | .Union => "Union") ++ " " ++
        printList (printMember atom) members ++ " " ++ printAttribute a ++ ")"

def printCompositeDefinitions (atom : Ident → String)
    (types : List Ctypes.composite_definition) : String :=
  printList (printCompositeDefinition atom) types

end ExportCtypes
end LCC
