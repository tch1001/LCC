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
  private def typSize : Ctypes.type → Nat
    | .Tvoid => 1
    | .Tint _ _ _ | .Tlong _ _ | .Tfloat _ _ | .Tstruct _ _ | .Tunion _ _ => 1
    | .Tpointer t _ | .Tarray t _ _ => 1 + typSize t
    | .Tfunction args res _ => 1 + typelistSize args + typSize res

  private def typelistSize : List Ctypes.type → Nat
    | [] => 0
    | t :: rest => typSize t + typelistSize rest
end

mutual
  private def typFuel (fuel : Nat) (atom : Ident → String) (t : Ctypes.type) : String :=
    match fuel with
    | 0 => "tvoid"
    | fuel + 1 =>
        match attr_of_type t with
        | { attr_volatile := false, attr_alignas := none } => rtypFuel fuel atom t
        | { attr_volatile := true, attr_alignas := none } =>
            "(tvolatile " ++ rtypFuel fuel atom t ++ ")"
        | { attr_volatile := false, attr_alignas := some n } =>
            "(talignas " ++ coqN n ++ " " ++ rtypFuel fuel atom t ++ ")"
        | { attr_volatile := true, attr_alignas := some n } =>
            "(tvolatile_alignas " ++ coqN n ++ " " ++ rtypFuel fuel atom t ++ ")"

  private def rtypFuel (fuel : Nat) (atom : Ident → String) : Ctypes.type → String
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
    | .Tpointer t _ => "(tptr " ++ typFuel fuel atom t ++ ")"
    | .Tarray t sz _ => "(tarray " ++ typFuel fuel atom t ++ " " ++ coqZ sz ++ ")"
    | .Tfunction args res cc =>
        "(Tfunction " ++ typlistFuel fuel atom args ++ " " ++ typFuel fuel atom res ++ " " ++
          callconv cc ++ ")"
    | .Tstruct id _ => "(Tstruct " ++ ident atom id ++ " noattr)"
    | .Tunion id _ => "(Tunion " ++ ident atom id ++ " noattr)"

  private def typlistFuel (fuel : Nat) (atom : Ident → String) : List Ctypes.type → String
    | [] => "nil"
    | ts => printList (typFuel fuel atom) ts
end

def typ (atom : Ident → String) (t : Ctypes.type) : String :=
  typFuel (typSize t + 1) atom t

def typlist (atom : Ident → String) (ts : List Ctypes.type) : String :=
  printList (typ atom) ts

def bitfield : Ctypes.bitfield → String
  | .Full => "Full"
  | .Bits sz sg pos width =>
      "(Bits " ++ intsize sz ++ " " ++ signedness sg ++ " " ++
        coqZ pos ++ " " ++ coqZ width ++ ")"

def printMember (atom : Ident → String) : Ctypes.member → String
  | .Member_plain id ty => "(Member_plain " ++ ident atom id ++ " " ++ typ atom ty ++ ")"
  | .Member_bitfield id sz sg a width padding =>
      "(Member_bitfield " ++ ident atom id ++ " " ++ intsize sz ++ " " ++
        signedness sg ++ " " ++ printAttribute a ++ " " ++ coqZ width ++ " " ++
        toString padding ++ ")"

def printCompositeDefinition (atom : Ident → String)
    : Ctypes.composite_definition → String
  | .Composite id su members a =>
      "(Composite " ++ ident atom id ++ " " ++
        (match su with | .Struct => "Struct" | .Union => "Union") ++ " " ++
        printList (printMember atom) members ++ " " ++ printAttribute a ++ ")"

def printCompositeDefinitions (atom : Ident → String)
    (types : List Ctypes.composite_definition) : String :=
  printList (printCompositeDefinition atom) types

/-! ## Focused contract -/

#guard
  printCompositeDefinition (fun _ => "node")
    (.Composite .xH .Struct [.Member_plain .xH (.Tunion .xH noattr)] noattr) ==
      "(Composite _node Struct ((Member_plain _node (Tunion _node noattr)) :: nil) noattr)"

end ExportCtypes
end LCC
