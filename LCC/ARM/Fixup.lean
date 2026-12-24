/- The pre-expansion convention reserves an entire D register for a single.
   Lower it to the physical argument lanes of arm/Asmexpand.ml. -/
import LCC.ARM.Asm

namespace LCC.ARM.Asmexpand
open Asm Ireg Freg Sreg

inductive Direction where
  | incoming | outgoing
  deriving DecidableEq, Repr

def coreReg : Nat → Ireg
  | 0 => IR0 | 1 => IR1 | 2 => IR2 | _ => IR3

def fpReg : Nat → Freg
  | 0 => FR0 | 1 => FR1 | 2 => FR2 | 3 => FR3
  | 4 => FR4 | 5 => FR5 | 6 => FR6 | _ => FR7

def singleReg : Nat → Sreg
  | 0 => SR0 | 1 => SR1 | 2 => SR2 | 3 => SR3
  | 4 => SR4 | 5 => SR5 | 6 => SR6 | 7 => SR7
  | 8 => SR8 | 9 => SR9 | 10 => SR10 | 11 => SR11
  | 12 => SR12 | 13 => SR13 | 14 => SR14 | _ => SR15

/-- The indices on the left are D registers in the internal convention.
    For EABI the core argument index also identifies this D register. -/
inductive Copy where
  | single (fr sr : Nat)
  | double (fr dr : Nat)
  | coreSingle (ir : Nat)
  | coreDouble (big : Bool) (ir : Nat)
  deriving DecidableEq, Repr

def Copy.emit (dir : Direction) : Copy → Code
  | .single f s =>
    if 2*f = s then [] else
      match dir with
      | .outgoing => [.Pfcpy_sf (singleReg s) (fpReg f)]
      | .incoming => [.Pfcpy_fs (fpReg f) (singleReg s)]
  | .double f d =>
    if f = d then [] else
      match dir with
      | .outgoing => [.Pfcpyd (fpReg d) (fpReg f)]
      | .incoming => [.Pfcpyd (fpReg f) (fpReg d)]
  | .coreSingle i =>
    match dir with
    | .outgoing => [.Pfcpy_if (coreReg i) (fpReg i)]
    | .incoming => [.Pfcpy_fi (fpReg i) (coreReg i)]
  | .coreDouble big i =>
    let lo := coreReg (if big then i+1 else i)
    let hi := coreReg (if big then i else i+1)
    match dir with
    | .outgoing => [.Pfcpy_iif lo hi (fpReg i)]
    | .incoming => [.Pfcpy_fii (fpReg i) lo hi]

/-- A copy between core registers and a D register. -/
def Copy.core : Copy → Bool
  | .coreSingle _ | .coreDouble .. => true
  | _ => false

/-- On entry, copies between D registers start with the last one, so that they
    overwrite no source. Copies from core registers have no such conflict. -/
def emitCopies (dir : Direction) (xs : List Copy) : Code :=
  let order := if dir = .incoming ∧ xs.all Copy.core = false then xs.reverse else xs
  order.flatMap (Copy.emit dir)

/-- At most one odd-numbered single can be free below the first unused
    double. Doubles pass over this hole. The next single fills it. -/
structure Pack where
  fr : Nat
  fresh : Nat
  hole : Option Nat
  deriving DecidableEq, Repr

def Pack.start : Pack := ⟨0,0,none⟩

def Pack.single (p : Pack) : Copy × Pack :=
  match p.hole with
  | some s => (.single p.fr s, ⟨p.fr+1, p.fresh, none⟩)
  | none => (.single p.fr (2*p.fresh), ⟨p.fr+1, p.fresh+1, some (2*p.fresh+1)⟩)

def Pack.double (p : Pack) : Copy × Pack :=
  (.double p.fr p.fresh, ⟨p.fr+1, p.fresh+1, p.hole⟩)

def actionsHF : List Typ → Pack → List Copy
  | [], _ => []
  | t :: ts, p =>
    if p.fr ≥ 8 then [] else
      match t with
      | .Tsingle => p.single.1 :: actionsHF ts p.single.2
      | .Tfloat | .Tany64 => p.double.1 :: actionsHF ts p.double.2
      | _ => actionsHF ts p

def evenWord (i : Nat) := (i+1)/2*2

def actionsSF (big : Bool) : List Typ → Nat → List Copy
  | [], _ => []
  | t :: ts, i =>
    if i ≥ 4 then [] else
      match t with
      | .Tint | .Tany32 => actionsSF big ts (i+1)
      | .Tsingle => .coreSingle i :: actionsSF big ts (i+1)
      | .Tlong => actionsSF big ts (evenWord i+2)
      | .Tfloat | .Tany64 =>
        if evenWord i < 4 then
          .coreDouble big (evenWord i) :: actionsSF big ts (evenWord i+2)
        else []

def argumentCopies (cfg : Config) (sg : Signature) : List Copy :=
  if useHF cfg sg then actionsHF (proj_sig_args sg) .start
  else actionsSF cfg.big_endian (proj_sig_args sg) 0

def resultCopies (cfg : Config) (sg : Signature) : List Copy :=
  if useHF cfg sg then []
  else actionsSF cfg.big_endian [proj_sig_res sg] 0

def fixup_arguments (cfg : Config) (dir : Direction) (sg : Signature) : Code :=
  emitCopies dir (argumentCopies cfg sg)

def fixup_result (cfg : Config) (dir : Direction) (sg : Signature) : Code :=
  emitCopies dir (resultCopies cfg sg)

end LCC.ARM.Asmexpand
