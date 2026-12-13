/- Immediate recognizers and integer constant generation, aarch64/Asmgen.v. -/
import LCC.AArch64.Asm

namespace LCC.AArch64.Asmgen
open Asm

namespace Automaton

inductive State where
  | SA | SB | SC | SD | SE | SF | SG | Sbad
  deriving DecidableEq

def next : State → Bool → State
  | .SA, false => .SB
  | .SA, true => .SC
  | .SB, false => .SB
  | .SB, true => .SD
  | .SC, false => .SE
  | .SC, true => .SC
  | .SD, false => .SF
  | .SD, true => .SD
  | .SE, false => .SE
  | .SE, true => .SG
  | .SF, false => .SF
  | .SG, true => .SG
  | _, _ => .Sbad

def run : Nat → State → Nat → Bool
  | 0, s, _ => s != .Sbad
  | n + 1, s, x => run n (next s (x.testBit 0)) (x / 2)

end Automaton

def logical_imm_length (x : Nat) (sixtyfour : Bool) : Nat :=
  let test (n : Nat) := x % (2^n) == (x >>> n) % (2^n)
  if sixtyfour && !test 32 then 64
  else if !test 16 then 32
  else if !test 8 then 16
  else if !test 4 then 8
  else if !test 2 then 4
  else 2

def is_logical_imm32 (x : Int32) : Bool :=
  x != I32.zero && x != I32.mone &&
    Automaton.run (logical_imm_length x.toNat false) .SA x.toNat

def is_logical_imm64 (x : Int64) : Bool :=
  x != I64.zero && x != I64.mone &&
    Automaton.run (logical_imm_length x.toNat true) .SA x.toNat

def is_arith_imm32 (x : Int32) : Bool :=
  x == I32.zero_ext 12 x || x == (I32.zero_ext 12 (x >>> 12) <<< 12)

def is_arith_imm64 (x : Int64) : Bool :=
  x == I64.zero_ext 12 x || x == (I64.zero_ext 12 (x >>> 12) <<< 12)

abbrev Fragment := BitVec 16 × Nat

/-- The already visited 16-bit fields are below every subsequent extraction.
    Thus the upstream clearing of the previous field is unnecessary here. -/
def decompose_int {w : Nat} (x : BitVec w) : Nat → Nat → List Fragment
  | 0, _ => []
  | n + 1, p =>
      let f := x.extractLsb' p 16
      let tail := decompose_int x n (p + 16)
      if f = 0 then tail else (f, p) :: tail

def invert {w : Nat} (neg : Bool) (x : BitVec w) := if neg then ~~~x else x

def loadimm_k (sz : Isize) (rd : Ireg) (neg : Bool) : List Fragment → Code → Code
  | [], k => k
  | (f, p) :: fs, k =>
      .Pmovk sz rd (invert neg f) p :: loadimm_k sz rd neg fs k

/-- MOVZ fills all other fields with zero, MOVN fills them with ones. -/
def loadimm_first (sz : Isize) (rd : Ireg) (neg : Bool) (f : BitVec 16) (p : Nat) : Instruction :=
  if neg then .Pmovn sz rd f p else .Pmovz sz rd f p

def loadimm_plan (sz : Isize) (rd : Ireg) (neg : Bool) : List Fragment → Code → Code
  | [], k => loadimm_first sz rd neg 0 0 :: k
  | (f, p) :: fs, k => loadimm_first sz rd neg f p :: loadimm_k sz rd neg fs k

def loadimm {w : Nat} (sz : Isize) (rd : Ireg) (n : BitVec w) (k : Code) : Code :=
  let count := w / 16
  let dz := decompose_int n count 0
  let dn := decompose_int (~~~n) count 0
  if dz.length ≤ dn.length then loadimm_plan sz rd false dz k
  else loadimm_plan sz rd true dn k

def loadimm32 (rd : Ireg) (n : Int32) (k : Code) : Code :=
  if is_logical_imm32 n then .Porrimm .W rd .XZR (I32.unsigned n) :: k
  else loadimm .W rd n k

def loadimm64 (rd : Ireg) (n : Int64) (k : Code) : Code :=
  if is_logical_imm64 n then .Porrimm .X rd .XZR (I64.unsigned n) :: k
  else loadimm .X rd n k

end LCC.AArch64.Asmgen
