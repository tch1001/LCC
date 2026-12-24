/- Machine code for operations on 64-bit integers that 32-bit ARM has no
   instructions for. The compiler calls them by the names of CompCert's
   runtime library.

   The arguments are in R1 (high) and R0 (low), and in R3 and R2, or a shift
   amount in R2. The result is in R1 and R0, and for conversions to floating
   point also in D0. -/
import LCC.ARM.Machine.Lower
import LCC.ARM.Events

namespace LCC.ARM.A32

/-- Return to the caller. -/
def ret : Item := always (.jump false 14)

/-- The register `m`. -/
def reg (m : Reg) : Operand := .shift m 0 0

/-! ## Shifts, by less than 64 -/

def shiftLeft : List Item := [
  always (.alu .rsb false 2 3 (.imm 0 32)),
  always (.alu .mov false 0 1 (.shiftReg 1 0 2)),
  always (.alu .mov false 0 3 (.shiftReg 0 1 3)),
  always (.alu .orr false 1 1 (reg 3)),
  always (.alu .sub false 2 3 (.imm 0 32)),
  always (.alu .mov false 0 3 (.shiftReg 0 0 3)),
  always (.alu .orr false 1 1 (reg 3)),
  always (.alu .mov false 0 0 (.shiftReg 0 0 2))]

def shiftRight : List Item := [
  always (.alu .rsb false 2 3 (.imm 0 32)),
  always (.alu .mov false 0 0 (.shiftReg 0 1 2)),
  always (.alu .mov false 0 3 (.shiftReg 1 0 3)),
  always (.alu .orr false 0 0 (reg 3)),
  always (.alu .sub false 2 3 (.imm 0 32)),
  always (.alu .mov false 0 3 (.shiftReg 1 1 3)),
  always (.alu .orr false 0 0 (reg 3)),
  always (.alu .mov false 0 1 (.shiftReg 1 1 2))]

def shiftSigned : List Item := [
  always (.alu .rsb false 2 3 (.imm 0 32)),
  always (.alu .mov false 0 0 (.shiftReg 0 1 2)),
  always (.alu .mov false 0 3 (.shiftReg 1 0 3)),
  always (.alu .orr false 0 0 (reg 3)),
  always (.alu .sub true 2 3 (.imm 0 32)),
  .inst 2 (.alu .mov false 0 0 (.shiftReg 1 2 3)),
  always (.alu .mov false 0 1 (.shiftReg 1 2 2))]

/-! ## The high half of a product -/

/-- The high half of the unsigned product. R4 and R5 go to D0. -/
def product : List Item := [
  always (.core2 false 4 5 0),
  always (.mul .umull 12 4 0 2),
  always (.mul .umull 5 4 0 3),
  always (.alu .add true 12 12 (reg 4)),
  always (.alu .adc false 5 5 (.imm 0 0)),
  always (.mul .umull 0 4 1 2),
  always (.alu .add true 12 12 (reg 4)),
  always (.alu .adc true 5 5 (reg 0)),
  always (.alu .mov false 0 2 (.imm 0 0)),
  always (.alu .adc false 2 2 (.imm 0 0)),
  always (.mul .umull 4 0 1 3),
  always (.alu .add true 0 0 (reg 5)),
  always (.alu .adc false 4 1 (reg 2))]

/-- Subtract one factor, in R5 and R4, if the other, in R3 and R2, is
    negative, and the other way round. -/
def correction : List Item := [
  always (.alu .and false 4 12 (.shift 3 2 31)),
  always (.alu .sub true 0 0 (reg 12)),
  always (.alu .and false 5 12 (.shift 3 2 31)),
  always (.alu .sbc false 1 1 (reg 12)),
  always (.alu .and false 2 12 (.shift 5 2 31)),
  always (.alu .sub true 0 0 (reg 12)),
  always (.alu .and false 3 12 (.shift 5 2 31)),
  always (.alu .sbc false 1 1 (reg 12))]

def highUnsigned : List Item := product ++ [always (.core2 true 4 5 0)]

def highSigned : List Item :=
  [always (.core2 false 0 1 1), always (.core2 false 2 3 2)] ++ product ++
    [always (.core2 true 2 3 1), always (.core2 true 4 5 2)] ++ correction ++ [always (.core2 true 4 5 0)]

/-! ## Division -/

/-- Before the loop: what must be kept goes to D0, D1 and D2, the remainder
    in R5 and R4 is 0, and R14 counts the bits. -/
def setup : List Item := [
  always (.core2 false 4 5 0),
  always (.core2 false 6 7 1),
  always (.core2 false 14 14 2),
  always (.alu .mov false 0 4 (.imm 0 0)),
  always (.alu .mov false 0 5 (.imm 0 0)),
  always (.alu .mov false 0 14 (.imm 0 64))]

/-- One bit: the dividend and the remainder move up by one, and the divisor is
    subtracted from the remainder if possible. Bits of the quotient take the
    place of those of the dividend. -/
def divideBit : List Item := [
  always (.alu .add true 0 0 (reg 0)),
  always (.alu .adc true 1 1 (reg 1)),
  always (.alu .adc true 4 4 (reg 4)),
  always (.alu .adc true 5 5 (reg 5)),
  always (.alu .mov false 0 12 (.imm 0 0)),
  always (.alu .adc false 12 12 (.imm 0 0)),
  always (.alu .sub true 4 6 (reg 2)),
  always (.alu .sbc true 5 7 (reg 3)),
  always (.alu .sbc true 12 12 (.imm 0 0)),
  .inst 2 (.alu .mov false 0 4 (reg 6)),
  .inst 2 (.alu .mov false 0 5 (reg 7)),
  always (.alu .adc false 0 0 (.imm 0 0)),
  always (.alu .sub true 14 14 (.imm 0 1))]

/-- Back to the first word of `divideBit`, unless R14 is 0. -/
def again : Item := .inst 1 (.branch false (BitVec.ofInt 24 (-15)))

def restore : List Item := [
  always (.core2 true 4 5 0),
  always (.core2 true 6 7 1),
  always (.core2 true 14 12 2)]

/-- Negate the pair `h`, `l` if the register `sign` is negative. -/
def negate (sign h l : Reg) : List Item := [
  always (.alu .mov false 0 12 (.shift sign 2 31)),
  always (.alu .eor false l l (reg 12)),
  always (.alu .eor false h h (reg 12)),
  always (.alu .sub true l l (reg 12)),
  always (.alu .sbc false h h (reg 12))]

/-- The remainder is the result. -/
def takeRemainder : List Item := [always (.alu .mov false 0 0 (reg 4)), always (.alu .mov false 0 1 (reg 5))]

/-- The pieces of a division. -/
structure Dividing where
  before : List Item
  after : List Item

def Dividing.code (d : Dividing) : List Item := d.before ++ setup ++ divideBit ++ [again] ++ d.after ++ restore ++ [ret]
def Dividing.steps (d : Dividing) : Nat := d.before.length + 6 + 64 * 14 + d.after.length + 4

def quotientUnsigned : Dividing := ⟨[], []⟩
def remainderUnsigned : Dividing := ⟨[], takeRemainder⟩
/-- The sign of the result is in D3. -/
def quotientSigned : Dividing where
  before := [always (.alu .eor false 1 12 (reg 3)), always (.core2 false 12 12 3)] ++ negate 1 1 0 ++ negate 3 3 2
  after := always (.core2 true 2 3 3) :: negate 2 1 0
def remainderSigned : Dividing where
  before := [always (.core2 false 1 1 3)] ++ negate 1 1 0 ++ negate 3 3 2
  after := always (.core2 true 2 3 3) :: takeRemainder ++ negate 2 1 0

/-! ## Conversions to floating point -/

/-- D0 is the value of the integer in R1 and R0. The constant is 2^32. -/
def toDouble (signed : Bool) : List Item := [
  always (.core false 0 0),
  always (.core false 2 1),
  always (.fp1 .ofIntu true 0 0),
  always (.fp1 (if signed then .ofInt else .ofIntu) true 1 1),
  always (.alu .mov false 0 12 (.imm 4 0x41)),
  always (.alu .orr false 12 12 (.imm 8 0xF0)),
  always (.alu .mov false 0 3 (.imm 0 0)),
  always (.core2 false 3 12 2),
  always (.fp2 .mul true 1 1 2),
  always (.fp2 .add true 1 0 0)]

/-- Replace the low 11 bits of an integer with more than 53 bits by one bit,
    so that rounding it to double precision first does not matter. -/
def nudge (signed : Bool) : List Item := [
  always (.alu .mov false 0 2 (.shift 1 (if signed then 2 else 1) 21)),
  always (.alu .add false 2 2 (.imm 0 (if signed then 1 else 0))),
  always (.cmp false 2 (.imm 0 (if signed then 2 else 1))),
  always (.alu .mov false 0 3 (.shift 0 0 21)),
  always (.alu .mov false 0 3 (.shift 3 1 21)),
  always (.alu .add false 3 3 (.imm 12 8)),
  always (.alu .sub false 3 3 (.imm 0 1)),
  always (.alu .orr false 0 3 (reg 3)),
  always (.alu .mov false 0 3 (.shift 3 1 11)),
  always (.alu .mov false 0 3 (.shift 3 0 11)),
  .inst 2 (.alu .mov false 0 0 (reg 3))]

/-- The result is in D0, and in R1 and R0 for the conventions without
    floating-point registers. -/
def longToDouble (signed : Bool) : List Item := toDouble signed ++ [always (.core2 true 0 1 0)]

/-- The result is in S0 and in R0. -/
def longToSingle (signed : Bool) : List Item := nudge signed ++ toDouble signed ++ [always (.fp1 .cvt true 0 0), always (.core true 0 0)]

/-! ## Conversions from floating point -/

/-- R1 and R0 are the integer part of D0, which is not negative: R1 that of
    D0 divided by 2^32, and R0 that of the rest. -/
def truncate : List Item := [
  always (.alu .mov false 0 12 (.imm 4 0x3D)),
  always (.alu .orr false 12 12 (.imm 8 0xF0)),
  always (.alu .mov false 0 3 (.imm 0 0)),
  always (.core2 false 3 12 1),
  always (.fp2 .mul true 0 1 1),
  always (.fp1 .toIntu true 1 1),
  always (.core true 2 1),
  always (.fp1 .ofIntu true 1 1),
  always (.alu .mov false 0 12 (.imm 4 0x41)),
  always (.alu .orr false 12 12 (.imm 8 0xF0)),
  always (.core2 false 3 12 2),
  always (.fp2 .mul true 1 1 2),
  always (.fp2 .sub true 0 0 1),
  always (.fp1 .toIntu true 0 0),
  always (.core true 0 0)]

/-- R2 is negative if D0 is, and D0 loses its sign. -/
def magnitudeOf : List Item := [
  always (.fcmpz true 0),
  always .fflags,
  always (.alu .mov false 0 12 (.imm 1 2)),
  always (.alu .mov false 0 2 (.imm 0 0)),
  .inst 4 (.alu .mov false 0 2 (reg 12)),
  always (.fp1 .abs true 0 0)]

/-- The argument is in D0, or, for the conventions without floating-point
    registers, in R1 and R0. -/
def doubleToLong (soft signed : Bool) : List Item :=
  (if soft then [always (.core2 false 0 1 0)] else []) ++ if signed then magnitudeOf ++ truncate ++ negate 2 1 0 else truncate

/-! ## The library -/

/-- A function: its words and the number of steps that it takes. -/
structure Stub where
  code : List Item
  steps : Nat

def straight (l : List Item) : Stub := ⟨l ++ [ret], l.length + 1⟩
def Dividing.stub (d : Dividing) : Stub := ⟨d.code, d.steps⟩

/-- The code of a builtin. `soft` selects the calling convention without
    floating-point registers. -/
def stubOf (soft : Bool) : standard_builtin → Option Stub
  | .BI_i64_shl => some (straight shiftLeft)
  | .BI_i64_shr => some (straight shiftRight)
  | .BI_i64_sar => some (straight shiftSigned)
  | .BI_i64_umulh => some (straight highUnsigned)
  | .BI_i64_smulh => some (straight highSigned)
  | .BI_i64_udiv => some quotientUnsigned.stub
  | .BI_i64_umod => some remainderUnsigned.stub
  | .BI_i64_sdiv => some quotientSigned.stub
  | .BI_i64_smod => some remainderSigned.stub
  | .BI_i64_utod => some (straight (longToDouble false))
  | .BI_i64_stod => some (straight (longToDouble true))
  | .BI_i64_utof => some (straight (longToSingle false))
  | .BI_i64_stof => some (straight (longToSingle true))
  | .BI_i64_dtou => some (straight (doubleToLong soft false))
  | .BI_i64_dtos => some (straight (doubleToLong soft true))
  | _ => none

/-- The calling convention passes and returns numbers in core registers. -/
def _root_.LCC.ARM.Config.soft (cfg : Config) : Bool := cfg.abi != .hardfloat

/-- The code of a library function. -/
def stub (soft : Bool) : ExternalFunction → Option Stub
  | .EF_runtime name sg => (Builtins.known name sg).bind (stubOf soft)
  | _ => none

end LCC.ARM.A32
