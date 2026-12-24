/- The machine parameters of the compiler passes above LTL, for 32-bit ARM.

   `LCC.Common` and `LCC.Backend` are the x86-64 instances of CompCert's
   `common/` and `backend/`: `Archi.ptr64` is true and `Ptrofs` has 64 bits.
   The modules in `LCC.ARM.Upper` are the instances for ARM. This file replaces
   `Archi.v` and the module `Ptrofs` of `Integers.v`. The configuration of the
   processor (byte order, NaN results, calling convention) is an instance
   argument. -/
import LCC.ARM.Values
import LCC.Lib.Integers

namespace LCC.ARM.Upper

/-- The configuration that the passes are compiled for. -/
class Conf where
  cfg : Config

namespace Archi

/-- Pointers have 32 bits. -/
def ptr64 : Bool := false

/-- 64-bit integers are split into pairs of 32-bit ones. -/
def splitlong : Bool := true

theorem splitlong_ptr32 (_ : splitlong = true) : ptr64 = false := rfl

def big_endian [Conf] : Bool := Conf.cfg.big_endian

def align_int64 : Int := 8

def align_float64 : Int := 8

end Archi

/-- The type of the argument of `malloc`. -/
abbrev Xsize_t : Xtype := .Xint

theorem type_of_Mptr : type_of_chunk Mptr = Tptr := rfl

theorem chunk_of_Tptr : chunk_of_type Tptr = Mptr := rfl

theorem proj_xtype_of_chunk (chunk : MemoryChunk) :
    proj_xtype (xtype_of_chunk chunk) = type_of_chunk chunk := by
  cases chunk <;> rfl

/-! ## Pointer offsets: `Ptrofs` of `Integers.v` with 32 bits -/

namespace POfs

abbrev repr : Int → Ptrofs := I32.repr
abbrev unsigned : Ptrofs → Int := I32.unsigned
abbrev max_unsigned : Int := I32.max_unsigned
abbrev zero : Ptrofs := I32.zero
abbrev one : Ptrofs := I32.one
abbrev eq : Ptrofs → Ptrofs → Bool := I32.eq
abbrev add : Ptrofs → Ptrofs → Ptrofs := I32.add
abbrev sub : Ptrofs → Ptrofs → Ptrofs := I32.sub
abbrev neg : Ptrofs → Ptrofs := I32.neg
abbrev cmpu : Comparison → Ptrofs → Ptrofs → Bool := I32.cmpu

/-- `Ptrofs.of_int`: the identity here. -/
def of_int (n : Int32) : Ptrofs := n

theorem of_int_eq (n : Int32) : of_int n = n := rfl

/-- `Ptrofs.of_int64`: truncation. -/
def of_int64 (n : Int64) : Ptrofs := repr (I64.unsigned n)

/-- `Ptrofs.to_int`: the identity here. -/
def to_int (n : Ptrofs) : Int32 := n

theorem to_int_eq (n : Ptrofs) : to_int n = n := rfl

/-- `Ptrofs.to_int64`: zero extension. -/
def to_int64 (n : Ptrofs) : Int64 := I64.repr (unsigned n)

theorem add_commut (x y : Ptrofs) : add x y = add y x := I32.add_commut x y

theorem add_assoc (x y z : Ptrofs) : add (add x y) z = add x (add y z) := I32.add_assoc x y z

theorem add_zero (x : Ptrofs) : add x zero = x := I32.add_zero x

theorem neg_involutive (x : Ptrofs) : neg (neg x) = x := I32.neg_involutive x

theorem sub_add_opp (x y : Ptrofs) : sub x y = add x (neg y) := I32.sub_add_opp x y

theorem sub_add_l (x y z : Ptrofs) : sub (add x y) z = add (sub x z) y := by
  show x + y - z = x - z + y
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc,
    BitVec.add_comm y (-z), ← BitVec.add_assoc]

theorem sub_add_r (x y z : Ptrofs) : sub x (add y z) = add (sub x z) (neg y) := by
  show x - (y + z) = x - z + -y
  rw [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.sub_eq_add_neg,
    BitVec.sub_eq_add_neg, BitVec.add_comm (-y) (-z), ← BitVec.add_assoc]

theorem sub_shifted (x y z : Ptrofs) : sub (add x z) (add y z) = sub x y := by
  show x + z - (y + z) = x - y
  rw [BitVec.sub_eq_iff_eq_add, ← BitVec.add_assoc, BitVec.sub_add_cancel]

theorem repr_add (x y : Int) : repr (x + y) = add (repr x) (repr y) := BitVec.ofInt_add ..

theorem negate_cmpu (c : Comparison) (x y : Ptrofs) :
    cmpu (negateComparison c) x y = !(cmpu c x y) := I32.negate_cmpu c x y

theorem swap_cmpu (c : Comparison) (x y : Ptrofs) :
    cmpu (swapComparison c) x y = cmpu c y x := I32.swap_cmpu c x y

theorem translate_cmpu (c : Comparison) (x y d : Ptrofs)
    (hx : 0 ≤ unsigned x + unsigned d ∧ unsigned x + unsigned d ≤ max_unsigned)
    (hy : 0 ≤ unsigned y + unsigned d ∧ unsigned y + unsigned d ≤ max_unsigned) :
    cmpu c (add x d) (add y d) = cmpu c x y :=
  I32.translate_cmpu c x y d hx hy

end POfs

end LCC.ARM.Upper
