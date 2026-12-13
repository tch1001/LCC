/-
  Target-indexed CompCert values and Memdata encoding. Reuse the original
  bytes and opaque fragment checks. A pointer is never encoded as integers.
-/
import LCC.Target.Spec
import LCC.Common.Memdata

namespace LCC.Target

/-- Unlike Val, the pointer constructor accepts exactly the target width. -/
inductive Value (t : Target) where
  | undef
  | int (n : Int32)
  | long (n : Int64)
  | single (f : Float32')
  | float (f : Float)
  | ptr (b : Block) (d : t.Ptrofs)
  deriving DecidableEq

namespace Value

/-- Use Val as storage in Memval.Fragment, widening offsets losslessly. -/
def toVal {t : Target} : Value t → Val
  | .undef => Vundef
  | .int n => Vint n
  | .long n => Vlong n
  | .single f => Vsingle f
  | .float f => Vfloat f
  | .ptr b d => Vptr b (d.setWidth 64)

/-- A malformed fragment with an out-of-range offset cannot be turned
    into an unrelated pointer by truncation. -/
def ofVal (t : Target) : Val → Value t
  | Vundef => .undef
  | Vint n => .int n
  | Vlong n => .long n
  | Vsingle f => .single f
  | Vfloat f => .float f
  | Vptr b d =>
    let off := d.setWidth t.pointerBits
    if off.setWidth 64 = d then .ptr b off else .undef

theorem ofVal_toVal {t : Target} (v : Value t) : ofVal t v.toVal = v := by
  cases v with
  | ptr b d =>
    have h : t.pointerBits ≤ 64 := by rcases t.pointerBits_range with h | h <;> omega
    simp only [toVal, ofVal, BitVec.setWidth_setWidth_of_le d h, BitVec.setWidth_eq, ↓reduceIte]
  | _ => rfl

theorem toVal_inj {t : Target} {x y : Value t} : x.toVal = y.toVal ↔ x = y :=
  ⟨fun h => by simpa only [ofVal_toVal] using congrArg (ofVal t) h, congrArg toVal⟩

theorem toVal_ofVal_built (v : Val) : (ofVal built v).toVal = v := by
  cases v <;> simp [ofVal, toVal, built, pointerBits, ptr64]

def offset_ptr {t : Target} (v : Value t) (delta : t.Ptrofs) : Value t :=
  match v with
  | .ptr b ofs => .ptr b (ofs + delta)
  | _ => .undef

theorem offset_assoc {t : Target} (v : Value t) (x y : t.Ptrofs) :
    (v.offset_ptr x).offset_ptr y = v.offset_ptr (x + y) := by
  cases v <;> simp [offset_ptr, BitVec.add_assoc]

theorem offset_built (v : Value built) (d : built.Ptrofs) :
    (v.offset_ptr d).toVal = Val.offset_ptr v.toVal d := by
  cases v <;> simp [offset_ptr, toVal, Val.offset_ptr, POfs.add, I64.add, built, pointerBits, ptr64] <;> rfl

end Value

open MemoryChunk

def rev_if_be (t : Target) (l : List Byte) : List Byte :=
  if t.big_endian then l.reverse else l

def encode_int (t : Target) (n : Nat) (x : Int) : List Byte :=
  t.rev_if_be (bytes_of_int n x)

def decode_int (t : Target) (l : List Byte) : Int :=
  int_of_bytes (t.rev_if_be l)

theorem encode_int_length (t : Target) (n : Nat) (x : Int) :
    (t.encode_int n x).length = n := by
  unfold encode_int rev_if_be
  cases t.big_endian <;> simp [length_bytes_of_int]

theorem decode_encode_int (t : Target) (n : Nat) (x : Int) :
    t.decode_int (t.encode_int n x) = x % 2 ^ (n * 8) := by
  unfold decode_int encode_int rev_if_be
  cases t.big_endian <;> simp [int_of_bytes_of_int]

theorem decode_encode_int_1 (t : Target) (x : Int32) :
    I32.repr (t.decode_int (t.encode_int 1 (I32.unsigned x))) = I32.zero_ext 8 x := by
  rw [decode_encode_int, ← LCC.decode_encode_int]
  exact LCC.decode_encode_int_1 x

theorem decode_encode_int_2 (t : Target) (x : Int32) :
    I32.repr (t.decode_int (t.encode_int 2 (I32.unsigned x))) = I32.zero_ext 16 x := by
  rw [decode_encode_int, ← LCC.decode_encode_int]
  exact LCC.decode_encode_int_2 x

theorem decode_encode_int_4 (t : Target) (x : Int32) :
    I32.repr (t.decode_int (t.encode_int 4 (I32.unsigned x))) = x := by
  rw [decode_encode_int, ← LCC.decode_encode_int]
  exact LCC.decode_encode_int_4 x

theorem decode_encode_int_8 (t : Target) (x : Int64) :
    I64.repr (t.decode_int (t.encode_int 8 (I64.unsigned x))) = x := by
  rw [decode_encode_int, ← LCC.decode_encode_int]
  exact LCC.decode_encode_int_8 x

/-- Target-specific pointer compatibility, plus target-independent
    normalization on all non-pointers. -/
def load_result (t : Target) (c : MemoryChunk) (v : Value t) : Value t :=
  match v with
  | .ptr .. =>
    match c with
    | Mint32 | Many32 => if t.ptr64 then .undef else v
    | Mint64 => if t.ptr64 then v else .undef
    | Many64 => v
    | _ => .undef
  | _ => Value.ofVal t (Val.load_result c v.toVal)

def encode_val (t : Target) (c : MemoryChunk) (v : Value t) : List Memval :=
  match v, c with
  | .int n, Mbool | .int n, Mint8signed | .int n, Mint8unsigned =>
    inj_bytes (t.encode_int 1 (I32.unsigned n))
  | .int n, Mint16signed | .int n, Mint16unsigned =>
    inj_bytes (t.encode_int 2 (I32.unsigned n))
  | .int n, Mint32 => inj_bytes (t.encode_int 4 (I32.unsigned n))
  | .long n, Mint64 => inj_bytes (t.encode_int 8 (I64.unsigned n))
  | .ptr .., Mint32 =>
    if t.ptr64 then List.replicate 4 .Undef else inj_value .Q32 v.toVal
  | .ptr .., Mint64 =>
    if t.ptr64 then inj_value .Q64 v.toVal else List.replicate 8 .Undef
  | .single f, Mfloat32 => inj_bytes (t.encode_int 4 (I32.unsigned (Float32'.to_bits f)))
  | .float f, Mfloat64 => inj_bytes (t.encode_int 8 (I64.unsigned (Float.to_bits f)))
  | _, Many32 => inj_value .Q32 v.toVal
  | _, Many64 => inj_value .Q64 v.toVal
  | _, _ => List.replicate (size_chunk_nat c) .Undef

def decode_val (t : Target) (c : MemoryChunk) (vs : List Memval) : Value t :=
  match proj_bytes vs with
  | some bs =>
    let x := t.decode_int bs
    match c with
    | Mbool => Value.ofVal t (Val.norm_bool (Vint (I32.zero_ext 8 (I32.repr x))))
    | Mint8signed => .int (I32.sign_ext 8 (I32.repr x))
    | Mint8unsigned => .int (I32.zero_ext 8 (I32.repr x))
    | Mint16signed => .int (I32.sign_ext 16 (I32.repr x))
    | Mint16unsigned => .int (I32.zero_ext 16 (I32.repr x))
    | Mint32 => .int (I32.repr x)
    | Mint64 => .long (I64.repr x)
    | Mfloat32 => .single (Float32'.of_bits (I32.repr x))
    | Mfloat64 => .float (Float.of_bits (I64.repr x))
    | Many32 | Many64 => .undef
  | none =>
    match c with
    | Mint32 => if t.ptr64 then .undef else t.load_result c (Value.ofVal t (proj_value .Q32 vs))
    | Many32 => t.load_result c (Value.ofVal t (proj_value .Q32 vs))
    | Mint64 => if t.ptr64 then t.load_result c (Value.ofVal t (proj_value .Q64 vs)) else .undef
    | Many64 => t.load_result c (Value.ofVal t (proj_value .Q64 vs))
    | _ => .undef

theorem encode_val_length (t : Target) (c : MemoryChunk) (v : Value t) :
    (t.encode_val c v).length = size_chunk_nat c := by
  cases v <;> cases c <;>
    simp [encode_val, inj_bytes, encode_int_length, length_inj_value, size_quantity_nat,
      size_chunk_nat, size_chunk] <;> split <;> simp [length_inj_value, size_quantity_nat]

theorem decode_encode_val (t : Target) (c : MemoryChunk) (v : Value t) :
    t.decode_val c (t.encode_val c v) = t.load_result c v := by
  cases v <;> cases c <;>
    simp [encode_val, decode_val, proj_inj_bytes, proj_bytes_inj_value, proj_inj_value,
      Value.ofVal_toVal, List.replicate, size_chunk_nat, size_chunk,
      proj_bytes, proj_value_undef_cons, decode_encode_int_1, decode_encode_int_2,
      decode_encode_int_4, decode_encode_int_8, I32.sign_ext_zero_ext, I32.zero_ext_idem,
      Float.of_to_bits, Float32'.of_to_bits]
  all_goals first | rfl | cases h : t.ptr64 <;>
    simp [h, proj_bytes_inj_value, proj_inj_value, Value.ofVal_toVal,
      proj_bytes, load_result] <;> rfl

theorem load_result_built (c : MemoryChunk) (v : Value built) :
    (built.load_result c v).toVal = Val.load_result c v.toVal := by
  cases v with
  | ptr => cases c <;> rfl
  | _ => exact Value.toVal_ofVal_built _

theorem encode_val_built (c : MemoryChunk) (v : Value built) :
    built.encode_val c v = LCC.encode_val c v.toVal := by
  cases v <;> cases c <;> rfl

theorem decode_val_built (c : MemoryChunk) (vs : List Memval) :
    (built.decode_val c vs).toVal = LCC.decode_val c vs := by
  unfold decode_val LCC.decode_val
  cases proj_bytes vs <;> cases c <;>
    first | rfl | exact Value.toVal_ofVal_built _ |
      simp [load_result_built, Value.toVal_ofVal_built, show built.ptr64 = true from rfl, Archi.ptr64]

end LCC.Target
