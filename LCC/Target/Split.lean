/-
  CompCert common/Memdata.v, "Breaking 64-bit memory accesses into two
  32-bit accesses". These theorems have inhabited 32-bit hypotheses.
-/
import LCC.Target.Memdata

namespace LCC.Target

open MemoryChunk

def Value.loword {t : Target} : Value t → Value t
  | .long n => .int (I64.loword n)
  | _ => .undef

def Value.hiword {t : Target} : Value t → Value t
  | .long n => .int (I64.hiword n)
  | _ => .undef

def Value.longofwords {t : Target} : Value t → Value t → Value t
  | .int hi, .int lo => .long (I64.ofwords hi lo)
  | _, _ => .undef

theorem Value.longofwords_toVal {t : Target} (x y : Value t) :
    (x.longofwords y).toVal = Val.longofwords x.toVal y.toVal := by
  cases x <;> cases y <;> rfl

theorem encode_int64 (t : Target) (i : Int64) :
    t.encode_int 8 (I64.unsigned i) =
      t.encode_int 4 (I32.unsigned (if t.big_endian then I64.hiword i else I64.loword i)) ++
      t.encode_int 4 (I32.unsigned (if t.big_endian then I64.loword i else I64.hiword i)) := by
  unfold encode_int rev_if_be
  rw [bytes_of_int64]
  cases t.big_endian <;> simp

/-- The width assumption excludes real 64-bit pointers stored in Mint64.
    It includes the PowerPC variants with 64-bit registers. -/
theorem encode_val_int64 (t : Target) (v : Value t) (h : t.ptr64 = false) :
    t.encode_val Mint64 v =
      t.encode_val Mint32 (if t.big_endian then v.hiword else v.loword) ++
      t.encode_val Mint32 (if t.big_endian then v.loword else v.hiword) := by
  cases v with
  | long i =>
    have he := t.encode_int64 i
    cases hb : t.big_endian <;>
      simp only [hb, Bool.false_eq_true, ↓reduceIte, Value.hiword, Value.loword, encode_val] at he ⊢ <;>
      simp [inj_bytes, he]
  | ptr b d => cases t.big_endian <;> simp [encode_val, h, Value.hiword, Value.loword] <;> rfl
  | _ => cases t.big_endian <;> rfl

private theorem int_of_four_bytes (bs : List Byte) (h : bs.length = 4) :
    I32.unsigned (I32.repr (int_of_bytes bs)) = int_of_bytes bs := by
  have hb := int_of_bytes_range bs
  rw [h, show (2 : Int) ^ (4 * 8) = I32.modulus by decide] at hb
  rw [I32.unsigned_repr_eq, Int.emod_eq_of_lt hb.1 hb.2]

private theorem decode_halves (lo hi : List Byte) (hl : lo.length = 4) (hh : hi.length = 4) :
    I64.repr (int_of_bytes (lo ++ hi)) =
      I64.ofwords (I32.repr (int_of_bytes hi)) (I32.repr (int_of_bytes lo)) := by
  rw [int_of_bytes_append, hl, I64.ofwords_add, int_of_four_bytes lo hl,
    int_of_four_bytes hi hh, Int.add_comm]

theorem decode_int64 (t : Target) (a b : List Byte) (ha : a.length = 4) (hb : b.length = 4) :
    I64.repr (t.decode_int (a ++ b)) =
      I64.ofwords (I32.repr (t.decode_int (if t.big_endian then a else b)))
        (I32.repr (t.decode_int (if t.big_endian then b else a))) := by
  unfold decode_int rev_if_be
  cases t.big_endian
  · exact decode_halves a b ha hb
  · simp only [↓reduceIte, List.reverse_append]
    exact decode_halves _ _ (by simp [hb]) (by simp [ha])

/-- The less-defined relation is necessary when either half contains
    fragments. A wide non-byte read is then undefined on a 32-bit target,
    even if a narrow read can reassemble a complete fragment. -/
theorem decode_val_int64 (t : Target) (a b : List Memval)
    (ha : a.length = 4) (hb : b.length = 4) (h : t.ptr64 = false) :
    Val.lessdef (t.decode_val Mint64 (a ++ b)).toVal
      ((t.decode_val Mint32 (if t.big_endian then a else b)).longofwords
        (t.decode_val Mint32 (if t.big_endian then b else a))).toVal := by
  cases hpa : proj_bytes a with
  | none =>
    simp only [decode_val, proj_bytes_append, hpa, h, Bool.false_eq_true, ↓reduceIte]
    exact .lessdef_undef _
  | some x =>
    cases hpb : proj_bytes b with
    | none =>
      simp only [decode_val, proj_bytes_append, hpa, hpb, h, Bool.false_eq_true, ↓reduceIte]
      exact .lessdef_undef _
    | some y =>
      have he := t.decode_int64 x y ((length_proj_bytes _ _ hpa).trans ha)
        ((length_proj_bytes _ _ hpb).trans hb)
      cases he' : t.big_endian <;>
        simp only [he', Bool.false_eq_true, ↓reduceIte, decode_val, proj_bytes_append,
          hpa, hpb, Value.longofwords, Value.toVal] at he ⊢ <;>
        rw [he] <;> exact .lessdef_refl _

end LCC.Target
