/-
  LCC — Lean C Compiler
  Laws relating shifts to zero- and sign-extensions, from CompCert
  `lib/Integers.v` (`shl_zero_ext`, `shru_zero_ext`, `shru_zero_ext_0`,
  `shl_sign_ext`, `shr_sign_ext`, `shru_shl`, `shr_shl` and their 64-bit
  versions).  AArch64 has combined extend-and-shift instructions, so its
  instruction selection needs them.  The file ends with the bitwise laws of
  64-bit integers that `LCC/Lib/Integers.lean` states only for 32 bits.

  Each law is proved once for `BitVec w` and then stated for `I32` and `I64`.
-/
import LCC.Lib.Integers

namespace LCC.AArch64

set_option linter.unusedSimpArgs false

namespace Bits

variable {w : Nat}

/-- Zero-extension from the `s` low bits. -/
def zx (s : Nat) (x : BitVec w) : BitVec w := (x.setWidth s).setWidth w
/-- Sign-extension from the `s` low bits. -/
def sx (s : Nat) (x : BitVec w) : BitVec w := (x.setWidth s).signExtend w

theorem get_zx (s : Nat) (x : BitVec w) (i : Nat) :
    (zx s x).getLsbD i = (decide (i < s) && x.getLsbD i) := by
  by_cases hi : i < w
  · simp [zx, BitVec.getLsbD_setWidth, hi]
  · simp [zx, BitVec.getLsbD_setWidth, hi, BitVec.getLsbD_of_ge x i (by omega)]

theorem get_sx (s : Nat) (x : BitVec w) (i : Nat) (hs : 0 < s) :
    (sx s x).getLsbD i =
      (decide (i < w) && x.getLsbD (if i < s then i else s - 1)) := by
  have hlast : s - 1 < s := by omega
  rw [sx, BitVec.getLsbD_signExtend, BitVec.msb_eq_getLsbD_last,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth]
  by_cases h : i < s
  · simp [h, -BitVec.getLsbD_eq_getElem]
  · simp [h, hlast, -BitVec.getLsbD_eq_getElem]

theorem get_sar (x : BitVec w) (n i : Nat) :
    (x.sshiftRight n).getLsbD i =
      (decide (i < w) && x.getLsbD (if i + n < w then i + n else w - 1)) := by
  rw [BitVec.getLsbD_sshiftRight, BitVec.msb_eq_getLsbD_last, Nat.add_comm n i]
  by_cases hi : i < w
  · by_cases h : i + n < w
    · simp [hi, h, Nat.not_le.mpr hi, -BitVec.getLsbD_eq_getElem]
    · simp [hi, h, Nat.not_le.mpr hi, -BitVec.getLsbD_eq_getElem]
  · simp [hi, Nat.le_of_not_lt hi]

theorem get_sll (x : BitVec w) (n i : Nat) :
    (x <<< n).getLsbD i = (decide (i < w) && !decide (i < n) && x.getLsbD (i - n)) := by
  simp [BitVec.getLsbD_shiftLeft]

theorem get_srl (x : BitVec w) (n i : Nat) :
    (x >>> n).getLsbD i = x.getLsbD (i + n) := by
  simp [BitVec.getLsbD_ushiftRight, Nat.add_comm]

/-- `Int.shl_zero_ext`. -/
theorem shl_zero_ext (s n : Nat) (x : BitVec w) :
    zx s x <<< n = zx (s + n) (x <<< n) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [get_sll, get_zx, hi]
  by_cases h : i < n
  · simp [h]
  · by_cases h' : i - n < s
    · simp [h, h', show i < s + n by omega]
    · simp [h, h', show ¬ i < s + n by omega]

/-- `Int.shru_zero_ext`. -/
theorem shru_zero_ext (s n : Nat) (x : BitVec w) :
    zx (s + n) x >>> n = zx s (x >>> n) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [get_srl, get_zx]
  by_cases h : i < s
  · simp [h]
  · simp [h]

/-- `Int.shru_zero_ext_0`. -/
theorem shru_zero_ext_0 (s n : Nat) (x : BitVec w) (h : s ≤ n) :
    zx s x >>> n = 0 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [get_srl, get_zx]
  simp [show ¬ i + n < s by omega]

/-- `Int.shl_sign_ext`. -/
theorem shl_sign_ext (s n : Nat) (x : BitVec w) (hs : 0 < s) :
    sx s x <<< n = sx (s + n) (x <<< n) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [get_sll, get_sx _ _ _ hs, get_sx _ _ _ (show 0 < s + n by omega), hi]
  by_cases h : i < n
  · simp [h, show i < s + n by omega]
  · have hw : i - n < w := by omega
    by_cases h' : i - n < s
    · simp [h, h', show i < s + n by omega, hw, hi]
    · by_cases hsn : s + n - 1 < w
      · simp [h, h', show ¬ i < s + n by omega, hw, hsn,
          show ¬ s + n - 1 < n by omega, show s + n - 1 - n = s - 1 by omega]
      · omega

/-- `Int.shr_sign_ext`. -/
theorem shr_sign_ext (s n : Nat) (x : BitVec w) (hs : 0 < s) (hsn : s + n < w) :
    (sx (s + n) x).sshiftRight n = sx s (x.sshiftRight n) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [get_sar, get_sx _ _ _ hs, get_sx _ _ _ (show 0 < s + n by omega), hi]
  by_cases h : i < s
  · simp [h, show i + n < w by omega, show i < w by omega]
  · have hs1 : s - 1 < w := by omega
    have hs2 : s - 1 + n < w := by omega
    by_cases h' : i + n < w
    · simp [h, h', hs1, hs2, show s + n - 1 = s - 1 + n by omega]
    · simp [h, h', hs1, hs2, show w - 1 < w by omega,
        show ¬ w - 1 < s + n by omega, show s + n - 1 = s - 1 + n by omega]

/-- `Int.shru_shl`. -/
theorem shru_shl (y z : Nat) (x : BitVec w) (hy : y < w) :
    (x <<< y) >>> z =
      if z < y then zx (w - y) x <<< (y - z) else zx (w - z) (x >>> (z - y)) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  split
  · simp only [get_srl, get_sll, get_zx, hi]
    by_cases h1 : i + z < w
    · by_cases h2 : i + z < y
      · simp [h2, show i < y - z by omega]
      · simp [h1, h2, show ¬ i < y - z by omega, show i + z - y < w - y by omega,
          show i - (y - z) = i + z - y by omega]
    · simp [h1, show ¬ i - (y - z) < w - y by omega]
  · simp only [get_srl, get_sll, get_zx]
    by_cases h1 : i + z < w
    · simp [h1, show ¬ i + z < y by omega, show i < w - z by omega,
        show i + (z - y) = i + z - y by omega]
    · simp [h1, show ¬ i < w - z by omega]

/-- `Int.shr_shl`. -/
theorem shr_shl (y z : Nat) (x : BitVec w) (hy : y < w) (hz : z < w) :
    (x <<< y).sshiftRight z =
      if z < y then sx (w - y) x <<< (y - z)
      else sx (w - z) (x.sshiftRight (z - y)) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  split
  · simp only [get_sar, get_sll, get_sx _ _ _ (show 0 < w - y by omega), hi]
    by_cases h1 : i + z < w
    · by_cases h2 : i + z < y
      · simp [h1, h2, show i < y - z by omega]
      · simp [h1, h2, show ¬ i < y - z by omega, show i + z - y < w - y by omega,
          show i - (y - z) = i + z - y by omega, show i + z - y < w by omega]
    · simp [h1, show ¬ i < y - z by omega, show ¬ i - (y - z) < w - y by omega,
        show ¬ w - 1 < y by omega, show w - 1 - y = w - y - 1 by omega,
        show w - 1 < w by omega, show i - (y - z) < w by omega]
  · simp only [get_sar, get_sll, get_sx _ _ _ (show 0 < w - z by omega), hi]
    by_cases h1 : i + z < w
    · simp [h1, show ¬ i + z < y by omega, show i < w - z by omega,
        show i + (z - y) = i + z - y by omega, show i + z - y < w by omega, hi]
    · simp [h1, show ¬ i < w - z by omega, show w - z - 1 < w by omega,
        show w - z - 1 + (z - y) < w by omega,
        show w - z - 1 + (z - y) = w - 1 - y by omega, show ¬ w - 1 < y by omega,
        show w - 1 < w by omega, show w - 1 - y < w by omega]

/-- `Int.or_ror`. -/
theorem or_ror (y z : Nat) (x : BitVec w) (hy : 0 < y) (h : y + z = w) :
    x <<< y ||| x >>> z = x.rotateRight z := by
  rw [BitVec.rotateRight_def, Nat.mod_eq_of_lt (by omega), BitVec.or_comm,
    show w - z = y by omega]

end Bits

/-! ## 32-bit integers -/

section I32

theorem i32_ltu {x y : Int32} : I32.ltu x y = true ↔ x.toNat < y.toNat := by
  simp [I32.ltu, BitVec.ult_eq_decide]

theorem i32_ltu_wordsize {x : Int32} : I32.ltu x I32.iwordsize = true ↔ x.toNat < 32 :=
  i32_ltu

theorem i32_sub_toNat {a n : Int32} (h : n.toNat ≤ a.toNat) :
    (I32.sub a n).toNat = a.toNat - n.toNat := by
  have ha := a.isLt; have hn := n.isLt
  simp only [I32.sub, BitVec.toNat_sub]
  omega

/-- `Int.shl_zero_ext`. -/
theorem i32_shl_zero_ext (s : Nat) (x n : Int32) :
    I32.shl (I32.zero_ext s x) n = I32.zero_ext (s + n.toNat) (I32.shl x n) :=
  Bits.shl_zero_ext s n.toNat x

/-- `Int.shl_sign_ext`. -/
theorem i32_shl_sign_ext (s : Nat) (x n : Int32) (h : 0 < s) :
    I32.shl (I32.sign_ext s x) n = I32.sign_ext (s + n.toNat) (I32.shl x n) :=
  Bits.shl_sign_ext s n.toNat x h

/-- `Int.shru_zero_ext`. -/
theorem i32_shru_zero_ext (s : Nat) (x n : Int32) :
    I32.shru (I32.zero_ext (s + n.toNat) x) n = I32.zero_ext s (I32.shru x n) :=
  Bits.shru_zero_ext s n.toNat x

/-- `Int.shru_zero_ext_0`. -/
theorem i32_shru_zero_ext_0 (s : Nat) (x n : Int32) (h : s ≤ n.toNat) :
    I32.shru (I32.zero_ext s x) n = I32.zero :=
  Bits.shru_zero_ext_0 s n.toNat x h

/-- `Int.shr_sign_ext`. -/
theorem i32_shr_sign_ext (s : Nat) (x n : Int32) (h : 0 < s) (hn : s + n.toNat < 32) :
    I32.shr (I32.sign_ext (s + n.toNat) x) n = I32.sign_ext s (I32.shr x n) :=
  Bits.shr_sign_ext s n.toNat x h hn

end I32

/-! ## 64-bit integers shifted by a 32-bit amount -/

section I64

theorem i64_count (n : Int32) : (I64.repr (I32.unsigned n)).toNat = n.toNat := by
  have h := n.isLt
  simp only [I64.repr, I32.unsigned, BitVec.toNat_ofInt]
  omega

theorem i64_shl' (x : Int64) (n : Int32) : I64.shl' x n = x <<< n.toNat := by
  show x <<< (I64.repr (I32.unsigned n)).toNat = _
  rw [i64_count]

theorem i64_shru' (x : Int64) (n : Int32) : I64.shru' x n = x >>> n.toNat := by
  show x >>> (I64.repr (I32.unsigned n)).toNat = _
  rw [i64_count]

theorem i64_shr' (x : Int64) (n : Int32) : I64.shr' x n = x.sshiftRight n.toNat := by
  show x.sshiftRight (I64.repr (I32.unsigned n)).toNat = _
  rw [i64_count]

theorem i64_ltu_wordsize {x : Int32} : I32.ltu x I64.iwordsize' = true ↔ x.toNat < 64 :=
  i32_ltu

/-- `Int64.shl'_zero_ext`. -/
theorem i64_shl'_zero_ext (s : Nat) (x : Int64) (n : Int32) :
    I64.shl' (I64.zero_ext s x) n = I64.zero_ext (s + n.toNat) (I64.shl' x n) := by
  rw [i64_shl', i64_shl']; exact Bits.shl_zero_ext s n.toNat x

/-- `Int64.shl'_sign_ext`. -/
theorem i64_shl'_sign_ext (s : Nat) (x : Int64) (n : Int32) (h : 0 < s) :
    I64.shl' (I64.sign_ext s x) n = I64.sign_ext (s + n.toNat) (I64.shl' x n) := by
  rw [i64_shl', i64_shl']; exact Bits.shl_sign_ext s n.toNat x h

/-- `Int64.shru'_zero_ext`. -/
theorem i64_shru'_zero_ext (s : Nat) (x : Int64) (n : Int32) :
    I64.shru' (I64.zero_ext (s + n.toNat) x) n = I64.zero_ext s (I64.shru' x n) := by
  rw [i64_shru', i64_shru']; exact Bits.shru_zero_ext s n.toNat x

/-- `Int64.shru'_zero_ext_0`. -/
theorem i64_shru'_zero_ext_0 (s : Nat) (x : Int64) (n : Int32) (h : s ≤ n.toNat) :
    I64.shru' (I64.zero_ext s x) n = I64.zero := by
  rw [i64_shru']; exact Bits.shru_zero_ext_0 s n.toNat x h

/-- `Int64.shr'_sign_ext`. -/
theorem i64_shr'_sign_ext (s : Nat) (x : Int64) (n : Int32) (h : 0 < s)
    (hn : s + n.toNat < 64) :
    I64.shr' (I64.sign_ext (s + n.toNat) x) n = I64.sign_ext s (I64.shr' x n) := by
  rw [i64_shr', i64_shr']; exact Bits.shr_sign_ext s n.toNat x h hn

/-- `Int64.shru'_shl'`. -/
theorem i64_shru'_shl' (x : Int64) (y z : Int32) (hy : y.toNat < 64) :
    I64.shru' (I64.shl' x y) z =
      if z.toNat < y.toNat
      then I64.shl' (I64.zero_ext (64 - y.toNat) x) (I32.sub y z)
      else I64.zero_ext (64 - z.toNat) (I64.shru' x (I32.sub z y)) := by
  rw [i64_shru', i64_shl']
  refine (Bits.shru_shl y.toNat z.toNat x hy).trans ?_
  split
  · rw [i64_shl', i32_sub_toNat (by omega)]; rfl
  · rw [i64_shru', i32_sub_toNat (by omega)]; rfl

/-- `Int64.shr'_shl'`. -/
theorem i64_shr'_shl' (x : Int64) (y z : Int32) (hy : y.toNat < 64) (hz : z.toNat < 64) :
    I64.shr' (I64.shl' x y) z =
      if z.toNat < y.toNat
      then I64.shl' (I64.sign_ext (64 - y.toNat) x) (I32.sub y z)
      else I64.sign_ext (64 - z.toNat) (I64.shr' x (I32.sub z y)) := by
  rw [i64_shr', i64_shl']
  refine (Bits.shr_shl y.toNat z.toNat x hy hz).trans ?_
  split
  · rw [i64_shl', i32_sub_toNat (by omega)]; rfl
  · rw [i64_shr', i32_sub_toNat (by omega)]; rfl

/-- `Int64.or_ror'`. -/
theorem i64_or_ror' (x : Int64) (y z : Int32) (hy : y.toNat < 64) (hz : z.toNat < 64)
    (h : I32.add y z = I64.iwordsize') :
    I64.or (I64.shl' x y) (I64.shru' x z) = I64.ror x (I64.repr (I32.unsigned z)) := by
  have h := congrArg BitVec.toNat h
  have h : (y.toNat + z.toNat) % 2 ^ 32 = 64 := h
  rw [i64_shl', i64_shru']
  show _ = x.rotateRight (I64.repr (I32.unsigned z)).toNat
  rw [i64_count]
  exact Bits.or_ror y.toNat z.toNat x (by omega) (by omega)

end I64

/-! ## Bitwise laws of 64-bit integers -/

theorem i64_and_zero (x : Int64) : I64.and x I64.zero = I64.zero := BitVec.and_zero
theorem i64_and_mone (x : Int64) : I64.and x I64.mone = x := by
  rw [I64.mone_allOnes]; exact BitVec.and_allOnes
theorem i64_and_commut (x y : Int64) : I64.and x y = I64.and y x := BitVec.and_comm x y
theorem i64_or_zero (x : Int64) : I64.or x I64.zero = x := BitVec.or_zero
theorem i64_or_mone (x : Int64) : I64.or x I64.mone = I64.mone := by
  rw [I64.mone_allOnes]; exact BitVec.or_allOnes
theorem i64_or_commut (x y : Int64) : I64.or x y = I64.or y x := BitVec.or_comm x y
theorem i64_xor_zero (x : Int64) : I64.xor x I64.zero = x := BitVec.xor_zero
theorem i64_xor_idem (x : Int64) : I64.xor x x = I64.zero := BitVec.xor_self
theorem i64_xor_commut (x y : Int64) : I64.xor x y = I64.xor y x := BitVec.xor_comm x y
theorem i64_xor_assoc (x y z : Int64) :
    I64.xor (I64.xor x y) z = I64.xor x (I64.xor y z) := BitVec.xor_assoc x y z
theorem i64_not_and_or_not (x y : Int64) :
    I64.not (I64.and x y) = I64.or (I64.not x) (I64.not y) := by
  simp only [I64.not_def]; exact BitVec.not_and
theorem i64_not_or_and_not (x y : Int64) :
    I64.not (I64.or x y) = I64.and (I64.not x) (I64.not y) := by
  simp only [I64.not_def]; exact BitVec.not_or

end LCC.AArch64
