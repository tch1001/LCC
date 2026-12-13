/- Width clipping for the four AArch64 bitfield forms. -/
import LCC.AArch64.Op

namespace LCC.AArch64.Bitfield

variable {w : Nat}

/-- Only bits below w - a survive a left shift by a. -/
theorem shl_zero (x : BitVec w) (n a : Nat) (ha : a < w) :
    ((x.setWidth (min n (w - a))).setWidth w) <<< a =
      ((x.setWidth n).setWidth w) <<< a := by
  by_cases h : n ≤ w - a
  · rw [Nat.min_eq_left h]
  rw [Nat.min_eq_right (show w - a ≤ n by omega)]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h₁ : i - a < w - a := by omega
  have h₂ : i - a < n := by omega
  simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, h₁, h₂]

theorem shl_sign (x : BitVec w) (n a : Nat) (ha : a < w) :
    ((x.setWidth (min n (w - a))).signExtend w) <<< a =
      ((x.setWidth n).signExtend w) <<< a := by
  by_cases h : n ≤ w - a
  · rw [Nat.min_eq_left h]
  rw [Nat.min_eq_right (show w - a ≤ n by omega)]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h₁ : i - a < w - a := by omega
  have h₂ : i - a < n := by omega
  simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_signExtend, if_true,
    BitVec.getLsbD_setWidth, h₁, h₂]

theorem zero_shru (x : BitVec w) (n a : Nat) :
    ((x >>> a).setWidth (min n (w - a))).setWidth w =
      ((x >>> a).setWidth n).setWidth w := by
  by_cases h : n ≤ w - a
  · rw [Nat.min_eq_left h]
  rw [Nat.min_eq_right (show w - a ≤ n by omega)]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases h₁ : i < w - a
  · have h₂ : i < n := by omega
    simp only [BitVec.getLsbD_setWidth, h₁, h₂]
  · have h₂ := BitVec.getLsbD_of_ge x (a+i) (by omega)
    simp [BitVec.getLsbD_setWidth, h₂]

/-- When the field is clipped, its sign bit is the original top bit.
    Every higher bit of the arithmetic shift already has this value. -/
theorem sign_shr (x : BitVec w) (n a : Nat) (ha : a < w) :
    ((x.sshiftRight a).setWidth (min n (w - a))).signExtend w =
      ((x.sshiftRight a).setWidth n).signExtend w := by
  by_cases h : n ≤ w - a
  · rw [Nat.min_eq_left h]
  rw [Nat.min_eq_right (show w - a ≤ n by omega)]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases h₁ : i < w - a
  · have h₂ : i < n := by omega
    simp only [BitVec.getLsbD_signExtend, if_true, BitVec.getLsbD_setWidth, h₁, h₂]
  · have sign : ((x.sshiftRight a).setWidth (w - a)).msb = x.msb := by
      have he : a + (w - a - 1) = w - 1 := by omega
      rw [BitVec.msb_setWidth, BitVec.getLsbD_sshiftRight, he, if_pos (by omega),
        ← BitVec.msb_eq_getLsbD_last]
      simp [show 0 < w - a by omega, show ¬ w ≤ w - a - 1 by omega]
    simp only [BitVec.getLsbD_signExtend, if_neg h₁, sign]
    split
    next hn =>
      rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_sshiftRight, if_neg (by omega)]
      simp [hn, show ¬ w ≤ i by omega]
    next hn =>
      rw [BitVec.msb_setWidth, BitVec.getLsbD_sshiftRight, if_neg (by omega)]
      simp [show 0 < n by omega, show ¬ w ≤ n - 1 by omega]

end LCC.AArch64.Bitfield
