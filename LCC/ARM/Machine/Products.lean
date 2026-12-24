/- The high half of the product of two 64-bit integers. -/
import LCC.ARM.Machine.Walk
import LCC.Lib.Integers

namespace LCC.ARM.A32

variable {t : Target} {s : MState}

/-! ## Words as natural numbers -/

theorem join_toNat (h l : BitVec 32) : (join h l).toNat = h.toNat * 4294967296 + l.toNat := by
  rw [join, BitVec.toNat_append, Nat.shiftLeft_eq, ← Nat.shiftLeft_eq, Nat.shiftLeft_add_eq_or_of_lt l.isLt, Nat.shiftLeft_eq]

theorem addWithCarry_toNat (x y : BitVec 32) (c : Bool) :
    (addWithCarry x y c).1.toNat = (x.toNat + y.toNat + c.toNat) % 4294967296 := by
  cases c <;> simp [addWithCarry, BitVec.toNat_add]

theorem low_toNat (w : BitVec 64) : (low w).toNat = w.toNat % 4294967296 := by simp [low]
theorem high_toNat (w : BitVec 64) : (high w).toNat = w.toNat / 4294967296 := by
  have := w.isLt
  simp only [high, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  omega

theorem square (x y : BitVec 32) : x.toNat * y.toNat ≤ 4294967295 * 4294967295 :=
  Nat.mul_le_mul (by have := x.isLt; omega) (by have := y.isLt; omega)

theorem product_toNat (x y : BitVec 32) : (x.setWidth 64 * y.setWidth 64).toNat = x.toNat * y.toNat := by
  have := square x y
  rw [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_setWidth]
  have := x.isLt
  have := y.isLt
  rw [Nat.mod_eq_of_lt (a := x.toNat) (by omega), Nat.mod_eq_of_lt (a := y.toNat) (by omega), Nat.mod_eq_of_lt (by omega)]

theorem mulhu_toNat (x y : Int64) : (I64.mulhu x y).toNat = x.toNat * y.toNat / 18446744073709551616 := by
  have lt : x.toNat * y.toNat < 18446744073709551616 * 18446744073709551616 := Nat.mul_lt_mul'' x.isLt y.isLt
  rw [I64.mulhu, I64.repr, I64.unsigned, I64.unsigned, I64.modulus, Int.fdiv_eq_ediv_of_nonneg _ (by decide), BitVec.toNat_ofInt]
  rw [← Int.natCast_mul]
  generalize x.toNat * y.toNat = p at *
  omega

/-- The sums of `product`. -/
theorem carries {p q r u : Nat} (a : p ≤ 4294967295 * 4294967295) (b : q ≤ 4294967295 * 4294967295) (c : r ≤ 4294967295 * 4294967295)
    (d : u ≤ 4294967295 * 4294967295) {k₁ s₁ k₂ s₂ k₃ k₄ : Nat} (h₁ : k₁ = if 4294967296 ≤ p / 4294967296 + r % 4294967296 then 1 else 0)
    (h₂ : k₂ = if 4294967296 ≤ (p / 4294967296 + r % 4294967296) % 4294967296 + q % 4294967296 then 1 else 0)
    (e₁ : s₁ = (r / 4294967296 + k₁) % 4294967296)
    (h₃ : k₃ = if 4294967296 ≤ s₁ + q / 4294967296 + k₂ then 1 else 0) (e₂ : s₂ = (s₁ + q / 4294967296 + k₂) % 4294967296)
    (h₄ : k₄ = if 4294967296 ≤ u % 4294967296 + s₂ then 1 else 0) :
    (u / 4294967296 + k₃ % 4294967296 + k₄) % 4294967296 * 4294967296 + (u % 4294967296 + s₂) % 4294967296 =
      (u * 18446744073709551616 + (q + r) * 4294967296 + p) / 18446744073709551616 := by
  have parts : ∀ x : Nat, ∃ h l, x / 4294967296 = h ∧ x % 4294967296 = l ∧ x = h * 4294967296 + l ∧ l < 4294967296 :=
    fun x => ⟨_, _, rfl, rfl, by omega, by omega⟩
  obtain ⟨p₁, p₀, ep₁, ep₀, ep, lp⟩ := parts p
  obtain ⟨q₁, q₀, eq₁, eq₀, eq, lq⟩ := parts q
  obtain ⟨r₁, r₀, er₁, er₀, er, lr⟩ := parts r
  obtain ⟨u₁, u₀, eu₁, eu₀, eu, lu⟩ := parts u
  rw [ep₁, er₀] at h₁ h₂
  rw [eq₀] at h₂
  rw [er₁] at e₁
  rw [eq₁] at h₃ e₂
  rw [eu₀] at h₄ ⊢
  rw [eu₁]
  clear ep₁ ep₀ eq₁ eq₀ er₁ er₀ eu₁ eu₀ parts
  subst ep eq er eu
  have small₁ : s₁ = r₁ + k₁ := by split at h₁ <;> omega
  have sum₁ : p₁ + r₀ = k₁ * 4294967296 + (p₁ + r₀) % 4294967296 := by split at h₁ <;> omega
  have lm : (p₁ + r₀) % 4294967296 < 4294967296 := Nat.mod_lt _ (by decide)
  generalize (p₁ + r₀) % 4294967296 = m at *
  clear h₁ e₁
  obtain ⟨m', sum₂, lm'⟩ : ∃ m', m + q₀ = k₂ * 4294967296 + m' ∧ m' < 4294967296 := ⟨(m + q₀) % 4294967296, by split at h₂ <;> omega, by omega⟩
  clear h₂
  have sum₃ : s₁ + q₁ + k₂ = k₃ * 4294967296 + s₂ ∧ s₂ < 4294967296 ∧ k₃ ≤ 1 := by split at h₃ <;> omega
  clear h₃ e₂
  have sum₄ : u₀ + s₂ = k₄ * 4294967296 + (u₀ + s₂) % 4294967296 ∧ k₄ ≤ 1 := by split at h₄ <;> omega
  have ls : (u₀ + s₂) % 4294967296 < 4294967296 := Nat.mod_lt _ (by decide)
  generalize (u₀ + s₂) % 4294967296 = w at *
  clear h₄
  have e : (u₁ * 4294967296 + u₀) * 18446744073709551616 + (q₁ * 4294967296 + q₀ + (r₁ * 4294967296 + r₀)) * 4294967296 + (p₁ * 4294967296 + p₀) =
      ((u₁ + k₃ + k₄) * 4294967296 + w) * 18446744073709551616 + (m' * 4294967296 + p₀) := by grind
  have small : u₁ + k₃ + k₄ < 4294967296 := by clear e; omega
  have rest : m' * 4294967296 + p₀ < 18446744073709551616 := by clear e; omega
  rw [e, Nat.mod_eq_of_lt (a := k₃) (by omega), Nat.mod_eq_of_lt small, Nat.mul_comm _ 18446744073709551616, Nat.mul_add_div (by decide),
    Nat.div_eq_of_lt rest, Nat.add_zero]

theorem product_after : After t product s fun s' =>
    join (s'.x 1) (s'.x 0) = I64.mulhu (join (s.x 1) (s.x 0)) (join (s.x 3) (s.x 2)) ∧ s'.d = upd s.d 0 (join (s.x 5) (s.x 4)) ∧
      ∀ r : Reg, r ∈ [6, 7, 8, 9, 10, 11, 13, 14] → s'.x r = s.x r := by
  execute [product]
  generalize s.x 0#4 = l, s.x 1#4 = h, s.x 2#4 = l', s.x 3#4 = h'
  apply BitVec.eq_of_toNat_eq
  have e : (h.toNat * 4294967296 + l.toNat) * (h'.toNat * 4294967296 + l'.toNat) =
      h'.toNat * h.toNat * 18446744073709551616 + (l'.toNat * h.toNat + h'.toNat * l.toNat) * 4294967296 + l'.toNat * l.toNat := by grind
  have a := square l' l
  have b := square l' h
  have c := square h' l
  have d := square h' h
  simp only [mulhu_toNat, join_toNat, addWithCarry_toNat, low_toNat, high_toNat, product_toNat, e, BitVec.toNat_add, BitVec.toNat_ofNat]
  generalize l'.toNat * l.toNat = p, l'.toNat * h.toNat = q, h'.toNat * l.toNat = r, h'.toNat * h.toNat = u at *
  clear e
  simp only [Bool.toNat, Bool.cond_decide, Nat.zero_mod, Nat.zero_add, Nat.add_zero]
  exact carries a b c d rfl rfl rfl rfl rfl rfl

theorem highUnsigned_does : Does t (highUnsigned ++ [ret]) 15 fun s s' =>
    join (s'.x 1) (s'.x 0) = I64.mulhu (join (s.x 1) (s.x 0)) (join (s.x 3) (s.x 2)) := by
  refine .straight (by decide) fun s => After.append.mpr (product_after.imp fun s₁ h => ?_)
  obtain ⟨value, d, x⟩ := h
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at x
  obtain ⟨x6, x7, x8, x9, x10, x11, x13, x14⟩ := x
  execute [d]
  exact ⟨x14, ⟨x6, x7, x8, x9, x10, x11, x13⟩, fun r h e => absurd h (by rw [e]; decide), value⟩

/-! ## Signed factors -/

/-- The sign of `x` in every bit. -/
theorem mask_and (x y : BitVec 32) : (y &&& x.sshiftRight 31) = if x.msb then y else 0 := by
  have : x.sshiftRight 31 = if x.msb then BitVec.allOnes 32 else 0 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have e : x.getLsbD 31 = x.msb := (BitVec.msb_eq_getLsbD_last x).symm
    have : (if 31 + i < 32 then x.getLsbD (31 + i) else x.msb) = x.msb := by
      split
      · rw [show 31 + i = 31 by omega, e]
      · rfl
    rw [BitVec.getLsbD_sshiftRight, this, decide_eq_false (by omega), Bool.not_false, Bool.true_and]
    cases x.msb
    · exact BitVec.getLsbD_zero.symm
    · exact (BitVec.getLsbD_allOnes.trans (decide_eq_true hi)).symm
  rw [this]
  split
  · exact BitVec.and_allOnes
  · exact BitVec.and_zero

/-- The low words decide whether the high words lose one. -/
theorem join_sub (h l h' l' : BitVec 32) {c : Bool} (hc : c = decide (l'.toNat ≤ l.toNat)) :
    join (addWithCarry h (~~~h') c).1 (l - l') = join h l - join h' l' := by
  subst hc
  have := h.isLt
  have := l.isLt
  have := h'.isLt
  have := l'.isLt
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, join_toNat, addWithCarry_toNat, BitVec.toNat_not, Bool.toNat, Bool.cond_decide]
  split <;> omega

theorem mulhs_mulhu (x y : Int64) : I64.mulhs x y = I64.mulhu x y - (if x.msb then y else 0) - (if y.msb then x else 0) := by
  have dv : ∀ p k : Int, (p + 18446744073709551616 * k).fdiv 18446744073709551616 = p.fdiv 18446744073709551616 + k := fun p k => by
    rw [Int.fdiv_eq_ediv_of_nonneg _ (by decide), Int.fdiv_eq_ediv_of_nonneg _ (by decide)]; omega
  have sx : I64.signed x = x.toNat - 18446744073709551616 * (if x.msb then 1 else 0 : Int) := by
    rw [I64.signed, BitVec.toInt_eq_msb_cond]; split <;> simp
  have sy : I64.signed y = y.toNat - 18446744073709551616 * (if y.msb then 1 else 0 : Int) := by
    rw [I64.signed, BitVec.toInt_eq_msb_cond]; split <;> simp
  have e : ∀ a b : Int, (x.toNat - 18446744073709551616 * a) * (y.toNat - 18446744073709551616 * b) =
      (x.toNat * y.toNat : Int) + 18446744073709551616 * (18446744073709551616 * (a * b) - a * y.toNat - b * x.toNat) := by intros; grind
  rw [I64.mulhs, I64.mulhu, sx, sy, e, I64.modulus, dv, I64.repr, I64.repr, I64.unsigned, I64.unsigned]
  generalize (x.toNat * y.toNat : Int).fdiv 18446744073709551616 = p
  clear dv sx sy e
  have := x.isLt
  have := y.isLt
  apply BitVec.eq_of_toNat_eq
  cases x.msb <;> cases y.msb <;>
    simp only [if_true, if_false, Bool.false_eq_true, BitVec.toNat_sub, BitVec.toNat_ofInt,
      show (0 : BitVec 64).toNat = 0 from rfl] <;> omega

theorem highSigned_does : Does t (highSigned ++ [ret]) 27 fun s s' =>
    join (s'.x 1) (s'.x 0) = I64.mulhs (join (s.x 1) (s.x 0)) (join (s.x 3) (s.x 2)) := by
  refine .straight (xs := highSigned) (by decide) fun s => ?_
  unfold highSigned
  execute [After.append]
  refine product_after.imp fun s₁ h => ?_
  obtain ⟨value, d, x⟩ := h
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at x
  obtain ⟨x6, x7, x8, x9, x10, x11, x13, x14⟩ := x
  execute [d]
  execute [correction]
  refine ⟨x14, ⟨x6, x7, x8, x9, x10, x11, x13⟩, fun r h => ?_, ?_⟩
  · rw [if_neg (by rintro rfl; revert h; decide), if_neg (by rintro rfl; revert h; decide), if_neg (by rintro rfl; revert h; decide)]
  · rw [← BitVec.toNat_and, ← BitVec.toNat_and, mulhs_mulhu]
    change _ = I64.mulhu (join (s.x 1#4) (s.x 0#4)) (join (s.x 3#4) (s.x 2#4)) at value
    have msb : ∀ h l, (join h l).msb = h.msb := fun h l => by
      rw [BitVec.msb_eq_getLsbD_last, BitVec.msb_eq_getLsbD_last, join, BitVec.getLsbD_append]; rfl
    have pair : ∀ (c : Bool) (h l : BitVec 32), (if c then join h l else 0) = join (if c then h else 0) (if c then l else 0) := by
      intro c h l; cases c <;> first | rfl | (simp [join])
    rw [← value, msb, msb, pair, pair, ← mask_and, ← mask_and, ← mask_and, ← mask_and]
    generalize s.x 2#4 &&& (s.x 1#4).sshiftRight 31 = a, s.x 3#4 &&& (s.x 1#4).sshiftRight 31 = b,
      s.x 0#4 &&& (s.x 3#4).sshiftRight 31 = c, s.x 1#4 &&& (s.x 3#4).sshiftRight 31 = d
    have := a.isLt
    have := c.isLt
    rw [join_sub, join_sub]
    · rfl
    · rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
      omega
    · rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq, BitVec.toNat_sub]
      omega

end LCC.ARM.A32
