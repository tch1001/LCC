/- Machine words that stand for values.

   `Rep A v w` says that the word `w` stands for `v` when block `b` begins at
   address `A b`, and `RepD` says it of the 64 bits of a D register, whose low
   half holds the values of 32 bits. An undefined value says nothing. The
   operations of the assembly semantics are mirrored by the machine's. -/
import LCC.ARM.Machine.Lower

namespace LCC.ARM.A32
open Asm

/-- The address where a block begins. Not every block has one. -/
abbrev Place := Block → Option Address

def Rep (A : Place) : Val → BitVec 32 → Prop
  | .Vint n, w => w = n
  | .Vsingle f, w => w = Float32'.to_bits f
  | .Vptr b o, w => ∃ a, A b = some a ∧ w = a + o
  | _, _ => True

def RepD (A : Place) : Val → BitVec 64 → Prop
  | .Vfloat f, w => w = Float.to_bits f
  | .Vlong n, w => w = n
  | v, w => Rep A v (low w)

variable {A : Place} {v v₁ v₂ v₃ : Val} {w w₁ w₂ w₃ : BitVec 32} {d d₁ d₂ : BitVec 64}

theorem Rep.undef : Rep A .Vundef w := trivial
theorem Rep.int (n : Int32) : Rep A (.Vint n) n := rfl

theorem Rep.mono {A' : Place} (sub : ∀ b a, A b = some a → A' b = some a) (h : Rep A v w) : Rep A' v w := by
  cases v <;> first | exact h | skip
  obtain ⟨a, ha, rfl⟩ := h
  exact ⟨a, sub _ _ ha, rfl⟩

theorem RepD.mono {A' : Place} (sub : ∀ b a, A b = some a → A' b = some a) (h : RepD A v d) : RepD A' v d := by
  cases v <;> first | exact h | exact Rep.mono (v := .Vptr _ _) sub h

theorem Rep.optbool (b : Bool) : Rep A (Val.of_bool b) (if b then 1 else 0) := by cases b <;> rfl

set_option hygiene false in
/-- Case analysis on operands, with the undefined results dismissed. -/
macro "values" : tactic =>
  `(tactic| first
    | (cases v <;> first | exact trivial | skip)
    | (cases v₁ <;> cases v₂ <;> first | exact trivial | skip))

/-! ## Halves of D registers -/

@[simp] theorem low_join (h l : BitVec 32) : low (join h l) = l := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [low, join, BitVec.getLsbD_setWidth, BitVec.getLsbD_append, hi, decide_true, Bool.true_and, if_true]

@[simp] theorem high_join (h l : BitVec 32) : high (join h l) = h := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [high, join, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append, hi, decide_true,
    Bool.true_and, show ¬ 32 + i < 32 by omega, if_false, Nat.add_sub_cancel_left]

theorem join_halves (w : BitVec 64) : join (high w) (low w) = w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [high, low, join, BitVec.getLsbD_append, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
  split
  · simp [*]
  · rw [show 32 + (i - 32) = i by omega]
    simp [show i - 32 < 32 by omega]

theorem ofwords_join (h l : Int32) : I64.ofwords h l = join h l := by
  rw [← I64.ofwords_recompose (join h l)]
  congr 1
  · exact (high_join h l).symm.trans (by simp [high, I64.hiword, BitVec.extractLsb', BitVec.setWidth_eq] <;> rfl)
  · exact (low_join h l).symm

theorem Rep.toD (h : Rep A v (low d)) (hv : ∀ f, v ≠ .Vfloat f) (hl : ∀ n, v ≠ .Vlong n) : RepD A v d := by
  cases v <;> first | exact h | exact absurd rfl (hv _) | exact absurd rfl (hl _)

/-! ## Sums -/

theorem Rep.add (h₁ : Rep A v₁ w₁) (h₂ : Rep A v₂ w₂) : Rep A (Val.add v₁ v₂) (w₁ + w₂) := by
  values
  · rw [show w₁ = _ from h₁, show w₂ = _ from h₂]; rfl
  · obtain ⟨a, ha, rfl⟩ := h₂
    rw [show w₁ = _ from h₁]
    exact ⟨a, ha, by simp only [I32.add]; ac_rfl⟩
  · obtain ⟨a, ha, rfl⟩ := h₁
    rw [show w₂ = _ from h₂]
    exact ⟨a, ha, by simp only [I32.add]; ac_rfl⟩

theorem Rep.sub (h₁ : Rep A v₁ w₁) (h₂ : Rep A v₂ w₂) : Rep A (Val.sub v₁ v₂) (w₁ - w₂) := by
  values
  · rw [show w₁ = _ from h₁, show w₂ = _ from h₂]; rfl
  · obtain ⟨a, ha, rfl⟩ := h₁
    rw [show w₂ = _ from h₂]
    refine ⟨a, ha, ?_⟩
    simp only [I32.sub, BitVec.sub_eq_add_neg]; ac_rfl
  · obtain ⟨a, ha, rfl⟩ := h₁
    obtain ⟨a', ha', rfl⟩ := h₂
    simp only [Val.sub]
    split
    · rename_i e
      subst e
      cases ha.symm.trans ha'
      simp only [Rep, I32.sub]
      bv_omega
    · trivial

theorem not_add_one {n : Nat} (a b : BitVec n) : a + ~~~b + (BitVec.ofBool true).setWidth n = a - b := by
  rw [BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add, BitVec.add_assoc]
  congr 2
  apply BitVec.eq_of_toNat_eq
  simp

theorem add_zero {n : Nat} (a b : BitVec n) : a + b + (BitVec.ofBool false).setWidth n = a + b := by simp

/-! ## Bitwise operations -/

theorem Rep.and (h₁ : Rep A v₁ w₁) (h₂ : Rep A v₂ w₂) : Rep A (Val.and v₁ v₂) (w₁ &&& w₂) := by
  values
  rw [show w₁ = _ from h₁, show w₂ = _ from h₂]; rfl

theorem Rep.or (h₁ : Rep A v₁ w₁) (h₂ : Rep A v₂ w₂) : Rep A (Val.or v₁ v₂) (w₁ ||| w₂) := by
  values
  rw [show w₁ = _ from h₁, show w₂ = _ from h₂]; rfl

theorem Rep.xor (h₁ : Rep A v₁ w₁) (h₂ : Rep A v₂ w₂) : Rep A (Val.xor v₁ v₂) (w₁ ^^^ w₂) := by
  values
  rw [show w₁ = _ from h₁, show w₂ = _ from h₂]; rfl

theorem Rep.not (h : Rep A v w) : Rep A (Val.notint v) (~~~w) := by
  values
  rw [show w = _ from h]
  simp only [Rep, Val.notint, I32.not, I32.xor, I32.mone_allOnes, BitVec.xor_allOnes]

/-! ## Shifts -/

theorem below {n : Int32} (h : I32.ltu n I32.iwordsize = true) : n.toNat < 32 := by
  simpa [I32.ltu, BitVec.ult_eq_decide, I32.iwordsize, I32.repr] using h

theorem small8 {n : Int32} (h : n.toNat < 32) : (n.setWidth 8).toNat = n.toNat := by
  rw [BitVec.toNat_setWidth]; omega

theorem Rep.shl (h₁ : Rep A v₁ w₁) (h₂ : Rep A v₂ w₂) : Rep A (Val.shl v₁ v₂) (shiftVar 0 (w₂.setWidth 8).toNat w₁) := by
  values
  rw [show w₁ = _ from h₁, show w₂ = _ from h₂]
  simp only [Val.shl]
  split
  · rename_i h
    simp [Rep, shiftVar, small8 (below h), I32.shl, BitVec.shiftLeft_eq']
  · trivial

theorem Rep.shru (h₁ : Rep A v₁ w₁) (h₂ : Rep A v₂ w₂) : Rep A (Val.shru v₁ v₂) (shiftVar 1 (w₂.setWidth 8).toNat w₁) := by
  values
  rw [show w₁ = _ from h₁, show w₂ = _ from h₂]
  simp only [Val.shru]
  split
  · rename_i h
    simp [Rep, shiftVar, small8 (below h), I32.shru, BitVec.ushiftRight_eq']
  · trivial

theorem Rep.shr (h₁ : Rep A v₁ w₁) (h₂ : Rep A v₂ w₂) : Rep A (Val.shr v₁ v₂) (shiftVar 2 (w₂.setWidth 8).toNat w₁) := by
  values
  rw [show w₁ = _ from h₁, show w₂ = _ from h₂]
  simp only [Val.shr]
  split
  · rename_i h
    simp [Rep, shiftVar, small8 (below h), I32.shr, BitVec.sshiftRight_eq']
  · trivial

/-! ## Products -/

theorem Rep.mul (h₁ : Rep A v₁ w₁) (h₂ : Rep A v₂ w₂) : Rep A (Val.mul v₁ v₂) (w₁ * w₂) := by
  values
  rw [show w₁ = _ from h₁, show w₂ = _ from h₂]; rfl

theorem low_mul (a b : BitVec 32) : low (a.setWidth 64 * b.setWidth 64) = a * b := by
  apply BitVec.eq_of_toNat_eq
  simp only [low, BitVec.toNat_setWidth, BitVec.toNat_mul]
  rw [Nat.mod_eq_of_lt (Nat.lt_trans a.isLt (by decide)), Nat.mod_eq_of_lt (Nat.lt_trans b.isLt (by decide))]
  omega

theorem low_mul_signed (a b : BitVec 32) : low (a.signExtend 64 * b.signExtend 64) = a * b := by
  have e : ∀ x : BitVec 32, (x.signExtend 64).setWidth 32 = x := by
    intro x
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend, hi, show i < 64 by omega, decide_true, Bool.true_and, if_true]
  rw [low, BitVec.setWidth_mul _ _ (by decide), e, e]

theorem high_mul (a b : BitVec 32) : high (a.setWidth 64 * b.setWidth 64) = I32.mulhu a b := by
  apply BitVec.eq_of_toNat_eq
  have hp : a.toNat * b.toNat < 2 ^ 64 := by
    have := Nat.mul_lt_mul'' a.isLt b.isLt
    simpa using this
  have e : (I32.unsigned a * I32.unsigned b).fdiv I32.modulus = ((a.toNat * b.toNat / 2 ^ 32 : Nat) : Int) := by
    rw [Int.fdiv_eq_ediv_of_nonneg _ (by decide)]
    simp only [I32.unsigned, I32.modulus]
    rw [Int.natCast_ediv, Int.natCast_mul]
    rfl
  rw [I32.mulhu, e, I32.repr, BitVec.ofInt_natCast]
  simp only [high, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt (Nat.lt_trans a.isLt (by decide)), Nat.mod_eq_of_lt (Nat.lt_trans b.isLt (by decide)),
    Nat.mod_eq_of_lt hp]

theorem high_mul_signed (a b : BitVec 32) : high (a.signExtend 64 * b.signExtend 64) = I32.mulhs a b := by
  have ha := a.toInt_lt
  have ha' := a.le_toInt
  have hb := b.toInt_lt
  have hb' := b.le_toInt
  have e : (a.signExtend 64 * b.signExtend 64) = BitVec.ofInt 64 (a.toInt * b.toInt) := by
    rw [BitVec.ofInt_mul, BitVec.signExtend, BitVec.signExtend]
  rw [e, I32.mulhs, I32.repr]
  simp only [I32.signed]
  generalize a.toInt * b.toInt = z
  apply BitVec.eq_of_toNat_eq
  rw [Int.fdiv_eq_ediv_of_nonneg _ (by decide)]
  simp only [high, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofInt, Nat.shiftRight_eq_div_pow,
    I32.modulus]
  omega

theorem Rep.mulhu (h₁ : Rep A v₁ w₁) (h₂ : Rep A v₂ w₂) :
    Rep A (Val.mulhu v₁ v₂) (high (w₁.setWidth 64 * w₂.setWidth 64)) := by
  values
  rw [show w₁ = _ from h₁, show w₂ = _ from h₂]; exact high_mul _ _

theorem Rep.mulhs (h₁ : Rep A v₁ w₁) (h₂ : Rep A v₂ w₂) :
    Rep A (Val.mulhs v₁ v₂) (high (w₁.signExtend 64 * w₂.signExtend 64)) := by
  values
  rw [show w₁ = _ from h₁, show w₂ = _ from h₂]; exact high_mul_signed _ _

/-! ## Constants -/

theorem Rep.movt {n : Int32} (hn : n.toNat < 65536) (h : Rep A v w) :
    Rep A (Val.or (Val.and v (.Vint 65535)) (.Vint (I32.shl n 16))) ((n.setWidth 16 ++ w.setWidth 16 : BitVec 32)) := by
  values
  rw [show w = _ from h]
  simp only [Rep, Val.and, Val.or, I32.and, I32.or, I32.shl, BitVec.shiftLeft_eq']
  rename_i x
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hb : ∀ j, 16 ≤ j → n.getLsbD j = false := fun j hj =>
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hn (Nat.pow_le_pow_right (n := 2) (by decide) hj))
  have hm : ∀ j, (65535 : BitVec 32).getLsbD j = decide (j < 16) := by
    intro j
    change Nat.testBit 65535 j = _
    exact Nat.testBit_two_pow_sub_one 16 j
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, hm, hi,
    show (16 : Int32).toNat = 16 from rfl, decide_true, Bool.true_and]
  by_cases h : i < 16
  · simp [h]
  · simp [h, show i - 16 < 16 by omega]

/-! ## Constants of operands -/

theorem immediate_some {n : Int32} {o : Operand} (h : immediate n = some o) (s : MState) : operand s o = some n := by
  unfold immediate at h
  obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp h
  have := List.find?_some hk
  exact congrArg some (eq_of_beq this)

theorem shift_some {r : Ireg} {ty t : BitVec 2} {n : Int32} {q : Reg} {k : BitVec 5} (h : shift r ty n = some (q,t,k)) :
    q = num r ∧ (n = 0 ∧ t = 0 ∧ k = 0 ∨ t = ty ∧ k.toNat = n.toNat ∧ 0 < n.toNat ∧ n.toNat < 32) := by
  unfold shift at h
  split at h
  · cases h; exact ⟨rfl, .inl ⟨by assumption, rfl, rfl⟩⟩
  · rename_i h0
    split at h <;> cases h
    refine ⟨rfl, .inr ⟨rfl, ?_, ?_, by assumption⟩⟩
    · rw [BitVec.toNat_setWidth]; omega
    · refine Nat.pos_of_ne_zero fun e => h0 (BitVec.eq_of_toNat_eq e)

end LCC.ARM.A32
