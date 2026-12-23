/-
  Machine words that stand for CompCert values.

  `Rep A v w` says that the 64-bit register contents `w` stands for `v` when
  block `b` begins at address `A b`. A 32-bit value only fixes the low half
  of its register, and an undefined value fixes nothing. The operations of
  the assembly semantics are mirrored by the machine operations.
-/
import LCC.AArch64.Machine.Lower

namespace LCC.AArch64.Machine
open Asm

/-- The address where a block begins. Not every block has one. -/
abbrev Place := Block → Option Address

def Rep (A : Place) : Val → BitVec 64 → Prop
  | .Vundef, _ => True
  | .Vint n, w => w.setWidth 32 = n
  | .Vlong n, w => w = n
  | .Vfloat f, w => w = Float.to_bits f
  | .Vsingle f, w => w.setWidth 32 = Float32'.to_bits f
  | .Vptr b ofs, w => ∃ a, A b = some a ∧ w = a + ofs

variable {A : Place} {v v₁ v₂ v₃ : Val} {w w₁ w₂ w₃ : BitVec 64}

theorem Rep.undef : Rep A .Vundef w := trivial

theorem Rep.long (n : Int64) : Rep A (.Vlong n) n := rfl

theorem Rep.int (n : Int32) : Rep A (.Vint n) (n.setWidth 64) := by
  simp only [Rep]
  exact BitVec.setWidth_setWidth_of_le n (by decide)

theorem Rep.mono {A' : Place} (sub : ∀ b a, A b = some a → A' b = some a) (h : Rep A v w) :
    Rep A' v w := by
  cases v <;> first | exact h | skip
  obtain ⟨a, ha, rfl⟩ := h
  exact ⟨a, sub _ _ ha, rfl⟩

@[simp] theorem low_low (x : BitVec 32) : (x.setWidth 64).setWidth 32 = x :=
  BitVec.setWidth_setWidth_of_le x (by decide)

/-- The low half of `w` stands for `v`, if `v` is a 32-bit integer. This is
    what 32-bit instructions need of their operands. -/
def Low (v : Val) (w : BitVec 64) : Prop := ∀ n, v = .Vint n → w.setWidth 32 = n

theorem Rep.low (h : Rep A v w) : Low v w := by
  intro n e
  subst e
  exact h

theorem Low.rep (n : Int32) (h : w.setWidth 32 = n) : Rep A (.Vint n) w := h

set_option hygiene false in
/-- Case analysis on operands, with the undefined results dismissed. -/
macro "values" : tactic =>
  `(tactic| first
    | (cases v <;> first | exact trivial | skip)
    | (cases v₁ <;> cases v₂ <;> first | exact trivial | skip))

/-! ## Sums -/

theorem Rep.addl (h₁ : Rep A v₁ w₁) (h₂ : Rep A v₂ w₂) : Rep A (Val.addl v₁ v₂) (w₁ + w₂) := by
  values
  · rw [show w₁ = _ from h₁, show w₂ = _ from h₂]; rfl
  · obtain ⟨a, ha, rfl⟩ := h₂
    rw [show w₁ = _ from h₁]
    exact ⟨a, ha, by simp only [POfs.add, POfs.of_int64, I64.add, POfs.repr, I64.repr_unsigned]; ac_rfl⟩
  · obtain ⟨a, ha, rfl⟩ := h₁
    rw [show w₂ = _ from h₂]
    exact ⟨a, ha, by simp only [POfs.add, POfs.of_int64, I64.add, POfs.repr, I64.repr_unsigned]; ac_rfl⟩

theorem Rep.subl (h₁ : Rep A v₁ w₁) (h₂ : Rep A v₂ w₂) : Rep A (Val.subl v₁ v₂) (w₁ - w₂) := by
  values
  · rw [show w₁ = _ from h₁, show w₂ = _ from h₂]; rfl
  · obtain ⟨a, ha, rfl⟩ := h₁
    rw [show w₂ = _ from h₂]
    refine ⟨a, ha, ?_⟩
    simp only [POfs.sub, POfs.of_int64, I64.sub, BitVec.sub_eq_add_neg, POfs.repr, I64.repr_unsigned]; ac_rfl
  · obtain ⟨a, ha, rfl⟩ := h₁
    obtain ⟨a', ha', rfl⟩ := h₂
    simp only [Val.subl]
    split
    · contradiction
    split
    · rename_i e
      subst e
      cases ha.symm.trans ha'
      simp only [Rep, POfs.to_int64, POfs.sub, I64.sub, I64.repr, POfs.unsigned, I64.unsigned]
      rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      bv_omega
    · trivial

theorem low_add (a b : BitVec 64) : a.setWidth 32 + b.setWidth 32 = (a + b).setWidth 32 :=
  (BitVec.setWidth_add a b (by decide)).symm

theorem Rep.add (h₁ : Low v₁ w₁) (h₂ : Low v₂ w₂) :
    Rep A (Val.add v₁ v₂) ((w₁.setWidth 32 + w₂.setWidth 32).setWidth 64) := by
  values
  simp only [Rep, Val.add, I32.add, low_low]
  rw [h₁ _ rfl, h₂ _ rfl]

theorem Rep.sub (h₁ : Low v₁ w₁) (h₂ : Low v₂ w₂) :
    Rep A (Val.sub v₁ v₂) ((w₁.setWidth 32 - w₂.setWidth 32).setWidth 64) := by
  values
  simp only [Rep, Val.sub, I32.sub, low_low]
  rw [h₁ _ rfl, h₂ _ rfl]

theorem not_add_one {n : Nat} (a b : BitVec n) : a + ~~~b + (BitVec.ofBool true).setWidth n = a - b := by
  rw [BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add, BitVec.add_assoc]
  congr 2
  apply BitVec.eq_of_toNat_eq
  simp

theorem add_zero {n : Nat} (a b : BitVec n) : a + b + (BitVec.ofBool false).setWidth n = a + b := by simp

theorem addSub_value (sf sub : Bool) (a b : BitVec 64) : (addSub sf sub a b).1 =
    sized sf (fun a b => if sub then a - b else a + b) a b := by
  cases sf <;> cases sub <;>
    simp only [addSub, addWithCarry, sized, if_true, if_false, Bool.false_eq_true, not_add_one, add_zero]

theorem Rep.addSub_addl (h₁ : Rep A v₁ w₁) (h₂ : Rep A v₂ w₂) :
    Rep A (Val.addl v₁ v₂) (addSub true false w₁ w₂).1 := by
  rw [addSub_value]; exact h₁.addl h₂

theorem Rep.addSub_subl (h₁ : Rep A v₁ w₁) (h₂ : Rep A v₂ w₂) :
    Rep A (Val.subl v₁ v₂) (addSub true true w₁ w₂).1 := by
  rw [addSub_value]; exact h₁.subl h₂

theorem Rep.addSub_add (h₁ : Low v₁ w₁) (h₂ : Low v₂ w₂) :
    Rep A (Val.add v₁ v₂) (addSub false false w₁ w₂).1 := by
  rw [addSub_value]; exact .add h₁ h₂

theorem Rep.addSub_sub (h₁ : Low v₁ w₁) (h₂ : Low v₂ w₂) :
    Rep A (Val.sub v₁ v₂) (addSub false true w₁ w₂).1 := by
  rw [addSub_value]; exact .sub h₁ h₂

/-! ## Bitwise operations -/

theorem Rep.andl (h₁ : Rep A v₁ w₁) (h₂ : Rep A v₂ w₂) : Rep A (Val.andl v₁ v₂) (w₁ &&& w₂) := by
  values
  rw [show w₁ = _ from h₁, show w₂ = _ from h₂]; rfl

theorem Rep.orl (h₁ : Rep A v₁ w₁) (h₂ : Rep A v₂ w₂) : Rep A (Val.orl v₁ v₂) (w₁ ||| w₂) := by
  values
  rw [show w₁ = _ from h₁, show w₂ = _ from h₂]; rfl

theorem Rep.xorl (h₁ : Rep A v₁ w₁) (h₂ : Rep A v₂ w₂) : Rep A (Val.xorl v₁ v₂) (w₁ ^^^ w₂) := by
  values
  rw [show w₁ = _ from h₁, show w₂ = _ from h₂]; rfl

theorem Rep.and (h₁ : Low v₁ w₁) (h₂ : Low v₂ w₂) :
    Rep A (Val.and v₁ v₂) ((w₁.setWidth 32 &&& w₂.setWidth 32).setWidth 64) := by
  values
  simp only [Rep, Val.and, I32.and, low_low]
  rw [h₁ _ rfl, h₂ _ rfl]

theorem Rep.or (h₁ : Low v₁ w₁) (h₂ : Low v₂ w₂) :
    Rep A (Val.or v₁ v₂) ((w₁.setWidth 32 ||| w₂.setWidth 32).setWidth 64) := by
  values
  simp only [Rep, Val.or, I32.or, low_low]
  rw [h₁ _ rfl, h₂ _ rfl]

theorem Rep.xor (h₁ : Low v₁ w₁) (h₂ : Low v₂ w₂) :
    Rep A (Val.xor v₁ v₂) ((w₁.setWidth 32 ^^^ w₂.setWidth 32).setWidth 64) := by
  values
  simp only [Rep, Val.xor, I32.xor, low_low]
  rw [h₁ _ rfl, h₂ _ rfl]

theorem Rep.notl (h : Rep A v w) : Rep A (Val.notl v) (~~~w) := by
  values
  rw [show w = _ from h]
  simp only [Rep, Val.notl, I64.not, I64.xor, I64.mone_allOnes, BitVec.xor_allOnes]

theorem Low.notint (h : Low v w) : Low (Val.notint v) (~~~w) := by
  intro n e
  cases v <;> try contradiction
  cases e
  simp only [I32.not, I32.xor, I32.mone_allOnes, BitVec.xor_allOnes]
  rw [← h _ rfl, BitVec.setWidth_not (by decide)]

/-! ## Shifts by constants -/

theorem amount_some {sf : Bool} {n : Int32} {k : BitVec 6} (h : amount sf n = some k) :
    k.toNat = n.toNat ∧ n.toNat < (if sf then 64 else 32) := by
  unfold amount at h
  by_cases lt : n.toNat < (if sf then 64 else 32)
  · rw [if_pos lt] at h
    cases h
    refine ⟨?_, lt⟩
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt]
    split at lt <;> omega
  · rw [if_neg lt] at h
    contradiction

theorem small_count (n : Int32) (h : n.toNat < 64) : (I64.repr (I32.unsigned n)).toNat = n.toNat := by
  simp only [I64.repr, I32.unsigned, BitVec.toNat_ofInt]
  omega

theorem shiftReg_int {type : BitVec 2} {k : BitVec 6} (h : k.toNat < 32) :
    shiftReg false type k w = some ((shiftConst type k.toNat (w.setWidth 32)).setWidth 64) := by
  simp [shiftReg, h]

theorem Rep.shift_long {s : ShiftOp} {type : BitVec 2} {k : BitVec 6} (h : Rep A v w)
    (hs : shiftOperand true s = some (type, k)) :
    ∃ x, shiftReg true type k w = some x ∧ Rep A (eval_shift_op_long v s) x := by
  refine ⟨_, rfl, ?_⟩
  cases s <;> simp only [shiftOperand, Option.map_eq_some_iff, Prod.mk.injEq] at hs
  case SOnone =>
    obtain ⟨rfl, rfl⟩ := hs
    simpa [shiftConst, eval_shift_op_long] using h
  all_goals
    obtain ⟨k', hk, rfl, rfl⟩ := hs
    obtain ⟨hk, lt⟩ := amount_some hk
    cases v <;> first | exact trivial | skip
    rw [show w = _ from h, hk]
    simp only [eval_shift_op_long, Val.shll, Val.shrlu, Val.shrl, Val.rorl]
    first
      | (split
         · simp [Rep, shiftConst, I64.shl', I64.shl, I64.shru', I64.shru, I64.shr', I64.shr,
             small_count _ lt, BitVec.shiftLeft_eq', BitVec.ushiftRight_eq', BitVec.sshiftRight_eq']
         · trivial)
      | simp [Rep, shiftConst, I64.ror, small_count _ lt]

theorem Low.shift_int {s : ShiftOp} {type : BitVec 2} {k : BitVec 6} (h : Low v w)
    (hs : shiftOperand false s = some (type, k)) :
    ∃ x, shiftReg false type k w = some x ∧ Low (eval_shift_op_int v s) x := by
  cases s <;> simp only [shiftOperand, Option.map_eq_some_iff, Prod.mk.injEq] at hs
  case SOnone =>
    obtain ⟨rfl, rfl⟩ := hs
    refine ⟨_, shiftReg_int (by decide), fun n e => ?_⟩
    rw [low_low, h n e]
    simp [shiftConst]
  all_goals
    obtain ⟨k', hk, rfl, rfl⟩ := hs
    obtain ⟨hk, lt⟩ := amount_some hk
    refine ⟨_, shiftReg_int (by simpa [hk] using lt), fun n e => ?_⟩
    cases v <;> first | contradiction | skip
    simp only [eval_shift_op_int, Val.shl, Val.shru, Val.shr, Val.ror] at e
    rw [low_low, h _ rfl, hk]
    first
      | (split at e <;> cases e
         simp [shiftConst, I32.shl, I32.shru, I32.shr,
           BitVec.shiftLeft_eq', BitVec.ushiftRight_eq', BitVec.sshiftRight_eq'])
      | (cases e; simp [shiftConst, I32.ror])

end LCC.AArch64.Machine
