/- Condition flags of the assembly semantics and of the machine. -/
import LCC.AArch64.Machine.Access

namespace LCC.AArch64.Machine
open Asm

variable {A : Place} {zones : Zones} {m : Mem} {v v₁ v₂ : Val} {w w₁ w₂ : BitVec 64}

/-- A flag value that is known agrees with the machine flag. -/
def Bit (v : Val) (b : Bool) : Prop := ∀ n, v = .Vint n → n = if b then 1 else 0

theorem Bit.undef (b : Bool) : Bit .Vundef b := fun _ h => by contradiction

theorem Bit.ofBool (b : Bool) : Bit (Val.of_bool b) b := by
  intro n h
  cases b <;> cases h <;> rfl

theorem Bit.ofOpt {o : Option Bool} {b : Bool} (h : ∀ x, o = some x → x = b) : Bit (Val.of_optbool o) b := by
  cases o with
  | none => exact .undef b
  | some x =>
    rw [← h x rfl]
    cases x <;> intro n e <;> cases e <;> rfl

theorem Bit.total {o : Option Bool} {b : Bool} (h : ∀ x, o = some x → x = b) :
    Bit (Val.maketotal (o.map Val.of_bool)) b := by
  cases o with
  | none => exact .undef b
  | some x => rw [← h x rfl]; exact .ofBool _

/-! ## Subtraction -/

theorem toInt_not {n : Nat} (hn : 0 < n) (y : BitVec n) : (~~~y).toInt = -y.toInt - 1 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  have := y.isLt
  have e : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  simp only [BitVec.toInt_eq_toNat_cond, BitVec.toNat_not, Nat.succ_eq_add_one] at *
  rw [e] at *
  split <;> split <;> omega

/-- The flags of a comparison, in terms of the compared numbers. -/
def difference {n : Nat} (x y : BitVec n) : Flags :=
  { n := (x - y).msb, z := x == y, c := !x.ult y, v := x.ssubOverflow y }

theorem compare_flags {n : Nat} (hn : 0 < n) (x y : BitVec n) :
    addWithCarry x (~~~y) true = (x - y, difference x y) := by
  have r : x + ~~~y + (BitVec.ofBool true).setWidth n = x - y := not_add_one x y
  simp only [addWithCarry, difference]
  rw [r]
  congr 2
  · rw [Bool.eq_iff_iff]
    simp only [beq_iff_eq, BitVec.sub_eq_iff_eq_add, BitVec.zero_add]
  · rw [Bool.eq_iff_iff]
    simp only [bne_iff_ne, BitVec.toNat_not, BitVec.toNat_sub, Bool.toNat_true, Bool.not_eq_true',
      BitVec.ult_eq_decide, decide_eq_false_iff_not]
    have := x.isLt
    have := y.isLt
    by_cases h : x.toNat < y.toNat
    · rw [Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [show 2 ^ n - y.toNat + x.toNat = (x.toNat - y.toNat) + 2 ^ n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
      omega
  · rw [toInt_not hn, Bool.eq_iff_iff]
    simp only [bne_iff_ne, Bool.toNat_true]
    by_cases h : x.ssubOverflow y = true
    · simp only [h, iff_true]
      have := (x - y).toInt_lt
      have := (x - y).le_toInt
      simp only [BitVec.ssubOverflow, Bool.or_eq_true, decide_eq_true_eq] at h
      omega
    · refine ⟨fun h' => absurd ?_ h', fun h' => absurd h' h⟩
      rw [BitVec.toInt_sub_of_not_ssubOverflow h]
      omega

theorem addSub_long (a b : BitVec 64) : addSub true true a b = (a - b, difference a b) := by
  simp only [addSub, if_true, compare_flags (by decide : 0 < 64)]

theorem addSub_int (a b : BitVec 64) : addSub false true a b =
    ((a.setWidth 32 - b.setWidth 32).setWidth 64, difference (a.setWidth 32) (b.setWidth 32)) := by
  simp only [addSub, if_true, Bool.false_eq_true, if_false, compare_flags (by decide : 0 < 32)]

/-! ## Comparison of integers and pointers -/

/-- The flags after a comparison stand for the four flag values. -/
structure Match (rs : Regset) (f : Flags) : Prop where
  n : Bit (rs (.CR .CN)) f.n
  z : Bit (rs (.CR .CZ)) f.z
  v : Bit (rs (.CR .CV)) f.v

theorem negative_msb (x : Int32) : Bit (.Vint (I32.negative x)) x.msb := by
  have e : I32.lt x I32.zero = x.msb := by
    rw [BitVec.msb_eq_toInt]
    exact BitVec.slt_eq_decide
  intro n h
  cases h
  simp only [I32.negative, e]
  rfl

theorem negativel_msb (x : Int64) : Bit (.Vint (I32.repr (I64.unsigned (I64.negative x)))) x.msb := by
  have e : I64.lt x I64.zero = x.msb := by
    rw [BitVec.msb_eq_toInt]
    exact BitVec.slt_eq_decide
  intro n h
  cases h
  simp only [I64.negative, e]
  cases x.msb <;> rfl

theorem overflow_int (x y : Int32) : Bit (.Vint (I32.sub_overflow x y I32.zero)) (x.ssubOverflow y) := by
  intro n h
  cases h
  have e : (I32.min_signed ≤ I32.signed x - I32.signed y - I32.signed I32.zero ∧
      I32.signed x - I32.signed y - I32.signed I32.zero ≤ I32.max_signed) ↔ ¬x.ssubOverflow y = true := by
    simp only [I32.signed, I32.min_signed, I32.max_signed, show (I32.zero : Int32).toInt = 0 from rfl,
      BitVec.ssubOverflow, Bool.or_eq_true, decide_eq_true_eq]
    omega
  simp only [I32.sub_overflow, e]
  cases x.ssubOverflow y <;> rfl

theorem overflow_long (x y : Int64) :
    Bit (.Vint (I32.repr (I64.unsigned (I64.sub_overflow x y I64.zero)))) (x.ssubOverflow y) := by
  intro n h
  cases h
  have e : (I64.min_signed ≤ I64.signed x - I64.signed y - I64.signed I64.zero ∧
      I64.signed x - I64.signed y - I64.signed I64.zero ≤ I64.max_signed) ↔ ¬x.ssubOverflow y = true := by
    simp only [I64.signed, I64.min_signed, I64.max_signed, show (I64.zero : Int64).toInt = 0 from rfl,
      BitVec.ssubOverflow, Bool.or_eq_true, decide_eq_true_eq]
    omega
  simp only [I64.sub_overflow, e]
  cases x.ssubOverflow y <;> rfl

/-- Weakly valid pointers point into the address space, not to zero. -/
theorem Layout.weak (lay : Layout A zones m) {b : Block} {o : Ptrofs} {a : Address} (ha : A b = some a)
    (h : Val.weak_valid_ptr (Mem.valid_pointer m) b (POfs.unsigned o) = true) :
    0 < a.toNat ∧ a.toNat + o.toNat < 2 ^ 64 := by
  simp only [Val.weak_valid_ptr, Bool.or_eq_true, Mem.valid_pointer_nonempty_perm] at h
  rcases h with h | h
  all_goals
    obtain ⟨a', ha', pos, hi⟩ := lay.placed _ _ (by simp only [POfs.unsigned, I64.unsigned]; omega) h
    cases ha.symm.trans ha'
    simp only [POfs.unsigned, I64.unsigned] at hi
    omega

theorem Layout.nonzero (lay : Layout A zones m) {b : Block} {o : Ptrofs} {a : Address} (ha : A b = some a)
    (h : Val.weak_valid_ptr (Mem.valid_pointer m) b (POfs.unsigned o) = true) : a + o ≠ 0 := by
  obtain ⟨pos, hi⟩ := lay.weak ha h
  intro e
  have := congrArg BitVec.toNat e
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt hi] at this
  change _ = 0 at this
  omega

theorem different (c : Comparison) {x y : Int64} (h : x ≠ y) {b : Bool}
    (hb : Val.cmp_different_blocks c = some b) : b = I64.cmpu c x y := by
  have : I64.eq x y = false := by simpa [I64.eq] using h
  cases c <;> cases hb <;> simp only [I64.cmpu, this] <;> rfl

/-- A pointer comparison that is defined is a comparison of addresses. -/
theorem Layout.unsigned (lay : Layout A zones m) (c : Comparison)
    (h₁ : Rep A v₁ w₁) (h₂ : Rep A v₂ w₂) {b : Bool} (h : Val.cmplu_bool (Mem.valid_pointer m) c v₁ v₂ = some b) :
    b = I64.cmpu c w₁ w₂ := by
  cases v₁ <;> cases v₂ <;> try contradiction
  · rw [show w₁ = _ from h₁, show w₂ = _ from h₂]
    exact (Option.some.inj h).symm
  · obtain ⟨a, ha, rfl⟩ := h₂
    simp only [Val.cmplu_bool, show LCC.Archi.ptr64 = true from rfl, Bool.not_true, Bool.false_eq_true, if_false] at h
    split at h <;> try contradiction
    rename_i valid
    rw [Bool.and_eq_true] at valid
    refine different c ?_ h
    rw [show w₁ = _ from h₁, show _ = I64.zero from eq_of_beq valid.1]
    exact (lay.nonzero ha valid.2).symm
  · obtain ⟨a, ha, rfl⟩ := h₁
    simp only [Val.cmplu_bool, show LCC.Archi.ptr64 = true from rfl, Bool.not_true, Bool.false_eq_true, if_false] at h
    split at h <;> try contradiction
    rename_i valid
    rw [Bool.and_eq_true] at valid
    refine different c ?_ h
    rw [show w₂ = _ from h₂, show _ = I64.zero from eq_of_beq valid.1]
    exact lay.nonzero ha valid.2
  · obtain ⟨a₁, ha₁, rfl⟩ := h₁
    obtain ⟨a₂, ha₂, rfl⟩ := h₂
    simp only [Val.cmplu_bool, show LCC.Archi.ptr64 = true from rfl, Bool.not_true, Bool.false_eq_true, if_false] at h
    split at h
    · rename_i e
      subst e
      cases ha₁.symm.trans ha₂
      split at h <;> try contradiction
      rename_i valid
      rw [Bool.and_eq_true] at valid
      obtain ⟨-, hi₁⟩ := lay.weak ha₁ valid.1
      obtain ⟨-, hi₂⟩ := lay.weak ha₁ valid.2
      cases h
      rename_i o₁ o₂
      have eq : I64.eq (a₁ + o₁) (a₁ + o₂) = I64.eq o₁ o₂ := by
        rw [Bool.eq_iff_iff]
        simp only [I64.eq, beq_iff_eq, BitVec.add_right_inj]
      have lt : ∀ {x y : BitVec 64}, a₁.toNat + x.toNat < 2 ^ 64 → a₁.toNat + y.toNat < 2 ^ 64 →
          I64.ltu (a₁ + x) (a₁ + y) = I64.ltu x y := by
        intro x y hx hy
        simp only [I64.ltu, BitVec.ult_eq_decide, BitVec.toNat_add, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]
        exact decide_eq_decide.mpr (by omega)
      change I64.cmpu c o₁ o₂ = _
      cases c <;> simp only [I64.cmpu, eq, lt hi₁ hi₂, lt hi₂ hi₁]
    · rename_i ne
      split at h <;> try contradiction
      rename_i valid
      simp only [Bool.and_eq_true, Mem.valid_pointer_nonempty_perm] at valid
      refine different c (fun e => ne ?_) h
      refine (lay.same ha₁ ha₂ (show 0 ≤ POfs.unsigned _ from Int.natCast_nonneg _) (show 0 ≤ POfs.unsigned _ from Int.natCast_nonneg _) valid.1 valid.2 ?_).1
      rwa [ofInt_unsigned, ofInt_unsigned]

theorem Rep.compare (rs : Regset) (lay : Layout A zones m) (h₁ : Rep A v₁ w₁) (h₂ : Rep A v₂ w₂) :
    let rs' := compare_long rs v₁ v₂ m
    Match rs' (difference w₁ w₂) ∧ Bit (rs' (.CR .CC)) (difference w₁ w₂).c := by
  simp only [compare_long]
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩ <;> simp only [set_flags]
  · have r : Rep A (Val.subl v₁ v₂) (w₁ - w₂) := h₁.subl h₂
    change Bit _ (w₁ - w₂).msb
    generalize Val.subl v₁ v₂ = v at r
    cases v <;> first | exact .undef _ | skip
    rw [show w₁ - w₂ = _ from r]
    exact negativel_msb _
  · exact .total fun _ h => lay.unsigned .Ceq h₁ h₂ h
  · cases v₁ <;> cases v₂ <;> first | exact .undef _ | skip
    rw [show w₁ = _ from h₁, show w₂ = _ from h₂]
    exact overflow_long _ _
  · exact .total fun _ h => lay.unsigned .Cge h₁ h₂ h

theorem Low.compare (rs : Regset) (h₁ : Low v₁ w₁) (h₂ : Low v₂ w₂) :
    let rs' := compare_int rs v₁ v₂ m
    let f := difference (w₁.setWidth 32) (w₂.setWidth 32)
    Match rs' f ∧ Bit (rs' (.CR .CC)) f.c := by
  simp only [compare_int]
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩ <;> simp only [set_flags]
  all_goals
    cases v₁ <;> cases v₂ <;> first | exact .undef _ | skip
    simp only [h₁ _ rfl, h₂ _ rfl]
  · exact negative_msb _
  · exact .ofOpt fun _ h => (Option.some.inj h).symm
  · exact overflow_int _ _
  · exact .ofOpt fun _ h => (Option.some.inj h).symm

/-! ## Conditions -/

/-- Conditions that read the carry flag. -/
def readsCarry : Testcond → Bool
  | .TChs | .TClo | .TChi | .TCls => true
  | _ => false

theorem flag_eq {rs : Regset} {c : Crbit} {b : Bool} {n : Int32} (h : Bit (rs (.CR c)) b)
    (e : Asm.flag rs c = some n) : n = if b then 1 else 0 := by
  unfold Asm.flag at e
  split at e
  · cases e
    exact h _ (by assumption)
  · contradiction

theorem Match.cond {rs : Regset} {f : Flags} (h : Match rs f) {c : Testcond}
    (hc : readsCarry c = true → Bit (rs (.CR .CC)) f.c) {b : Bool} (e : eval_testcond c rs = some b) :
    holds (condition c) f = b := by
  obtain ⟨n, z, k, v⟩ := f
  obtain ⟨hn, hz, hv⟩ := h
  cases c <;> simp only [eval_testcond, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq, readsCarry, forall_const] at e hc
  case TCeq | TCne =>
    obtain ⟨_, z', rfl⟩ := e
    rw [flag_eq hz z']
    cases n <;> cases z <;> cases k <;> cases v <;> rfl
  case TChs | TClo =>
    obtain ⟨_, c', rfl⟩ := e
    rw [flag_eq hc c']
    cases n <;> cases z <;> cases k <;> cases v <;> rfl
  case TCmi | TCpl =>
    obtain ⟨_, n', rfl⟩ := e
    rw [flag_eq hn n']
    cases n <;> cases z <;> cases k <;> cases v <;> rfl
  case TChi | TCls =>
    obtain ⟨_, c', _, z', rfl⟩ := e
    rw [flag_eq hc c', flag_eq hz z']
    cases n <;> cases z <;> cases k <;> cases v <;> rfl
  case TCge | TClt =>
    obtain ⟨_, v', _, n', rfl⟩ := e
    rw [flag_eq hv v', flag_eq hn n']
    cases n <;> cases z <;> cases k <;> cases v <;> rfl
  case TCgt | TCle =>
    obtain ⟨_, v', _, n', _, z', rfl⟩ := e
    rw [flag_eq hv v', flag_eq hn n', flag_eq hz z']
    cases n <;> cases z <;> cases k <;> cases v <;> rfl

/-! ## Comparisons by addition and by AND -/

/-- Comparing with a negative number by adding its magnitude. The carry flag
    disagrees for zero, the overflow flag for the least number. -/
theorem addition_flags {n : Nat} (x k : BitVec (n + 1)) (pos : 0 < k.toNat) (small : k.toNat < 2 ^ n) :
    addWithCarry x k false = (x - (-k), difference x (-k)) := by
  have r : x + k + (BitVec.ofBool false).setWidth (n + 1) = x - (-k) := by
    rw [add_zero, BitVec.sub_eq_add_neg, BitVec.neg_neg]
  have e : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have ti : (-k).toInt = -k.toInt := by
    simp only [BitVec.toInt_eq_toNat_cond, BitVec.toNat_neg]
    rw [Nat.mod_eq_of_lt (by omega)]
    split <;> split <;> omega
  simp only [addWithCarry, difference]
  rw [r]
  congr 2
  · rw [Bool.eq_iff_iff]
    simp only [beq_iff_eq, BitVec.sub_eq_iff_eq_add, BitVec.zero_add]
  · rw [Bool.eq_iff_iff]
    simp only [bne_iff_ne, BitVec.toNat_sub, BitVec.toNat_neg, Bool.toNat_false, Bool.not_eq_true',
      BitVec.ult_eq_decide, decide_eq_false_iff_not]
    have := x.isLt
    rw [Nat.mod_eq_of_lt (show 2 ^ (n + 1) - k.toNat < 2 ^ (n + 1) by omega)]
    by_cases h : x.toNat + k.toNat < 2 ^ (n + 1)
    · rw [Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [show 2 ^ (n + 1) - (2 ^ (n + 1) - k.toNat) + x.toNat = (x.toNat + k.toNat - 2 ^ (n + 1)) + 2 ^ (n + 1) by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
  · rw [Bool.eq_iff_iff]
    simp only [bne_iff_ne, Bool.toNat_false]
    by_cases h : x.ssubOverflow (-k) = true
    · simp only [h, iff_true]
      have := (x - (-k)).toInt_lt
      have := (x - (-k)).le_toInt
      simp only [BitVec.ssubOverflow, Bool.or_eq_true, decide_eq_true_eq] at h
      omega
    · refine ⟨fun h' => absurd ?_ h', fun h' => absurd h' h⟩
      rw [BitVec.toInt_sub_of_not_ssubOverflow h]
      omega

/-- ANDS leaves the overflow flag clear, as a comparison with zero does. -/
theorem compare_zero {n : Nat} (x : BitVec (n + 1)) :
    difference x 0#(n + 1) = { n := x.msb, z := x == 0#(n + 1), c := true, v := false } := by
  have := x.toInt_lt
  have := x.le_toInt
  simp only [difference, BitVec.sub_zero, BitVec.ult_eq_decide, BitVec.toNat_ofNat, Nat.zero_mod, Nat.not_lt_zero,
    decide_false, Bool.not_false, BitVec.ssubOverflow, BitVec.toInt_zero, Int.sub_zero]
  congr 1
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
  omega

end LCC.AArch64.Machine
