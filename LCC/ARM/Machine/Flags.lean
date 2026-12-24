/- Condition flags of the assembly semantics and of the machine. -/
import LCC.ARM.Machine.Layout

namespace LCC.ARM.A32
open Asm

variable {A : Place} {fixed : Address → Prop} {m : Mem} {v v₁ v₂ : Val} {w w₁ w₂ : BitVec 32}

def bitVal (b : Bool) : Int32 := if b then 1 else 0

/-- A flag value that is known agrees with the machine flag. -/
def Bit (v : Val) (b : Bool) : Prop := v = .Vundef ∨ v = .Vint (bitVal b)

theorem Bit.undef (b : Bool) : Bit .Vundef b := .inl rfl

theorem Bit.ofBool (b : Bool) : Bit (Val.of_bool b) b := by cases b <;> exact .inr rfl

theorem Bit.ofOpt {o : Option Bool} {b : Bool} (h : ∀ x, o = some x → x = b) : Bit (Val.of_optbool o) b := by
  cases o with
  | none => exact .undef b
  | some x => rw [← h x rfl]; cases x <;> exact .inr rfl

theorem Bit.rep {b : Bool} (h : Bit v b) : Rep A v (bitVal b) := by
  rcases h with rfl | rfl
  · trivial
  · rfl

/-! ## Subtraction -/

theorem toInt_not {n : Nat} (hn : 0 < n) (y : BitVec n) : (~~~y).toInt = -y.toInt - 1 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  have := y.isLt
  have e : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  simp only [BitVec.toInt_eq_toNat_cond, BitVec.toNat_not, Nat.succ_eq_add_one] at *
  rw [e] at *
  split <;> split <;> omega

/-- The flags of a comparison, in terms of the compared numbers. -/
def difference (x y : BitVec 32) : Flags :=
  { n := (x - y).msb, z := x == y, c := !x.ult y, v := x.ssubOverflow y }

theorem compare_flags (x y : BitVec 32) : addWithCarry x (~~~y) true = (x - y, difference x y) := by
  have r : x + ~~~y + (BitVec.ofBool true).setWidth 32 = x - y := not_add_one x y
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
    · rw [show 2 ^ 32 - y.toNat + x.toNat = (x.toNat - y.toNat) + 2 ^ 32 by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
      omega
  · rw [toInt_not (by decide), Bool.eq_iff_iff]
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

theorem addWithCarry_comm (x y : BitVec 32) (c : Bool) : addWithCarry x y c = addWithCarry y x c := by
  simp only [addWithCarry, BitVec.add_comm x y, Nat.add_comm x.toNat, Int.add_comm x.toInt]

/-! ## Comparison of integers and pointers -/

def Flags.get (f : Flags) : Crbit → Bool
  | .CN => f.n
  | .CZ => f.z
  | .CC => f.c
  | .CV => f.v

def Match (rs : Regset) (f : Flags) : Prop := ∀ c, Bit (rs (.CR c)) (f.get c)

theorem negative_msb (x : Int32) : Bit (.Vint (I32.negative x)) x.msb := by
  have e : I32.lt x I32.zero = x.msb := by
    rw [BitVec.msb_eq_toInt]
    exact BitVec.slt_eq_decide
  right
  simp only [I32.negative, e]
  cases x.msb <;> rfl

theorem overflow_int (x y : Int32) : Bit (.Vint (I32.sub_overflow x y I32.zero)) (x.ssubOverflow y) := by
  have e : (I32.min_signed ≤ I32.signed x - I32.signed y - I32.signed I32.zero ∧
      I32.signed x - I32.signed y - I32.signed I32.zero ≤ I32.max_signed) ↔ ¬x.ssubOverflow y = true := by
    simp only [I32.signed, I32.min_signed, I32.max_signed, show (I32.zero : Int32).toInt = 0 from rfl,
      BitVec.ssubOverflow, Bool.or_eq_true, decide_eq_true_eq]
    omega
  right
  simp only [I32.sub_overflow, e]
  cases x.ssubOverflow y <;> rfl

/-- Weakly valid pointers point into the address space, not to zero. -/
theorem Layout.weak (lay : Layout A fixed m) {b : Block} {o : Ptrofs} {a : Address} (ha : A b = some a)
    (h : Val.weak_valid_ptr (Mem.valid_pointer m) b (I32.unsigned o) = true) :
    0 < a.toNat ∧ a.toNat + o.toNat < 2 ^ 32 := by
  simp only [Val.weak_valid_ptr, Bool.or_eq_true, Mem.valid_pointer_nonempty_perm] at h
  rcases h with h | h
  all_goals
    obtain ⟨a', ha', pos, lo, hi⟩ := lay.placed _ _ h
    cases ha.symm.trans ha'
    simp only [I32.unsigned] at lo hi
    omega

theorem Layout.nonzero (lay : Layout A fixed m) {b : Block} {o : Ptrofs} {a : Address} (ha : A b = some a)
    (h : Val.weak_valid_ptr (Mem.valid_pointer m) b (I32.unsigned o) = true) : a + o ≠ 0 := by
  obtain ⟨pos, hi⟩ := lay.weak ha h
  intro e
  have := congrArg BitVec.toNat e
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt hi] at this
  change _ = 0 at this
  omega

theorem different (c : Comparison) {x y : Int32} (h : x ≠ y) {b : Bool}
    (hb : Val.cmp_different_blocks c = some b) : b = I32.cmpu c x y := by
  have : I32.eq x y = false := by simpa [I32.eq] using h
  cases c <;> cases hb <;> simp only [I32.cmpu, this] <;> rfl

theorem weak_mono {vp vp' : ValidPtr} (h : ∀ b o, vp b o = true → vp' b o = true) {b : Block} {o : Int}
    (hv : Val.weak_valid_ptr vp b o = true) : Val.weak_valid_ptr vp' b o = true := by
  simp only [Val.weak_valid_ptr, Bool.or_eq_true] at *
  exact hv.imp (h _ _) (h _ _)

/-- A pointer comparison that is defined is a comparison of addresses. -/
theorem Layout.unsigned (lay : Layout A fixed m) {vp : ValidPtr} (hvp : ∀ b o, vp b o = true → Mem.valid_pointer m b o = true)
    (c : Comparison) (h₁ : Rep A v₁ w₁) (h₂ : Rep A v₂ w₂) {b : Bool} (h : Val.cmpu_bool vp c v₁ v₂ = some b) :
    b = I32.cmpu c w₁ w₂ := by
  cases v₁ <;> cases v₂ <;> try contradiction
  · rw [show w₁ = _ from h₁, show w₂ = _ from h₂]
    exact (Option.some.inj h).symm
  · obtain ⟨a, ha, rfl⟩ := h₂
    simp only [Val.cmpu_bool] at h
    split at h <;> try contradiction
    rename_i valid
    rw [Bool.and_eq_true] at valid
    refine different c ?_ h
    rw [show w₁ = _ from h₁, show _ = I32.zero from eq_of_beq valid.1]
    exact (lay.nonzero ha (weak_mono hvp valid.2)).symm
  · obtain ⟨a, ha, rfl⟩ := h₁
    simp only [Val.cmpu_bool] at h
    split at h <;> try contradiction
    rename_i valid
    rw [Bool.and_eq_true] at valid
    refine different c ?_ h
    rw [show w₂ = _ from h₂, show _ = I32.zero from eq_of_beq valid.1]
    exact lay.nonzero ha (weak_mono hvp valid.2)
  · obtain ⟨a₁, ha₁, rfl⟩ := h₁
    obtain ⟨a₂, ha₂, rfl⟩ := h₂
    simp only [Val.cmpu_bool] at h
    split at h
    · rename_i e
      subst e
      cases ha₁.symm.trans ha₂
      split at h <;> try contradiction
      rename_i valid
      rw [Bool.and_eq_true] at valid
      obtain ⟨-, hi₁⟩ := lay.weak ha₁ (weak_mono hvp valid.1)
      obtain ⟨-, hi₂⟩ := lay.weak ha₁ (weak_mono hvp valid.2)
      cases h
      rename_i o₁ o₂
      have eq : I32.eq (a₁ + o₁) (a₁ + o₂) = I32.eq o₁ o₂ := by
        rw [Bool.eq_iff_iff]
        simp only [I32.eq, beq_iff_eq, BitVec.add_right_inj]
      have lt : ∀ {x y : BitVec 32}, a₁.toNat + x.toNat < 2 ^ 32 → a₁.toNat + y.toNat < 2 ^ 32 →
          I32.ltu (a₁ + x) (a₁ + y) = I32.ltu x y := by
        intro x y hx hy
        simp only [I32.ltu, BitVec.ult_eq_decide, BitVec.toNat_add, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]
        exact decide_eq_decide.mpr (by omega)
      change I32.cmpu c o₁ o₂ = _
      cases c <;> simp only [I32.cmpu, eq, lt hi₁ hi₂, lt hi₂ hi₁]
    · rename_i ne
      split at h <;> try contradiction
      rename_i valid
      rw [Bool.and_eq_true] at valid
      have p₁ := (Mem.valid_pointer_nonempty_perm _ _ _).mp (hvp _ _ valid.1)
      have p₂ := (Mem.valid_pointer_nonempty_perm _ _ _).mp (hvp _ _ valid.2)
      refine different c (fun e => ne ?_) h
      refine (lay.same ha₁ ha₂ p₁ p₂ ?_).1
      rwa [ofInt_unsigned, ofInt_unsigned]

theorem Rep.compare (rs : Regset) (lay : Layout A fixed m) {vp : ValidPtr}
    (hvp : ∀ b o, vp b o = true → Mem.valid_pointer m b o = true) (h₁ : Rep A v₁ w₁) (h₂ : Rep A v₂ w₂) :
    Match (compare_int rs v₁ v₂ vp) (difference w₁ w₂) := by
  intro c
  cases c <;> simp only [compare_int, set_flags, Flags.get, difference]
  · have r : Rep A (Val.sub v₁ v₂) (w₁ - w₂) := h₁.sub h₂
    generalize Val.sub v₁ v₂ = v at r
    cases v <;> first | exact .undef _ | skip
    rw [show w₁ - w₂ = _ from r]
    exact negative_msb _
  · exact .ofOpt fun _ h => lay.unsigned hvp .Ceq h₁ h₂ h
  · exact .ofOpt fun _ h => lay.unsigned hvp .Cge h₁ h₂ h
  · cases v₁ <;> cases v₂ <;> first | exact .undef _ | skip
    rw [show w₁ = _ from h₁, show w₂ = _ from h₂]
    exact overflow_int _ _

theorem Match.undef (rs : Regset) (f : Flags) : Match (undef_flags rs) f := fun _ => .undef _

/-! ## Addition -/

theorem Rep.addition (rs : Regset) (h₁ : Rep A v₁ w₁) (h₂ : Rep A v₂ w₂) :
    Match (addFlags rs v₁ v₂) (addWithCarry w₁ w₂ false).2 := by
  unfold addFlags
  split
  · rename_i x y
    rw [show w₁ = _ from h₁, show w₂ = _ from h₂]
    have e : x + y + (BitVec.ofBool false).setWidth 32 = x + y := add_zero x y
    intro c
    cases c <;> simp only [set_flags, Flags.get, addWithCarry, e]
    · exact negative_msb _
    · exact .ofBool _
    · right
      simp only [I32.add_carry, I32.unsigned, I32.modulus, show (I32.zero : Int32).toNat = 0 from rfl, Bool.toNat_false,
        BitVec.toNat_add]
      by_cases h : x.toNat + y.toNat < 2 ^ 32
      · rw [if_pos (by omega), Nat.mod_eq_of_lt h]
        simp [bitVal]
        rfl
      · rw [if_neg (by omega), show ((x.toNat + y.toNat) % 2 ^ 32 != x.toNat + y.toNat + 0) = true by
          rw [bne_iff_ne]; have := Nat.mod_lt (x.toNat + y.toNat) (show 0 < 2 ^ 32 by decide); omega]
        rfl
    · right
      have h' := @BitVec.toInt_add 32 x y
      simp only [I32.add_overflow, I32.signed, I32.min_signed, I32.max_signed, show (I32.zero : Int32).toInt = 0 from rfl,
        Bool.toNat_false, h']
      have := x.toInt_lt
      have := x.le_toInt
      have := y.toInt_lt
      have := y.le_toInt
      by_cases h : -2147483648 ≤ x.toInt + y.toInt + 0 ∧ x.toInt + y.toInt + 0 ≤ 2147483647
      · rw [if_pos h, show ((x.toInt + y.toInt).bmod (2 ^ 32) != x.toInt + y.toInt + ((0 : Nat) : Int)) = false by
          rw [bne_eq_false_iff_eq, Int.bmod_eq_of_le (by omega) (by omega)]; omega]
        rfl
      · rw [if_neg h, show ((x.toInt + y.toInt).bmod (2 ^ 32) != x.toInt + y.toInt + ((0 : Nat) : Int)) = true by
          rw [bne_iff_ne]
          have := @Int.bmod_lt (x.toInt + y.toInt) (2 ^ 32) (by decide)
          have := @Int.le_bmod (x.toInt + y.toInt) (2 ^ 32) (by decide)
          omega]
        rfl
  · exact .undef _ _

/-! ## Conditions -/

theorem Match.cond {rs : Regset} {f : Flags} (h : Match rs f) {c : Testcond} {b : Bool} (e : eval_testcond c rs = some b) :
    holds (condition c) f = b ∧ holds (opposite c) f = !b := by
  have flag : ∀ {k : Crbit} {n : Int32}, (match rs (.CR k) with | .Vint n => some n | _ => none) = some n → n = bitVal (f.get k) := by
    intro k n hn
    rcases h k with h | h <;> rw [h] at hn <;> cases hn
    rfl
  obtain ⟨n, z, k, v⟩ := f
  cases c <;> simp only [eval_testcond, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at e
  case TCeq | TCne | TChs | TClo | TCmi | TCpl =>
    obtain ⟨_, h₁, rfl⟩ := e
    rw [flag h₁]
    cases n <;> cases z <;> cases k <;> cases v <;> decide
  case TChi | TCls =>
    obtain ⟨_, h₁, _, h₂, rfl⟩ := e
    rw [flag h₁, flag h₂]
    cases n <;> cases z <;> cases k <;> cases v <;> decide
  case TCge | TClt =>
    obtain ⟨_, h₁, _, h₂, rfl⟩ := e
    rw [flag h₁, flag h₂]
    cases n <;> cases z <;> cases k <;> cases v <;> decide
  case TCgt | TCle =>
    obtain ⟨_, h₁, _, h₂, _, h₃, rfl⟩ := e
    rw [flag h₁, flag h₂, flag h₃]
    cases n <;> cases z <;> cases k <;> cases v <;> decide

/-! ## Floating point -/

theorem compared (rs : Regset) (o : Option Ordering) : Match (compare_order rs o) (compareFlags o) := by
  intro c
  rcases o with _ | (_ | _ | _) <;> cases c <;> exact .inr rfl

theorem condition_ne (c : Testcond) : condition c ≠ 15 ∧ opposite c ≠ 15 := by cases c <;> decide

end LCC.ARM.A32
