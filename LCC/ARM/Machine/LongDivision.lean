/- Division of 64-bit integers, bit by bit. -/
import LCC.ARM.Machine.Products

namespace LCC.ARM.A32

variable {t : Target} {Z : Zones} {s s' : MState} {l : List Item} {base : Address}

/-! ## Division of natural numbers -/

/-- One bit: `st.1` is the remainder so far, `st.2` has the rest of the
    dividend above the bits of the quotient. -/
def divideStep (D : Nat) (st : Nat × Nat) : Nat × Nat :=
  let w := 2 * st.1 + st.2 / 9223372036854775808
  if D ≤ w then (w - D, 2 * st.2 % 18446744073709551616 + 1) else (w, 2 * st.2 % 18446744073709551616)

def divideSteps (D : Nat) : Nat → Nat × Nat → Nat × Nat
  | 0, st => st
  | n + 1, st => divideSteps D n (divideStep D st)

theorem divideStep_ok {D a b i k : Nat} (pos : 0 < D) (whole : i + k = 63) (ha : a < 2 ^ k) (hb : b < 2 ^ (i + 1)) :
    divideStep D (a % D, b * 2 ^ k + a / D) =
      ((2 * a + b / 2 ^ i) % D, b % 2 ^ i * 2 ^ (k + 1) + (2 * a + b / 2 ^ i) / D) := by
  have q : a / D < 2 ^ k := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ha
  have p63 : 9223372036854775808 = 2 ^ k * 2 ^ i := by rw [← Nat.pow_add, Nat.add_comm k, whole]
  have p64 : 18446744073709551616 = 2 ^ (k + 1) * 2 ^ i := by rw [← Nat.pow_add, show k + 1 + i = 64 by omega]
  have top : (b * 2 ^ k + a / D) / 9223372036854775808 = b / 2 ^ i := by
    rw [p63, ← Nat.div_div_eq_div_mul, Nat.mul_comm b, Nat.mul_add_div (Nat.two_pow_pos k), Nat.div_eq_of_lt q, Nat.add_zero]
  have rest : 2 * (b * 2 ^ k + a / D) % 18446744073709551616 = b % 2 ^ i * 2 ^ (k + 1) + 2 * (a / D) := by
    have lt : 2 * (a / D) < 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
    rw [show 2 * (b * 2 ^ k + a / D) = 2 ^ (k + 1) * b + 2 * (a / D) by rw [Nat.pow_succ]; grind, p64, Nat.mod_mul,
      Nat.mul_add_mod, Nat.mod_eq_of_lt lt, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt lt, Nat.add_zero]
    grind
  have bit : b / 2 ^ i < 2 := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos i)]; rw [Nat.pow_succ] at hb; omega
  have r := Nat.mod_lt a pos
  have split := Nat.div_add_mod a D
  have e : 2 * a + b / 2 ^ i = D * (2 * (a / D)) + (2 * (a % D) + b / 2 ^ i) := by grind
  simp only [divideStep, top, rest]
  rw [e, Nat.mul_add_mod, Nat.mul_add_div pos]
  generalize b / 2 ^ i = t at *
  split
  · rename_i le
    have : (2 * (a % D) + t) / D = 1 := by
      rw [show 2 * (a % D) + t = D * 1 + (2 * (a % D) + t - D) by omega, Nat.mul_add_div pos, Nat.div_eq_of_lt (by omega)]
    rw [this, Nat.mod_eq_sub_mod le, Nat.mod_eq_of_lt (a := 2 * (a % D) + t - D) (by omega), Nat.add_assoc]
  · rw [Nat.mod_eq_of_lt (a := 2 * (a % D) + t) (by omega), Nat.div_eq_of_lt (a := 2 * (a % D) + t) (by omega)]
    rfl

theorem divideSteps_ok {D i k a b : Nat} (pos : 0 < D) (whole : i + k = 64) (ha : a < 2 ^ k) (hb : b < 2 ^ i) :
    divideSteps D i (a % D, b * 2 ^ k + a / D) = ((a * 2 ^ i + b) % D, (a * 2 ^ i + b) / D) := by
  induction i generalizing k a b with
  | zero =>
    have : b = 0 := by omega
    subst this
    simp [divideSteps]
  | succ i ih =>
    have bit : b / 2 ^ i < 2 := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos i)]; rw [Nat.pow_succ] at hb; omega
    have e : a * 2 ^ (i + 1) + b = (2 * a + b / 2 ^ i) * 2 ^ i + b % 2 ^ i := by
      have := Nat.div_add_mod b (2 ^ i)
      rw [Nat.pow_succ]; grind
    rw [divideSteps, divideStep_ok pos (by omega) ha hb, ih (by omega) (by rw [Nat.pow_succ]; omega) (Nat.mod_lt _ (Nat.two_pow_pos i)), e]

theorem divideSteps_all {N D : Nat} (pos : 0 < D) (lt : N < 18446744073709551616) : divideSteps D 64 (0, N) = (N % D, N / D) := by
  have := divideSteps_ok (a := 0) (b := N) (k := 0) (i := 64) pos rfl (by decide) lt
  simpa using this

/-! ## One bit on the machine -/

theorem full (x y : BitVec 32) (c : Bool) :
    (addWithCarry x y c).1.toNat + 4294967296 * (addWithCarry x y c).2.c.toNat = x.toNat + y.toNat + c.toNat := by
  rw [addWithCarry_toNat, carry]
  have := x.isLt
  have := y.isLt
  have := c.toNat_le
  simp only [Bool.toNat, Bool.cond_decide] at *
  split <;> omega

private def double : List Item := divideBit.take 6
private def subtract : List Item := (divideBit.drop 6).take 3
private def choose : List Item := divideBit.drop 9

/-- The parts of the machine state that division is about. -/
def dividend (s : MState) : Nat := (join (s.x 1) (s.x 0)).toNat
def divisor (s : MState) : Nat := (join (s.x 3) (s.x 2)).toNat
def remainder (s : MState) : Nat := (join (s.x 5) (s.x 4)).toNat

private theorem double_after : After t double s fun s' =>
    (dividend s' = 2 * dividend s % 18446744073709551616 ∧
      (s'.x 12).toNat * 18446744073709551616 + remainder s' = 2 * remainder s + dividend s / 9223372036854775808) ∧
      s'.d = s.d ∧ ∀ r : Reg, r ∈ [2, 3, 8, 9, 10, 11, 13, 14] → s'.x r = s.x r := by
  unfold double divideBit
  simp [reg, After.always, After.nil, exec, operand, MState.r, alu, shiftConst, MState.setR, MState.next, upd_at, dividend, remainder, join_toNat]
  have h₁ := full (s.x 0#4) (s.x 0#4) false
  generalize addWithCarry (s.x 0#4) (s.x 0#4) false = q₁ at *
  have h₂ := full (s.x 1#4) (s.x 1#4) q₁.2.c
  generalize addWithCarry (s.x 1#4) (s.x 1#4) q₁.2.c = q₂ at *
  have h₃ := full (s.x 4#4) (s.x 4#4) q₂.2.c
  generalize addWithCarry (s.x 4#4) (s.x 4#4) q₂.2.c = q₃ at *
  have h₄ := full (s.x 5#4) (s.x 5#4) q₃.2.c
  generalize addWithCarry (s.x 5#4) (s.x 5#4) q₃.2.c = q₄ at *
  have h₅ := full 0#32 0#32 q₄.2.c
  generalize addWithCarry 0#32 0#32 q₄.2.c = q₅ at *
  have := q₁.2.c.toNat_le
  have := q₂.2.c.toNat_le
  have := q₃.2.c.toNat_le
  have := q₄.2.c.toNat_le
  have := q₅.2.c.toNat_le
  have := (s.x 0#4).isLt
  have := (s.x 1#4).isLt
  have := q₁.1.isLt
  have := q₂.1.isLt
  simp only [Bool.toNat_false, show (0#32).toNat = 0 from rfl] at *
  omega

private theorem subtract_after : After t subtract s fun s' =>
    ((join (s'.x 7) (s'.x 6)).toNat = ((s.x 12).toNat * 18446744073709551616 + remainder s + (18446744073709551616 - divisor s)) % 18446744073709551616 ∧
      s'.flags.c = decide (divisor s ≤ (s.x 12).toNat * 18446744073709551616 + remainder s)) ∧
      s'.d = s.d ∧ ∀ r : Reg, r ∈ [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 13, 14] → s'.x r = s.x r := by
  unfold subtract divideBit
  simp [reg, After.always, After.nil, exec, operand, MState.r, alu, shiftConst, MState.setR, MState.next, upd_at, divisor, remainder, join_toNat]
  have h₁ := full (s.x 4#4) (~~~s.x 2#4) true
  generalize addWithCarry (s.x 4#4) (~~~s.x 2#4) true = q₁ at *
  have h₂ := full (s.x 5#4) (~~~s.x 3#4) q₁.2.c
  generalize addWithCarry (s.x 5#4) (~~~s.x 3#4) q₁.2.c = q₂ at *
  have h₃ := full (s.x 12#4) 4294967295#32 q₂.2.c
  generalize addWithCarry (s.x 12#4) 4294967295#32 q₂.2.c = q₃ at *
  have := q₁.2.c.toNat_le
  have := q₂.2.c.toNat_le
  have := (s.x 2#4).isLt
  have := (s.x 3#4).isLt
  have := (s.x 4#4).isLt
  have := (s.x 5#4).isLt
  have := q₁.1.isLt
  have := q₂.1.isLt
  have := q₃.1.isLt
  simp only [Bool.toNat_true, BitVec.toNat_not, show (4294967295#32).toNat = 4294967295 from rfl] at *
  refine ⟨by omega, ?_⟩
  cases h : q₃.2.c <;> rw [h] at h₃ <;> simp only [Bool.toNat_true, Bool.toNat_false] at h₃
  · exact (decide_eq_false (by omega)).symm
  · exact (decide_eq_true (by omega)).symm

private theorem choose_after : After t choose s fun s' =>
    ((dividend s % 2 = 0 → dividend s' = dividend s + s.flags.c.toNat) ∧
      remainder s' = (if s.flags.c then (join (s.x 7) (s.x 6)).toNat else remainder s) ∧
      s'.x 14 = s.x 14 - 1 ∧ s'.flags.z = decide (s.x 14 = 1)) ∧
      s'.d = s.d ∧ ∀ r : Reg, r ∈ [2, 3, 8, 9, 10, 11, 13] → s'.x r = s.x r := by
  unfold choose divideBit
  simp [reg, After.always, After.move_reg, After.nil, holds_hs, exec, operand, MState.r, alu, MState.setR, MState.next, upd_at, dividend, remainder, join_toNat]
  have one : (addWithCarry (s.x 14#4) 4294967294#32 true).1 = s.x 14#4 - 1#32 := addWithCarry_sub (s.x 14#4) 1#32
  refine ⟨fun even => ?_, by split <;> rfl, one, ?_⟩
  · have := full (s.x 0#4) 0#32 s.flags.c
    have := s.flags.c.toNat_le
    have := (s.x 0#4).isLt
    have := (addWithCarry (s.x 0#4) 0#32 s.flags.c).2.c.toNat_le
    simp only [show (0#32).toNat = 0 from rfl] at *
    omega
  · change ((addWithCarry (s.x 14#4) 4294967294#32 true).1 == 0) = _
    rw [one, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
    constructor
    · intro h
      have := congrArg (· + 1#32) h
      simpa [BitVec.sub_add_cancel] using this
    · intro h
      rw [h]; rfl

theorem divideBit_after : After t divideBit s fun s' =>
    ((remainder s < divisor s → (remainder s', dividend s') = divideStep (divisor s) (remainder s, dividend s)) ∧
      s'.x 14 = s.x 14 - 1 ∧ s'.flags.z = decide (s.x 14 = 1)) ∧
      s'.d = s.d ∧ ∀ r : Reg, r ∈ [2, 3, 8, 9, 10, 11, 13] → s'.x r = s.x r := by
  rw [show divideBit = double ++ (subtract ++ choose) from rfl, After.append]
  refine double_after.imp fun s₁ ⟨⟨n₁, r₁⟩, d₁, x₁⟩ => ?_
  rw [After.append]
  refine subtract_after.imp fun s₂ ⟨⟨r₂, c₂⟩, d₂, x₂⟩ => choose_after.imp fun s₃ ⟨⟨n₃, r₃, l₃, z₃⟩, d₃, x₃⟩ => ?_
  have e : s₂.x 14 = s.x 14 := (x₂ 14 (by decide)).trans (x₁ 14 (by decide))
  refine ⟨⟨fun lt => ?_, by rw [l₃, e], by rw [z₃, e]⟩, d₃.trans (d₂.trans d₁), fun r hr => ?_⟩
  · have D : divisor s₁ = divisor s := by rw [divisor, divisor, x₁ 2 (by decide), x₁ 3 (by decide)]
    have N : dividend s₂ = dividend s₁ := by rw [dividend, dividend, x₂ 0 (by decide), x₂ 1 (by decide)]
    have R : remainder s₂ = remainder s₁ := by rw [remainder, remainder, x₂ 4 (by decide), x₂ 5 (by decide)]
    have n₃ := n₃ (by rw [N, n₁]; omega)
    rw [N, n₁] at n₃
    rw [D] at r₂ c₂
    rw [r₁] at r₂ c₂
    rw [r₂, R] at r₃
    have small : divisor s < 18446744073709551616 := BitVec.isLt _
    have small' : remainder s₁ < 18446744073709551616 := BitVec.isLt _
    rw [divideStep, n₃, r₃, c₂]
    dsimp only
    by_cases h : divisor s ≤ 2 * remainder s + dividend s / 9223372036854775808
    · simp only [h, decide_true, if_true, Bool.toNat_true, Prod.mk.injEq, and_true]
      have : dividend s < 18446744073709551616 := BitVec.isLt _
      omega
    · simp only [h, decide_false, if_false, Bool.toNat_false, Bool.false_eq_true, Prod.mk.injEq, Nat.add_zero, and_true]
      omega
  · have m₁ : r ∈ [2, 3, 8, 9, 10, 11, 13, 14] := by revert r; decide
    have m₂ : r ∈ [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 13, 14] := by clear m₁; revert r; decide
    rw [x₃ r hr, x₂ r m₂, x₁ r m₁]

/-! ## All bits -/

theorem divideStep_lt {D : Nat} {st : Nat × Nat} (h : st.1 < D) (lt : st.2 < 18446744073709551616) : (divideStep D st).1 < D := by
  unfold divideStep
  dsimp only
  split <;> dsimp only <;> omega

theorem loop_walk {k : Nat} (words : ∀ j x, (divideBit ++ [again])[j]? = some x → l[k + j]? = some x) (n : Nat) (small : n < 4294967296)
    {s : MState} (count : (s.x 14).toNat = n + 1) (pc : s.pc = base + BitVec.ofNat 32 (4 * k)) :
    ∃ s', Walk t Z l base (14 * (n + 1)) s s' ∧ s'.pc = base + BitVec.ofNat 32 (4 * (k + 14)) ∧ s'.mem = s.mem ∧
      (remainder s < divisor s → (remainder s', dividend s') = divideSteps (divisor s) (n + 1) (remainder s, dividend s)) ∧
      s'.d = s.d ∧ ∀ r : Reg, r ∈ [2, 3, 8, 9, 10, 11, 13] → s'.x r = s.x r := by
  induction n generalizing s with
  | zero =>
    obtain ⟨s₁, e, ⟨value, -, z⟩, d, x⟩ := divideBit_after (t := t) (s := s)
    obtain ⟨walk, mem, pc'⟩ := Walk.evals (Z := Z) (l := l) e (by decide) k pc fun j x hx =>
      words j x (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hx).1, hx])
    have one : s.x 14 = 1 := BitVec.eq_of_toNat_eq count
    have stay : perform t 1 (.branch false (BitVec.ofInt 24 (-15))) s₁ = some s₁.next := by
      rw [perform, show holds 1 _ = _ from holds_ne _, z, one]; rfl
    refine ⟨s₁.next, walk.trans (.step (k + 13) pc' (words 13 _ rfl) (by decide) stay ⟨fun _ _ => rfl, .none rfl⟩ (.done _)), ?_, mem, fun lt => ?_, d, x⟩
    · rw [next_pc, pc', BitVec.add_assoc]
      change _ = base + BitVec.ofNat 32 (4 * (k + 13) + 4)
      rw [BitVec.ofNat_add]; rfl
    · exact value lt
  | succ n ih =>
    obtain ⟨s₁, e, ⟨value, c, z⟩, d, x⟩ := divideBit_after (t := t) (s := s)
    obtain ⟨walk, mem, pc'⟩ := Walk.evals (Z := Z) (l := l) e (by decide) k pc fun j x hx =>
      words j x (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hx).1, hx])
    have more : s.x 14 ≠ 1 := fun h => by rw [h] at count; simp at count
    have back : perform t 1 (.branch false (BitVec.ofInt 24 (-15))) s₁ = some { s₁ with pc := base + BitVec.ofNat 32 (4 * k) } := by
      rw [perform, show holds 1 _ = _ from holds_ne _, z, decide_eq_false more]
      have e : s₁.pc + 8 + (BitVec.ofInt 24 (-15)).signExtend 32 <<< 2 = base + BitVec.ofNat 32 (4 * k) := by
        rw [pc', show 4 * (k + divideBit.length) = 4 * k + 52 by rw [show divideBit.length = 13 from rfl]; omega, BitVec.ofNat_add, BitVec.add_assoc,
          BitVec.add_assoc, BitVec.add_assoc, show 52#32 + (8 + (BitVec.ofInt 24 (-15)).signExtend 32 <<< 2) = 0#32 by decide, BitVec.add_zero]
      simp only [Bool.not_false, if_true, exec, Bool.false_eq_true, if_false, e]
    obtain ⟨s₂, walk₂, pc₂, mem₂, value₂, d₂, x₂⟩ := ih (s := { s₁ with pc := base + BitVec.ofNat 32 (4 * k) }) (by omega) (by
      change (s₁.x 14).toNat = _
      rw [c, BitVec.toNat_sub, count]
      simp; omega) rfl
    refine ⟨s₂, ?_, pc₂, mem₂.trans mem, fun lt => ?_, d₂.trans d, fun r hr => (x₂ r hr).trans (x r hr)⟩
    · have := walk.trans (.step (k + 13) pc' (words 13 _ rfl) (by decide) back ⟨fun _ _ => rfl, .none rfl⟩ walk₂)
      rwa [show divideBit.length + (14 * (n + 1) + 1) = 14 * (n + 1 + 1) by rw [show divideBit.length = 13 from rfl]; omega] at this
    · have v := value lt
      have D : divisor s₁ = divisor s := by rw [divisor, divisor, x 2 (by decide), x 3 (by decide)]
      have r : remainder s₁ = (divideStep (divisor s) (remainder s, dividend s)).1 := congrArg Prod.fst v
      rw [show divideSteps (divisor s) (n + 1 + 1) (remainder s, dividend s) = divideSteps (divisor s) (n + 1) (divideStep (divisor s) (remainder s, dividend s)) from rfl, ← v]
      have := value₂ (by
        change remainder s₁ < divisor s₁
        rw [D, r]; exact divideStep_lt lt (BitVec.isLt _))
      rw [this]
      change divideSteps (divisor s₁) _ (remainder s₁, dividend s₁) = _
      rw [D]

/-! ## Before and after the loop -/

theorem setup_after : After t setup s fun s' =>
    (dividend s' = dividend s ∧ divisor s' = divisor s ∧ remainder s' = 0 ∧ s'.x 14 = 64) ∧
      (∀ f : Reg, s'.d f = if f = 2 then join (s.x 14) (s.x 14) else if f = 1 then join (s.x 7) (s.x 6) else if f = 0 then join (s.x 5) (s.x 4) else s.d f) ∧
      ∀ r : Reg, r ∈ [2, 3, 8, 9, 10, 11, 13] → s'.x r = s.x r := by
  execute [setup, dividend, divisor, remainder]
  rfl

/-- Registers that the loop does not change, with those that `setup` saved. -/
structure Saved (s₀ s : MState) : Prop where
  x : ∀ r : Reg, r ∈ [8, 9, 10, 11, 13] → s.x r = s₀.x r
  first : s.d 0 = join (s₀.x 5) (s₀.x 4)
  second : s.d 1 = join (s₀.x 7) (s₀.x 6)
  link : s.d 2 = join (s₀.x 14) (s₀.x 14)
  d : ∀ r : Reg, 3 ≤ r.toNat → s.d r = s₀.d r

theorem restore_after {s₀ : MState} (h : Saved s₀ s) : After t restore s fun s' =>
    (∀ r : Reg, r ∈ [4, 5, 6, 7, 8, 9, 10, 11, 13, 14] → s'.x r = s₀.x r) ∧ s'.d = s.d ∧ ∀ r : Reg, r ∈ [0, 1] → s'.x r = s.x r := by
  obtain ⟨x, first, second, link, d⟩ := h
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at x
  obtain ⟨x₁, x₂, x₃, x₄, x₅⟩ := x
  execute [restore]
  refine ⟨?_, ?_, ?_, ?_, x₁, x₂, x₃, x₄, x₅, ?_⟩
  · exact (congrArg low first).trans (low_join _ _)
  · exact (congrArg high first).trans (high_join _ _)
  · exact (congrArg low second).trans (low_join _ _)
  · exact (congrArg high second).trans (high_join _ _)
  · exact (congrArg low link).trans (low_join _ _)

theorem inside {xs ys zs : List Item} {j : Nat} {x : Item} (h : ys[j]? = some x) : (xs ++ (ys ++ zs))[xs.length + j]? = some x := by
  rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left, List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1, h]

/-- A division does what its first and last piece make of the quotient and the
    remainder. `mid` relates the states before and after the first piece. -/
theorem Dividing.does {d : Dividing} (ok : d.before.all simpleItem = true) (ok' : d.after.all simpleItem = true)
    {mid : MState → MState → Prop} {value : MState → BitVec 64 → Prop}
    (before : ∀ s, After t d.before s fun s' => mid s s' ∧ (∀ r : Reg, r ∈ [4, 5, 6, 7, 8, 9, 10, 11, 13, 14] → s'.x r = s.x r) ∧
      ∀ r : Reg, 8 ≤ r.toNat → s'.d r = s.d r)
    (after : ∀ s₀ s₁ s, mid s₀ s₁ → s.d 3 = s₁.d 3 →
      (0 < divisor s₁ → dividend s = dividend s₁ / divisor s₁ ∧ remainder s = dividend s₁ % divisor s₁) →
      After t d.after s fun s' => value s₀ (join (s'.x 1) (s'.x 0)) ∧ (∀ r : Reg, r ∈ [8, 9, 10, 11, 13] → s'.x r = s.x r) ∧ s'.d = s.d) :
    Does t d.code d.steps fun s s' => value s (join (s'.x 1) (s'.x 0)) := by
  intro Z s
  obtain ⟨s₂, e₂, s₁, ⟨m₁, x₁, d₁⟩, ⟨n₂, v₂, r₂, c₂⟩, d₂, x₂⟩ :
      After t (d.before ++ setup) s fun s₂ => ∃ s₁ : MState, (mid s s₁ ∧ (∀ r : Reg, r ∈ [4, 5, 6, 7, 8, 9, 10, 11, 13, 14] → s₁.x r = s.x r) ∧
        ∀ r : Reg, 8 ≤ r.toNat → s₁.d r = s.d r) ∧ _ :=
    After.append.mpr ((before s).imp fun s₁ h => (setup_after (s := s₁)).imp fun s₂ h' => ⟨s₁, h, h'⟩)
  have c₁ : d.code = [] ++ ((d.before ++ setup) ++ (divideBit ++ [again] ++ d.after ++ restore ++ [ret])) := by simp [Dividing.code]
  have c₂' : d.code = (d.before ++ setup) ++ ((divideBit ++ [again]) ++ (d.after ++ restore ++ [ret])) := by simp [Dividing.code]
  have c₃ : d.code = (d.before ++ setup ++ divideBit ++ [again]) ++ ((d.after ++ restore) ++ [ret]) := by simp [Dividing.code]
  have c₄ : d.code = (d.before ++ setup ++ divideBit ++ [again] ++ d.after ++ restore) ++ ([ret] ++ []) := by simp [Dividing.code]
  have simple₁ : (d.before ++ setup).all simpleItem = true := by rw [List.all_append, ok]; decide
  have simple₂ : (d.after ++ restore).all simpleItem = true := by rw [List.all_append, ok']; decide
  obtain ⟨w₁, mem₁, pc₁⟩ := Walk.evals (Z := Z) (l := d.code) (base := s.pc) e₂ simple₁ 0 (by simp) fun j x hx => by rw [c₁]; exact inside hx
  obtain ⟨s₃, w₂, pc₂, mem₂, v₃, d₃, x₃⟩ := loop_walk (t := t) (Z := Z) (l := d.code) (base := s.pc) (k := 0 + (d.before ++ setup).length)
    (fun j x hx => by rw [c₂', Nat.zero_add]; exact inside hx) 63 (by decide) (s := s₂) (by rw [c₂]; rfl) pc₁
  have D3 : s₃.d 3 = s₁.d 3 := by rw [d₃, d₂]; rfl
  obtain ⟨s₅, e₅, s₄, ⟨m₄, x₄, d₄⟩, x₅, d₅, y₅⟩ : After t (d.after ++ restore) s₃ fun s₅ => ∃ s₄ : MState, (value s (join (s₄.x 1) (s₄.x 0)) ∧
      (∀ r : Reg, r ∈ [8, 9, 10, 11, 13] → s₄.x r = s₃.x r) ∧ s₄.d = s₃.d) ∧ (∀ r : Reg, r ∈ [4, 5, 6, 7, 8, 9, 10, 11, 13, 14] → s₅.x r = s₁.x r) ∧
        s₅.d = s₄.d ∧ ∀ r : Reg, r ∈ [0, 1] → s₅.x r = s₄.x r := by
    refine After.append.mpr ((after s s₁ s₃ m₁ D3 fun pos => ?_).imp fun s₄ h => (restore_after (s₀ := s₁) (s := s₄) ?_).imp fun s₅ h' => ⟨s₄, h, h'⟩)
    · have := v₃ (by rw [r₂, v₂]; exact pos)
      rw [r₂, v₂, n₂, show 63 + 1 = 64 from rfl, divideSteps_all pos (BitVec.isLt _)] at this
      exact ⟨congrArg Prod.snd this, congrArg Prod.fst this⟩
    · obtain ⟨-, x₄, d₄⟩ := h
      refine ⟨fun r hr => ?_, ?_, ?_, ?_, fun r hr => ?_⟩
      · have : r ∈ [2, 3, 8, 9, 10, 11, 13] := by revert r; decide
        rw [x₄ r hr, x₃ r this, x₂ r this]
      · rw [d₄, d₃, d₂]; rfl
      · rw [d₄, d₃, d₂]; rfl
      · rw [d₄, d₃, d₂]; rfl
      · rw [d₄, d₃, d₂, if_neg (by rintro rfl; revert hr; decide), if_neg (by rintro rfl; revert hr; decide),
          if_neg (by rintro rfl; revert hr; decide)]
  obtain ⟨w₃, mem₃, pc₃⟩ := Walk.evals (Z := Z) (l := d.code) (base := s.pc) e₅ simple₂ (0 + (d.before ++ setup).length + 14) pc₂ fun j x hx => by
    rw [c₃, show 0 + (d.before ++ setup).length + 14 = (d.before ++ setup ++ divideBit ++ [again]).length by
      simp [divideBit, Nat.add_assoc]]; exact inside hx
  have here : d.code[0 + (d.before ++ setup).length + 14 + (d.after ++ restore).length]? = some (.inst 14 (.jump false 14)) := by
    rw [c₄, show 0 + (d.before ++ setup).length + 14 + (d.after ++ restore).length =
      (d.before ++ setup ++ divideBit ++ [again] ++ d.after ++ restore).length + 0 by
      simp [divideBit]; omega]
    exact inside (ys := [ret]) rfl
  have last : Walk t Z d.code s.pc 1 s₅ { s₅ with pc := s₅.x 14 } :=
    .step (i := .jump false 14) _ pc₃ here (by decide) (perform_always rfl) ⟨fun _ _ => rfl, .none rfl⟩ (.done _)
  have all := w₁.trans (w₂.trans (w₃.trans last))
  rw [show (d.before ++ setup).length + (14 * (63 + 1) + ((d.after ++ restore).length + 1)) = d.steps by
    simp [Dividing.steps, setup, restore]; omega] at all
  refine ⟨_, all, ?_, ⟨fun r hr => ?_, fun r hr => ?_, mem₃.trans (mem₂.trans mem₁)⟩, ?_⟩
  · exact (x₅ 14 (by decide)).trans (x₁ 14 (by decide))
  · have : r ∈ [4, 5, 6, 7, 8, 9, 10, 11, 13, 14] := by revert r; decide
    exact (x₅ r this).trans (x₁ r this)
  · refine (congrFun (d₅.trans (d₄.trans d₃)) r).trans ?_
    rw [d₂, if_neg (by rintro rfl; revert hr; decide), if_neg (by rintro rfl; revert hr; decide), if_neg (by rintro rfl; revert hr; decide)]
    exact d₁ r hr
  · change value s (join (s₅.x 1) (s₅.x 0))
    rw [y₅ 0 (by decide), y₅ 1 (by decide)]
    exact m₄

/-! ## The four functions -/

theorem quotientUnsigned_does : Does t quotientUnsigned.code quotientUnsigned.steps fun s s' => join (s.x 3) (s.x 2) ≠ 0 →
    join (s'.x 1) (s'.x 0) = I64.divu (join (s.x 1) (s.x 0)) (join (s.x 3) (s.x 2)) := by
  refine Dividing.does (mid := fun s s' => s' = s)
    (value := fun s w => join (s.x 3) (s.x 2) ≠ 0 → w = I64.divu (join (s.x 1) (s.x 0)) (join (s.x 3) (s.x 2))) rfl rfl
    (fun s => After.nil.mpr ⟨rfl, fun _ _ => rfl, fun _ _ => rfl⟩) fun s₀ s₁ s mid _ h => After.nil.mpr ⟨fun ne => ?_, fun _ _ => rfl, rfl⟩
  subst mid
  apply BitVec.eq_of_toNat_eq
  rw [I64.divu, BitVec.toNat_udiv]
  exact (h (Nat.pos_of_ne_zero fun z => ne (BitVec.eq_of_toNat_eq z))).1

theorem remainderUnsigned_does : Does t remainderUnsigned.code remainderUnsigned.steps fun s s' => join (s.x 3) (s.x 2) ≠ 0 →
    join (s'.x 1) (s'.x 0) = I64.modu (join (s.x 1) (s.x 0)) (join (s.x 3) (s.x 2)) := by
  refine Dividing.does (mid := fun s s' => s' = s)
    (value := fun s w => join (s.x 3) (s.x 2) ≠ 0 → w = I64.modu (join (s.x 1) (s.x 0)) (join (s.x 3) (s.x 2))) rfl rfl
    (fun s => After.nil.mpr ⟨rfl, fun _ _ => rfl, fun _ _ => rfl⟩) fun s₀ s₁ s mid _ h => ?_
  subst mid
  execute [remainderUnsigned, takeRemainder]
  intro ne
  apply BitVec.eq_of_toNat_eq
  rw [I64.modu, BitVec.toNat_umod]
  exact (h (Nat.pos_of_ne_zero fun z => ne (BitVec.eq_of_toNat_eq z))).2

theorem mask_xor (x y : BitVec 32) : (y ^^^ x.sshiftRight 31) = if x.msb then ~~~y else y := by
  have := mask_and x (BitVec.allOnes 32)
  rw [BitVec.allOnes_and] at this
  rw [this]
  split
  · exact BitVec.xor_allOnes
  · exact BitVec.xor_zero

/-- What `negate` computes. -/
theorem negate_pair (sign h l : BitVec 32) {c : Bool}
    (hc : c = decide ((sign.sshiftRight 31).toNat ≤ (l ^^^ sign.sshiftRight 31).toNat)) :
    join (addWithCarry (h ^^^ sign.sshiftRight 31) (~~~sign.sshiftRight 31) c).1 ((l ^^^ sign.sshiftRight 31) - sign.sshiftRight 31) =
      if sign.msb then - join h l else join h l := by
  rw [join_sub _ _ _ _ hc, mask_xor, mask_xor]
  have := mask_and sign (BitVec.allOnes 32)
  rw [BitVec.allOnes_and] at this
  rw [this]
  cases sign.msb
  · simp only [Bool.false_eq_true, if_false]
    exact BitVec.sub_zero _
  · simp only [if_true]
    apply BitVec.eq_of_toNat_eq
    have := h.isLt
    have := l.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_neg, join_toNat, BitVec.toNat_not, show (BitVec.allOnes 32).toNat = 4294967295 from rfl]
    omega

private theorem borrow (l m : BitVec 32) :
    decide (4294967295 ≤ (l.toNat ^^^ m.toNat) + (4294967295 - m.toNat)) = decide (m.toNat ≤ (l ^^^ m).toNat) := by
  have := m.isLt
  rw [← BitVec.toNat_xor, Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
  omega

theorem negate_dividend : After t (negate 1 1 0) s fun s' =>
    join (s'.x 1) (s'.x 0) = (if (s.x 1).msb then - join (s.x 1) (s.x 0) else join (s.x 1) (s.x 0)) ∧ s'.d = s.d ∧
      ∀ r : Reg, r ∈ [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14] → s'.x r = s.x r := by
  execute [negate]
  exact negate_pair _ _ _ (borrow _ _)

theorem negate_divisor : After t (negate 3 3 2) s fun s' =>
    join (s'.x 3) (s'.x 2) = (if (s.x 3).msb then - join (s.x 3) (s.x 2) else join (s.x 3) (s.x 2)) ∧ s'.d = s.d ∧
      ∀ r : Reg, r ∈ [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14] → s'.x r = s.x r := by
  execute [negate]
  exact negate_pair _ _ _ (borrow _ _)

theorem negate_result : After t (negate 2 1 0) s fun s' =>
    join (s'.x 1) (s'.x 0) = (if (s.x 2).msb then - join (s.x 1) (s.x 0) else join (s.x 1) (s.x 0)) ∧ s'.d = s.d ∧
      ∀ r : Reg, r ∈ [4, 5, 6, 7, 8, 9, 10, 11, 13, 14] → s'.x r = s.x r := by
  execute [negate]
  exact negate_pair _ _ _ (borrow _ _)

theorem join_msb (h l : BitVec 32) : (join h l).msb = h.msb := by
  rw [BitVec.msb_eq_getLsbD_last, BitVec.msb_eq_getLsbD_last, join, BitVec.getLsbD_append]; rfl

/-- The absolute value. -/
def magnitude (x : Int64) : Int64 := if x.msb then - x else x

theorem divs_magnitude (x y : Int64) : I64.divs x y = if x.msb ^^ y.msb then - (magnitude x / magnitude y) else magnitude x / magnitude y := by
  rw [I64.divs, BitVec.sdiv, magnitude, magnitude]
  cases x.msb <;> cases y.msb <;> rfl

theorem mods_magnitude (x y : Int64) : I64.mods x y = if x.msb then - (magnitude x % magnitude y) else magnitude x % magnitude y := by
  rw [I64.mods, BitVec.srem, magnitude, magnitude]
  cases x.msb <;> cases y.msb <;> rfl

theorem magnitude_pos {y : Int64} (h : y ≠ 0) : 0 < (magnitude y).toNat := by
  refine Nat.pos_of_ne_zero fun z => h ?_
  have z : magnitude y = 0 := BitVec.eq_of_toNat_eq z
  unfold magnitude at z
  split at z
  · exact BitVec.neg_eq_zero_iff.mp z
  · exact z

/-- The operands become their absolute values. -/
theorem sizes_after (sign : MState → BitVec 32) (first : List Item)
    (h : After t first s fun s' => low (s'.d 3) = sign s ∧ (∀ r : Reg, 8 ≤ r.toNat → s'.d r = s.d r) ∧
      ∀ r : Reg, r ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14] → s'.x r = s.x r) :
    After t (first ++ negate 1 1 0 ++ negate 3 3 2) s fun s' =>
      (low (s'.d 3) = sign s ∧ join (s'.x 1) (s'.x 0) = magnitude (join (s.x 1) (s.x 0)) ∧ join (s'.x 3) (s'.x 2) = magnitude (join (s.x 3) (s.x 2))) ∧
      (∀ r : Reg, r ∈ [4, 5, 6, 7, 8, 9, 10, 11, 13, 14] → s'.x r = s.x r) ∧ ∀ r : Reg, 8 ≤ r.toNat → s'.d r = s.d r := by
  rw [List.append_assoc, After.append]
  refine h.imp fun s₁ ⟨sg, d₁, x₁⟩ => After.append.mpr (negate_dividend.imp fun s₂ ⟨v₂, d₂, x₂⟩ => negate_divisor.imp fun s₃ ⟨v₃, d₃, x₃⟩ => ?_)
  refine ⟨⟨by rw [d₃, d₂, sg], ?_, ?_⟩, fun r hr => ?_, fun r hr => by rw [d₃, d₂, d₁ r hr]⟩
  · rw [x₃ 0 (by decide), x₃ 1 (by decide), v₂, x₁ 0 (by decide), x₁ 1 (by decide), magnitude, join_msb]
  · rw [v₃, x₂ 2 (by decide), x₂ 3 (by decide), x₁ 2 (by decide), x₁ 3 (by decide), magnitude, join_msb]
  · rw [x₃ r (by revert r; decide), x₂ r (by revert r; decide), x₁ r (by revert r; decide)]

theorem quotientSigned_does : Does t quotientSigned.code quotientSigned.steps fun s s' => join (s.x 3) (s.x 2) ≠ 0 →
    join (s'.x 1) (s'.x 0) = I64.divs (join (s.x 1) (s.x 0)) (join (s.x 3) (s.x 2)) := by
  refine Dividing.does (mid := fun s s' => low (s'.d 3) = s.x 1 ^^^ s.x 3 ∧ join (s'.x 1) (s'.x 0) = magnitude (join (s.x 1) (s.x 0)) ∧
      join (s'.x 3) (s'.x 2) = magnitude (join (s.x 3) (s.x 2)))
    (value := fun s w => join (s.x 3) (s.x 2) ≠ 0 → w = I64.divs (join (s.x 1) (s.x 0)) (join (s.x 3) (s.x 2))) rfl rfl
    (fun s => sizes_after (fun s => s.x 1 ^^^ s.x 3) _ (by execute [After.nil]; exact fun r h e => absurd h (by rw [e]; decide))) fun s₀ s₁ s ⟨sign, x, y⟩ same h => ?_
  rw [show quotientSigned.after = [always (.core2 true 2 3 3)] ++ negate 2 1 0 from rfl, After.append]
  have first : After t [always (.core2 true 2 3 3)] s fun s' => s'.x 2 = low (s.d 3) ∧ s'.d = s.d ∧
      ∀ r : Reg, r ∈ [0, 1, 8, 9, 10, 11, 13] → s'.x r = s.x r := by execute [After.nil]
  refine first.imp fun s₂ ⟨x₂, d₂, k₂⟩ => negate_result.imp fun s₃ ⟨v₃, d₃, k₃⟩ => ⟨fun ne => ?_, fun r hr => ?_, d₃.trans d₂⟩
  · rw [v₃, x₂, same, sign, k₂ 0 (by decide), k₂ 1 (by decide), divs_magnitude, join_msb, join_msb, BitVec.msb_xor]
    have q := (h (by rw [divisor, y]; exact magnitude_pos ne)).1
    have : join (s.x 1) (s.x 0) = magnitude (join (s₀.x 1) (s₀.x 0)) / magnitude (join (s₀.x 3) (s₀.x 2)) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_udiv, ← x, ← y]
      exact q
    rw [this]
  · rw [k₃ r (by revert r; decide), k₂ r (by revert r; decide)]

theorem remainderSigned_does : Does t remainderSigned.code remainderSigned.steps fun s s' => join (s.x 3) (s.x 2) ≠ 0 →
    join (s'.x 1) (s'.x 0) = I64.mods (join (s.x 1) (s.x 0)) (join (s.x 3) (s.x 2)) := by
  refine Dividing.does (mid := fun s s' => low (s'.d 3) = s.x 1 ∧ join (s'.x 1) (s'.x 0) = magnitude (join (s.x 1) (s.x 0)) ∧
      join (s'.x 3) (s'.x 2) = magnitude (join (s.x 3) (s.x 2)))
    (value := fun s w => join (s.x 3) (s.x 2) ≠ 0 → w = I64.mods (join (s.x 1) (s.x 0)) (join (s.x 3) (s.x 2))) rfl rfl
    (fun s => sizes_after (fun s => s.x 1) _ (by execute [After.nil]; exact fun r h e => absurd h (by rw [e]; decide))) fun s₀ s₁ s ⟨sign, x, y⟩ same h => ?_
  rw [show remainderSigned.after = (always (.core2 true 2 3 3) :: takeRemainder) ++ negate 2 1 0 from rfl, After.append]
  have first : After t (always (.core2 true 2 3 3) :: takeRemainder) s fun s' => s'.x 2 = low (s.d 3) ∧ s'.x 0 = s.x 4 ∧ s'.x 1 = s.x 5 ∧ s'.d = s.d ∧
      ∀ r : Reg, r ∈ [8, 9, 10, 11, 13] → s'.x r = s.x r := by execute [takeRemainder]
  refine first.imp fun s₂ ⟨x₂, y₂, z₂, d₂, k₂⟩ => negate_result.imp fun s₃ ⟨v₃, d₃, k₃⟩ => ⟨fun ne => ?_, fun r hr => ?_, d₃.trans d₂⟩
  · rw [v₃, x₂, same, sign, y₂, z₂, mods_magnitude, join_msb]
    have q := (h (by rw [divisor, y]; exact magnitude_pos ne)).2
    have : join (s.x 5) (s.x 4) = magnitude (join (s₀.x 1) (s₀.x 0)) % magnitude (join (s₀.x 3) (s₀.x 2)) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_umod, ← x, ← y]
      exact q
    rw [this]
  · rw [k₃ r (by revert r; decide), k₂ r hr]

end LCC.ARM.A32
