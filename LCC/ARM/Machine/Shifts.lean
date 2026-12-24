/- Shifts of 64-bit integers by a variable amount. -/
import LCC.ARM.Machine.Walk
import LCC.Lib.Integers

namespace LCC.ARM.A32

variable {t : Target}

private theorem amounts {n : Nat} (h : n < 64) : n % 256 = n ∧ (4294967296 - n + 32) % 256 = (if n ≤ 32 then 32 - n else 288 - n) ∧
    (4294967264 + n) % 256 = (if n < 32 then 224 + n else n - 32) := by
  refine ⟨by omega, ?_, ?_⟩ <;> split <;> omega

theorem join_bit (h l : BitVec 32) (i : Nat) : (join h l).getLsbD i = if i < 32 then l.getLsbD i else h.getLsbD (i - 32) := by
  simp only [join, BitVec.getLsbD_append]

private theorem beyond (w : BitVec 32) {k : Nat} (h : 32 ≤ k) : w.getLsbD k = false := BitVec.getLsbD_of_ge w k h

theorem shiftLeft_words (h l : BitVec 32) {n : Nat} (lt : n < 64) :
    join (h <<< (n % 256) ||| l >>> ((4294967296 - n + 32) % 256) ||| l <<< ((4294967264 + n) % 256)) (l <<< (n % 256)) =
      join h l <<< n := by
  obtain ⟨e₁, e₂, e₃⟩ := amounts lt
  rw [e₁, e₂, e₃]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [join_bit, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, hi, decide_true, Bool.true_and]
  by_cases h₂ : i < 32
  · by_cases h₃ : i < n
    · simp [h₂, h₃]
    · simp [h₂, h₃, show i - n < 32 by omega]
  have h₄ : i - 32 < 32 := by omega
  by_cases h₁ : n < 32
  · have h₅ : i - 32 < 224 + n := by omega
    simp only [h₂, h₁, h₄, h₅, show n ≤ 32 by omega, show ¬ i < n by omega, if_true, if_false, decide_true, decide_false, Bool.not_true, Bool.not_false,
      Bool.false_and, Bool.true_and, Bool.or_false]
    by_cases h₃ : i - 32 < n
    · simp only [h₃, show i - n < 32 by omega, decide_true, Bool.not_true, Bool.false_and, Bool.false_or, if_true]
      congr 1; omega
    · simp only [h₃, show ¬ i - n < 32 by omega, decide_false, Bool.not_false, Bool.true_and, if_false, beyond l (show 32 ≤ 32 - n + (i - 32) by omega),
        Bool.or_false]
      congr 1; omega
  · simp only [h₂, h₁, h₄, show i - 32 < n by omega, show i - n < 32 by omega, if_true, if_false, decide_true, Bool.not_true, Bool.false_and, Bool.true_and,
      Bool.false_or]
    by_cases h₃ : i < n
    · simp only [h₃, show i - 32 < n - 32 by omega, decide_true, Bool.not_true, Bool.false_and, Bool.or_false]
      split
      · omega
      · exact beyond l (by omega)
    · simp only [h₃, show ¬ i - 32 < n - 32 by omega, decide_false, Bool.not_false, Bool.true_and, show i - 32 - (n - 32) = i - n by omega]
      split
      · rw [show 32 - n + (i - 32) = i - n by omega, Bool.or_self]
      · rw [beyond l (by omega), Bool.false_or]

theorem shiftRight_words (h l : BitVec 32) {n : Nat} (lt : n < 64) :
    join (h >>> (n % 256)) (l >>> (n % 256) ||| h <<< ((4294967296 - n + 32) % 256) ||| h >>> ((4294967264 + n) % 256)) =
      join h l >>> n := by
  obtain ⟨e₁, e₂, e₃⟩ := amounts lt
  rw [e₁, e₂, e₃]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [join_bit, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or]
  by_cases h₂ : i < 32
  · simp only [h₂, if_true, decide_true, Bool.true_and]
    by_cases h₁ : n < 32
    · simp only [h₁, show n ≤ 32 by omega, if_true, beyond h (show 32 ≤ 224 + n + i by omega), Bool.or_false]
      by_cases h₃ : n + i < 32
      · simp only [h₃, show i < 32 - n by omega, if_true, decide_true, Bool.not_true, Bool.false_and, Bool.or_false]
      · simp only [h₃, show ¬ i < 32 - n by omega, if_false, decide_false, Bool.not_false, Bool.true_and, beyond l (show 32 ≤ n + i by omega), Bool.false_or]
        congr 1; omega
    · simp only [h₁, if_false, show ¬ n + i < 32 by omega, beyond l (show 32 ≤ n + i by omega), Bool.false_or, show n - 32 + i = n + i - 32 by omega]
      split
      · have : n = 32 := by omega
        subst this
        simp
      · simp only [show i < 288 - n by omega, decide_true, Bool.not_true, Bool.false_and, Bool.false_or]
  · simp only [h₂, if_false, show ¬ n + i < 32 by omega]
    congr 1; omega

theorem shiftSigned_words (h l : BitVec 32) {n : Nat} (lt : n < 64) :
    join (h.sshiftRight (n % 256)) (if 32 ≤ n then h.sshiftRight ((4294967264 + n) % 256)
        else l >>> (n % 256) ||| h <<< ((4294967296 - n + 32) % 256)) = (join h l).sshiftRight n := by
  obtain ⟨e₁, e₂, e₃⟩ := amounts lt
  rw [e₁, e₂, e₃]
  have msb : (join h l).msb = h.msb := by
    rw [BitVec.msb_eq_getLsbD_last, BitVec.msb_eq_getLsbD_last, join_bit]; rfl
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [join_bit, BitVec.getLsbD_sshiftRight, msb, hi, show ¬ 64 ≤ i by omega, decide_false, Bool.not_false, Bool.true_and]
  by_cases h₂ : i < 32
  · simp only [h₂, if_true]
    by_cases h₁ : 32 ≤ n
    · simp only [h₁, if_true, show ¬ n < 32 by omega, if_false, BitVec.getLsbD_sshiftRight, show ¬ 32 ≤ i by omega, decide_false, Bool.not_false, Bool.true_and,
        show ¬ n + i < 32 by omega, show n - 32 + i = n + i - 32 by omega]
      by_cases h₃ : n + i < 64
      · simp only [h₃, show n + i - 32 < 32 by omega, if_true]
      · simp only [h₃, show ¬ n + i - 32 < 32 by omega, if_false]
    · simp only [h₁, if_false, show n ≤ 32 by omega, if_true, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, h₂, decide_true, Bool.true_and,
        show n + i < 64 by omega]
      by_cases h₃ : n + i < 32
      · simp only [h₃, show i < 32 - n by omega, if_true, decide_true, Bool.not_true, Bool.false_and, Bool.or_false]
      · simp only [h₃, show ¬ i < 32 - n by omega, if_false, decide_false, Bool.not_false, Bool.true_and, beyond l (show 32 ≤ n + i by omega), Bool.false_or]
        congr 1; omega
  · simp only [h₂, if_false, BitVec.getLsbD_sshiftRight, show ¬ 32 ≤ i - 32 by omega, decide_false, Bool.not_false, Bool.true_and, show ¬ n + i < 32 by omega,
      show n + (i - 32) = n + i - 32 by omega]
    by_cases h₃ : n + i < 64
    · simp only [h₃, show n + i - 32 < 32 by omega, if_true]
    · simp only [h₃, show ¬ n + i - 32 < 32 by omega, if_false]

theorem shiftLeft_does : Does t (shiftLeft ++ [ret]) 9 fun s s' => (s.x 2).toNat < 64 →
    join (s'.x 1) (s'.x 0) = join (s.x 1) (s.x 0) <<< (s.x 2).toNat := by
  refine .straight (by decide) fun s => ?_
  execute [shiftLeft]
  exact shiftLeft_words _ _

theorem shiftRight_does : Does t (shiftRight ++ [ret]) 9 fun s s' => (s.x 2).toNat < 64 →
    join (s'.x 1) (s'.x 0) = join (s.x 1) (s.x 0) >>> (s.x 2).toNat := by
  refine .straight (by decide) fun s => ?_
  execute [shiftRight]
  exact shiftRight_words _ _

theorem shiftSigned_does : Does t (shiftSigned ++ [ret]) 8 fun s s' => (s.x 2).toNat < 64 →
    join (s'.x 1) (s'.x 0) = (join (s.x 1) (s.x 0)).sshiftRight (s.x 2).toNat := by
  refine .straight (by decide) fun s => ?_
  execute [shiftSigned]
  exact shiftSigned_words _ _

end LCC.ARM.A32
