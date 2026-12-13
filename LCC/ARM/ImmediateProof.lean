/- ARM and Thumb immediate decomposition. The proof is independent of
   the chosen window stride, starting bit, and number of iterations. -/
import LCC.ARM.Immediate

namespace LCC.ARM.Asmgen

/-- Applying two disjoint masked pieces in succession is equivalent to
    applying the original word once. -/
def Recombines {A : Type} (f : A → Int32 → A) : Prop :=
  ∀ x n m, f (f x (I32.and n m)) (I32.and n (I32.not m)) = f x n

private theorem fold_decompose {A : Type} (f : A → Int32 → A) (h : Recombines f)
    (hz : ∀ x, f x 0 = x) (s b : Int32) (k : Nat) (n p : Int32) (x : A) :
    (decompose s b k n p).foldl f x = f x n := by
  induction k generalizing n p x with
  | zero => simp only [decompose]; split <;> simp_all
  | succ k ih =>
    rw [decompose]
    split
    · exact ih _ _ _
    · simp only [List.foldl_cons, ih, h _ _ _]

theorem decompose_int_nonempty (cfg : Config) (n : Int32) : decompose_int cfg n ≠ [] := by
  unfold decompose_int
  cases decompose_int_base cfg n <;> simp

theorem decompose_int_general {A : Type} (f : A → Int32 → A) (h : Recombines f)
    (hz : ∀ x, f x 0 = x) (cfg : Config) (n : Int32) (x : A) :
    (decompose_int cfg n).foldl f x = f x n := by
  have hb : (decompose_int_base cfg n).foldl f x = f x n := by
    unfold decompose_int_base
    split
    · split
      · rfl
      · exact fold_decompose _ h hz 1 1 24 n 0 x
    · exact fold_decompose _ h hz 2 3 12 n 0 x
  unfold decompose_int
  cases e : decompose_int_base cfg n with
  | nil =>
    rw [e] at hb
    exact (hz x).trans hb
  | cons i l => rw [e] at hb; exact hb

theorem mask_or (n m : Int32) : I32.or (I32.and n m) (I32.and n (I32.not m)) = n := by
  rw [← I32.and_or_distrib, I32.or_not_self, I32.and_mone]

theorem mask_add (n m : Int32) : I32.add (I32.and n m) (I32.and n (I32.not m)) = n := by
  refine (BitVec.add_eq_or_of_and_eq_zero _ _ ?_).trans (mask_or n m)
  rw [I32.not_def]
  unfold I32.and
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi]
  cases n.getLsbD i <;> cases m.getLsbD i <;> rfl

theorem mask_xor (n m : Int32) : I32.xor (I32.and n m) (I32.and n (I32.not m)) = n := by
  rw [I32.not_def]
  unfold I32.and I32.xor
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_xor, hi]
  cases n.getLsbD i <;> cases m.getLsbD i <;> rfl

theorem decompose_int_or (cfg : Config) (n x : Int32) :
    (decompose_int cfg n).foldl I32.or x = I32.or x n :=
  decompose_int_general _ (by intro a b c; rw [I32.or_assoc, mask_or]) I32.or_zero cfg n x

theorem decompose_int_xor (cfg : Config) (n x : Int32) :
    (decompose_int cfg n).foldl I32.xor x = I32.xor x n :=
  decompose_int_general _ (by intro a b c; rw [I32.xor_assoc, mask_xor]) I32.xor_zero cfg n x

theorem decompose_int_add (cfg : Config) (n x : Int32) :
    (decompose_int cfg n).foldl I32.add x = I32.add x n :=
  decompose_int_general _ (by intro a b c; rw [I32.add_assoc, mask_add]) I32.add_zero cfg n x

theorem decompose_int_sub (cfg : Config) (n x : Int32) :
    (decompose_int cfg n).foldl I32.sub x = I32.sub x n := by
  apply decompose_int_general _ _ I32.sub_zero_l
  intro a b c
  simp only [I32.sub_add_opp, I32.add_assoc, ← I32.neg_add_distr, mask_add]

def bic (x y : Int32) := I32.and x (I32.not y)

theorem decompose_int_bic (cfg : Config) (n x : Int32) :
    (decompose_int cfg n).foldl bic x = bic x n := by
  apply decompose_int_general
  · intro a b c
    unfold bic
    rw [I32.and_assoc, ← I32.not_or_and_not, mask_or]
  · intro a
    exact (congrArg (I32.and a) I32.not_zero).trans (I32.and_mone a)

end LCC.ARM.Asmgen
