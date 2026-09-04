/-
  LCC — Lean C Compiler
  Splitting `Validator_complete.is_non_terminal_closed` by state ranges.

  Kernel-checking `is_non_terminal_closed` for the C automaton in a single
  declaration needs more than 58 GB (OOM-killed after three hours).  The
  `forallb_items` fold is an `&&`-accumulation over the item map, so the
  check factors into per-state-range checks (`chunkPred`), each of which can
  be closed by `decide +kernel` in its own `lean` process; `is_non_terminal_closed_of_chunks`
  glues them back together.  Nothing here has a Coq counterpart — Coq runs
  the whole check with `vm_compute` in one go.
-/
import LCC.MenhirLib.Validator_complete

namespace LCC.MenhirLib

namespace Raw
variable {α : Type}

private theorem and4_comm (a b c d : Bool) :
    ((a && b) && (c && d)) = ((a && c) && (b && d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

/-- An `&&`-accumulating fold over a conjunction of two predicates is the
    conjunction of the two folds (accumulators tracked separately). -/
theorem fold_and (P Q : α → Bool) :
    ∀ (t : Raw α) (a b : Bool),
      Raw.fold (fun x acc => acc && (P x && Q x)) t (a && b) =
        (Raw.fold (fun x acc => acc && P x) t a &&
          Raw.fold (fun x acc => acc && Q x) t b)
  | .leaf, _, _ => rfl
  | .node l x _ r, a, b => by
    simp only [Raw.fold]
    rw [fold_and P Q l a b, and4_comm, fold_and P Q r]

/-- Folding `&& true` changes nothing. -/
theorem fold_true : ∀ (t : Raw α) (a : Bool),
    Raw.fold (fun _ acc => acc && true) t a = a
  | .leaf, _ => rfl
  | .node l _ _ r, a => by
    show Raw.fold (fun _ acc => acc && true) r
      (Raw.fold (fun _ acc => acc && true) l a && true) = a
    rw [fold_true l, Bool.and_true, fold_true r]

end Raw

namespace Validator_complete
variable {G : Grammar} (A : Automaton G)

/-- `forallb_items` distributes over `&&`. -/
theorem forallb_items_and (im : StateProdPosMap A)
    (P Q : A.state → G.production → Nat → TerminalSet G → Bool) :
    forallb_items A im (fun s p pos l => P s p pos l && Q s p pos l) =
      (forallb_items A im P && forallb_items A im Q) := by
  unfold forallb_items FMap.fold
  exact Raw.fold_and (fun kv => P kv.1.1 kv.1.2.1 kv.1.2.2 kv.2)
    (fun kv => Q kv.1.1 kv.1.2.1 kv.1.2.2 kv.2) im true true

/-- `forallb_items` of the constant-`true` predicate. -/
theorem forallb_items_true (im : StateProdPosMap A) :
    forallb_items A im (fun _ _ _ _ => true) = true := by
  unfold forallb_items FMap.fold
  exact Raw.fold_true im true

/-- The body of `is_non_terminal_closed`, as a predicate on items. -/
def ntc_body (im : StateProdPosMap A) (s1 : A.state) (prod : G.production)
    (pos : Nat) (lset : TerminalSet G) : Bool :=
  match future_of_prod (G := G) prod pos with
  | .NT nt :: q =>
    (all_list (A := G.production)).all fun p =>
      if compare_eqb (G.prod_lhs p) nt then
        (if nullable_word A q then
          FSet.subset lset (find_items_map A im s1 p 0)
        else true) &&
        FSet.subset (first_word_set A q) (find_items_map A im s1 p 0)
      else true
  | _ => true

theorem is_non_terminal_closed_eq (im : StateProdPosMap A) :
    is_non_terminal_closed A im = forallb_items A im (ntc_body A im) := rfl

/-- `P` restricted to the items whose state has index in `[lo, hi)`. -/
def chunkPred (f : A.state → Nat)
    (P : A.state → G.production → Nat → TerminalSet G → Bool) (lo hi : Nat) :
    A.state → G.production → Nat → TerminalSet G → Bool :=
  fun s p pos l => if lo ≤ f s ∧ f s < hi then P s p pos l else true

theorem chunkPred_full (f : A.state → Nat)
    (P : A.state → G.production → Nat → TerminalSet G → Bool) (n : Nat)
    (hf : ∀ s, f s < n) : chunkPred A f P 0 n = P := by
  funext s p pos l
  simp [chunkPred, hf s]

theorem chunkPred_empty (f : A.state → Nat)
    (P : A.state → G.production → Nat → TerminalSet G → Bool) (lo : Nat) :
    chunkPred A f P lo lo = fun _ _ _ _ => true := by
  funext s p pos l
  unfold chunkPred
  split
  · exfalso; omega
  · rfl

theorem chunkPred_split (f : A.state → Nat)
    (P : A.state → G.production → Nat → TerminalSet G → Bool) (lo mid hi : Nat)
    (h1 : lo ≤ mid) (h2 : mid ≤ hi) :
    chunkPred A f P lo hi = fun s p pos l =>
      chunkPred A f P lo mid s p pos l && chunkPred A f P mid hi s p pos l := by
  funext s p pos l
  unfold chunkPred
  split <;> split <;> split <;> first | rfl | (exfalso; omega) | simp

/-- Conjunction of the range checks for a list of ranges. -/
def chunkAll (im : StateProdPosMap A) (f : A.state → Nat)
    (P : A.state → G.production → Nat → TerminalSet G → Bool) :
    List (Nat × Nat) → Bool
  | [] => true
  | (lo, hi) :: rs => forallb_items A im (chunkPred A f P lo hi) && chunkAll im f P rs

/-- `chain lo hi rs`: the ranges `rs` tile `[lo, hi)` contiguously. -/
def chain : Nat → Nat → List (Nat × Nat) → Bool
  | lo, hi, [] => lo == hi
  | lo, hi, (a, b) :: rs => (a == lo) && decide (a ≤ b) && chain b hi rs

theorem chain_le : ∀ (rs : List (Nat × Nat)) (lo hi : Nat),
    chain lo hi rs = true → lo ≤ hi
  | [], lo, hi, h => by
    simp only [chain, beq_iff_eq] at h; omega
  | (a, b) :: rs, lo, hi, h => by
    simp only [chain, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨rfl, hab⟩, hrest⟩ := h
    exact Nat.le_trans hab (chain_le rs b hi hrest)

theorem forallb_chunks (im : StateProdPosMap A) (f : A.state → Nat)
    (P : A.state → G.production → Nat → TerminalSet G → Bool) :
    ∀ (rs : List (Nat × Nat)) (lo hi : Nat),
      chain lo hi rs = true → chunkAll A im f P rs = true →
      forallb_items A im (chunkPred A f P lo hi) = true
  | [], lo, hi, hc, _ => by
    simp only [chain, beq_iff_eq] at hc
    subst hc
    rw [chunkPred_empty]
    exact forallb_items_true A im
  | (a, b) :: rs, lo, hi, hc, hall => by
    simp only [chain, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
    obtain ⟨⟨rfl, hab⟩, hrest⟩ := hc
    simp only [chunkAll, Bool.and_eq_true] at hall
    obtain ⟨h1, h2⟩ := hall
    have hbh := chain_le rs b hi hrest
    rw [chunkPred_split A f P a b hi hab hbh, forallb_items_and, h1,
      forallb_chunks im f P rs b hi hrest h2]
    rfl

/-- The glue: `is_non_terminal_closed` follows from the per-range checks,
    provided the ranges tile `[0, n)` and every state index is below `n`. -/
theorem is_non_terminal_closed_of_chunks (im : StateProdPosMap A)
    (f : A.state → Nat) (n : Nat) (hf : ∀ s, f s < n)
    (rs : List (Nat × Nat)) (hc : chain 0 n rs = true)
    (hall : chunkAll A im f (ntc_body A im) rs = true) :
    is_non_terminal_closed A im = true := by
  have h := forallb_chunks A im f (ntc_body A im) rs 0 n hc hall
  rw [chunkPred_full A f (ntc_body A im) n hf] at h
  rw [is_non_terminal_closed_eq]
  exact h

end Validator_complete

end LCC.MenhirLib
