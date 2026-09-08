/-
  LCC — Lean C Compiler
  Port of Coq's `Coq.Sorting.Mergesort` (module `Sort`), the bottom-up
  mergesort with an explicit stack of pending merges that CompCert
  instantiates in `cfrontend/Cminorgen.v` (`Module VarSort := Mergesort.Sort
  (VarOrder)`).

  Lean's own `List.mergeSort` is a *stable* sort; Coq's `Mergesort.Sort` is
  not stable in the same way, so the two disagree on the relative order of
  elements with equal keys.  That order is observable in CompCert's output
  (it fixes the stack-slot assignment computed by `Cminorgen.build_compilenv`),
  so the pass must use this algorithm and not `List.mergeSort`.

  Everything here is core Lean: no Mathlib, no `sorry`, no `axiom`.
-/

namespace LCC
namespace Mergesort

variable {α : Type _}

/-! ## The algorithm -/

/-- `Mergesort.Sort.merge`.

  Coq writes this as a `Fixpoint` with a nested `merge_aux` fixpoint so that
  it is structurally recursive; the resulting function is the one below, and
  in particular the `≤?` test is *not* strict, so on equal elements the head
  of the *first* list is emitted first. -/
def merge (le : α → α → Bool) : List α → List α → List α
  | [], l₂ => l₂
  | l₁, [] => l₁
  | a₁ :: l₁', a₂ :: l₂' =>
      if le a₁ a₂ then a₁ :: merge le l₁' (a₂ :: l₂')
      else a₂ :: merge le (a₁ :: l₁') l₂'
termination_by l₁ l₂ => l₁.length + l₂.length

/-- `Mergesort.Sort.merge_list_to_stack`.  Adding `l` to the stack of pending
  merges is like adding one to a binary number, the carry being propagated by
  merging. -/
def mergeListToStack (le : α → α → Bool) :
    List (Option (List α)) → List α → List (Option (List α))
  | [], l => [some l]
  | none :: stack', l => some l :: stack'
  | some l' :: stack', l => none :: mergeListToStack le stack' (merge le l' l)

/-- `Mergesort.Sort.merge_stack`. -/
def mergeStack (le : α → α → Bool) : List (Option (List α)) → List α
  | [] => []
  | none :: stack' => mergeStack le stack'
  | some l :: stack' => merge le l (mergeStack le stack')

/-- `Mergesort.Sort.iter_merge`. -/
def iterMerge (le : α → α → Bool) :
    List (Option (List α)) → List α → List α
  | stack, [] => mergeStack le stack
  | stack, a :: l' => iterMerge le (mergeListToStack le stack [a]) l'

/-- `Mergesort.Sort.sort`. -/
def sort (le : α → α → Bool) (l : List α) : List α :=
  iterMerge le [] l

/-- `Mergesort.Sort.flatten_stack`. -/
def flattenStack (le : α → α → Bool) : List (Option (List α)) → List α
  | [] => []
  | none :: stack' => flattenStack le stack'
  | some l :: stack' => l ++ flattenStack le stack'

/-! ## Permutation -/

/-- `Mergesort.Sort.Permuted_merge` (stated in the reverse orientation). -/
theorem merge_perm (le : α → α → Bool) :
    ∀ l₁ l₂ : List α, (merge le l₁ l₂).Perm (l₁ ++ l₂) := by
  intro l₁
  induction l₁ with
  | nil => intro l₂; simp [merge]
  | cons a l₁ ih =>
    intro l₂
    induction l₂ with
    | nil => simp [merge]
    | cons b l₂ ih₂ =>
      rw [merge]
      by_cases h : le a b
      · simp only [h, if_true, List.cons_append]
        exact (ih (b :: l₂)).cons a
      · simp only [h, if_false, Bool.false_eq_true]
        refine List.Perm.trans (ih₂.cons b) ?_
        exact List.perm_middle.symm

/-- `Mergesort.Sort.Permuted_merge_list_to_stack`. -/
theorem mergeListToStack_perm (le : α → α → Bool) :
    ∀ (stack : List (Option (List α))) (l : List α),
      (flattenStack le (mergeListToStack le stack l)).Perm
        (l ++ flattenStack le stack) := by
  intro stack
  induction stack with
  | nil => intro l; simp [mergeListToStack, flattenStack]
  | cons hd stack' ih =>
    cases hd with
    | none => intro l; simp [mergeListToStack, flattenStack]
    | some l' =>
      intro l
      rw [mergeListToStack, flattenStack]
      refine List.Perm.trans (ih (merge le l' l)) ?_
      rw [flattenStack, ← List.append_assoc]
      exact ((merge_perm le l' l).trans List.perm_append_comm).append_right _

/-- `Mergesort.Sort.Permuted_merge_stack`. -/
theorem mergeStack_perm (le : α → α → Bool) :
    ∀ stack : List (Option (List α)),
      (mergeStack le stack).Perm (flattenStack le stack) := by
  intro stack
  induction stack with
  | nil => simp [mergeStack, flattenStack]
  | cons hd stack' ih =>
    cases hd with
    | none => simpa [mergeStack, flattenStack] using ih
    | some l =>
      rw [mergeStack, flattenStack]
      exact (merge_perm le l _).trans (ih.append_left l)

/-- `Mergesort.Sort.Permuted_iter_merge`. -/
theorem iterMerge_perm (le : α → α → Bool) :
    ∀ (l : List α) (stack : List (Option (List α))),
      (iterMerge le stack l).Perm (flattenStack le stack ++ l) := by
  intro l
  induction l with
  | nil => intro stack; simpa [iterMerge] using mergeStack_perm le stack
  | cons a l ih =>
    intro stack
    rw [iterMerge]
    refine List.Perm.trans (ih (mergeListToStack le stack [a])) ?_
    refine List.Perm.trans ((mergeListToStack_perm le stack [a]).append_right l) ?_
    simpa using List.perm_middle.symm

/-- `Mergesort.Sort.Permuted_sort` (stated in the reverse orientation): the
  sorted list is a permutation of the input. -/
theorem sort_perm (le : α → α → Bool) (l : List α) : (sort le l).Perm l := by
  simpa [sort, flattenStack] using iterMerge_perm le l []

/-! ## Sortedness

  As in Coq, only *totality* of `le` is required, and the conclusion is the
  "locally sorted" predicate (each element is `le` its immediate successor).
  Transitivity would be needed to upgrade this to `List.Pairwise`; CompCert
  never uses it, so it is not proved here. -/

/-- `Coq.Sorting.Sorted.LocallySorted`, specialised to a boolean order. -/
inductive LocallySorted (le : α → α → Bool) : List α → Prop
  | nil : LocallySorted le []
  | cons₁ (a : α) : LocallySorted le [a]
  | consₙ {a b : α} {l : List α} :
      LocallySorted le (b :: l) → le a b = true → LocallySorted le (a :: b :: l)

/-- The head of `merge le (a :: l₁) (b :: l₂)` is `a` or `b`; hence any `x`
  below both can be consed in front of a sorted merge. -/
theorem LocallySorted.cons_merge (le : α → α → Bool) {x a b : α}
    {l₁ l₂ : List α} (hxa : le x a = true) (hxb : le x b = true)
    (h : LocallySorted le (merge le (a :: l₁) (b :: l₂))) :
    LocallySorted le (x :: merge le (a :: l₁) (b :: l₂)) := by
  rw [merge] at h ⊢
  by_cases hab : le a b
  · simp only [hab, if_true] at h ⊢
    exact .consₙ h hxa
  · simp only [hab, if_false, Bool.false_eq_true] at h ⊢
    exact .consₙ h hxb

/-- `Mergesort.Sort.Sorted_merge`. -/
theorem sorted_merge (le : α → α → Bool)
    (htotal : ∀ x y, le x y = true ∨ le y x = true) :
    ∀ l₁ l₂ : List α, LocallySorted le l₁ → LocallySorted le l₂ →
      LocallySorted le (merge le l₁ l₂) := by
  intro l₁
  induction l₁ with
  | nil => intro l₂ _ h₂; simpa [merge] using h₂
  | cons a l₁ ih =>
    intro l₂
    induction l₂ with
    | nil => intro h₁ _; simpa [merge] using h₁
    | cons b l₂ ih₂ =>
      intro h₁ h₂
      rw [merge]
      by_cases hab : le a b
      · simp only [hab, if_true]
        cases l₁ with
        | nil => simpa [merge] using LocallySorted.consₙ h₂ hab
        | cons c l₁ =>
          cases h₁ with
          | consₙ h₁' hac =>
            exact LocallySorted.cons_merge le hac hab (ih _ h₁' h₂)
      · simp only [hab, if_false, Bool.false_eq_true]
        have hba : le b a = true := (htotal a b).resolve_left (by simpa using hab)
        cases l₂ with
        | nil => simpa [merge] using LocallySorted.consₙ h₁ hba
        | cons c l₂ =>
          cases h₂ with
          | consₙ h₂' hbc =>
            exact LocallySorted.cons_merge le hba hbc (ih₂ h₁ h₂')

/-- `Mergesort.Sort.SortedStack`. -/
def SortedStack (le : α → α → Bool) : List (Option (List α)) → Prop
  | [] => True
  | none :: stack' => SortedStack le stack'
  | some l :: stack' => LocallySorted le l ∧ SortedStack le stack'

/-- `Mergesort.Sort.Sorted_merge_list_to_stack`. -/
theorem sorted_mergeListToStack (le : α → α → Bool)
    (htotal : ∀ x y, le x y = true ∨ le y x = true) :
    ∀ (stack : List (Option (List α))) (l : List α),
      SortedStack le stack → LocallySorted le l →
      SortedStack le (mergeListToStack le stack l) := by
  intro stack
  induction stack with
  | nil => intro l _ hl; exact ⟨hl, trivial⟩
  | cons hd stack' ih =>
    cases hd with
    | none => intro l hs hl; exact ⟨hl, hs⟩
    | some l' =>
      intro l hs hl
      exact ih _ hs.2 (sorted_merge le htotal _ _ hs.1 hl)

/-- `Mergesort.Sort.Sorted_merge_stack`. -/
theorem sorted_mergeStack (le : α → α → Bool)
    (htotal : ∀ x y, le x y = true ∨ le y x = true) :
    ∀ stack : List (Option (List α)),
      SortedStack le stack → LocallySorted le (mergeStack le stack) := by
  intro stack
  induction stack with
  | nil => intro _; exact .nil
  | cons hd stack' ih =>
    cases hd with
    | none => intro hs; exact ih hs
    | some l => intro hs; exact sorted_merge le htotal _ _ hs.1 (ih hs.2)

/-- `Mergesort.Sort.Sorted_iter_merge`. -/
theorem sorted_iterMerge (le : α → α → Bool)
    (htotal : ∀ x y, le x y = true ∨ le y x = true) :
    ∀ (l : List α) (stack : List (Option (List α))),
      SortedStack le stack → LocallySorted le (iterMerge le stack l) := by
  intro l
  induction l with
  | nil => intro stack hs; exact sorted_mergeStack le htotal stack hs
  | cons a l ih =>
    intro stack hs
    exact ih _ (sorted_mergeListToStack le htotal stack [a] hs (.cons₁ a))

/-- `Mergesort.Sort.LocallySorted_sort`. -/
theorem sort_sorted (le : α → α → Bool)
    (htotal : ∀ x y, le x y = true ∨ le y x = true) (l : List α) :
    LocallySorted le (sort le l) :=
  sorted_iterMerge le htotal l [] trivial

end Mergesort
end LCC
