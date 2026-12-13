/-
  Mixed branch and literal label allocation by the real x86 target printer.
  The invariant applies between resets at function boundaries.
-/
import LCC.Backend.PrintAsmaux

namespace LCC.PrintAsmProof

open PrintAsmaux

inductive Key where
  | branch (l : Asm.label)
  | word (n : Int32)
  | quad (n : Int64)
  deriving DecidableEq

def lookup (st : PState) : Key → Option Nat
  | .branch l => PTree.get l st.current_function_labels
  | .word n => st.literal32_labels.lookup n
  | .quad n => st.literal64_labels.lookup n

def allocate : Key → PM Nat
  | .branch l => transl_label l
  | .word n => label_literal32 n
  | .quad n => label_literal64 n

structure ValidLabels (st : PState) : Prop where
  bounded : ∀ k n, lookup st k = some n → n < st.next_label
  unique : ∀ k k' n, lookup st k = some n → lookup st k' = some n → k = k'

theorem initial_labels (cfg : Config) : ValidLabels { cfg := cfg } := by
  constructor
  · intro k n h
    cases k <;> simp [lookup, PTree.gempty] at h
  · intro k k' n h
    cases k <;> simp [lookup, PTree.gempty] at h

private def insert (st : PState) : Key → PState
  | .branch l => { st with next_label := st.next_label + 1,
                            current_function_labels :=
                              PTree.set l st.next_label st.current_function_labels }
  | .word n => { st with next_label := st.next_label + 1,
                          literal32_labels := (n, st.next_label) :: st.literal32_labels }
  | .quad n => { st with next_label := st.next_label + 1,
                          literal64_labels := (n, st.next_label) :: st.literal64_labels }

private theorem allocate_eq (st : PState) (k : Key) :
    allocate k st = match lookup st k with
      | some n => (n, st)
      | none => (st.next_label, insert st k) := by
  cases k <;> simp only [allocate, lookup, transl_label, label_literal32, label_literal64,
    StateT.bind, bind, get, getThe, MonadStateOf.get, StateT.get, pure]
  all_goals split <;> rename_i h <;> rw [h] <;> rfl

private theorem lookup_insert (st : PState) (k q : Key) :
    lookup (insert st k) q = if q = k then some st.next_label else lookup st q := by
  cases k <;> cases q <;> simp [insert, lookup, PTree.gsspec, List.lookup_cons, eq_comm]
  all_goals split <;> rename_i h <;> grind

private theorem insert_valid {st : PState} (h : ValidLabels st) (k : Key) :
    ValidLabels (insert st k) := by
  have inc : (insert st k).next_label = st.next_label + 1 := by cases k <;> rfl
  constructor
  · intro q n hn
    rw [inc]
    rw [lookup_insert] at hn
    split at hn
    · exact (Option.some.inj hn) ▸ Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (h.bounded q n hn)
  · intro q q' n hn hn'
    rw [lookup_insert] at hn hn'
    split at hn <;> split at hn'
    · exact by grind
    · have := h.bounded q' n hn'
      have := Option.some.inj hn
      omega
    · have := h.bounded q n hn
      have := Option.some.inj hn'
      omega
    · exact h.unique q q' n hn hn'

theorem allocate_valid {st : PState} (h : ValidLabels st) (k : Key) :
    ValidLabels (allocate k st).2 ∧
    lookup (allocate k st).2 k = some (allocate k st).1 ∧
    ∀ q n, lookup st q = some n → lookup (allocate k st).2 q = some n := by
  rw [allocate_eq]
  cases hk : lookup st k with
  | some n => exact ⟨h, hk, fun _ _ hq => hq⟩
  | none =>
    refine ⟨insert_valid h k, ?_, ?_⟩
    · simp [lookup_insert]
    · intro q n hq
      have ne : q ≠ k := by rintro rfl; simp [hk] at hq
      simp [lookup_insert, ne, hq]

/-- Aliasing of the numbers assigned by successive queries is equivalent
    to equality of the full keys, including which table was consulted. -/
theorem allocate_alias {st : PState} (h : ValidLabels st) (k q : Key) :
    (allocate k st).1 = (allocate q (allocate k st).2).1 ↔ k = q := by
  obtain ⟨h₁, hk, _⟩ := allocate_valid h k
  obtain ⟨h₂, hq, hold⟩ := allocate_valid h₁ q
  have hk' := hold _ _ hk
  constructor
  · intro heq
    rw [heq] at hk'
    exact h₂.unique _ _ _ hk' hq
  · rintro rfl
    exact Option.some.inj (hk'.symm.trans hq)

/-- The fresh numbers used for a jump table or a compound branch cannot
    coincide with any live branch or literal label. -/
theorem temporary_fresh {st : PState} (h : ValidLabels st) (q : Key) :
    ValidLabels (new_label st).2 ∧ lookup st q ≠ some (new_label st).1 := by
  have same (q) : lookup (new_label st).2 q = lookup st q := by cases q <;> rfl
  constructor
  · constructor
    · intro k n hk
      rw [same] at hk
      exact Nat.lt_succ_of_lt (h.bounded _ _ hk)
    · intro k k' n hk hk'
      rw [same] at hk hk'
      exact h.unique _ _ _ hk hk'
  · intro he
    exact Nat.lt_irrefl _ (h.bounded _ _ he)

end LCC.PrintAsmProof
