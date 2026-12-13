/-
  LCC — Lean C Compiler
  Exact graph reachability for the actual finite Cleanup sweep.
-/
import LCC.Cparser.CleanupTraversal

namespace LCC.Cparser.Cleanup
open LCC.C

theorem initial_mem (p : C.program) (r : IdSet) (i : ident) :
    i ∈ addInitial p r ↔ i ∈ r ∨ ∃ g ∈ p, exported g ∧ i ∈ dependencies g := by
  induction p generalizing r with
  | nil => simp [addInitial]
  | cons g gs ih =>
    rw [initial_cons, ih]
    by_cases hg : exported g
    · simp [hg, (collectGlob_spec g).union r i, dependencies, or_assoc]
    · simp [hg]

theorem scanStep_mem (g : globdecl) (r : IdSet) (i : ident) :
    i ∈ scanStep g r ↔ i ∈ r ∨ mentioned g r ∧ i ∈ dependencies g := by
  unfold scanStep
  by_cases h : mentioned g r
  · simp [h, (collectGlob_spec g).union r i, dependencies]
  · simp [h]

theorem scanStep_extends (g : globdecl) (r : IdSet) : r.Sublist (scanStep g r) := by
  unfold scanStep
  split
  · exact (collectGlob_spec g).extend _
  · exact List.Sublist.refl _

theorem scan_extends (p : C.program) (r : IdSet) : r.Sublist (addNeededOne p r) := by
  induction p generalizing r with
  | nil => exact List.Sublist.refl _
  | cons g gs ih =>
    rw [scan_cons]
    exact (scanStep_extends _ _).trans (ih _)

/-- Any node active before a sweep has sent all its references by the end. -/
theorem scan_collects (p : C.program) (r : IdSet) (g : globdecl)
    (hg : g ∈ p) (hm : mentioned g r) : dependencies g ⊆ addNeededOne p r := by
  induction p generalizing r with
  | nil => contradiction
  | cons x xs ih =>
    rw [scan_cons]
    rcases List.mem_cons.mp hg with rfl | hg
    · intro i hi
      exact (scan_extends xs _).subset ((scanStep_mem _ _ _).mpr (Or.inr ⟨hm, hi⟩))
    · exact ih _ hg (mentioned_mono (scanStep_extends _ _).subset hm)

theorem saturate_extends (n : Nat) (p : C.program) (r : IdSet) :
    r.Sublist (saturate n p r) := by
  induction n generalizing r with
  | zero => exact List.Sublist.refl _
  | succ n ih =>
    rw [saturate]
    split
    · exact scan_extends _ _
    · exact (scan_extends p r).trans (ih _)

/-- A set closed under the identifiers supplied by any declaration in p. -/
def Closed (p : C.program) (r : IdSet) : Prop :=
  ∀ g ∈ p, mentioned g r → dependencies g ⊆ r

theorem scan_bound (p : C.program) (r t : IdSet) (hrt : r ⊆ t) (hc : Closed p t) :
    addNeededOne p r ⊆ t := by
  induction p generalizing r with
  | nil => exact hrt
  | cons g gs ih =>
    rw [scan_cons]
    apply ih
    · intro i hi
      rcases (scanStep_mem _ _ _).mp hi with h | ⟨hm, hi⟩
      · exact hrt h
      · exact hc g (by simp) (mentioned_mono hrt hm) hi
    · exact fun x hx => hc x (List.mem_cons_of_mem _ hx)

theorem saturate_bound (n : Nat) (p : C.program) (r t : IdSet)
    (hrt : r ⊆ t) (hc : Closed p t) : saturate n p r ⊆ t := by
  induction n generalizing r with
  | zero => exact hrt
  | succ n ih =>
    rw [saturate]
    split
    · exact scan_bound _ _ _ hrt hc
    · exact ih _ (scan_bound _ _ _ hrt hc)

private def inactive (p : C.program) (r : IdSet) : C.program :=
  p.filter (fun g => !mentioned g r)

private theorem inactive_sublist (p : C.program) {r t : IdSet} (h : r ⊆ t) :
    (inactive p t).Sublist (inactive p r) := by
  have eq : inactive p t = (inactive p r).filter (fun g => !mentioned g t) := by
    rw [inactive, inactive, List.filter_filter]
    congr 1
    funext g
    by_cases hm : mentioned g r
    · simp [hm, mentioned_mono h hm]
    · simp [hm]
  rw [eq]
  exact List.filter_sublist

private theorem scan_closed_or_drop (p : C.program) (r : IdSet) :
    Closed p (addNeededOne p r) ∨
    (inactive p (addNeededOne p r)).length < (inactive p r).length := by
  by_cases h : (inactive p (addNeededOne p r)).length < (inactive p r).length
  · exact Or.inr h
  have eq := (inactive_sublist p (scan_extends p r).subset).eq_of_length_le (Nat.le_of_not_lt h)
  left
  intro g hg hm
  apply scan_collects _ _ _ hg
  by_cases hr : mentioned g r
  · exact hr
  have hin : g ∈ inactive p r := by simp [inactive, hg, hr]
  rw [← eq] at hin
  simp [inactive, hm] at hin

private theorem saturate_closed (n : Nat) (p : C.program) (r : IdSet)
    (hf : (inactive p r).length < n) : Closed p (saturate n p r) := by
  induction n generalizing r with
  | zero => omega
  | succ n ih =>
    rw [saturate]
    split
    · rename_i he
      have eq := (scan_extends p r).eq_of_length (beq_iff_eq.mp he).symm
      intro g hg hm
      rw [← eq] at hm
      exact scan_collects p r g hg hm
    · rcases scan_closed_or_drop p r with hc | hd
      · intro g hg hm
        have h := saturate_bound n p _ _ (List.Subset.refl _) hc
        exact List.Subset.trans (hc _ hg (mentioned_mono h hm)) (saturate_extends n p _).subset
      · exact ih _ (by omega)

/-- The production budget suffices even if a declaration introduces many
    identifiers. Every sweep that leaves a missing dependency must have
    activated a previously inactive declaration. -/
theorem references_closed (p : C.program) : Closed p (references p) := by
  apply saturate_closed
  exact Nat.lt_succ_of_le List.filter_sublist.length_le

/-- Any declaration exported by the compiler, or supplying an identifier
    used by another needed declaration. No mention of the sweep algorithm. -/
inductive Needed (p : C.program) : globdecl → Prop where
  | root {g} : g ∈ p → exported g → Needed p g
  | dependency {d i g} : Needed p d → i ∈ dependencies d → g ∈ p → supplies i g → Needed p g

def Referenced (p : C.program) (i : ident) : Prop :=
  ∃ g, Needed p g ∧ i ∈ dependencies g

theorem referenced_of_mem {p : C.program} {i : ident} (hi : i ∈ references p) :
    Referenced p i := by
  have step (q : C.program) (hq : q ⊆ p) (r : IdSet)
      (hr : ∀ j ∈ r, Referenced p j) : ∀ j ∈ addNeededOne q r, Referenced p j := by
    induction q generalizing r with
    | nil => exact hr
    | cons g gs ih =>
      rw [scan_cons]
      apply ih (fun _ h => hq (List.mem_cons_of_mem _ h))
      intro j hj
      rcases (scanStep_mem _ _ _).mp hj with h | ⟨hm, hj⟩
      · exact hr _ h
      · obtain ⟨k, hk, hs⟩ := (mentioned_iff _ _).mp hm
        obtain ⟨d, hd, hk⟩ := hr _ hk
        exact ⟨g, .dependency hd hk (hq List.mem_cons_self) hs, hj⟩
  have all (n : Nat) (r : IdSet) (hr : ∀ j ∈ r, Referenced p j) :
      ∀ j ∈ saturate n p r, Referenced p j := by
    induction n generalizing r with
    | zero => exact hr
    | succ n ih =>
      rw [saturate]
      have hs := step p (List.Subset.refl _) r hr
      split
      · exact hs
      · exact ih _ hs
  apply all _ (addInitial p []) _ i hi
  intro j hj
  rcases (initial_mem _ _ _).mp hj with h | ⟨g, hg, hx, hj⟩
  · contradiction
  · exact ⟨g, .root hg hx, hj⟩

theorem dependencies_kept {p : C.program} {g : globdecl} (hg : g ∈ program p) :
    dependencies g ⊆ references p := by
  obtain ⟨hg, hk⟩ := (program_mem _ _).mp hg
  rcases (keep_iff _ _).mp hk with hx | hm
  · intro i hi
    exact (saturate_extends _ _ _).subset ((initial_mem _ _ _).mpr (Or.inr ⟨g, hg, hx, hi⟩))
  · exact references_closed p g hg hm

theorem Needed.kept {p : C.program} {g : globdecl} (h : Needed p g) : g ∈ program p := by
  induction h with
  | root hg hx => exact (program_mem _ _).mpr ⟨hg, keep_exported _ hx⟩
  | dependency _ hi hg hs ih =>
    exact (program_mem _ _).mpr ⟨hg, keep_supplies (dependencies_kept ih hi) hs⟩

theorem references_iff (p : C.program) (i : ident) : i ∈ references p ↔ Referenced p i := by
  refine ⟨referenced_of_mem, ?_⟩
  rintro ⟨g, hg, hi⟩
  exact dependencies_kept hg.kept hi

theorem program_iff_needed (p : C.program) (g : globdecl) : g ∈ program p ↔ Needed p g := by
  refine ⟨?_, Needed.kept⟩
  intro hg
  obtain ⟨hg, hk⟩ := (program_mem _ _).mp hg
  rcases (keep_iff _ _).mp hk with hx | hm
  · exact .root hg hx
  · obtain ⟨i, hi, hs⟩ := (mentioned_iff _ _).mp hm
    obtain ⟨d, hd, hi⟩ := referenced_of_mem hi
    exact .dependency hd hi hg hs

/-- Every direct use in a retained declaration resolves to the same complete
    list of matching declarations and definitions as in the input. -/
theorem dependency_resolution (p : C.program) {g : globdecl} (hg : g ∈ program p)
    {i : ident} (hi : i ∈ dependencies g) :
    (program p).filter (supplies i) = p.reverse.filter (supplies i) :=
  resolution_eq p (dependencies_kept hg hi)

theorem Needed.transfer {p q : C.program} {g : globdecl}
    (h : Needed p g) (hq : ∀ d, Needed p d → d ∈ q) : Needed q g := by
  induction h with
  | root hg hx => exact .root (hq _ (.root hg hx)) hx
  | dependency hd hi hg hs ih =>
    exact .dependency ih hi (hq _ (.dependency hd hi hg hs)) hs

/-- A second run with the required reverse buffer convention removes
    nothing, preserving even duplicate declaration order. -/
theorem program_idempotent (p : C.program) : program (program p).reverse = program p := by
  rw [program_eq (program p).reverse, List.reverse_reverse]
  apply List.filter_eq_self.mpr
  intro g hg
  have hn := (program_iff_needed _ _).mp hg
  have ht : Needed (program p).reverse g :=
    hn.transfer (fun _ hd => List.mem_reverse.mpr hd.kept)
  exact ((program_mem _ _).mp ht.kept).2

end LCC.Cparser.Cleanup
