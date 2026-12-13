/-
  LCC — Lean C Compiler
  Preservation of defined closed signed-int observations by Cleanup.
-/
import LCC.Cparser.CleanupProof
import LCC.Cparser.CSemantics
import LCC.Cparser.Elab

namespace LCC.Cparser.Cleanup
open CSemantics

theorem findMain_filter (p : C.program) (r : IdSet) {fs : List C.fundef}
    (hp : findMain p = some fs) (hf : ∀ f ∈ fs, visibleFundef f = true) :
    findMain (p.filter (keepGlobdecl r)) = some fs := by
  induction p using findMain.induct generalizing fs with
  | case1 => exact hp
  | case2 f loc gs ih =>
    rw [findMain] at hp
    cases hs : findMain gs with
    | none => simp [hs] at hp
    | some xs =>
      by_cases hm : f.fd_name.name == "main"
      · simp [hs, hm] at hp
        subst fs
        have hv := hf f (by simp)
        have ht := ih hs (fun g hg => hf g (by simp [hg]))
        simp [keepGlobdecl, hv, findMain, hm, ht]
      · simp [hs, hm] at hp
        subst fs
        rw [List.filter_cons]
        split <;> simp [findMain, hm, ih hs hf]
  | case3 _ _ _ _ hm => simp [findMain, hm] at hp
  | case4 _ _ _ _ hm ih =>
    simp [findMain, hm] at hp
    rw [List.filter_cons]
    split <;> simp [findMain, hm, ih hp hf]
  | case5 => simp_all [findMain]

theorem evalMain_visible {f : C.fundef} {v : Int32} (h : evalMain f = some v) :
    visibleFundef f = true := by
  unfold evalMain guard at h
  split at h
  · rename_i ok
    simp at ok
    simp [visibleFundef, ok.1.1.1.1.2, ok.1.1.1.2]
  · contradiction

/-- The filter preserves a defined main regardless of its reference set. -/
theorem evalProgram_filter (p : C.program) (r : IdSet) {v : Int32}
    (h : evalProgram p = some v) : evalProgram (p.filter (keepGlobdecl r)) = some v := by
  unfold evalProgram at h ⊢
  cases hp : findMain p with
  | none => simp [hp] at h
  | some fs =>
    match fs with
    | [] | _ :: _ :: _ => simp [hp] at h
    | [f] =>
      simp [hp] at h
      have hf : ∀ g ∈ [f], visibleFundef g = true := by
        simpa using evalMain_visible h
      rw [findMain_filter _ _ hp hf]
      exact h

/-- This theorem requires a defined observation on the source tree only.
    No validator, reachability bound, or successful target evaluation is
    assumed. Elab stores the declarations in reverse order. -/
theorem evalProgram_preserved (p : C.program) {v : Int32}
    (h : evalProgram p.reverse = some v) : evalProgram (program p) = some v := by
  rw [program_eq]
  exact evalProgram_filter _ _ h

/-- The actual Elab operation uses programWithEvents on the buffered
    declarations, preserving the ordered removal stream and clearing the
    buffer. No unobvious reordering convention is needed by clients. -/
theorem elaborated_program_preserved (es : Elab.ElabState) (ds : Diagnostics.DiagState)
    {v : Int32} (h : evalProgram es.top_declarations.reverse = some v) :
    ∃ q es', Elab.elaborated_program es ds = .ok ((q, es'), ds) ∧
      evalProgram q = some v ∧ es'.top_declarations = [] ∧
      es'.cleanupRemovalEvents = (programWithEvents es.top_declarations).removalEvents := by
  exact ⟨_, _, rfl, evalProgram_preserved _ h, rfl, rfl⟩

end LCC.Cparser.Cleanup
