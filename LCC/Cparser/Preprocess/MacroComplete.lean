import LCC.Cparser.Preprocess.MacrosProof

namespace LCC.Cparser.Preprocess

/-- The property holds at every budget from some threshold onward. -/
def Sufficient (P : Nat → Prop) : Prop := ∃ n, ∀ fuel ≥ n, P fuel

theorem Rescans.complete (h : Rescans defs input out) :
    Sufficient (fun fuel => rescan defs fuel input = some out) := by
  induction h using Rescans.rec
    (motive_2 := fun used input out _ =>
      Sufficient (fun fuel => prescan defs fuel used input = some out))
  · exact ⟨0, fun _ _ => by simp [rescan]⟩
  · rename_i ok missing _ ih
    obtain ⟨n, next⟩ := ih
    refine ⟨n + 1, ?_⟩
    rintro (_ | fuel) bound
    · omega
    · simp [rescan, guard, ok, missing, next fuel (by omega)]
  · rename_i ok fresh found grammar new _ ih
    obtain ⟨n, next⟩ := ih
    refine ⟨n + 1, ?_⟩
    rintro (_ | fuel) bound
    · omega
    · simp [rescan, guard, ok, fresh, found, grammar, replace_iff.mpr new, next fuel (by omega)]
  · rename_i ok fresh found openParen parse arity grammar _ new _ ih₁ ih₂
    obtain ⟨n, argsOK⟩ := ih₁
    obtain ⟨m, next⟩ := ih₂
    refine ⟨max n m + 1, ?_⟩
    rintro (_ | fuel) bound
    · omega
    · have parsed := parse.complete
      simp only [List.reverse_nil] at parsed
      simp [rescan, guard, ok, fresh, found, openParen, parsed, arity, grammar, argsOK fuel (by omega),
        replace_iff.mpr new, next fuel (by omega)]
  · exact ⟨0, fun _ _ => by simp [prescan]⟩
  · rename_i use ordinary _ _ ih₁ ih₂
    obtain ⟨n, argOK⟩ := ih₁
    obtain ⟨m, tailOK⟩ := ih₂
    refine ⟨max n m + 1, ?_⟩
    rintro (_ | fuel) bound
    · omega
    · simp [prescan, use, ordinary, argOK fuel (by omega), tailOK fuel (by omega)]
  · rename_i use pass _ ih
    obtain ⟨n, tailOK⟩ := ih
    refine ⟨n + 1, ?_⟩
    rintro (_ | fuel) bound
    · omega
    · simp [prescan, use, pass, tailOK fuel (by omega)]
  · rename_i use _ ih
    obtain ⟨n, tailOK⟩ := ih
    refine ⟨n + 1, ?_⟩
    rintro (_ | fuel) bound
    · omega
    · simp [prescan, use, tailOK fuel (by omega)]

theorem Expands.complete (h : Expands defs off input out) :
    Sufficient (fun fuel => expand defs off fuel input = some out) := by
  obtain ⟨v, hv, rfl⟩ := h
  obtain ⟨n, ok⟩ := hv.complete
  exact ⟨n, fun fuel bound => by simp [expand, ok fuel bound]⟩

end LCC.Cparser.Preprocess
