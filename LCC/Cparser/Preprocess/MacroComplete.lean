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
  · rename_i here ok missing _ ih
    obtain ⟨n, next⟩ := ih
    refine ⟨n + 1, ?_⟩
    rintro (_ | fuel) bound
    · omega
    · simp [rescan, guard, here, ok, missing, next fuel (by omega)]
  · rename_i ok missing _ ih
    obtain ⟨n, next⟩ := ih
    refine ⟨n + 1, ?_⟩
    rintro (_ | fuel) bound
    · omega
    · simp [rescan, Marks.here_ordinary ok, guard, ok, missing, next fuel (by omega)]
  · rename_i ok found sure _ ih
    obtain ⟨n, next⟩ := ih
    refine ⟨n + 1, ?_⟩
    rintro (_ | fuel) bound
    · omega
    · simp [rescan, Marks.here_ordinary ok, guard, ok, found, sure, next fuel (by omega)]
  · rename_i params body ts rest off ok sure found no _ ih
    obtain ⟨n, next⟩ := ih
    refine ⟨n + 1, ?_⟩
    rintro (_ | fuel) bound
    · omega
    · rw [rescan]
      simp only [Marks.here_ordinary ok, guard, ok, if_true, found, List.contains_iff_mem, sure, if_false, next fuel (by omega)]
      cases h : Marked.trimLeft ts with
      | nil => rfl
      | cons t rest =>
        obtain ⟨t, off⟩ := t
        have : t ≠ "(" := by rintro rfl; exact no _ _ h
        simp [this]
  · rename_i ok sure fresh found grammar new _ ih
    obtain ⟨n, next⟩ := ih
    refine ⟨n + 1, ?_⟩
    rintro (_ | fuel) bound
    · omega
    · simp [rescan, Marks.here_ordinary ok, guard, ok, sure, fresh, found, grammar, replace_iff.mpr new, next fuel (by omega)]
  · rename_i ok sure fresh found openParen parse arity grammar _ new _ ih₁ ih₂
    obtain ⟨n, argsOK⟩ := ih₁
    obtain ⟨m, next⟩ := ih₂
    refine ⟨max n m + 1, ?_⟩
    rintro (_ | fuel) bound
    · omega
    · have parsed := parse.complete
      simp only [List.reverse_nil] at parsed
      simp [rescan, Marks.here_ordinary ok, guard, ok, sure, fresh, found, openParen, parsed, arity, grammar, argsOK fuel (by omega),
        replace_iff.mpr new, next fuel (by omega)]
  · exact ⟨0, fun _ _ => by simp [prescan]⟩
  · rename_i use _ _ ih₁ ih₂
    obtain ⟨n, argOK⟩ := ih₁
    obtain ⟨m, tailOK⟩ := ih₂
    refine ⟨max n m + 1, ?_⟩
    rintro (_ | fuel) bound
    · omega
    · simp [prescan, use, argOK fuel (by omega), tailOK fuel (by omega)]
  · rename_i use _ ih
    obtain ⟨n, tailOK⟩ := ih
    refine ⟨n + 1, ?_⟩
    rintro (_ | fuel) bound
    · omega
    · simp [prescan, use, tailOK fuel (by omega)]

theorem Rescans.unique (a : Rescans defs input out) (b : Rescans defs input out') : out = out' := by
  obtain ⟨n, ha⟩ := a.complete
  obtain ⟨m, hb⟩ := b.complete
  exact Option.some.inj ((ha _ (Nat.le_max_left n m)).symm.trans (hb _ (Nat.le_max_right n m)))

theorem Expands.complete (h : Expands defs off input out) :
    Sufficient (fun fuel => expand defs off fuel input = some out) := by
  obtain ⟨v, hv, none, rfl⟩ := h
  obtain ⟨n, ok⟩ := hv.complete
  refine ⟨n, fun fuel bound => ?_⟩
  have : v.all (fun t => (defs.lookup t.1).isNone) = true :=
    List.all_eq_true.mpr fun t ht => Option.isNone_iff_eq_none.mpr (none t ht)
  simp only [expand, ok fuel bound, Option.bind_some, this, if_true]

end LCC.Cparser.Preprocess
