import LCC.Cparser.Preprocess.MacrosProof

namespace LCC.Cparser.Preprocess

/-- The property holds at every budget from some threshold onward. -/
def Sufficient (P : Nat → Prop) : Prop := ∃ n, ∀ fuel ≥ n, P fuel

theorem Arguments.complete (h : Arguments n cur done input args tail) :
    arguments n cur.reverse done.reverse input = some (args, tail) := by
  induction h with
  | finish => rw [arguments.eq_def]; simp
  | push _ ih => rw [arguments.eq_def]; simpa using ih
  | pop _ ih => rw [arguments.eq_def]; simpa using ih
  | separator _ ih => rw [arguments.eq_def]; simpa using ih
  | other notOpen notClose comma _ ih =>
    rw [arguments.eq_def]
    simpa [notOpen, notClose, show ¬(_ = "," ∧ _ = 0) from fun h => comma h.1 h.2] using ih

theorem Substitutes.complete (h : Substitutes bindings input out) :
    input.flatMap (fun tok => (bindings.lookup tok).getD [tok]) = out := by
  induction h with
  | nil => rfl
  | keep missing _ ih => simp [missing, ih]
  | replace entry _ ih => simp [entry, ih]

theorem Expands.complete (h : Expands defs off input out) :
    Sufficient (fun fuel => expand defs off fuel input = some out) := by
  induction h using Expands.rec
    (motive_2 := fun off input out _ =>
      Sufficient (fun fuel => expandArgs defs off fuel input = some out))
  · exact ⟨0, fun _ _ => by simp [expand]⟩
  · rename_i t off ts rest ok enabled missing _ ih
    obtain ⟨n, next⟩ := ih
    refine ⟨n + 1, ?_⟩
    rintro (_ | fuel) bound
    · omega
    · have tail := next fuel (by omega)
      simp [expand, guard, ok, enabled, missing, tail]
  · rename_i t off body repl ts rest ok enabled found _ _ ih₁ ih₂
    obtain ⟨n, bodyOK⟩ := ih₁
    obtain ⟨m, tailOK⟩ := ih₂
    refine ⟨max n m + 1, ?_⟩
    rintro (_ | fuel) bound
    · omega
    · have replacement := bodyOK fuel (by omega)
      have tail := tailOK fuel (by omega)
      simp [expand, guard, ok, enabled, found, replacement, tail]
  · rename_i t off params body afterName ts raw tail pending template values subst repl rest
      ok enabled found openParen parse arity prepared _ substitution _ _ ih₁ ih₂ ih₃
    obtain ⟨n, argsOK⟩ := ih₁
    obtain ⟨m, bodyOK⟩ := ih₂
    obtain ⟨k, tailOK⟩ := ih₃
    refine ⟨max n (max m k) + 1, ?_⟩
    rintro (_ | fuel) bound
    · omega
    · have args := argsOK fuel (by omega)
      have replacement := bodyOK fuel (by omega)
      have suffix := tailOK fuel (by omega)
      have parsed : arguments 0 [] [] ts = some (raw, tail) := parse.complete
      have inserted : substitute params values template = subst := substitution.complete
      simp [expand, guard, ok, enabled, found, openParen, parsed, arity, prepared.complete, args,
        inserted, replacement, suffix]
  · exact ⟨0, fun _ _ => by simp [expandArgs]⟩
  · rename_i ordinary _ _ ih₁ ih₂
    obtain ⟨n, argOK⟩ := ih₁
    obtain ⟨m, tailOK⟩ := ih₂
    refine ⟨max n m + 1, ?_⟩
    rintro (_ | fuel) bound
    · omega
    · have arg := argOK fuel (by omega)
      have tail := tailOK fuel (by omega)
      simp [expandArgs, ordinary, arg, tail]
  · rename_i pass _ ih
    obtain ⟨n, tailOK⟩ := ih
    refine ⟨n + 1, ?_⟩
    rintro (_ | fuel) bound
    · omega
    · have tail := tailOK fuel (by omega)
      simp [expandArgs, pass, tail]

end LCC.Cparser.Preprocess
