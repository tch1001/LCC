import LCC.Driver.Preprocess
import LCC.Cparser.Preprocess.ValidateProof

namespace LCC.Driver.Preprocess

/-- The exact text justified by the preprocessing derivation is the input
    of the existing parser/elaboration/C2C entry point. No assumption
    about the correctness of an external preprocessor is needed. -/
theorem checkedRun_sound
    (h : checkedRun env opts sourcename source = some result) :
    ∃ text, Cparser.Preprocess.Translates env source text ∧
      FrontendHook.run opts sourcename text = result := by
  obtain ⟨text, translated, consumed⟩ := Option.map_eq_some_iff.mp h
  exact ⟨text, Cparser.Preprocess.run_sound translated, consumed⟩

theorem validatedRun_sound
    (h : validatedRun env opts sourcename source candidate = some result) :
    ∃ text, Cparser.Preprocess.Validated env source candidate text ∧
      FrontendHook.run opts sourcename text = result := by
  obtain ⟨text, validated, consumed⟩ := Option.map_eq_some_iff.mp h
  exact ⟨text, Cparser.Preprocess.validate_sound validated, consumed⟩

/-- In particular, an accepted candidate cannot change any downstream
    atom, AST node, debug state or diagnostic in this adapter. -/
theorem validatedRun_checked
    (h : validatedRun env opts sourcename source candidate = some result) :
    checkedRun env opts sourcename source = some result := by
  obtain ⟨text, validated, consumed⟩ := Option.map_eq_some_iff.mp h
  exact Option.map_eq_some_iff.mpr ⟨text, Cparser.Preprocess.validate_run validated, consumed⟩

end LCC.Driver.Preprocess
