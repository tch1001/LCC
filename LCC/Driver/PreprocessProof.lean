import LCC.Driver.Preprocess
import LCC.Cparser.PreprocessProof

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

end LCC.Driver.Preprocess
