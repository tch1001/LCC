import LCC.Cparser.Preprocess.ValidateComplete
import LCC.Driver.PreprocessProof

namespace LCC.Driver.Preprocess

open Cparser.Preprocess (Translates Validated Sufficient)

/-- A frontend run on semantically justified text is reproduced, including
    any diagnostics, with all sufficiently large preprocessing budgets. -/
theorem checkedRun_complete (prep : Translates env source text)
    (front : FrontendHook.run opts sourcename text = result) :
    Sufficient fun fuel =>
      checkedRun {env with fuel} opts sourcename source = some result := by
  obtain ⟨n, ok⟩ := prep.complete
  exact ⟨n, fun fuel bound => Option.map_eq_some_iff.mpr ⟨text, ok fuel bound, front⟩⟩

theorem validatedRun_complete (prep : Validated env source candidate text)
    (front : FrontendHook.run opts sourcename text = result) :
    Sufficient fun fuel =>
      validatedRun {env with fuel} opts sourcename source candidate = some result := by
  obtain ⟨n, ok⟩ := prep.complete
  exact ⟨n, fun fuel bound => Option.map_eq_some_iff.mpr ⟨text, ok fuel bound, front⟩⟩

end LCC.Driver.Preprocess
