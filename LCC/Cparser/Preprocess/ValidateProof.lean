import LCC.Cparser.Preprocess.Validate
import LCC.Cparser.PreprocessProof

namespace LCC.Cparser.Preprocess

inductive CandidateLines : List Tokens → Tokens → Prop
  | nil : CandidateLines [] []
  | marker : Preprocess.marker (compact raw) = true → CandidateLines rest ts →
      CandidateLines (raw :: rest) ts
  | text : (∀ t ∈ compact raw, ordinaryToken t = true) → CandidateLines rest ts →
      CandidateLines (raw :: rest) (compact raw ++ ts)

/-- The raw candidate has its own lexical derivation. All non-marker tokens
    must appear unchanged in the stated order. -/
def Candidate (text : String) (ts : Tokens) : Prop :=
  Physical text text.toList ∧ ∃ scanned, Scans text.toList scanned ∧
    CandidateLines (scanned.splitOn "\n") ts

private theorem guard_true {b : Bool} (h : (guard b : Option Unit) = some u) :
    b = true := by
  cases b <;> simp_all [guard]

theorem checkLines_sound (h : checkLines input = some out) : CandidateLines input out := by
  induction input generalizing out with
  | nil => cases Option.some.inj h; exact .nil
  | cons ts rest ih =>
    rw [checkLines] at h
    split at h
    · rename_i isMarker
      exact .marker isMarker (ih h)
    · obtain ⟨_, valid, after⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨_, next, eq⟩ := Option.bind_eq_some_iff.mp after
      cases Option.some.inj eq
      exact .text (List.all_eq_true.mp (guard_true valid)) (ih next)

theorem candidateSpelling_sound (h : candidateSpelling text = some out) : Candidate text out := by
  obtain ⟨input, phys, after⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, valid, after⟩ := Option.bind_eq_some_iff.mp after
  obtain ⟨scanned, scannedOk, checked⟩ := Option.bind_eq_some_iff.mp after
  have same := beq_iff_eq.mp (guard_true valid)
  subst input
  obtain ⟨_, path, eq⟩ := scan_sound scannedOk
  exact ⟨physical_iff.mp phys, scanned, by simpa [eq] using path, checkLines_sound checked⟩

/-- Both the raw external output and the returned canonical text have
    exactly the spellings justified by the source derivation. -/
def Validated (env : Env) (source candidate text : String) : Prop :=
  ∃ ts spelled, Preprocesses env source ts ∧ Candidate candidate ts ∧
    text = render ts ∧ Tokenizes text spelled ∧ spellings spelled = ts

theorem Validated.translates (h : Validated env source candidate text) :
    Translates env source text := by
  obtain ⟨ts, spelled, prep, _, rest⟩ := h
  exact ⟨ts, spelled, prep, rest⟩

theorem validate_sound (h : validate env source candidate = some text) :
    Validated env source candidate text := by
  obtain ⟨ts, prep, after⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨actual, read, after⟩ := Option.bind_eq_some_iff.mp after
  obtain ⟨_, equal, canonical⟩ := Option.bind_eq_some_iff.mp after
  have same := beq_iff_eq.mp (guard_true equal)
  subst actual
  obtain ⟨spelled, tokenize, after⟩ := Option.bind_eq_some_iff.mp canonical
  obtain ⟨_, valid, eq⟩ := Option.bind_eq_some_iff.mp after
  cases Option.some.inj eq
  exact ⟨ts, spelled, preprocess_sound prep, candidateSpelling_sound read, rfl,
    tokens_sound tokenize, beq_iff_eq.mp (guard_true valid)⟩

/-- The external output may prevent acceptance. It cannot influence the
    returned canonical text of a successful check. -/
theorem validate_run (h : validate env source candidate = some text) :
    run env source = some text := by
  obtain ⟨ts, prep, after⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, _, checked⟩ := Option.bind_eq_some_iff.mp after
  obtain ⟨_, _, canonical⟩ := Option.bind_eq_some_iff.mp checked
  exact Option.bind_eq_some_iff.mpr ⟨ts, prep, canonical⟩

end LCC.Cparser.Preprocess
