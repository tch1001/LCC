import LCC.Cparser.Preprocess.Complete
import LCC.Cparser.Preprocess.ValidateProof

namespace LCC.Cparser.Preprocess

private theorem not_marker (ordinary : ∀ t ∈ ts, ordinaryToken t = true) :
    marker ts = false := by
  rw [marker.eq_def]
  split
  · have invalid : ordinaryToken "#" = true := ordinary "#" (by simp_all)
    contradiction
  · rfl

theorem CandidateLines.complete (h : CandidateLines input out) :
    checkLines input = some out := by
  induction h with
  | nil => rfl
  | marker valid _ ih => simp [checkLines, valid, ih]
  | text ordinary _ ih =>
    have allowed := List.all_eq_true.mpr ordinary
    simp [checkLines, not_marker ordinary, allowed, guard, ih]

theorem Candidate.complete (h : Candidate text ts) : candidateSpelling text = some ts := by
  obtain ⟨physical, scanned, path, valid⟩ := h
  have parsed : scan text.toList.length text.toList [] = some scanned := by
    simpa using path.complete text.toList.length [] (Nat.le_refl _)
  simp [candidateSpelling, physical_iff.mpr physical, guard, parsed, valid.complete]

theorem Validated.complete (h : Validated env source candidate text) :
    Sufficient (fun fuel => validate {env with fuel} source candidate = some text) := by
  obtain ⟨_, _, prep, other, rfl, tokenize, same⟩ := h
  obtain ⟨n, ok⟩ := prep.complete
  refine ⟨n, fun fuel bound => ?_⟩
  simp [validate, ok fuel bound, other.complete, tokenize.complete, same, guard]

theorem validated_iff :
    Validated env source candidate text ↔
      ∃ fuel, validate {env with fuel} source candidate = some text := by
  constructor
  · intro h
    obtain ⟨n, ok⟩ := h.complete
    exact ⟨n, ok n (Nat.le_refl _)⟩
  · rintro ⟨fuel, h⟩
    exact validate_sound (env := {env with fuel}) h

/-- With a given successful direct run, validation accepts exactly the
    candidates carrying the independently derived source spellings. -/
theorem validate_iff_of_run (success : run env source = some text) :
    validate env source candidate = some text ↔
      ∃ ts, Preprocesses env source ts ∧ Candidate candidate ts := by
  constructor
  · intro h
    obtain ⟨ts, _, derived, raw, _⟩ := validate_sound h
    exact ⟨ts, derived, raw⟩
  · rintro ⟨ts, derived, raw⟩
    obtain ⟨out, prep, result⟩ := Option.bind_eq_some_iff.mp success
    cases derived.unique (preprocess_sound prep)
    apply Option.bind_eq_some_iff.mpr
    refine ⟨_, prep, ?_⟩
    apply Option.bind_eq_some_iff.mpr
    refine ⟨_, raw.complete, ?_⟩
    apply Option.bind_eq_some_iff.mpr
    exact ⟨(), by simp [guard], result⟩

end LCC.Cparser.Preprocess
