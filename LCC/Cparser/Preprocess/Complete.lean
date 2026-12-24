/-
  Every derivation in the restricted semantics is executable given
  sufficient fuel. The bound depends on the derivation.
-/
import LCC.Cparser.Preprocess.Unique

namespace LCC.Cparser.Preprocess

theorem Parses.complete (h : Parses input ds) : input.mapM line = some ds := by
  induction h with
  | nil => rfl
  | cons hd _ ih => simp [List.mapM_cons, hd, ih]

theorem Reads.complete (h : Reads file source ds) : readSource file source = some ds := by
  obtain ⟨ts, ls, lexical, parse, rfl⟩ := h
  exact Option.bind_eq_some_iff.mpr ⟨ts, numbered_iff.mpr lexical, by simp [lines, parse.complete]⟩

theorem expandLines_complete (h : Rescans defs (joined ls) out) (done : pending defs out = false) :
    Sufficient (fun fuel => expandLines fuel defs ls = some (spell out)) := by
  obtain ⟨n, ok⟩ := h.complete
  refine ⟨n, fun fuel bound => ?_⟩
  cases first : expandParts fuel defs (parts 0 ls) with
  | none => simp [expandLines, first, ok fuel bound, done]
  | some v =>
    have hv := expandParts_sound first
    rw [parts_flatten] at hv
    simp [expandLines, first, hv.unique h, done]

theorem Truth.complete (h : Truth defs test b) :
    Sufficient (fun fuel => evalTest fuel defs test = some b) := by
  cases h with
  | defined => exact ⟨0, fun _ _ => rfl⟩
  | allDefined ok =>
    exact ⟨0, fun _ _ => congrArg some (Bool.eq_iff_iff.mpr (List.all_eq_true.trans ok.symm))⟩
  | anyDefined ok =>
    exact ⟨0, fun _ _ => congrArg some (Bool.eq_iff_iff.mpr (List.any_eq_true.trans ok.symm))⟩
  | expression resolve expansion valid =>
    obtain ⟨n, ok⟩ := expansion.complete
    obtain ⟨m, evaluated⟩ := valid.complete
    refine ⟨max n m, fun fuel bound => ?_⟩
    have expanded := ok fuel (by omega)
    have result := evaluated fuel (by omega)
    simp [evalTest, resolve.complete, expanded, result]

theorem Chooses.complete {test : Condition} (h : Chooses defs enabled test b) :
    Sufficient (fun fuel => choose fuel defs enabled test = some b) := by
  cases h with
  | inactive => exact ⟨0, fun _ _ => rfl⟩
  | test truth =>
    obtain ⟨n, ok⟩ := truth.complete
    exact ⟨n, fun fuel bound => Option.map_eq_some_iff.mpr ⟨_, ok fuel bound, rfl⟩⟩

theorem Step.complete (h : Step s d next act) :
    Sufficient (fun fuel => step fuel s d = some (next, act)) := by
  cases h with
  | skip inactive skipped =>
    refine ⟨0, fun _ _ => ?_⟩
    cases skipped <;> simp [step, inactive]
  | text active expansion done =>
    obtain ⟨n, ok⟩ := expandLines_complete expansion done
    refine ⟨n, fun fuel bound => ?_⟩
    simp [step, active, ok fuel bound]
  | define active fresh =>
    exact ⟨0, fun _ _ => by simp [step, active, fresh]⟩
  | again active found same =>
    exact ⟨0, fun _ _ => by simp [step, active, found, same, guard]⟩
  | undef active | includeFile active | null active | line active => exact ⟨0, fun _ _ => by simp [step, active]⟩
  | start choice | elif choice =>
    obtain ⟨n, ok⟩ := choice.complete
    exact ⟨n, fun fuel bound => by simp [step, ok fuel bound]⟩
  | otherwise | finish => exact ⟨0, fun _ _ => rfl⟩

/-- Both directive depth and macro expansion depth may exceed the chosen
    threshold independently. They need not equal one another. -/
theorem Processes.complete (h : Processes headers paths s ds final ts) :
    ∃ n, ∀ budget fuel, n ≤ budget → n ≤ fuel →
      process headers paths budget fuel s ds = some (final, ts) := by
  induction h with
  | nil => exact ⟨0, fun _ _ _ _ => by simp [process]⟩
  | emit hd _ ih =>
    obtain ⟨n, next⟩ := hd.complete
    obtain ⟨m, tail⟩ := ih
    refine ⟨max n m + 1, ?_⟩
    rintro budget (_ | fuel) big deep
    · omega
    · have ok := next budget (by omega)
      have rest := tail budget fuel (by omega) (by omega)
      simp [process, ok, rest]
  | includeFile hd lookup read _ _ ih₁ ih₂ =>
    obtain ⟨n, next⟩ := hd.complete
    obtain ⟨m, included⟩ := ih₁
    obtain ⟨k, tail⟩ := ih₂
    refine ⟨max n (max m k) + 1, ?_⟩
    rintro budget (_ | fuel) big deep
    · omega
    · have ok := next budget (by omega)
      have body := included budget fuel (by omega) (by omega)
      have rest := tail budget fuel (by omega) (by omega)
      simp [process, ok, lookup, read.complete, body, rest]

theorem Preprocesses.complete (h : Preprocesses env source ts) :
    Sufficient (fun fuel => preprocess {env with fuel} source = some ts) := by
  obtain ⟨valid, _, _, read, execution⟩ := h
  obtain ⟨n, ok⟩ := execution.complete
  refine ⟨n, fun fuel bound => ?_⟩
  have valid' : env.predefined.all (fun (name, _) => macroName name) = true :=
    List.all_eq_true.mpr valid.1
  have aliases : env.aliases.all (fun (k, v) => macroName k && macroName v) = true := by
    simpa only [List.all_eq_true, Bool.and_eq_true] using valid.2
  have result := ok fuel fuel bound bound
  simp [preprocess, valid', aliases, guard, read.complete]
  exact Option.bind_eq_some_iff.mpr ⟨_, result, rfl⟩

theorem Translates.complete (h : Translates env source text) :
    Sufficient (fun fuel => run {env with fuel} source = some text) := by
  obtain ⟨_, _, prep, rfl, tokenize, same⟩ := h
  obtain ⟨n, ok⟩ := prep.complete
  refine ⟨n, fun fuel bound => ?_⟩
  simp [run, ok fuel bound, tokenize.complete, same, guard]

/-- Exact domain of the checked preprocessor over all budgets. -/
theorem translates_iff :
    Translates env source text ↔ ∃ fuel, run {env with fuel} source = some text := by
  constructor
  · intro h
    obtain ⟨n, ok⟩ := h.complete
    exact ⟨n, ok n (Nat.le_refl _)⟩
  · rintro ⟨fuel, h⟩
    exact run_sound (env := {env with fuel}) h

end LCC.Cparser.Preprocess
