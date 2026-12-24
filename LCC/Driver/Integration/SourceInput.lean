/-
  The source side of an accepted unit in a given fragment. The tree of the
  canonical text and the tree of the transcript read by the compiler are
  both checked against the program from the real elaborator. The result
  comes from the canonical source.
-/
import LCC.Cparser.Preprocess.ValidateProof
import LCC.Cparser.Preprocess.Boundary
import LCC.Driver.Integration.Capture
import LCC.Driver.Integration.SourceLanguage

namespace LCC.Integration.Source

open Cparser

variable {α : Type}

def shared (L : Language α) (ast : List definition) (c : Capture) : Bool :=
  L.validate ast c.typed && L.validate c.parsed c.typed

/-- Later stages add their own checks on the captured trees. -/
def read (L : Language α) (opts : Pipeline.Options) (fuel : Nat) (env : Preprocess.Env)
    (name source candidate : String) : Option (Capture × α) := do
  let text ← Preprocess.validate env source candidate
  let ast ← (Parse.parse_string name text).toOption
  let c ← capture opts name candidate
  if opts.flags.main_function_name == "main" && shared L ast c then
    let r ← L.eval fuel ast
    return (c, r)
  else none

structure Input (L : Language α) (opts : Pipeline.Options) (fuel : Nat) (env : Preprocess.Env)
    (name source candidate : String) (c : Capture) (r : α) : Prop where
  canonical : ∃ text ast, Preprocess.Validated env source candidate text ∧
    Parse.parse_preprocessed_text name text = .ok ast ∧
    shared L ast c ∧ L.eval fuel ast = some r
  observation : observe L env name source fuel = some r
  execution : Execution opts name candidate c
  main : opts.flags.main_function_name = "main"

variable {L : Language α} {opts : Pipeline.Options} {fuel : Nat} {env : Preprocess.Env}
  {name source candidate : String} {c : Capture} {r : α}

theorem read_sound (h : read L opts fuel env name source candidate = some (c, r)) :
    Input L opts fuel env name source candidate c r := by
  obtain ⟨text, hp, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨ast, ha, h⟩ := Option.bind_eq_some_iff.mp h
  have parsed : Parse.parse_string name text = .ok ast := by
    cases hr : Parse.parse_string name text <;> simp [hr, Except.toOption] at ha
    rw [ha]
  obtain ⟨cap, hc, h⟩ := Option.bind_eq_some_iff.mp h
  split at h <;> try contradiction
  rename_i ok
  simp only [Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨n, he, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  have validated := Preprocess.validate_sound hp
  have checked := (Parse.parse_preprocessed_text_iff ..).mpr
    ⟨validated.translates.no_splices, Parse.parse_string_sound parsed⟩
  exact ⟨⟨text, ast, validated, checked, ok.2, he⟩,
    by simp [observe, Preprocess.validate_run hp, parsed, Except.toOption, he],
    capture_iff.mp hc, ok.1⟩

theorem Input.sourceReturn (i : Input L opts fuel env name source candidate c r) :
    Returns L env name source r := observe_sound i.observation

/-- What the later stages use: the elaborated program returns the value of
    the source at the same budget. -/
theorem Input.typed (i : Input L opts fuel env name source candidate c r) :
    L.run fuel c.typed = some r := by
  obtain ⟨_, _, _, _, ok, observed⟩ := i.canonical
  simp only [shared, Bool.and_eq_true] at ok
  exact (L.sound ok.1 fuel).symm.trans observed

/-- The typed program has no other value, at any budget. -/
theorem Input.typed_iff (i : Input L opts fuel env name source candidate c r) (v : α) :
    (∃ n, L.run n c.typed = some v) ↔ Returns L env name source v := by
  obtain ⟨text, ast, hp, ha, ok, _⟩ := i.canonical
  simp only [shared, Bool.and_eq_true] at ok
  have parsed := (Parse.parse_string_iff ..).mpr (Parse.parse_preprocessed_text_sound ha).2
  simp only [← L.sound ok.1, returns_iff]
  constructor
  · exact fun ⟨n, h⟩ => ⟨text, ast, n, hp.translates, parsed, h⟩
  · rintro ⟨text', ast', n, hp', parsed', h⟩
    cases hp.translates.unique hp'
    cases Except.ok.inj (parsed.symm.trans parsed')
    exact ⟨n, h⟩

/-- The transcript has the observations of the canonical source. -/
theorem Input.parsed (i : Input L opts fuel env name source candidate c r) :
    ∃ text ast, Preprocess.Validated env source candidate text ∧
      Parse.parse_preprocessed_text name text = .ok ast ∧
      ∀ n, L.eval n c.parsed = L.eval n ast := by
  obtain ⟨text, ast, hp, ha, ok, _⟩ := i.canonical
  simp only [shared, Bool.and_eq_true] at ok
  exact ⟨text, ast, hp, ha, fun n => (L.sound ok.2 n).trans (L.sound ok.1 n).symm⟩

/-- The checks of `read` alone. The source is not evaluated. -/
def scan (L : Language α) (opts : Pipeline.Options) (env : Preprocess.Env)
    (name source candidate : String) : Option Capture := do
  let text ← Preprocess.validate env source candidate
  let ast ← (Parse.parse_string name text).toOption
  let c ← capture opts name candidate
  if opts.flags.main_function_name == "main" && shared L ast c then return c else none

/-- The checks use only the validator of the fragment. -/
theorem scan_congr {L' : Language α} (h : L.validate = L'.validate) :
    scan L opts env name source candidate = scan L' opts env name source candidate := by
  have h : shared L = shared L' := by funext ast c; simp only [shared, h]
  unfold scan
  rw [h]

/-- After the checks, every result of the source text is one of the program
    from the elaborator. -/
theorem scan_input (h : scan L opts env name source candidate = some c)
    (run : Returns L env name source r) : ∃ n, Input L opts n env name source candidate c r := by
  obtain ⟨text, hp, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨ast, ha, h⟩ := Option.bind_eq_some_iff.mp h
  have parsed : Parse.parse_string name text = .ok ast := by
    cases hr : Parse.parse_string name text <;> simp [hr, Except.toOption] at ha
    rw [ha]
  obtain ⟨text', ast', n, hp', parsed', he⟩ := returns_iff.mp run
  cases (Preprocess.validate_sound hp).translates.unique hp'
  cases Except.ok.inj (parsed.symm.trans parsed')
  obtain ⟨cap, hc, h⟩ := Option.bind_eq_some_iff.mp h
  refine ⟨n, read_sound ?_⟩
  split at h <;> cases h
  rename_i ok
  simp only [read, hp, ha, hc, ok, he, bind, Option.bind_some, if_true, pure]

theorem read_scan (h : read L opts fuel env name source candidate = some (c, r)) :
    scan L opts env name source candidate = some c := by
  obtain ⟨text, hp, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨ast, ha, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨cap, hc, h⟩ := Option.bind_eq_some_iff.mp h
  split at h <;> try contradiction
  rename_i ok
  obtain ⟨n, he, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  simp only [scan, hp, ha, hc, ok, bind, Option.bind_some, if_true, pure]

/-- The transcript, the options and the budget do not affect the result. -/
theorem read_unique {opts' : Pipeline.Options} {fuel' : Nat} {candidate' : String}
    {c' : Capture} {r' : α}
    (h : read L opts fuel env name source candidate = some (c, r))
    (h' : read L opts' fuel' env name source candidate' = some (c', r')) : r = r' :=
  (read_sound h).sourceReturn.unique (read_sound h').sourceReturn

end LCC.Integration.Source
