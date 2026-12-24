/-
  The source side of an accepted unit of int functions. The tree of the
  canonical text and the tree of the transcript read by the compiler are
  both checked against the program from the real elaborator. The result
  comes from the canonical source.
-/
import LCC.Cparser.Preprocess.ValidateProof
import LCC.Cparser.Preprocess.Boundary
import LCC.Cparser.ElabFunComplete
import LCC.Driver.Integration.Capture
import LCC.Driver.Integration.UnitLanguage

namespace LCC.Integration.UnitSource

open Cparser ElabProof

def shared (ast : List definition) (c : Capture) : Bool :=
  Functions.validate ast c.typed && Functions.validate c.parsed c.typed

/-- Later stages add their own checks on the captured trees. -/
def read (opts : Pipeline.Options) (fuel : Nat) (env : Preprocess.Env)
    (name source candidate : String) : Option (Capture × Int32) := do
  let text ← Preprocess.validate env source candidate
  let ast ← (Parse.parse_string name text).toOption
  let c ← capture opts name candidate
  if opts.flags.main_function_name == "main" && shared ast c then
    let r ← Functions.evalProgram fuel ast
    return (c, r)
  else none

structure Input (opts : Pipeline.Options) (fuel : Nat) (env : Preprocess.Env)
    (name source candidate : String) (c : Capture) (r : Int32) : Prop where
  canonical : ∃ text ast, Preprocess.Validated env source candidate text ∧
    Parse.parse_preprocessed_text name text = .ok ast ∧
    shared ast c ∧ Functions.evalProgram fuel ast = some r
  observation : observe env name source fuel = some r
  execution : Execution opts name candidate c
  main : opts.flags.main_function_name = "main"

variable {opts : Pipeline.Options} {fuel : Nat} {env : Preprocess.Env}
  {name source candidate : String} {c : Capture} {r : Int32}

theorem read_sound (h : read opts fuel env name source candidate = some (c, r)) :
    Input opts fuel env name source candidate c r := by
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

theorem Input.sourceReturn (i : Input opts fuel env name source candidate c r) :
    Returns env name source r := observe_sound i.observation

/-- What the later stages use: the elaborated program returns the value of
    the source at the same budget. -/
theorem Input.typed (i : Input opts fuel env name source candidate c r) :
    CSemantics.Calls.runProgram fuel c.typed = some r := by
  obtain ⟨_, _, _, _, ok, observed⟩ := i.canonical
  simp only [shared, Bool.and_eq_true] at ok
  exact Functions.validate_run ok.1 observed

/-- The typed program has no other value, at any budget. -/
theorem Input.typed_iff (i : Input opts fuel env name source candidate c r) (v : Int32) :
    (∃ n, CSemantics.Calls.runProgram n c.typed = some v) ↔ Returns env name source v := by
  obtain ⟨text, ast, hp, ha, ok, _⟩ := i.canonical
  simp only [shared, Bool.and_eq_true] at ok
  have parsed := (Parse.parse_string_iff ..).mpr (Parse.parse_preprocessed_text_sound ha).2
  rw [← Functions.validate_terminates_iff ok.1, returns_terminates_iff]
  constructor
  · exact fun h => ⟨text, ast, hp.translates, parsed, h⟩
  · rintro ⟨text', ast', hp', parsed', h⟩
    cases hp.translates.unique hp'
    cases Except.ok.inj (parsed.symm.trans parsed')
    exact h

theorem Input.sharedTyping (i : Input opts fuel env name source candidate c r) :
    ∃ text ast, Preprocess.Validated env source candidate text ∧
      Parse.parse_preprocessed_text name text = .ok ast ∧
      Functions.evalProgram fuel ast = some r ∧
      Functions.TypedProgram ast c.typed ∧ Functions.TypedProgram c.parsed c.typed ∧
      ∀ n, Functions.evalProgram n c.parsed = Functions.evalProgram n ast := by
  obtain ⟨text, ast, hp, ha, ok, he⟩ := i.canonical
  simp only [shared, Bool.and_eq_true] at ok
  exact ⟨text, ast, hp, ha, he, Functions.validate_typed ok.1, Functions.validate_typed ok.2,
    Functions.validate_transport ok.2 ok.1⟩

theorem Input.parsed (i : Input opts fuel env name source candidate c r) :
    Functions.evalProgram fuel c.parsed = some r := by
  obtain ⟨_, _, _, _, he, _, _, same⟩ := i.sharedTyping
  exact (same fuel).trans he

/-- The transcript, the options and the budget do not affect the result. -/
theorem read_unique {opts' : Pipeline.Options} {fuel' : Nat} {candidate' : String}
    {c' : Capture} {r' : Int32}
    (h : read opts fuel env name source candidate = some (c, r))
    (h' : read opts' fuel' env name source candidate' = some (c', r')) : r = r' :=
  (read_sound h).sourceReturn.unique (read_sound h').sourceReturn

end LCC.Integration.UnitSource
