/-
  The canonical parser and real driver may see different locations,
  whitespace and file markers. Validate their Cabs trees independently
  against the very same typed tree. Observe the canonical source only.
-/
import LCC.Cparser.Preprocess.ValidateProof
import LCC.Cparser.Preprocess.Boundary
import LCC.Cparser.ElabScopedCheck
import LCC.Driver.Integration.LoopLanguage
import LCC.Driver.Integration.LoopRuns

namespace LCC.Integration.LoopSource

open Cparser Cfrontend.C2CProof.Direct.Loops

/-- Both input trees must validate in the same lifetime semantics.
    The first arm retains the original, fresh-stamp check. The second
    restores outer scopes on block exits, including break and continue. -/
def shared (ast : List definition) (c : Capture) : Bool :=
  (ElabProof.Loops.validate ast c.typed && ElabProof.Loops.validate c.parsed c.typed) ||
  (ElabProof.Loops.Scoped.validate ast c.typed &&
    ElabProof.Loops.Scoped.validate c.parsed c.typed)

theorem shared_iff {ast : List definition} {c : Capture} :
    shared ast c ↔
      (ElabProof.Loops.validate ast c.typed ∧ ElabProof.Loops.validate c.parsed c.typed) ∨
      (ElabProof.Loops.Scoped.validate ast c.typed ∧
        ElabProof.Loops.Scoped.validate c.parsed c.typed) := by
  simp [shared]

def read (opts : Pipeline.Options) (fuel : Nat) (env : Preprocess.Env)
    (name source candidate : String) : Option (Capture × Int32) := do
  let text ← Preprocess.validate env source candidate
  let ast ← (Parse.parse_string name text).toOption
  let c ← capture opts name candidate
  if opts.flags.main_function_name == "main" &&
      shared ast c &&
      loopProgram c.tr.cAst then
    let r ← ElabProof.Loops.evalProgram fuel ast
    return (c, r)
  else none

structure Input (opts : Pipeline.Options) (fuel : Nat) (env : Preprocess.Env)
    (name source candidate : String) (c : Capture) (r : Int32) : Prop where
  canonical : ∃ text ast, Preprocess.Validated env source candidate text ∧
    Parse.parse_preprocessed_text name text = .ok ast ∧
    shared ast c ∧ ElabProof.Loops.evalProgram fuel ast = some r
  observation : observe env name source fuel = some r
  execution : Execution opts name candidate c
  main : opts.flags.main_function_name = "main"
  supported : loopProgram c.tr.cAst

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
  obtain ⟨⟨main, canonical⟩, supported⟩ := ok
  obtain ⟨n, he, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  have validated := Preprocess.validate_sound hp
  have checked := (Parse.parse_preprocessed_text_iff ..).mpr
    ⟨validated.translates.no_splices, Parse.parse_string_sound parsed⟩
  exact ⟨⟨text, ast, validated, checked, canonical, he⟩,
    by simp [observe, Preprocess.validate_run hp, parsed, Except.toOption, he],
    capture_iff.mp hc, main, supported⟩

theorem Input.sourceReturn (i : Input opts fuel env name source candidate c r) :
    Returns env name source r :=
  observe_sound i.observation

theorem Input.sharedTyping (i : Input opts fuel env name source candidate c r) :
    ∃ text ast, Preprocess.Validated env source candidate text ∧
      Parse.parse_preprocessed_text name text = .ok ast ∧
      ElabProof.Loops.evalProgram fuel ast = some r ∧
      ((ElabProof.Loops.TypedProgram ast c.typed ∧
        ElabProof.Loops.TypedProgram c.parsed c.typed) ∨
       (ElabProof.Loops.Scoped.TypedProgram ast c.typed ∧
        ElabProof.Loops.Scoped.TypedProgram c.parsed c.typed)) := by
  obtain ⟨text, ast, hp, ha, ht, he⟩ := i.canonical
  refine ⟨text, ast, hp, ha, he, ?_⟩
  rcases shared_iff.mp ht with ⟨a,b⟩ | ⟨a,b⟩
  · exact .inl ⟨ElabProof.Loops.validate_typed a, ElabProof.Loops.validate_typed b⟩
  · exact .inr ⟨ElabProof.Loops.Scoped.validate_typed a,
      ElabProof.Loops.Scoped.validate_typed b⟩

/-- Any two accepted transcripts for this source give the same result
    even under different compiler options and source evaluation budgets. -/
theorem read_unique {opts' : Pipeline.Options} {fuel' : Nat} {candidate' : String}
    {c' : Capture} {r' : Int32}
    (h : read opts fuel env name source candidate = some (c, r))
    (h' : read opts' fuel' env name source candidate' = some (c', r')) : r = r' :=
  (read_sound h).sourceReturn.unique (read_sound h').sourceReturn

end LCC.Integration.LoopSource
