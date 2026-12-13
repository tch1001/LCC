/-
  An optional verified path for a restricted C source language.
  No gcc, IO, external assembler or linker appears in this computation.
-/
import LCC.Driver.Integration.Typed
import LCC.Cparser.ElabProof
import LCC.Cparser.PreprocessProof

namespace LCC.Integration

open Cparser

/-- Observe the parsed syntax directly. In particular the return value
    has no dependency on elaboration, compilation or either machine. -/
def observe (env : Preprocess.Env) (name source : String) : Option Int32 := do
  let text ← Preprocess.run env source
  let ast ← (Parse.parse_string name text).toOption
  ElabProof.evalProgram ast

/-- The computation returns only expanded instructions. Its internal
    checks may reject even if ordinary LCC compilation succeeds. -/
def compile (opts : Pipeline.Options) (fuel : Nat) (env : Preprocess.Env)
    (name source : String) : Option Asm.program := do
  let text ← Preprocess.run env source
  let c ← capture opts name text
  if ElabProof.validate c.parsed c.typed then
    let (_, q) ← compileTyped opts c fuel
    return q
  else none

variable {opts : Pipeline.Options} {fuel : Nat} {env : Preprocess.Env}
  {name source : String} {q : Asm.program}

theorem compile_iff : compile opts fuel env name source = some q ↔
    ∃ text c r,
      Preprocess.run env source = some text ∧ Execution opts name text c ∧
      ElabProof.validate c.parsed c.typed = true ∧ compileTyped opts c fuel = some (r, q) := by
  simp only [compile, bind, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨text, hp, c, hc, ht⟩
    split at ht
    next ok =>
      obtain ⟨⟨r, _⟩, h, he⟩ := Option.bind_eq_some_iff.mp ht
      cases Option.some.inj he
      exact ⟨text, c, r, hp, capture_iff.mp hc, ok, h⟩
    · contradiction
  · rintro ⟨text, c, r, hp, hc, ok, h⟩
    refine ⟨text, hp, c, hc.capture_eq, ?_⟩
    rw [if_pos ok]
    exact Option.bind_eq_some_iff.mpr ⟨(r, q), h, rfl⟩

/-- Keep all intermediate witnesses in the same theorem. No successful
    elaboration, successful pass, or source behavior appears as a premise. -/
theorem compile_sound [ExternalCalls] (h : compile opts fuel env name source = some q) :
    ∃ text c r,
      Preprocess.Translates env source text ∧
      Execution opts name text c ∧
      ElabProof.TypedProgram c.parsed c.typed ∧
      ElabProof.evalProgram c.parsed = some r ∧ observe env name source = some r ∧
      TypedResult c r q ∧ compileExpanded opts c.tr fuel = some q := by
  obtain ⟨text, c, r, hp, hc, he, ht⟩ := compile_iff.mp h
  obtain ⟨typed, agree⟩ := ElabProof.validate_sound he
  have result := compileTyped_sound ht
  have hs := agree.trans result.before
  exact ⟨text, c, r, Preprocess.run_sound hp, hc, typed, hs,
    by simp [observe, hp, hc.2.2.1, Except.toOption, hs],
    result, (compileTyped_iff.mp ht).2.2⟩

/-- Exactly the silent return of the source evaluator, in both directions.
    Failure of any validator produces no code, not a weaker conclusion. -/
theorem compile_behavior [ExternalCalls] (h : compile opts fuel env name source = some q)
    (b : ProgramBehavior) :
    ProgramBehaves (AsmexpandProof.semantics q) b ↔
      ∃ r, observe env name source = some r ∧ b = .Terminates E0 r := by
  obtain ⟨_, _, r, _, _, _, _, hr, result, _⟩ := compile_sound h
  rw [result.expanded, hr]
  simp

end LCC.Integration
