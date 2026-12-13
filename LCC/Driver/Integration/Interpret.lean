/-
  One freestanding source, all target configurations. The frontend is
  fixed. Recompute the Csyntax-to-Cminor pipeline with each target layout.
  Use the deployed simulation to justify the reference run. Check every
  other interpreter against that run before reporting a result.
-/
import LCC.Driver.Integration.Direct
import LCC.Target.SimplExprBackend

namespace LCC.Integration.Interpret

open Cparser Cfrontend

def lower (t : Target) (c : Capture) : Res Cminor.program :=
  letI : CompilerOptions := Clflags.compilerOptions {}
  letI : SimplExpr.FreshIdentOracle := Pipeline.freshIdentOracle c.tr.c2cState.atoms
  Target.SimplExpr.lower t c.tr.csyntax

def execute (t : Target) (c : Capture) (fuel : Nat) : Res (Option (Trace × Int32 × Mem)) :=
  letI : CompilerOptions := Clflags.compilerOptions {}
  letI : SimplExpr.FreshIdentOracle := Pipeline.freshIdentOracle c.tr.c2cState.atoms
  Target.SimplExpr.execute t c.tr.csyntax (fun _ _ _ => none) fuel

/-- Reject errors, resource exhaustion, and observable events. -/
def silent (t : Target) (c : Capture) (fuel : Nat) : Option Int32 :=
  match execute t c fuel with
  | .ok (some ([], n, _)) => some n
  | _ => none

/-- The reference result comes from executing the lowered Cminor. Require
    defined source evaluation, but never use the source value as a test. -/
def check (env : Preprocess.Env) (name source : String) (fuel : Nat) : Option Int32 := do
  let text ← Preprocess.run env source
  let c ← capture {} name text
  if ElabProof.validate c.parsed c.typed && passes {} name c &&
      C2CProof.Direct.localProgram c.tr.cAst then
    let _ ← ElabProof.evalProgram c.parsed
    let ref ← silent Target.built c fuel
    if Target.all.all (fun t => silent t c fuel == some ref) then some ref else none
  else none

variable {t : Target} {c : Capture} {fuel : Nat} {n : Int32}
  {env : Preprocess.Env} {name source : String}

theorem silent_iff :
    silent t c fuel = some n ↔ ∃ m, execute t c fuel = .ok (some (E0, n, m)) := by
  constructor
  · unfold silent
    split
    · rename_i a m eq
      intro h
      cases h
      exact ⟨m, eq⟩
    · intro h
      contradiction
  · rintro ⟨m, h⟩
    rw [silent, h]
    rfl

def Runs (t : Target) (c : Capture) (fuel : Nat) (n : Int32) : Prop :=
  ∃ q m, lower t c = .ok q ∧ execute t c fuel = .ok (some (E0, n, m)) ∧
    ∀ other, ProgramBehaves (Target.Cminor.standardSemantics t other q) (.Terminates E0 n)

theorem silent_runs (h : silent t c fuel = some n) : Runs t c fuel n := by
  obtain ⟨m, hm⟩ := silent_iff.mp h
  letI : CompilerOptions := Clflags.compilerOptions {}
  letI : SimplExpr.FreshIdentOracle := Pipeline.freshIdentOracle c.tr.c2cState.atoms
  obtain ⟨q, hq, step⟩ := Res.bind_inversion hm
  exact ⟨q, m, hq, hm, fun other => Target.Cminor.executeStandard_sound other (Res.ok.inj step)⟩

/-- Derive the reference result from source behavior, without assuming
    source safety or comparing to a supplied result. -/
theorem reference [ExternalCalls] {r : Int32}
    (sem : ∀ b, ProgramBehaves (Csem.semantics c.tr.csyntax) b ↔ b = .Terminates E0 n)
    (h : silent Target.built c fuel = some r) : r = n := by
  letI : CompilerOptions := Clflags.compilerOptions {}
  letI : SimplExpr.FreshIdentOracle := Pipeline.freshIdentOracle c.tr.c2cState.atoms
  letI : Cstrategy.StrategyDecisions (Csem.globalenv c.tr.csyntax) :=
    ⟨fun _ _ _ _ => Classical.propDecidable _, fun _ _ _ _ _ _ => Classical.propDecidable _⟩
  obtain ⟨_, run⟩ := silent_iff.mp h
  have safe : ∀ b, ProgramBehaves (Csem.semantics c.tr.csyntax) b → not_wrong b := by
    intro b hb
    rw [(sem b).mp hb]
    trivial
  exact (ProgramBehavior.Terminates.inj ((sem _).mp
    (Target.SimplExpr.execute_safe run safe))).2

theorem check_sound [ExternalCalls] (h : check env name source fuel = some n) :
    SourceReturns env name source n ∧
    ∃ text c, Preprocess.Translates env source text ∧ Execution {} name text c ∧
      (∀ b, ProgramBehaves (Csem.semantics c.tr.csyntax) b ↔ b = .Terminates E0 n) ∧
      ∀ t, Runs t c fuel n := by
  obtain ⟨text, prep, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨c, hc, h⟩ := Option.bind_eq_some_iff.mp h
  split at h <;> try contradiction
  rename_i valid
  simp only [Bool.and_eq_true] at valid
  obtain ⟨⟨typed, trace⟩, shape⟩ := valid
  obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨r, hr, h⟩ := Option.bind_eq_some_iff.mp h
  split at h <;> try contradiction
  rename_i agreed
  cases h
  have e := capture_iff.mp hc
  have before := (ElabProof.validate_sound typed).2.symm.trans hv
  have after := TransformProof.validate_sound (e.passes_sound trace).1 before
  have sem := (C2CProof.validate_sound (e.local_conversion rfl shape after)).2
  have result := reference sem hr
  have parsed : Parse.parse_preprocessed_text name text = .ok c.parsed := by
    simp only [Parse.parse_preprocessed_text, e.2.1, bind, Except.bind, e.2.2.1]
  have ht := Preprocess.run_sound prep
  refine ⟨sourceReturns_parse_iff.mpr ⟨text, c.parsed, ht, parsed, hv.trans (congrArg some result.symm)⟩,
    text, c, ht, e, result.symm ▸ sem, fun t => ?_⟩
  exact silent_runs (eq_of_beq (List.all_eq_true.mp agreed t (Target.all_complete t)))

theorem bytes_sound [ExternalCalls] {input : ByteArray}
    (h : withSourceBytes input (fun s => check env name s fuel) = some n) :
    ∃ source text c, source.toUTF8 = input ∧ SourceReturns env name source n ∧
      Preprocess.Translates env source text ∧ Execution {} name text c ∧ ∀ t, Runs t c fuel n := by
  obtain ⟨s, utf, hs⟩ := withSourceBytes_iff.mp h
  obtain ⟨src, text, c, ht, e, _, all⟩ := check_sound hs
  exact ⟨s, text, c, utf, src, ht, e, all⟩

end LCC.Integration.Interpret
