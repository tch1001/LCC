/-
  A guarded entry point to the deployed Cminor backend. The program's
  explicit target, the selected configuration and the effective -target
  option must agree before the compiler can run.
-/
import LCC.Target.CminorReplay
import LCC.Driver.Target
import LCC.Driver.CompilerTrace

namespace LCC.Target.Cminor

open LCC.Cminor

variable [CompilerOptions] [SelectOp.SymbolRelocationOracle]
  [Selection.IfConversionHeuristic] [RTLgen.BranchPredictionOracle]
  [Inlining.InliningOracle] [Linearize.EnumerationOracle] [Allocation.RegallocOracle]

/-- Preserve the ordinary compiler's structured errors and use the same
    request validation as the two command-line entry points. -/
def compileFor (t : Target) (cfg : Configuration.Config) (requested : Option String)
    (p : program) : Res Asm.program :=
  if cfg.target? = some t then
    match Configuration.validateRequest cfg requested with
    | .ok () => (CompilerTrace.transf_cminor_program p).outcome
    | .error e => .error (msg e)
  else .error (msg "Cminor target does not match the selected configuration")

theorem compileFor_iff [Compiler.CompilerPrinters] (t : Target) (cfg : Configuration.Config)
    (requested : Option String) (p : program) (q : Asm.program) :
    compileFor t cfg requested p = .ok q ↔
      t = built ∧ cfg.target? = some t ∧ (∀ name ∈ requested, name ∈ t.names) ∧
        Compiler.transf_cminor_program p = .ok q := by
  constructor
  · unfold compileFor
    split
    · rename_i ht
      cases hv : Configuration.validateRequest cfg requested with
      | error => intro h; cases h
      | ok =>
        obtain ⟨hc, hn⟩ := (Configuration.validateRequest_iff ..).mp hv
        have he := Option.some.inj (ht.symm.trans hc)
        subst t
        rw [CompilerTrace.transf_cminor_program_outcome]
        exact fun h => ⟨rfl, ht, hn, h⟩
    · intro h; cases h
  · rintro ⟨rfl, hc, hn, hq⟩
    have hv := (Configuration.validateRequest_iff cfg requested).mpr ⟨hc, hn⟩
    simp [compileFor, hc, hv, CompilerTrace.transf_cminor_program_outcome, hq]

theorem compileFor_unsupported (t : Target) (cfg : Configuration.Config)
    (requested : Option String) (p : program) (ht : t ≠ built) :
    ∃ err, compileFor t cfg requested p = .error err := by
  cases h : compileFor t cfg requested p with
  | error e => exact ⟨e, rfl⟩
  | ok q => exact False.elim (ht ((compileFor_iff ..).mp h).1)

variable [ExternalCalls] {t : Target} {cfg : Configuration.Config} {requested : Option String}
  {p : program} {q : Asm.program}

/-- Use the complete checked backend pass chain. The endpoint is Asm
    before expansion, with the original external-call semantics. -/
theorem compileFor_simulation (hc : compileFor t cfg requested p = .ok q) :
    Smallstep.ForwardSimulation (standardSemantics t effectsBuilt p) (Asm.semantics q) := by
  obtain ⟨rfl, _, _, hq⟩ := (compileFor_iff ..).mp hc
  rw [standardSemantics_built]
  exact Compiler.backend_semantic_preservation (Compiler.transf_cminor_program_match hq)

theorem compiled_behavior {beh : ProgramBehavior}
    (hc : compileFor t cfg requested p = .ok q)
    (hb : ProgramBehaves (standardSemantics t effectsBuilt p) beh) (hs : not_wrong beh) :
    ProgramBehaves (Asm.semantics q) beh :=
  forward_simulation_same_safe_behavior (compileFor_simulation hc) hb hs

/-- A successful target-tagged interpreter run and compilation witness
    exactly the same trace and return code in the generated Asm semantics.
    The theorem makes no assumption about undefined calls being successful. -/
theorem execute_compiled {input : VolatileInput} {fuel : Nat} {tr : Trace} {n : Int32} {m : Mem}
    (hr : executeStandard t p input fuel = some (tr, n, m))
    (hc : compileFor t cfg requested p = .ok q) :
    ProgramBehaves (Asm.semantics q) (.Terminates tr n) :=
  compiled_behavior hc (executeStandard_sound effectsBuilt hr) trivial

/-- Replay may supply different results to repeated reads of the same
    volatile address. Every accepted trace is preserved by compilation. -/
theorem replay_compiled {fuel : Nat} {tr : Trace} {n : Int32} {m : Mem}
    (hr : replayProgram t p tr fuel = some (n, m))
    (hc : compileFor t cfg requested p = .ok q) :
    ProgramBehaves (Asm.semantics q) (.Terminates tr n) :=
  compiled_behavior hc (replayProgram_sound effectsBuilt hr) trivial

end LCC.Target.Cminor
