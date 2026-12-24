/-
  A checked, non-debug path from the real traced compiler to expanded Asm.
  Checking is optional and may reject. The semantics are unbounded.
-/
import LCC.Driver.PipelineProof
import LCC.X86.AsmexpandProof.Fast

namespace LCC.Integration

open Driver.FrontendHook Smallstep

/-- Match the allocation options used by Pipeline.compileCFile. -/
def allocator (tr : Translation) : IRC.Config :=
  Pipeline.allocatorOptions tr

def traceResult (opts : Pipeline.Options) (tr : Translation) : Res Asm.program :=
  (Pipeline.compile_csyntaxTrace tr.csyntax tr.c2cState.atoms opts
    tr.c2cState.decl_atom (allocator tr)).outcome

def expand (opts : Pipeline.Options) (tr : Translation) (p : Asm.program) : Res Asm.program :=
  @Asmexpand.expand_program (Clflags.compilerOptions opts.flags)
    (Atoms.Table.toOracle tr.c2cState.atoms) {} p

/-- Check the actual result of expansion, refusing debug builds and cases
    outside the terminating, silent fragment accepted by the validator.
    `fastCheck` equals `check`. -/
def compileExpanded (opts : Pipeline.Options) (tr : Translation) (fuel : Nat) :
    Option Asm.program :=
  if opts.flags.option_g then none else
  match traceResult opts tr with
  | .error _ => none
  | .ok p =>
    match expand opts tr p with
    | .error _ => none
    | .ok q => if AsmexpandProof.fastCheck fuel p q then some q else none

variable {opts : Pipeline.Options} {tr : Translation} {fuel : Nat} {q : Asm.program}

theorem compileExpanded_iff :
    compileExpanded opts tr fuel = some q ↔ opts.flags.option_g = false ∧
      ∃ p, traceResult opts tr = .ok p ∧ expand opts tr p = .ok q ∧
        AsmexpandProof.check fuel p q = true := by
  unfold compileExpanded
  simp only [AsmexpandProof.fastCheck_eq]
  constructor
  · intro h
    split at h
    · contradiction
    next disabled =>
      split at h
      · contradiction
      next p hp =>
        split at h
        · contradiction
        next a ha =>
          split at h
          next accepted =>
            cases h
            exact ⟨Bool.eq_false_iff.mpr disabled, p, hp, ha, accepted⟩
          · contradiction
  · rintro ⟨hg, p, hp, he, hc⟩
    simp only [hg, Bool.false_eq_true, if_false, hp, he, hc, if_true]

/-- Link the exact checked Asm to the non-debug driver renderer. This
    establishes what was rendered, without interpreting the resulting text. -/
theorem compileExpanded_render (h : compileExpanded opts tr fuel = some q)
    (cwd : String) (sources : List (String × String)) :
    Pipeline.finish_translation (traceResult opts tr) tr.c2cState opts cwd sources =
      .ok (PrintAsm.renderProgram (Pipeline.printerConfig
        (Pipeline.withExpanderAtoms tr.c2cState.atoms) opts tr.c2cState.decl_atom) q) := by
  obtain ⟨hg, p, hp, he, _⟩ := compileExpanded_iff.mp h
  unfold expand at he
  simp only [Pipeline.finish_translation, hg, Bool.not_false, if_true,
    Pipeline.finish_csyntax, hp, he]

theorem expanded_single_events (q : Asm.program) :
    single_events (AsmexpandProof.semantics q) := by
  rintro _ _ _ ⟨rfl, _⟩
  exact Nat.zero_le _

theorem compileExpanded_correct [ExternalCalls] (h : compileExpanded opts tr fuel = some q) :
    BackwardSimulation (Csem.semantics tr.csyntax) (AsmexpandProof.semantics q) := by
  obtain ⟨_, p, hp, he, hc⟩ := compileExpanded_iff.mp h
  letI : CompilerOptions := Clflags.compilerOptions opts.flags
  letI : Asmexpandaux.InternStringOracle := Atoms.Table.toOracle tr.c2cState.atoms
  exact compose_backward_simulation (expanded_single_events q)
    (Pipeline.compile_csyntaxTrace_correct tr.csyntax tr.c2cState.atoms opts
      tr.c2cState.decl_atom (allocator tr) hp)
    (AsmexpandProof.expand_program_correct he hc)

/-- Behavior existence closes the converse. This rules out vacuous
    refinement via a target with no executions. -/
theorem compileExpanded_returns [ExternalCalls] {r : Int32}
    (h : compileExpanded opts tr fuel = some q)
    (hs : ∀ b, ProgramBehaves (Csem.semantics tr.csyntax) b → b = .Terminates E0 r)
    (b : ProgramBehavior) :
    ProgramBehaves (AsmexpandProof.semantics q) b ↔ b = .Terminates E0 r := by
  have safe : ∀ b, ProgramBehaves (Csem.semantics tr.csyntax) b → not_wrong b := by
    intro b hb
    rw [hs b hb]
    trivial
  have only : ∀ b, ProgramBehaves (AsmexpandProof.semantics q) b → b = .Terminates E0 r :=
    fun b hb => hs b (backward_simulation_same_safe_behavior (compileExpanded_correct h) safe hb)
  refine ⟨only b, fun eq => ?_⟩
  obtain ⟨b', hb'⟩ := program_behaves_exists (AsmexpandProof.semantics q)
  rw [eq, ← only b' hb']
  exact hb'

end LCC.Integration
