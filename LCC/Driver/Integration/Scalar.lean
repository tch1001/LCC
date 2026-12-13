/-
  Raw freestanding C to the experimental IA32 and Win64 entry machines.
  The scalar adapter checks layout-independent syntax and produces an
  assembly listing. Execution is on decoded internal instruction lists.
-/
import LCC.Driver.Integration.Language
import LCC.X86.CheckedSource

namespace LCC.Integration

open Cparser
namespace Scalar

variable {env : Preprocess.Env} {name text source asm : String} {t : Target}

/-- Run the real restricted scalar adapter only after validating the
    canonical source through the typed and transformed trees. -/
def compile (target : Target) (env : Preprocess.Env) (name source : String) : Option String := do
  let text ← Preprocess.run env source
  let c ← capture {} name text
  if ElabProof.validate c.parsed c.typed && TransformProof.validate c.typed c.tr.cAst then
    let _ ← Cfrontend.C2CProof.validate c.tr.cAst c.tr.csyntax
    (X86.ScalarSource.compileCheckedMain target name text).toOption
  else none

private theorem agreement {c : Capture} {u : Driver.FrontendHook.Translation}
    (e : Execution {} name text c) (h : X86.ScalarSource.frontend name text = .ok u) :
    u = c.tr := by
  have run : Driver.FrontendHook.run {} name text = .ok (c.tr, c.diagnostics) := e.1
  unfold X86.ScalarSource.frontend at h
  simp only [e.2.1, e.2.2.1, run, bind, Except.bind, pure, Except.pure] at h
  split at h <;> simp_all

/-- All the possible Csem behaviors coincide with the source return.
    In particular the safety premise of the entry refinements follows. -/
theorem sound [ExternalCalls] (h : compile t env name source = some asm) :
    ∃ text n, Preprocess.Translates env source text ∧ SourceReturns env name source n ∧
      X86.ScalarSource.compileCheckedMain t name text = .ok asm ∧
      ∀ u, X86.ScalarSource.frontend name text = .ok u →
        ∀ b, ProgramBehaves (Csem.semantics u.csyntax) b ↔ b = .Terminates E0 n := by
  obtain ⟨text, hpre, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨c, captureOk, h⟩ := Option.bind_eq_some_iff.mp h
  split at h <;> try contradiction
  rename_i ok
  obtain ⟨elaborated, transforms⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨n, converted, h⟩ := Option.bind_eq_some_iff.mp h
  have built : X86.ScalarSource.compileCheckedMain t name text = .ok asm := by
    cases hr : X86.ScalarSource.compileCheckedMain t name text <;> simp [hr, Except.toOption] at h
    rw [h]
  have e := capture_iff.mp captureOk
  obtain ⟨typed, behaviors⟩ := Cfrontend.C2CProof.validate_sound converted
  have eval := (ElabProof.validate_sound elaborated).2.trans
    ((TransformProof.validate_eq transforms).trans typed)
  have observed : observe env name source = some n := by
    simp [observe, hpre, e.2.2.1, Except.toOption, eval]
  refine ⟨text, n, Preprocess.run_sound hpre, .of_observe observed, built, ?_⟩
  intro u hu
  rw [agreement e hu]
  exact behaviors

private theorem safe [ExternalCalls] {p : Csyntax.program} {n : Int32}
    (h : ∀ b, ProgramBehaves (Csem.semantics p) b ↔ b = .Terminates E0 n) :
    ∀ b, ProgramBehaves (Csem.semantics p) b → not_wrong b := by
  intro b hb
  rw [(h b).mp hb]
  trivial

/-- The compiled entry restores the caller's stack and returns the source
    integer in the IA32 accumulator. Windows and Unix models remain separate. -/
theorem ia32 [ExternalCalls] {sys : X86_32.System}
    (h : compile (.x86_32 sys) env name source = some asm)
    (s : X86_32.State) (ra : Int32) (tail : X86_32.Stack) (hs : s.stack = some ra :: tail) :
    ∃ (g : X86_32.Function) (s' : X86_32.State), ∃ (symbol pre post : String),
      asm = pre ++ g.text symbol ++ post ∧
      X86_32.runCode g.asm.fn_code s = some (ra, s') ∧ s'.stack = tail ∧
      SourceReturns env name source s'.ax := by
  obtain ⟨_, n, _, result, compiled, agree⟩ := sound h
  obtain ⟨u, hu, _, entry⟩ := X86.ScalarSource.source_ia32 compiled
  letI : Cstrategy.StrategyDecisions (Csem.globalenv u.csyntax) :=
    ⟨fun _ _ _ _ => Classical.propDecidable _, fun _ _ _ _ _ _ => Classical.propDecidable _⟩
  obtain ⟨cm, _, g, s', pre, post, _, _, _, printed, run, stack, hb⟩ :=
    entry (safe (agree u hu)) s ra tail hs
  have eq : s'.ax = n := (ProgramBehavior.Terminates.inj ((agree u hu _).mp hb)).2
  exact ⟨g, s', Atoms.extern_atom u.c2cState.atoms cm.prog_main, pre, post, printed, run, stack, eq.symm ▸ result⟩

/-- The Win64 decoder returns the source integer and full caller PC
    independently of the initial physical register contents. -/
theorem win64 [ExternalCalls]
    (h : compile (.x86_64 .cygwin) env name source = some asm)
    (s : X86_32.State) (ra : Int64) (tail : X86_32.Stack)
    (hs : s.stack = some (I64.loword ra) :: some (I64.hiword ra) :: tail) :
    ∃ (g : X86_64.Win64.Function) (n : Int32), ∃ (symbol pre post : String),
      asm = pre ++ g.text symbol ++ post ∧
      (∀ regs, X86_64.Win64.runCode g.asm regs s = some (ra, .Vint n, tail)) ∧
      SourceReturns env name source n := by
  obtain ⟨_, n, _, result, compiled, agree⟩ := sound h
  obtain ⟨u, hu, _, entry⟩ := X86.ScalarSource.source_win64 compiled
  letI : Cstrategy.StrategyDecisions (Csem.globalenv u.csyntax) :=
    ⟨fun _ _ _ _ => Classical.propDecidable _, fun _ _ _ _ _ _ => Classical.propDecidable _⟩
  obtain ⟨cm, _, g, r, pre, post, _, _, _, printed, run, hb⟩ :=
    entry (safe (agree u hu)) s ra tail hs
  have eq : r = n := (ProgramBehavior.Terminates.inj ((agree u hu _).mp hb)).2
  exact ⟨g, r, Atoms.extern_atom u.c2cState.atoms cm.prog_main, pre, post, printed, run, eq.symm ▸ result⟩

end Scalar
end LCC.Integration
