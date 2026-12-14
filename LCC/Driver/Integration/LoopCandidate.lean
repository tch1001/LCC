/-
  Composition for a supplied source, untrusted transcript, object and
  linked AMD64 image. The input carries no expected result or trace.
-/
import LCC.Driver.Integration.Candidate
import LCC.Driver.Integration.LoopValidation
import LCC.Driver.Integration.LoopDerivation
import LCC.X86.Binary.LoopAgreement
import LCC.X86.Binary.Loop.Concrete

namespace LCC.Integration.LoopSource

open Cparser

def check (opts : Pipeline.Options) (fuel : Nat) (env : Preprocess.Env)
    (name source candidate : String) (obj exe : ByteArray) : Option Output := do
  let o ← prepare opts fuel env name source candidate
  if Binary.LoopRefinement.check fuel o.names o.program obj exe then some o else none

structure Verified [ExternalCalls] (opts : Pipeline.Options) (fuel : Nat)
    (env : Preprocess.Env) (name source candidate : String)
    (o : Output) (obj exe : ByteArray) : Prop extends
    Prepared opts fuel env name source candidate o where
  files : Binary.Valid o.names o.program obj exe
  layout : exe.size + 64 < 2^64
  paired : ∃ s pcs,
    Binary.Located ⟨o.names,o.program,obj,exe⟩ o.program.prog_main s ∧
    pcs.length ≤ fuel ∧ Binary.Loop.Returns exe s.exe pcs o.result ∧
    Binary.LoopTrace.Observed ⟨o.names,o.program,obj,exe⟩ s pcs o.result

variable {opts : Pipeline.Options} {fuel : Nat} {env : Preprocess.Env}
  {name source candidate : String} {o : Output} {obj exe : ByteArray}

theorem check_iff :
    check opts fuel env name source candidate obj exe = some o ↔
    prepare opts fuel env name source candidate = some o ∧
    Binary.LoopRefinement.check fuel o.names o.program obj exe := by
  simp [check, Option.bind_eq_some_iff]

theorem check_sound [ExternalCalls]
    (h : check opts fuel env name source candidate obj exe = some o) :
    Verified opts fuel env name source candidate o obj exe := by
  obtain ⟨hp, hc⟩ := check_iff.mp h
  have p := prepare_sound hp
  obtain ⟨valid, s, pcs, r, loc, bound, bytes, observed⟩ := Binary.LoopRefinement.paired hc
  have eq : r = o.result := observed.result p.expanded
  subst r
  exact ⟨p, valid, (Binary.LoopRefinement.check_iff.mp hc).1, s, pcs, loc, bound, bytes, observed⟩

/-- The exact sequence of executed instruction positions and the source
    return value characterize all projected returns on each entry. There
    is an aligned file-backed entry for every 64-bit caller address. -/
theorem check_returns [ExternalCalls]
    (h : check opts fuel env name source candidate obj exe = some o) :
    Returns env name source o.result ∧ Binary.Valid o.names o.program obj exe ∧
    ∃ s pcs, Binary.Located ⟨o.names,o.program,obj,exe⟩ o.program.prog_main s ∧
      Binary.LoopTrace.Observed ⟨o.names,o.program,obj,exe⟩ s pcs o.result ∧
      (∀ ra, ra < 2^64 → ∃ sp m, sp % 16 = 8 ∧ Binary.Machine.Entry exe s.exe 0 sp ra m) ∧
      ∀ bias sp ra m, Binary.Machine.Entry exe s.exe bias sp ra m →
        ∀ regs flags ps r, Binary.Loop.Returned m (bias+s.exe.addr) s.exe.size
            sp ra regs flags ps r ↔ pcs = ps ∧ Returns env name source r := by
  have v := check_sound h
  have src := v.input.sourceReturn
  obtain ⟨s, pcs, loc, _, bytes, observed⟩ := v.paired
  refine ⟨src, v.files, s, pcs, loc, observed, Binary.LoopRefinement.caller loc v.layout, ?_⟩
  intro bias sp ra m entry regs flags ps r
  rw [bytes.iff_returned entry regs flags]
  exact and_congr_right fun _ => ⟨fun eq => eq ▸ src, src.unique⟩

/-- If both source languages accept the same transcript, their compiler
    output and result coincide. They can use different checking budgets. -/
theorem compatible [ExternalCalls] {old : Output} {k : Nat}
    (a : checkCandidate opts k env name source candidate obj exe = some old)
    (b : check opts fuel env name source candidate obj exe = some o) : old = o := by
  obtain ⟨c, n, p⟩ := old
  obtain ⟨c', r, q⟩ := o
  have ha := checkCandidate_sound a
  have hb := check_sound b
  have eq : c = c' := Option.some.inj
    (ha.execution.capture_eq.symm.trans hb.input.execution.capture_eq)
  subst c'
  obtain ⟨_, behavior⟩ := hb.behavior
  have same : ProgramBehavior.Terminates E0 n = .Terminates E0 r :=
    (behavior.csem _).mp ((ha.behaviors.csem _).mpr rfl)
  cases same
  obtain ⟨_, x, hx, ex, _⟩ := compileExpanded_iff.mp (compileTyped_iff.mp ha.compiled).2.2
  obtain ⟨_, y, hy, ey, _⟩ := compileExpanded_iff.mp hb.compiled
  cases Res.ok.inj (hx.symm.trans hy)
  have eq : p = q := Res.ok.inj (ex.symm.trans ey)
  subst q
  rfl

theorem emits [ExternalCalls] (s : Pipeline.Session)
    (hf : s.frontEnd = Pipeline.defaultFrontEnd) {input output : String}
    {a u b : Void IO.RealWorld}
    (hr : Pipeline.readPreprocessed input a = .ok candidate u)
    (hio : Pipeline.compileCFile s name input output a = .ok () b)
    (h : check s.options fuel env name source candidate obj exe = some o) :
    Verified s.options fuel env name source candidate o obj exe ∧
      ∃ v, Pipeline.emitAssembly output (o.assembly s.options) v = .ok () b := by
  have result := check_sound h
  exact ⟨result, compileCFile_expanded s hf hr result.input.execution result.compiled hio⟩

/-- Source observations, expressed using the same behavior type as the
    compiler and expansion theorems. -/
def Behavior (env : Preprocess.Env) (name source : String) (b : ProgramBehavior) : Prop :=
  ∃ r, Returns env name source r ∧ b = .Terminates E0 r

/-- One common source behavior set characterizes the transformed C tree,
    Csem, both assembly programs and every compatible projected caller. -/
theorem Verified.behaviors [ExternalCalls]
    (v : Verified opts fuel env name source candidate o obj exe) :
    ∃ p s pcs,
      traceResult opts o.trees.tr = .ok p ∧ expand opts o.trees.tr p = .ok o.program ∧
      Binary.LoopTrace.Observed ⟨o.names,o.program,obj,exe⟩ s pcs o.result ∧
      (∀ ra < 2^64, ∃ sp m, sp % 16 = 8 ∧ Binary.Machine.Entry exe s.exe 0 sp ra m) ∧
      ∀ b, (LoopBehavior o.trees.tr.cAst b ↔ Behavior env name source b) ∧
        (ProgramBehaves (Csem.semantics o.trees.tr.csyntax) b ↔ Behavior env name source b) ∧
        (ProgramBehaves (Asm.semantics p) b ↔ Behavior env name source b) ∧
        (ProgramBehaves (AsmexpandProof.semantics o.program) b ↔ Behavior env name source b) ∧
        ∀ bias sp ra m, Binary.Machine.Entry exe s.exe bias sp ra m → ∀ regs flags,
          Binary.LoopRefinement.ByteBehavior s.exe m bias sp ra regs flags b ↔
            Behavior env name source b := by
  obtain ⟨_, result⟩ := v.behavior
  obtain ⟨p, trace, expansion, all⟩ := result.behaviors
  obtain ⟨s, pcs, loc, _, bytes, observed⟩ := v.paired
  refine ⟨p, s, pcs, trace, expansion, observed, Binary.LoopRefinement.caller loc v.layout, ?_⟩
  intro b
  obtain ⟨csem, asm, expanded⟩ := all b
  have source := v.toPrepared.returns b
  have typed := expanded.symm.trans source
  refine ⟨typed, csem.trans typed, asm.trans typed, source, ?_⟩
  intro bias sp ra m entry regs flags
  exact (Binary.LoopRefinement.equivalent observed bytes entry regs flags b).symm.trans source

/-- Allow a different choice for every architecturally undefined flag
    at every body step. None can alter the certified trace or the result. -/
theorem Verified.completed [ExternalCalls]
    (v : Verified opts fuel env name source candidate o obj exe) :
    ∃ s pcs, Binary.LoopTrace.Observed ⟨o.names,o.program,obj,exe⟩ s pcs o.result ∧
      (∀ ra < 2^64, ∃ sp m, sp % 16 = 8 ∧ Binary.Machine.Entry exe s.exe 0 sp ra m) ∧
      ∀ bias sp ra m, Binary.Machine.Entry exe s.exe bias sp ra m →
        ∀ regs flags choices ps r, Binary.Loop.Completed m (bias+s.exe.addr) s.exe.size
            sp ra regs flags choices ps r ↔ pcs = ps ∧ Returns env name source r := by
  obtain ⟨s, pcs, loc, _, bytes, observed⟩ := v.paired
  refine ⟨s, pcs, observed, Binary.LoopRefinement.caller loc v.layout, ?_⟩
  intro bias sp ra m entry regs flags choices ps r
  rw [bytes.iff_completed entry regs flags choices]
  have src := v.input.sourceReturn
  exact and_congr_right fun _ => ⟨fun eq => eq ▸ src, src.unique⟩

end LCC.Integration.LoopSource
