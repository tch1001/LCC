/-
  Relate all three behavior sets to a finite typed-C derivation.
  The derivation fixes control flow and values without mentioning
  evaluation fuel, compilation or machine execution.
-/
import LCC.Cfrontend.C2CLoopBigstep
import LCC.Driver.Integration.LoopPrefix

namespace LCC.Cfrontend.C2CProof.Direct.Loops

open Cparser

/-- A derivation, in place of any evaluation equation, suffices for the
    exact behavior of the installed program. -/
theorem InstalledProgram.derived [ExternalCalls] {p : C.program}
    {tp : Csyntax.program} {r : Int32}
    (installed : InstalledProgram p tp) (h : CSemantics.Loops.Derives p r) :
    ∀ b, ProgramBehaves (Csem.semantics tp) b ↔ b = .Terminates E0 r := by
  obtain ⟨_, run⟩ := CSemantics.Loops.derives_iff.mp h
  exact installed.exits run

end LCC.Cfrontend.C2CProof.Direct.Loops

namespace LCC.Integration

open Cparser CSemantics.Loops Cfrontend.C2CProof.Direct.Loops

/-- The finite behaviors of the transformed signed-int fragment. -/
def LoopBehavior (p : C.program) (b : ProgramBehavior) : Prop :=
  ∃ r, Derives p r ∧ b = .Terminates E0 r

variable {opts : Pipeline.Options} {name text : String} {c : Capture}
  {n fuel : Nat} {r : Int32} {q : Asm.program} {l : LoopPrefix}

theorem loopBehavior_iff {p : C.program} (h : Derives p r) (b : ProgramBehavior) :
    LoopBehavior p b ↔ b = .Terminates E0 r := by
  constructor
  · rintro ⟨v, hv, rfl⟩
    rw [hv.unique h]
  · exact fun eq => ⟨r, h, eq⟩

theorem LoopResult.derivation [ExternalCalls] (h : LoopResult opts c n fuel r q) :
    Derives c.tr.cAst r :=
  derives_iff.mpr ⟨n, h.transformed⟩

/-- Exactly the same behavior set at Csem, the compiler's Asm result
    and the expanded program, expressed by the independent typed rules. -/
theorem LoopResult.behaviors [ExternalCalls] (h : LoopResult opts c n fuel r q) :
    ∃ p, traceResult opts c.tr = .ok p ∧ expand opts c.tr p = .ok q ∧
    ∀ b, (ProgramBehaves (Csem.semantics c.tr.csyntax) b ↔ LoopBehavior c.tr.cAst b) ∧
      (ProgramBehaves (Asm.semantics p) b ↔ LoopBehavior c.tr.cAst b) ∧
      (ProgramBehaves (AsmexpandProof.semantics q) b ↔ LoopBehavior c.tr.cAst b) := by
  obtain ⟨p, trace, expansion, _, before⟩ := h.asm
  refine ⟨p, trace, expansion, ?_⟩
  intro b
  rw [loopBehavior_iff h.derivation]
  exact ⟨h.csem b, before b, h.expanded b⟩

/-- No false positives and eventual acceptance for every finite derivation
    on a recognized driver prefix. The statement does not run C2C. -/
theorem observeLoops_derives_iff (h : checkLoopPrefix opts name text = some l) :
    Derives l.transformed.program r ↔
      ∃ k, ∀ n ≥ k, observeLoops opts name text n = some r := by
  simp only [derives_iff, returns_iff, observeLoops, h, bind, Option.bind_some]

/-- Start with prefix recognition and a finite derivation. Successful real
    translation, the Csem theorem and eventual source acceptance follow.
    The machine part remains conditional on actual checked expansion. -/
theorem checkLoopPrefix_complete [ExternalCalls]
    (h : checkLoopPrefix opts name text = some l) (hd : Derives l.transformed.program r) :
    ∃ c k, Execution opts name text c ∧ c.loopPrefix = l ∧
      (∀ b, ProgramBehaves (Csem.semantics c.tr.csyntax) b ↔ LoopBehavior l.transformed.program b) ∧
      ∀ n ≥ k, observeLoops opts name text n = some r ∧
        ∀ fuel q, compileExpanded opts c.tr fuel = some q →
          compileLoops opts c n fuel = some (r, q) ∧ LoopResult opts c n fuel r q := by
  obtain ⟨main, syntaxOk, c, exec, same, installed⟩ := checkLoopPrefix_sound h
  obtain ⟨k, eventual⟩ := (observeLoops_derives_iff h).mp hd
  refine ⟨c, k, exec, same, ?_, ?_⟩
  · intro b
    exact (installed.derived hd b).trans (loopBehavior_iff hd b).symm
  intro m hm
  refine ⟨eventual m hm, ?_⟩
  intro budget program hc
  have run := eventual m hm
  unfold observeLoops at run
  rw [h] at run
  subst l
  have accepted := compileLoops_iff.mpr ⟨main,
    show loopProgram c.tr.cAst from syntaxOk,
    show runProgram m c.tr.cAst = some r from run, hc⟩
  exact ⟨accepted, compileLoops_sound exec accepted⟩

end LCC.Integration
