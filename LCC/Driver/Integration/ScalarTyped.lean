/-
  Units of the scalar fragment, from the unit that Elab produced in a
  driver execution to Csem, pre-expansion Asm and checked expanded Asm.
  The fragment has all integer types, assignments and increments inside
  expressions, comma, goto, switch and (mutually) recursive functions.
  The Csem part covers all evaluation orders.
-/
import LCC.Driver.Integration.Capture
import LCC.Cparser.ScalarDriverProof
import LCC.Cfrontend.C2CScalarProgram
import LCC.X86.AsmexpandProof.Behavior

namespace LCC.Integration

open Cparser Cfrontend Driver.FrontendHook Diagnostics
open C2CProof.Scalars (scalarProgram convertScalars_correct)

variable {opts : Pipeline.Options} {name text : String} {c : Capture}
  {n m fuel fuel' : Nat} {r v : Int32} {p q q' : Asm.program}

/-! ## From Csem to the printed program -/

/-- Exact behaviors at the three levels, all including existence. -/
structure Levels [ExternalCalls] (opts : Pipeline.Options) (c : Capture)
    (fuel : Nat) (r : Int32) (q : Asm.program) : Prop where
  csem : ∀ b, ProgramBehaves (Csem.semantics c.tr.csyntax) b ↔ b = .Terminates E0 r
  asm : ∃ p, traceResult opts c.tr = .ok p ∧ expand opts c.tr p = .ok q ∧
    AsmexpandProof.check fuel p q ∧
    ∀ b, ProgramBehaves (Asm.semantics p) b ↔ b = .Terminates E0 r
  expanded : ∀ b, ProgramBehaves (AsmexpandProof.semantics q) b ↔ b = .Terminates E0 r
  simulation : Smallstep.BackwardSimulation (Csem.semantics c.tr.csyntax)
    (AsmexpandProof.semantics q)

/-- The unconditional compiler theorem and the checked expansion, for a
    converted program with exactly one behavior. -/
theorem levels [ExternalCalls]
    (csem : ∀ b, ProgramBehaves (Csem.semantics c.tr.csyntax) b ↔ b = .Terminates E0 r)
    (compiled : compileExpanded opts c.tr fuel = some q) : Levels opts c fuel r q := by
  obtain ⟨_, p, trace, expansion, checked⟩ := compileExpanded_iff.mp compiled
  refine ⟨csem, ⟨p, trace, expansion, checked, ?_⟩,
    compileExpanded_returns compiled (fun b => (csem b).mp), compileExpanded_correct compiled⟩
  have only : ∀ b, ProgramBehaves (Asm.semantics p) b → b = .Terminates E0 r :=
    fun _ => Pipeline.compile_csyntaxTrace_returns c.tr.csyntax c.tr.c2cState.atoms opts
      c.tr.c2cState.decl_atom (allocator c.tr) trace (fun b => (csem b).mp)
  obtain ⟨b, hb⟩ := program_behaves_exists (Asm.semantics p)
  exact fun b' => ⟨only b', fun eq => by rw [eq, ← only b hb]; exact hb⟩

/-- Concrete machine runs of both programs at the checked budget. Their
    result is the typed one, by the preservation proofs. -/
theorem Levels.runs [ExternalCalls] (h : Levels opts c fuel r q) :
    ∃ p s t, traceResult opts c.tr = .ok p ∧ expand opts c.tr p = .ok q ∧
      AsmexpandProof.sourceStart p = some s ∧ AsmexpandProof.sourceRun p fuel s = some r ∧
      AsmexpandProof.start q = some t ∧ AsmexpandProof.targetRun q fuel t = some r := by
  obtain ⟨p, trace, expansion, checked, before⟩ := h.asm
  unfold AsmexpandProof.check at checked
  split at checked <;> try contradiction
  rename_i s t hs ht
  split at checked <;> try contradiction
  rename_i a b ha hb
  have same : a = b := of_decide_eq_true checked
  subst b
  obtain ⟨sf, steps, final⟩ := AsmexpandProof.sourceRun_sound ha
  have eq := (before (.Terminates E0 a)).mp
    (.program_runs _ _ (AsmexpandProof.sourceStart_sound hs)
      (.state_terminates _ sf _ steps final))
  cases (ProgramBehavior.Terminates.inj eq).2
  exact ⟨p, s, t, trace, expansion, hs, ha, ht, hb⟩

/-! ## The scalar fragment -/

/-- The converter's output is the program from the driver's own call. All
    functions of the unit are installed in it under their own atoms, and
    all evaluation orders give the typed result. -/
theorem Execution.scalar_csem [ExternalCalls] (h : Execution opts name text c)
    (main : opts.flags.main_function_name = "main") (shape : scalarProgram c.tr.cAst)
    (run : CSemantics.Scalars.Returns c.tr.cAst r) :
    (∃ Γ F, C2CProof.Scalars.Installed c.tr.cAst c.tr.csyntax Γ F) ∧
    ∀ b, ProgramBehaves (Csem.semantics c.tr.csyntax) b ↔ b = .Terminates E0 r := by
  obtain ⟨_, _, _, _, _, d, _, _, _, _, _, action⟩ := h
  obtain ⟨tp, st, Γ, F, converted, installed, result⟩ := convertScalars_correct shape run
    c.tr.unblockEvents (conversionInput opts.flags c.tr.elabState) rfl main d
  have eq := Except.ok.inj (converted.symm.trans action)
  have same : tp = c.tr.csyntax := congrArg (fun v => v.1.1) eq
  rw [← same]
  exact ⟨⟨Γ, F, installed⟩, result⟩

/-- Compare the driver's actual transformation stages with the unit from
    Elab, starting from the diagnostics at that point. -/
def scalarPasses (opts : Pipeline.Options) (name : String) (c : Capture) : Bool :=
  match Diag.run ((Elab.elab_file c.parsed).run (elabInput opts.flags name))
      (DiagState.reset { opts.diagnostics with messages := #[] }) with
  | .error _ => false
  | .ok (_, d) => checkScalarTransforms opts.flags initialEnvironment.1 c.tr.elabState c.typed d

/-- A result of the elaborated unit is the result of the unit given to C2C. -/
theorem Execution.scalar_transformed (h : Execution opts name text c)
    (passes : scalarPasses opts name c) (run : CSemantics.Scalars.Returns c.typed r) :
    CSemantics.Scalars.Returns c.tr.cAst r := by
  obtain ⟨_, _, _, _, _, _, helab, _, _, transform, _⟩ := h
  simp only [scalarPasses, helab] at passes
  exact transformWithDebug_scalars transform passes run

/-- All static checks of the path from Elab to the printed program, with
    the compiler. Nothing here evaluates the source or the typed unit. -/
def compileScalars (opts : Pipeline.Options) (name : String) (c : Capture) (fuel : Nat) :
    Option Asm.program :=
  if opts.flags.main_function_name == "main" && scalarPasses opts name c &&
      scalarProgram c.tr.cAst then compileExpanded opts c.tr fuel else none

theorem compileScalars_iff :
    compileScalars opts name c fuel = some q ↔ opts.flags.main_function_name = "main" ∧
      scalarPasses opts name c ∧ scalarProgram c.tr.cAst ∧
      compileExpanded opts c.tr fuel = some q := by
  simp [compileScalars, and_assoc]

/-- The interface for a source proof. It supplies the execution and a
    result of the elaborated unit. Everything after Elab is covered. -/
theorem compileScalars_levels [ExternalCalls] (h : Execution opts name text c)
    (run : CSemantics.Scalars.Returns c.typed r)
    (compiled : compileScalars opts name c fuel = some q) :
    CSemantics.Scalars.Returns c.tr.cAst r ∧ Levels opts c fuel r q := by
  obtain ⟨main, passes, shape, compiled⟩ := compileScalars_iff.mp compiled
  have final := h.scalar_transformed passes run
  exact ⟨final, levels (h.scalar_csem main shape final).2 compiled⟩

/-- The behaviors that the typed evaluation gives to a unit. -/
def ScalarBehavior (p : C.program) (b : ProgramBehavior) : Prop :=
  ∃ r, CSemantics.Scalars.Returns p r ∧ b = .Terminates E0 r

theorem scalarBehavior_iff {p : C.program} (h : CSemantics.Scalars.Returns p r)
    (b : ProgramBehavior) : ScalarBehavior p b ↔ b = .Terminates E0 r := by
  constructor
  · rintro ⟨v, hv, rfl⟩
    rw [hv.unique h]
  · exact fun eq => ⟨r, h, eq⟩

/-- One behavior set for the elaborated unit, Csem, the compiler's Asm and
    the printed Asm. -/
theorem compileScalars_behaviors [ExternalCalls] (h : Execution opts name text c)
    (run : CSemantics.Scalars.Returns c.typed r)
    (compiled : compileScalars opts name c fuel = some q) :
    ∃ p, traceResult opts c.tr = .ok p ∧ expand opts c.tr p = .ok q ∧
    ∀ b, (ProgramBehaves (Csem.semantics c.tr.csyntax) b ↔ ScalarBehavior c.typed b) ∧
      (ProgramBehaves (Asm.semantics p) b ↔ ScalarBehavior c.typed b) ∧
      (ProgramBehaves (AsmexpandProof.semantics q) b ↔ ScalarBehavior c.typed b) := by
  obtain ⟨_, result⟩ := compileScalars_levels h run compiled
  obtain ⟨p, trace, expansion, _, before⟩ := result.asm
  refine ⟨p, trace, expansion, fun b => ?_⟩
  rw [scalarBehavior_iff run]
  exact ⟨result.csem b, before b, result.expanded b⟩

/-- A larger budget keeps the code. -/
theorem compileScalars_increase (h : compileScalars opts name c fuel = some q)
    (le : fuel ≤ fuel') : compileScalars opts name c fuel' = some q := by
  obtain ⟨main, passes, shape, compiled⟩ := compileScalars_iff.mp h
  obtain ⟨hg, p, trace, expand, checked⟩ := compileExpanded_iff.mp compiled
  exact compileScalars_iff.mpr ⟨main, passes, shape,
    compileExpanded_iff.mpr ⟨hg, p, trace, expand, AsmexpandProof.check_mono checked le⟩⟩

end LCC.Integration
