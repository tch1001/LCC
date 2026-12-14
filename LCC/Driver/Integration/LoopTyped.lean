/-
  The actual post-transform typed C tree in a driver execution determines
  every behavior of Csem, pre-expansion Asm and checked expanded Asm.
  No Csyntax interpreter is used to accept or compare return values.
-/
import LCC.Driver.Integration.Capture
import LCC.Cfrontend.C2CLoopProgram

namespace LCC.Integration

open Cparser Cfrontend C2CProof.Direct.Loops Driver.FrontendHook

variable {opts : Pipeline.Options} {name text : String} {c : Capture}
  {n fuel : Nat} {r : Int32} {p q : Asm.program}

/-- Instantiate direct conversion with the real atom table, elaboration
    debug state, Unblock events, builtin environment and diagnostics.
    The converter output is identified by the driver's own call. -/
theorem Execution.loop_csem [ExternalCalls] (h : Execution opts name text c)
    (main : opts.flags.main_function_name = "main")
    (syntaxOk : loopProgram c.tr.cAst)
    (run : CSemantics.Loops.runProgram n c.tr.cAst = some r) :
    ∀ b, ProgramBehaves (Csem.semantics c.tr.csyntax) b ↔ b = .Terminates E0 r := by
  obtain ⟨_, _, _, _, _, d, _, _, _, _, _, action⟩ := h
  obtain ⟨tp, st, converted, result⟩ := convertLoop_correct syntaxOk run c.tr.unblockEvents
    (conversionInput opts.flags c.tr.elabState) rfl main d
  have eq := Except.ok.inj (converted.symm.trans action)
  have same : tp = c.tr.csyntax := congrArg (fun v => v.1.1) eq
  rw [← same]
  exact result

/-- The actual allocation configuration and unit-specific compiler
    oracles preserve the unique return before any expansion validation. -/
theorem Execution.loop_asm [ExternalCalls] (h : Execution opts name text c)
    (main : opts.flags.main_function_name = "main")
    (syntaxOk : loopProgram c.tr.cAst)
    (run : CSemantics.Loops.runProgram n c.tr.cAst = some r)
    (trace : traceResult opts c.tr = .ok p) :
    ∀ b, ProgramBehaves (Asm.semantics p) b ↔ b = .Terminates E0 r := by
  have source := h.loop_csem main syntaxOk run
  have only : ∀ b, ProgramBehaves (Asm.semantics p) b → b = .Terminates E0 r :=
    fun _ => Pipeline.compile_csyntaxTrace_returns c.tr.csyntax c.tr.c2cState.atoms opts
      c.tr.c2cState.decl_atom (allocator c.tr) trace (fun b => (source b).mp)
  obtain ⟨b, hb⟩ := program_behaves_exists (Asm.semantics p)
  intro b'
  exact ⟨only b', fun eq => by rw [eq, ← only b hb]; exact hb⟩

/-- The expansion checker validates the two Asm programs independently
    of the typed C run. Its backward simulation transfers the result. -/
theorem Execution.loop_expanded [ExternalCalls] (h : Execution opts name text c)
    (main : opts.flags.main_function_name = "main")
    (syntaxOk : loopProgram c.tr.cAst)
    (run : CSemantics.Loops.runProgram n c.tr.cAst = some r)
    (compiled : compileExpanded opts c.tr fuel = some q) :
    ∀ b, ProgramBehaves (AsmexpandProof.semantics q) b ↔ b = .Terminates E0 r :=
  compileExpanded_returns compiled (fun b => (h.loop_csem main syntaxOk run b).mp)

/-- Check the entry name and typed syntax, then run source and compiler
    with independent budgets. The result is paired with the expanded
    program. Callers supply the actual capture equation for soundness. -/
def compileLoops (opts : Pipeline.Options) (c : Capture) (n fuel : Nat) :
    Option (Int32 × Asm.program) := do
  if opts.flags.main_function_name == "main" && loopProgram c.tr.cAst then
    let r ← CSemantics.Loops.runProgram n c.tr.cAst
    let q ← compileExpanded opts c.tr fuel
    return (r, q)
  else none

theorem compileLoops_iff :
    compileLoops opts c n fuel = some (r, q) ↔ opts.flags.main_function_name = "main" ∧
      loopProgram c.tr.cAst ∧ CSemantics.Loops.runProgram n c.tr.cAst = some r ∧
      compileExpanded opts c.tr fuel = some q := by
  simp [compileLoops, Option.bind_eq_some_iff, and_assoc]

/-- The two machine programs are the exact trace and expansion results.
    All three semantic characterizations include existence. -/
structure LoopResult [ExternalCalls] (opts : Pipeline.Options) (c : Capture)
    (n fuel : Nat) (r : Int32) (q : Asm.program) : Prop where
  transformed : CSemantics.Loops.runProgram n c.tr.cAst = some r
  csem : ∀ b, ProgramBehaves (Csem.semantics c.tr.csyntax) b ↔ b = .Terminates E0 r
  asm : ∃ p, traceResult opts c.tr = .ok p ∧ expand opts c.tr p = .ok q ∧
    AsmexpandProof.check fuel p q ∧
    ∀ b, ProgramBehaves (Asm.semantics p) b ↔ b = .Terminates E0 r
  expanded : ∀ b, ProgramBehaves (AsmexpandProof.semantics q) b ↔ b = .Terminates E0 r
  simulation : Smallstep.BackwardSimulation (Csem.semantics c.tr.csyntax)
    (AsmexpandProof.semantics q)

theorem compileLoops_sound [ExternalCalls] (h : Execution opts name text c)
    (accepted : compileLoops opts c n fuel = some (r, q)) : LoopResult opts c n fuel r q := by
  obtain ⟨main, shape, run, compiled⟩ := compileLoops_iff.mp accepted
  obtain ⟨_, p, trace, expansion, checked⟩ := compileExpanded_iff.mp compiled
  exact ⟨run, h.loop_csem main shape run, ⟨p, trace, expansion, checked,
    h.loop_asm main shape run trace⟩, h.loop_expanded main shape run compiled,
    compileExpanded_correct compiled⟩

end LCC.Integration
