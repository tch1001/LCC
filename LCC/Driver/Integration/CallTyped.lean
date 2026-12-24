/-
  Units of int functions with direct calls, from the typed tree in a
  driver execution to Csem, pre-expansion Asm and checked expanded Asm.
  The typed result determines every behavior at the three levels. The
  Csem part covers all evaluation orders of calls inside expressions.
-/
import LCC.Driver.Integration.Capture
import LCC.Cparser.CallDriverProof
import LCC.Cfrontend.C2CCallProgram
import LCC.X86.AsmexpandProof.Behavior

namespace LCC.Integration

open Cparser Cfrontend C2CProof.Calls Driver.FrontendHook Diagnostics

variable {opts : Pipeline.Options} {name text : String} {c : Capture}
  {n m fuel fuel' : Nat} {r v : Int32} {p q q' : Asm.program}

/-- The converter's output is the program from the driver's own call. All
    functions of the unit are installed in it under their own atoms. -/
theorem Execution.call_installed [ExternalCalls] (h : Execution opts name text c)
    (main : opts.flags.main_function_name = "main") (shape : callProgram c.tr.cAst)
    (run : CSemantics.Calls.Returns c.tr.cAst r) :
    (∃ T, Installed c.tr.cAst c.tr.csyntax T) ∧
    ∀ b, ProgramBehaves (Csem.semantics c.tr.csyntax) b ↔ b = .Terminates E0 r := by
  obtain ⟨_, _, _, _, _, d, _, _, _, _, _, action⟩ := h
  obtain ⟨tp, st, T, converted, installed, result⟩ := convertCalls_correct shape run
    c.tr.unblockEvents (conversionInput opts.flags c.tr.elabState) rfl main d
  have eq := Except.ok.inj (converted.symm.trans action)
  have same : tp = c.tr.csyntax := congrArg (fun v => v.1.1) eq
  rw [← same]
  exact ⟨⟨T, installed⟩, result⟩

theorem Execution.call_csem [ExternalCalls] (h : Execution opts name text c)
    (main : opts.flags.main_function_name = "main") (shape : callProgram c.tr.cAst)
    (run : CSemantics.Calls.Returns c.tr.cAst r) :
    ∀ b, ProgramBehaves (Csem.semantics c.tr.csyntax) b ↔ b = .Terminates E0 r :=
  (h.call_installed main shape run).2

/-- The unconditional compiler theorem, for the program and the options of
    this execution, before any validation of the expansion. -/
theorem Execution.call_asm [ExternalCalls] (h : Execution opts name text c)
    (main : opts.flags.main_function_name = "main") (shape : callProgram c.tr.cAst)
    (run : CSemantics.Calls.Returns c.tr.cAst r)
    (trace : traceResult opts c.tr = .ok p) :
    ∀ b, ProgramBehaves (Asm.semantics p) b ↔ b = .Terminates E0 r := by
  have source := h.call_csem main shape run
  have only : ∀ b, ProgramBehaves (Asm.semantics p) b → b = .Terminates E0 r :=
    fun _ => Pipeline.compile_csyntaxTrace_returns c.tr.csyntax c.tr.c2cState.atoms opts
      c.tr.c2cState.decl_atom (allocator c.tr) trace (fun b => (source b).mp)
  obtain ⟨b, hb⟩ := program_behaves_exists (Asm.semantics p)
  intro b'
  exact ⟨only b', fun eq => by rw [eq, ← only b hb]; exact hb⟩

/-- The program that the driver prints. -/
theorem Execution.call_expanded [ExternalCalls] (h : Execution opts name text c)
    (main : opts.flags.main_function_name = "main") (shape : callProgram c.tr.cAst)
    (run : CSemantics.Calls.Returns c.tr.cAst r)
    (compiled : compileExpanded opts c.tr fuel = some q) :
    ∀ b, ProgramBehaves (AsmexpandProof.semantics q) b ↔ b = .Terminates E0 r :=
  compileExpanded_returns compiled (fun b => (h.call_csem main shape run b).mp)

/-- Check the entry name and the unit, then run the typed program and the
    compiler. The two budgets are independent. -/
def compileCalls (opts : Pipeline.Options) (c : Capture) (n fuel : Nat) :
    Option (Int32 × Asm.program) := do
  if opts.flags.main_function_name == "main" && callProgram c.tr.cAst then
    let r ← CSemantics.Calls.runProgram n c.tr.cAst
    let q ← compileExpanded opts c.tr fuel
    return (r, q)
  else none

theorem compileCalls_iff :
    compileCalls opts c n fuel = some (r, q) ↔ opts.flags.main_function_name = "main" ∧
      callProgram c.tr.cAst ∧ CSemantics.Calls.runProgram n c.tr.cAst = some r ∧
      compileExpanded opts c.tr fuel = some q := by
  simp [compileCalls, Option.bind_eq_some_iff, and_assoc]

/-- The behaviors that the typed rules give to a unit. -/
def CallBehavior (p : C.program) (b : ProgramBehavior) : Prop :=
  ∃ r, CSemantics.Calls.Derives p r ∧ b = .Terminates E0 r

theorem callBehavior_iff {p : C.program} (h : CSemantics.Calls.Derives p r)
    (b : ProgramBehavior) : CallBehavior p b ↔ b = .Terminates E0 r := by
  constructor
  · rintro ⟨v, hv, rfl⟩
    rw [hv.unique h]
  · exact fun eq => ⟨r, h, eq⟩

/-- Exact behaviors at the three levels, all including existence. -/
structure CallResult [ExternalCalls] (opts : Pipeline.Options) (c : Capture)
    (fuel : Nat) (r : Int32) (q : Asm.program) : Prop where
  transformed : CSemantics.Calls.Derives c.tr.cAst r
  installed : ∃ T, Installed c.tr.cAst c.tr.csyntax T
  csem : ∀ b, ProgramBehaves (Csem.semantics c.tr.csyntax) b ↔ b = .Terminates E0 r
  asm : ∃ p, traceResult opts c.tr = .ok p ∧ expand opts c.tr p = .ok q ∧
    AsmexpandProof.check fuel p q ∧
    ∀ b, ProgramBehaves (Asm.semantics p) b ↔ b = .Terminates E0 r
  expanded : ∀ b, ProgramBehaves (AsmexpandProof.semantics q) b ↔ b = .Terminates E0 r
  simulation : Smallstep.BackwardSimulation (Csem.semantics c.tr.csyntax)
    (AsmexpandProof.semantics q)

/-- Any finite typed result suffices. No evaluation budget appears. -/
theorem Execution.call_result [ExternalCalls] (h : Execution opts name text c)
    (main : opts.flags.main_function_name = "main") (shape : callProgram c.tr.cAst)
    (run : CSemantics.Calls.Derives c.tr.cAst r)
    (compiled : compileExpanded opts c.tr fuel = some q) : CallResult opts c fuel r q := by
  have finite := CSemantics.Calls.derives_iff.mp run
  obtain ⟨_, p, trace, expansion, checked⟩ := compileExpanded_iff.mp compiled
  obtain ⟨installed, csem⟩ := h.call_installed main shape finite
  exact ⟨run, installed, csem, ⟨p, trace, expansion, checked,
    h.call_asm main shape finite trace⟩, h.call_expanded main shape finite compiled,
    compileExpanded_correct compiled⟩

theorem compileCalls_sound [ExternalCalls] (h : Execution opts name text c)
    (accepted : compileCalls opts c n fuel = some (r, q)) : CallResult opts c fuel r q := by
  obtain ⟨main, shape, run, compiled⟩ := compileCalls_iff.mp accepted
  exact h.call_result main shape (CSemantics.Calls.derives_iff.mpr ⟨n, run⟩) compiled

/-- One behavior set for Csem, the compiler's Asm and the printed Asm,
    given by the typed rules for the unit which the driver converted. -/
theorem CallResult.behaviors [ExternalCalls] (h : CallResult opts c fuel r q) :
    ∃ p, traceResult opts c.tr = .ok p ∧ expand opts c.tr p = .ok q ∧
    ∀ b, (ProgramBehaves (Csem.semantics c.tr.csyntax) b ↔ CallBehavior c.tr.cAst b) ∧
      (ProgramBehaves (Asm.semantics p) b ↔ CallBehavior c.tr.cAst b) ∧
      (ProgramBehaves (AsmexpandProof.semantics q) b ↔ CallBehavior c.tr.cAst b) := by
  obtain ⟨p, trace, expansion, _, before⟩ := h.asm
  refine ⟨p, trace, expansion, fun b => ?_⟩
  rw [callBehavior_iff h.transformed]
  exact ⟨h.csem b, before b, h.expanded b⟩

/-- Concrete machine runs of both programs at the checked budget. Their
    result is the typed one, by the preservation proofs. -/
theorem CallResult.runs [ExternalCalls] (h : CallResult opts c fuel r q) :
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

/-- Larger budgets keep the result and the exact code. -/
theorem compileCalls_increase (h : compileCalls opts c n fuel = some (r, q))
    (source : n ≤ m) (target : fuel ≤ fuel') :
    compileCalls opts c m fuel' = some (r, q) := by
  obtain ⟨main, shape, run, compiled⟩ := compileCalls_iff.mp h
  obtain ⟨hg, p, trace, expand, checked⟩ := compileExpanded_iff.mp compiled
  exact compileCalls_iff.mpr ⟨main, shape, CSemantics.Calls.runProgram_mono source run,
    compileExpanded_iff.mpr ⟨hg, p, trace, expand, AsmexpandProof.check_mono checked target⟩⟩

theorem compileCalls_unique (h : compileCalls opts c n fuel = some (r, q))
    (h' : compileCalls opts c m fuel' = some (v, q')) : r = v ∧ q = q' := by
  have left := compileCalls_increase h (Nat.le_max_left n m) (Nat.le_max_left fuel fuel')
  have right := compileCalls_increase h' (Nat.le_max_right n m) (Nat.le_max_right fuel fuel')
  exact Prod.mk.inj (Option.some.inj (left.symm.trans right))

/-! ## From the unit that Elab produced -/

/-- Compare the driver's actual transformation stages with the unit from
    Elab, starting from the diagnostics at that point. -/
def callPasses (opts : Pipeline.Options) (name : String) (c : Capture) : Bool :=
  match Diag.run ((Elab.elab_file c.parsed).run (elabInput opts.flags name))
      (DiagState.reset { opts.diagnostics with messages := #[] }) with
  | .error _ => false
  | .ok (_, d) => checkCallTransforms opts.flags initialEnvironment.1 c.tr.elabState c.typed d

/-- A result of the elaborated unit is the result of the unit given to C2C. -/
theorem Execution.call_transformed (h : Execution opts name text c)
    (passes : callPasses opts name c) (run : CSemantics.Calls.Derives c.typed r) :
    CSemantics.Calls.Derives c.tr.cAst r := by
  obtain ⟨_, _, _, _, _, _, helab, _, _, transform, _⟩ := h
  simp only [callPasses, helab] at passes
  exact transformWithDebug_calls transform passes run

/-- All static checks of the path from Elab to the printed program, with
    the compiler. Nothing here evaluates the source or the typed unit. -/
def compileCallUnit (opts : Pipeline.Options) (name : String) (c : Capture) (fuel : Nat) :
    Option Asm.program :=
  if opts.flags.main_function_name == "main" && callPasses opts name c &&
      callProgram c.tr.cAst then compileExpanded opts c.tr fuel else none

theorem compileCallUnit_iff :
    compileCallUnit opts name c fuel = some q ↔ opts.flags.main_function_name = "main" ∧
      callPasses opts name c ∧ callProgram c.tr.cAst ∧
      compileExpanded opts c.tr fuel = some q := by
  simp [compileCallUnit, and_assoc]

/-- The interface for a source proof. It supplies the execution and a
    result of the elaborated unit. Everything after Elab is covered. -/
theorem compileCallUnit_result [ExternalCalls] (h : Execution opts name text c)
    (run : CSemantics.Calls.Derives c.typed r)
    (compiled : compileCallUnit opts name c fuel = some q) : CallResult opts c fuel r q := by
  obtain ⟨main, passes, shape, compiled⟩ := compileCallUnit_iff.mp compiled
  exact h.call_result main shape (h.call_transformed passes run) compiled

theorem compileCallUnit_behaviors [ExternalCalls] (h : Execution opts name text c)
    (run : CSemantics.Calls.Derives c.typed r)
    (compiled : compileCallUnit opts name c fuel = some q) :
    ∃ p, traceResult opts c.tr = .ok p ∧ expand opts c.tr p = .ok q ∧
    ∀ b, (ProgramBehaves (Csem.semantics c.tr.csyntax) b ↔ CallBehavior c.typed b) ∧
      (ProgramBehaves (Asm.semantics p) b ↔ CallBehavior c.typed b) ∧
      (ProgramBehaves (AsmexpandProof.semantics q) b ↔ CallBehavior c.typed b) := by
  have result := compileCallUnit_result h run compiled
  obtain ⟨p, trace, expansion, _, before⟩ := result.asm
  refine ⟨p, trace, expansion, fun b => ?_⟩
  rw [callBehavior_iff run]
  exact ⟨result.csem b, before b, result.expanded b⟩

end LCC.Integration
