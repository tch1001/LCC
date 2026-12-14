/-
  An accepted transformed loop program returns one value on all budgets
  where it terminates. Recover both exact successful machine runs at the
  expansion budget, as well as the unbounded behavior theorem.
-/
import LCC.Driver.Integration.LoopTyped
import LCC.Cfrontend.C2CLoopFuel
import LCC.X86.AsmexpandProof.Behavior

namespace LCC.Integration

open Cparser Cfrontend.C2CProof.Direct.Loops

variable {opts : Pipeline.Options} {name text : String} {c : Capture}
  {n m fuel fuel' : Nat} {r v : Int32} {q q' : Asm.program}

/-- Source evaluation and expansion validation have independent budgets.
    Increasing either preserves both outputs, including the exact code. -/
theorem compileLoops_increase (h : compileLoops opts c n fuel = some (r, q))
    (source : n ≤ m) (target : fuel ≤ fuel') :
    compileLoops opts c m fuel' = some (r, q) := by
  obtain ⟨main, syntaxOk, run, compiled⟩ := compileLoops_iff.mp h
  obtain ⟨hg, p, trace, expand, checked⟩ := compileExpanded_iff.mp compiled
  exact compileLoops_iff.mpr ⟨main, syntaxOk,
    CSemantics.Loops.runProgram_increase run source,
    compileExpanded_iff.mpr ⟨hg, p, trace, expand, AsmexpandProof.check_mono checked target⟩⟩

theorem compileLoops_unique (h : compileLoops opts c n fuel = some (r, q))
    (h' : compileLoops opts c m fuel' = some (v, q')) : r = v ∧ q = q' := by
  have left := compileLoops_increase h (Nat.le_max_left n m) (Nat.le_max_left fuel fuel')
  have right := compileLoops_increase h' (Nat.le_max_right n m) (Nat.le_max_right fuel fuel')
  exact Prod.mk.inj (Option.some.inj (left.symm.trans right))

/-- Recover the actual machine states and the results of both bounded
    executions at the accepted budget. The equality to the typed result
    follows from the semantic preservation proof, independently of the
    machine-to-machine comparison inside AsmexpandProof.check. -/
theorem LoopResult.runs [ExternalCalls] (h : LoopResult opts c n fuel r q) :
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

/-- Eliminate the source budget from the expanded behavior statement.
    Only existence of a finite typed result is required. -/
theorem Execution.loop_behavior [ExternalCalls] (h : Execution opts name text c)
    (main : opts.flags.main_function_name = "main")
    (syntaxOk : loopProgram c.tr.cAst)
    (finite : ∃ r, CSemantics.Loops.Returns c.tr.cAst r)
    (compiled : compileExpanded opts c.tr fuel = some q)
    (b : ProgramBehavior) :
    ProgramBehaves (AsmexpandProof.semantics q) b ↔
      ∃ r, CSemantics.Loops.Returns c.tr.cAst r ∧ b = .Terminates E0 r := by
  obtain ⟨r, hr⟩ := finite
  obtain ⟨n, hn⟩ := hr
  rw [h.loop_expanded main syntaxOk hn compiled]
  refine ⟨fun eq => ⟨r, ⟨n, hn⟩, eq⟩, ?_⟩
  rintro ⟨v, hv, eq⟩
  rw [eq, hv.unique ⟨n, hn⟩]

/-- A source derivation with any height and a successful checked expansion
    suffice to run both concrete machines at the checked expansion budget. -/
theorem Execution.loop_runs [ExternalCalls] (h : Execution opts name text c)
    (main : opts.flags.main_function_name = "main")
    (syntaxOk : loopProgram c.tr.cAst)
    (finite : CSemantics.Loops.Returns c.tr.cAst r)
    (compiled : compileExpanded opts c.tr fuel = some q) :
    ∃ p s t, traceResult opts c.tr = .ok p ∧ expand opts c.tr p = .ok q ∧
      AsmexpandProof.sourceStart p = some s ∧ AsmexpandProof.sourceRun p fuel s = some r ∧
      AsmexpandProof.start q = some t ∧ AsmexpandProof.targetRun q fuel t = some r := by
  obtain ⟨n, hn⟩ := finite
  exact (compileLoops_sound h (compileLoops_iff.mpr ⟨main, syntaxOk, hn, compiled⟩)).runs

end LCC.Integration
