/-
  The compiler from CompCert C to expanded x86-64 assembly.

  `Compiler.transf_c_program_correct` ends at Asm with pseudo-instructions
  and unlimited stack. Here the compiler's output passes `staticCheck` and
  `Asmexpand.expand_program`. The result has the stack pointer, return
  addresses and one stack block of fixed size as the hardware does, and
  every behavior of it is one that the C semantics allows. The external
  functions are those of a library.

  For programs without a static bound of the stack, `codeCheck` replaces
  `staticCheck`, and the result can also run out of stack.

  The theorems are about `Raw.semantics`, in which small copies of structures
  move bytes. Without such copies it is `Open.semantics`. Programs that call
  `malloc` and `free` run in `Heap.semantics`; the theorems for them have
  `heap` in their names.
-/
import LCC.Driver.Compiler
import LCC.X86.AsmexpandProof.Static.Overflow
import LCC.X86.AsmexpandProof.Static.Typed

namespace LCC.ExpandedCompiler
open Smallstep AsmexpandProof
open AsmexpandProof.Static (guarded staticCheck codeCheck marks Mode)
open Cparser.CSemantics.Objects (Library events)

/-- A step has at most one event, an output. -/
theorem raw_event {L : Library} {H : Raw.Marks} {ge : Asm.genv} {s s' : Asm.State} {t : Trace}
    (h : Raw.Step (Open.meaning L) H ge s t s') : t = E0 ∨ ∃ a v, t = [.Event_annot a v] := by
  cases s with
  | State rs m =>
  rcases Raw.tick_inv h with h | ⟨_, _, _, _, _, _, rfl⟩
  case inr => exact .inl rfl
  rcases Open.tick_inv h with ⟨_, rfl⟩ | ⟨name, sg, _, h⟩ | ⟨f, sg, _, h⟩ | ⟨_, _, _, h⟩
  · exact .inl rfl
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, call, _, _⟩ := Open.answer_inv h
    obtain ⟨_, a, _, _, _, _, _, _, rfl⟩ := Library.sem_iff.mp
      (Open.meaning_iff (ge := Genv.to_senv ge).mpr ⟨call, rfl⟩)
    unfold Cparser.CSemantics.Objects.Answer.log
    cases a.output with
    | none => exact .inl rfl
    | some e => exact .inr ⟨_, _, rfl⟩
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, call, _⟩ := Open.respond_inv h
    obtain ⟨_, _, e⟩ := Option.map_eq_some_iff.mp call
    cases e
    exact .inl rfl
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, e⟩ := Open.manage_inv h
    exact .inl e

theorem determinate_of_event {S : Semantics} (det : SemDeterministic S)
    (small : ∀ {s t s'}, S.step S.globalenv s t s' → t = E0 ∨ ∃ a v, t = [.Event_annot a v]) : Determinate S := by
  refine ⟨fun s t₁ s₁ t₂ s₂ h₁ h₂ => ?_, fun s t s' h => ?_, det.det_initial_state, det.det_final_nostep,
    det.det_final_state⟩
  · obtain ⟨rfl, rfl⟩ := det.det_step _ _ _ _ _ h₁ h₂
    refine ⟨?_, fun _ => rfl⟩
    rcases small h₁ with rfl | ⟨a, v, rfl⟩
    · exact .match_traces_E0
    · exact .match_traces_annot _ _
  · rcases small h with rfl | ⟨a, v, rfl⟩ <;> simp [E0]

theorem raw_determinate (L : Library) (H : Raw.Marks) (q : Asm.program) :
    Determinate (Raw.semantics (Open.meaning L) H q) :=
  determinate_of_event (Raw.deterministic (Open.meaning L) H q) fun h => raw_event h

theorem heap_determinate (L : Library) (H : Raw.Marks) (q : Asm.program) :
    Determinate (Heap.semantics (Open.meaning L) H q) :=
  determinate_of_event (Heap.deterministic (Open.meaning L) H q) fun {s _ _} h => by
    cases s with
    | State rs m =>
    rcases Heap.tick_inv h with ⟨_, h⟩ | ⟨_, _, _, e⟩
    · exact raw_event h
    · exact .inl e

variable [CompilerOptions] [SelectOp.SymbolRelocationOracle] [Selection.IfConversionHeuristic]
  [RTLgen.BranchPredictionOracle] [Inlining.InliningOracle] [Linearize.EnumerationOracle]
  [Allocation.RegallocOracle] [Asmexpandaux.InternStringOracle]
  {p : Csyntax.program} {tp xp : Asm.program} {hooks : Asmexpandaux.DebugHooks}

/-- All passes from the evaluation strategy to Mach with the return addresses
    of the expanded code. -/
theorem mach_forward (L : Library) (chain : Compiler.match_prog p tp) : ∃ mp, Asmgenproof.match_prog mp tp ∧
    ForwardSimulation (@Cstrategy.semantics L.calls p) (@Static.mach (guarded L).calls mp) := by
  obtain ⟨p₁, h₁, p₂, h₂, p₃, h₃, p₄, h₄, p₅, h₅, p₆, h₆, r₁, k₁, r₂, k₂, r₃, k₃, r₄, k₄, r₅, k₅, r₆, k₆,
    r₇, k₇, r₈, k₈, r₉, k₉, r₁₀, k₁₀, r₁₁, k₁₁, r₁₂, k₁₂, r₁₃, k₁₃, r₁₄, k₁₄, r₁₅, k₁₅, rfl⟩ := chain
  have front : ForwardSimulation (@Cstrategy.semantics L.calls p) (@RTL.semantics L.calls r₈) := by
    letI := L.calls
    refine compose_forward_simulations (SimplExprproof.transl_program_correct p p₁ h₁) ?_
    refine compose_forward_simulations (SimplLocalsproof.transf_program_correct p₁ p₂ h₂) ?_
    refine compose_forward_simulations (Cshmgenproof.transl_program_correct p₂ p₃ h₃) ?_
    refine compose_forward_simulations (Cminorgenproof.transl_program_correct p₃ p₄ h₄) ?_
    refine compose_forward_simulations (Selectionproof.transf_program_correct p₄ p₅ h₅) ?_
    refine compose_forward_simulations (RTLgenproof.transf_program_correct p₅ p₆ h₆) ?_
    refine compose_forward_simulations (Compiler.match_if_simulation RTL.semantics optim_tailcalls
      Tailcallproof.match_prog _ _ k₁ (fun p tp h => Tailcallproof.transf_program_correct p tp h)) ?_
    refine compose_forward_simulations (Inliningproof.transf_program_correct _ _ k₂) ?_
    refine compose_forward_simulations (Renumberproof.transf_program_correct _ _ k₃) ?_
    refine compose_forward_simulations (Compiler.match_if_simulation RTL.semantics optim_constprop
      Constpropproof.match_prog _ _ k₄ (fun p tp h => Constpropproof.transf_program_correct p tp h)) ?_
    refine compose_forward_simulations (Compiler.match_if_simulation RTL.semantics optim_constprop
      Renumberproof.match_prog _ _ k₅ (fun p tp h => Renumberproof.transf_program_correct p tp h)) ?_
    refine compose_forward_simulations (Compiler.match_if_simulation RTL.semantics optim_CSE
      CSEproof.match_prog _ _ k₆ (fun p tp h => CSEproof.transf_program_correct p tp h)) ?_
    refine compose_forward_simulations (Compiler.match_if_simulation RTL.semantics optim_redundancy
      Deadcodeproof.match_prog _ _ k₇ (fun p tp h => Deadcodeproof.transf_program_correct p tp h)) ?_
    exact Unusedglobproof.transf_program_correct k₈
  have back : ForwardSimulation (@RTL.semantics (guarded L).calls r₈) (@Static.mach (guarded L).calls r₁₄) := by
    letI := (guarded L).calls
    refine compose_forward_simulations (Allocproof.transf_program_correct _ _ k₉) ?_
    refine compose_forward_simulations (Tunnelingproof.transf_program_correct _ _ k₁₀) ?_
    refine compose_forward_simulations (Linearizeproof.transf_program_correct _ _ k₁₁) ?_
    refine compose_forward_simulations (CleanupLabelsproof.transf_program_correct _ _ k₁₂) ?_
    refine compose_forward_simulations (Compiler.match_if_simulation Linear.semantics debug
      Debugvarproof.match_prog _ _ k₁₃ (fun p tp h => Debugvarproof.transf_program_correct p tp h)) ?_
    exact letI := Static.origin; Stackingproof.transf_program_correct _ _ k₁₄
      Static.returns (fun _ _ _ _ h => Static.returns_exists h)
  exact ⟨r₁₄, k₁₅, compose_forward_simulations front
    (compose_forward_simulations (Static.rtl_typed L (Allocproof.wt_prog _ _ k₉)) back)⟩

section Machine
variable [Mode]

theorem mode_deterministic (F : Open.Meaning) (H : Raw.Marks) (q : Asm.program) :
    SemDeterministic (Mode.semantics F H q) := by
  cases h : Mode.heap with
  | true => exact Mode.semantics_heap h F H q ▸ Heap.deterministic F H q
  | false => exact Mode.semantics_raw h F H q ▸ Raw.deterministic F H q

theorem mode_determinate (L : Library) (H : Raw.Marks) (q : Asm.program) :
    Determinate (Mode.semantics (Open.meaning L) H q) := by
  cases h : Mode.heap with
  | true => exact Mode.semantics_heap h _ H q ▸ heap_determinate L H q
  | false => exact Mode.semantics_raw h _ H q ▸ raw_determinate L H q

/-- All passes, from the evaluation strategy to the expanded code. -/
theorem mode_forward (L : Library) (quiet : debug () = false) (chain : Compiler.match_prog p tp)
    (check : staticCheck tp Mode.heap = true) (exp : Asmexpand.expand_program hooks tp = .ok xp) :
    ForwardSimulation (@Cstrategy.semantics L.calls p) (Mode.semantics (Open.meaning L) (marks tp) xp) := by
  obtain ⟨_, gen, sim⟩ := mach_forward L chain
  letI := (guarded L).calls
  exact compose_forward_simulations sim (Static.static_forward (Static.allowed_meaning L) quiet gen check exp)

theorem mode_backward_of_forward (L : Library)
    (forward : ForwardSimulation (@Cstrategy.semantics L.calls p) (Mode.semantics (Open.meaning L) (marks tp) xp)) :
    BackwardSimulation (@Csem.semantics L.calls p) (Mode.semantics (Open.meaning L) (marks tp) xp) := by
  letI := L.calls
  letI : Cstrategy.StrategyDecisions (Csem.globalenv p) :=
    ⟨fun _ _ _ _ => Classical.propDecidable _, fun _ _ _ _ _ _ => Classical.propDecidable _⟩
  have target := mode_determinate L (marks tp) xp
  have source : StronglyReceptive (Cstrategy.semantics p) :=
    let ⟨receptive, traces⟩ := Cstrategy.semantics_strongly_receptive p
    ⟨receptive, fun s t s' h => traces s t s' h⟩
  exact compose_backward_simulation target.sd_traces
    (factor_backward_simulation (Cstrategy.strategy_simulation p)
      (Csem.semantics_single_events p) source.ssr_well_behaved)
    (forward_to_backward_simulation _ _ (factor_forward_simulation forward target.sd_traces)
      (atomic_receptive source) target)

theorem mode_backward (L : Library) (quiet : debug () = false)
    (chain : Compiler.match_prog p tp) (check : staticCheck tp Mode.heap = true)
    (exp : Asmexpand.expand_program hooks tp = .ok xp) :
    BackwardSimulation (@Csem.semantics L.calls p) (Mode.semantics (Open.meaning L) (marks tp) xp) :=
  mode_backward_of_forward L (mode_forward L quiet chain check exp)

theorem mode_backward_or_overflows (L : Library) (quiet : debug () = false)
    (chain : Compiler.match_prog p tp) (check : codeCheck tp Mode.heap = true)
    (exp : Asmexpand.expand_program hooks tp = .ok xp) :
    BackwardSimulation (@Csem.semantics L.calls p) (Mode.semantics (Open.meaning L) (marks tp) xp) ∨
      ∃ t, Mode.Overflows (Open.meaning L) (marks tp) xp t := by
  obtain ⟨_, gen, sim⟩ := mach_forward L chain
  letI := (guarded L).calls
  exact (Static.code_forward (Static.allowed_meaning L) quiet gen check exp).imp_left fun forward =>
    mode_backward_of_forward L (compose_forward_simulations sim forward)

theorem mode_terminates_or_overflows (L : Library) (quiet : debug () = false)
    (chain : Compiler.match_prog p tp) (check : codeCheck tp Mode.heap = true)
    (exp : Asmexpand.expand_program hooks tp = .ok xp) {t : Trace} {r : Int32}
    (csem : ∀ b, ProgramBehaves (@Csem.semantics L.calls p) b → b = .Terminates t r) :
    (∀ b, ProgramBehaves (Mode.semantics (Open.meaning L) (marks tp) xp) b ↔ b = .Terminates t r) ∨
      ∃ t₁ t₂, t = t₁ ++ t₂ ∧ Mode.Overflows (Open.meaning L) (marks tp) xp t₁ := by
  have strategy : ProgramBehaves (@Cstrategy.semantics L.calls p) (.Terminates t r) := by
    letI := L.calls
    letI : Cstrategy.StrategyDecisions (Csem.globalenv p) :=
      ⟨fun _ _ _ _ => Classical.propDecidable _, fun _ _ _ _ _ _ => Classical.propDecidable _⟩
    obtain ⟨b, hb⟩ := program_behaves_exists (Cstrategy.semantics p)
    rw [← csem b (backward_simulation_same_safe_behavior (Cstrategy.strategy_simulation p)
      (fun b hb => by rw [csem b hb]; trivial) hb)]
    exact hb
  obtain ⟨_, gen, sim⟩ := mach_forward L chain
  have low := forward_simulation_same_safe_behavior sim strategy trivial
  letI := (guarded L).calls
  refine (Static.code_terminates (Static.allowed_meaning L) quiet gen check exp low).imp_left fun high b =>
    ⟨fun hb => ?_, fun e => e ▸ high⟩
  have same := program_behaves_deterministic (mode_deterministic (Open.meaning L) (marks tp) xp) high hb
  cases b with
  | Terminates t' r' => rw [same.1, same.2]
  | _ => cases same

end Machine

/-! ## Without `malloc` -/

section
variable (L : Library) (quiet : debug () = false) (chain : Compiler.match_prog p tp)
include quiet chain

/-- **The compiler is correct up to the expanded assembly**, for every
    evaluation order that C allows. -/
theorem backward (check : staticCheck tp = true) (exp : Asmexpand.expand_program hooks tp = .ok xp) :
    BackwardSimulation (@Csem.semantics L.calls p) (Raw.semantics (Open.meaning L) (marks tp) xp) :=
  letI : Mode := ⟨false⟩
  Mode.semantics_raw rfl _ _ xp ▸ mode_backward L quiet chain check exp

/-- **Without a bound on the stack:** the compiler is correct up to the
    expanded assembly, or the execution runs out of stack. -/
theorem backward_or_overflows (check : codeCheck tp = true) (exp : Asmexpand.expand_program hooks tp = .ok xp) :
    BackwardSimulation (@Csem.semantics L.calls p) (Raw.semantics (Open.meaning L) (marks tp) xp) ∨
      ∃ t, Raw.Overflows (Open.meaning L) (marks tp) xp t :=
  letI : Mode := ⟨false⟩
  Mode.overflows_raw rfl _ _ xp ▸ Mode.semantics_raw rfl _ _ xp ▸ mode_backward_or_overflows L quiet chain check exp

/-- A program with one behaviour, which terminates: the expanded program has
    exactly this behaviour, or it runs out of stack after a part of the
    events. -/
theorem terminates_or_overflows (check : codeCheck tp = true) (exp : Asmexpand.expand_program hooks tp = .ok xp)
    {t : Trace} {r : Int32} (csem : ∀ b, ProgramBehaves (@Csem.semantics L.calls p) b → b = .Terminates t r) :
    (∀ b, ProgramBehaves (Raw.semantics (Open.meaning L) (marks tp) xp) b ↔ b = .Terminates t r) ∨
      ∃ t₁ t₂, t = t₁ ++ t₂ ∧ Raw.Overflows (Open.meaning L) (marks tp) xp t₁ :=
  letI : Mode := ⟨false⟩
  Mode.overflows_raw rfl _ _ xp ▸ Mode.semantics_raw rfl _ _ xp ▸ mode_terminates_or_overflows L quiet chain check exp csem

/-! ## With `malloc` and `free` -/

/-- **The compiler is correct for programs with `malloc` and `free`**, for
    every evaluation order that C allows. -/
theorem heap_backward (check : staticCheck tp true = true) (exp : Asmexpand.expand_program hooks tp = .ok xp) :
    BackwardSimulation (@Csem.semantics L.calls p) (Heap.semantics (Open.meaning L) (marks tp) xp) :=
  letI : Mode := ⟨true⟩
  Mode.semantics_heap rfl _ _ xp ▸ mode_backward L quiet chain check exp

theorem heap_terminates_or_overflows (check : codeCheck tp true = true)
    (exp : Asmexpand.expand_program hooks tp = .ok xp) {t : Trace} {r : Int32}
    (csem : ∀ b, ProgramBehaves (@Csem.semantics L.calls p) b → b = .Terminates t r) :
    (∀ b, ProgramBehaves (Heap.semantics (Open.meaning L) (marks tp) xp) b ↔ b = .Terminates t r) ∨
      ∃ t₁ t₂, t = t₁ ++ t₂ ∧ Heap.Overflows (Open.meaning L) (marks tp) xp t₁ :=
  letI : Mode := ⟨true⟩
  Mode.overflows_heap rfl _ _ xp ▸ Mode.semantics_heap rfl _ _ xp ▸ mode_terminates_or_overflows L quiet chain check exp csem

end

end LCC.ExpandedCompiler
