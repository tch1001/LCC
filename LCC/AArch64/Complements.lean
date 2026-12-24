/- driver/Complements.v for AArch64: what the simulations of Compiler and
   ExpandedCompiler say about whole-program behaviors. The statements are
   proved for every target semantics, then used for both assembly languages
   and for separately compiled units. Excluded middle for the predicates of
   Cstrategy.v is taken from Lean's library, so it is no premise here. -/
import LCC.AArch64.ExpandedLink

namespace LCC.AArch64.Complements
open Smallstep Target

/-- The two uses of excluded middle in Cstrategy.v. -/
noncomputable def strategyDecisions [ExternalCalls] (ge : Csem.genv) :
    Cstrategy.StrategyDecisions ge :=
  ⟨fun _ _ _ _ => Classical.propDecidable _, fun _ _ _ _ _ _ => Classical.propDecidable _⟩

attribute [local instance] strategyDecisions

/-- A set of observable behaviors. -/
abbrev Specification := ProgramBehavior → Prop

def Satisfies (L : Semantics) (spec : Specification) : Prop :=
  ∀ beh, ProgramBehaves L beh → spec beh

/-- A program satisfies such a specification only if it cannot go wrong. -/
def SafetyEnforcing (spec : Specification) : Prop := ∀ beh, spec beh → not_wrong beh

theorem improves_cases {beh beh' : ProgramBehavior} (h : behavior_improves beh' beh) :
    beh' = beh ∨ ∃ t b, beh' = .GoesWrong t ∧ beh = behavior_app t b :=
  h.imp id fun ⟨t, wrong, b, eq⟩ => ⟨t, b, wrong, eq⟩

/-- What a backward simulation gives for the behaviors of `code`. -/
structure Refines (source code : Semantics) : Prop where
  /-- `transf_c_program_preservation` -/
  preservation : ∀ beh, ProgramBehaves code beh →
    ∃ beh', ProgramBehaves source beh' ∧ behavior_improves beh' beh
  /-- `transf_c_program_is_refinement` -/
  is_refinement : Satisfies source not_wrong →
    ∀ beh, ProgramBehaves code beh → ProgramBehaves source beh
  /-- `transf_c_program_preserves_spec` -/
  preserves_spec : ∀ spec, SafetyEnforcing spec → Satisfies source spec → Satisfies code spec
  /-- `transf_c_program_preserves_initial_trace` -/
  preserves_initial_trace : ∀ t, Satisfies source (behavior_prefix t) →
    Satisfies code (behavior_prefix t)

theorem Refines.of_backward {source code : Semantics} (sim : BackwardSimulation source code) :
    Refines source code where
  preservation _ h := backward_simulation_behavior_improves sim h
  is_refinement safe _ h := backward_simulation_same_safe_behavior sim safe h
  preserves_spec spec enforcing sat beh h :=
    sat beh (backward_simulation_same_safe_behavior sim (fun b hb => enforcing b (sat b hb)) h)
  preserves_initial_trace t sat beh h := by
    obtain ⟨beh', source, improves⟩ := backward_simulation_behavior_improves sim h
    obtain ⟨b₁, pre⟩ := sat beh' source
    rcases improves_cases improves with rfl | ⟨t', b, wrong, rfl⟩
    · exact ⟨b₁, pre⟩
    · rw [pre] at wrong
      cases b₁ <;> simp only [behavior_app, ProgramBehavior.GoesWrong.injEq, reduceCtorEq] at wrong
      subst wrong
      exact ⟨behavior_app _ b, behavior_app_assoc ..⟩

/-- If the source has exactly one behavior, and it is defined, the code has
    the same one. -/
theorem Refines.exact {source code : Semantics} (h : Refines source code) {beh : ProgramBehavior}
    (defined : not_wrong beh) (only : ∀ b, ProgramBehaves source b ↔ b = beh)
    (b : ProgramBehavior) : ProgramBehaves code b ↔ b = beh := by
  have same : ∀ b, ProgramBehaves code b → b = beh := fun b hb =>
    (only b).mp (h.is_refinement (fun b hb => (only b).mp hb ▸ defined) b hb)
  refine ⟨same b, ?_⟩
  rintro rfl
  obtain ⟨b', hb⟩ := program_behaves_exists code
  exact same b' hb ▸ hb

/-! ## The evaluation strategy of the compiler

  For the order of evaluation that the compiler chooses, behaviors are
  preserved in both directions, and the big-step semantics of Cstrategy
  determines the behavior of the code. -/

section Strategy
variable [ExternalCalls] {p : Csyntax.program} {code : Semantics}

/-- `transf_cstrategy_program_preservation`. -/
theorem cstrategy_preservation (target : Determinate code)
    (sim : ForwardSimulation (Cstrategy.semantics p) code) :
    (∀ beh, ProgramBehaves (Cstrategy.semantics p) beh →
      ∃ beh', ProgramBehaves code beh' ∧ behavior_improves beh beh') ∧
    Refines (Cstrategy.semantics p) code ∧
    (∀ beh, not_wrong beh → ProgramBehaves (Cstrategy.semantics p) beh →
      ProgramBehaves code beh) := by
  have source : StronglyReceptive (Cstrategy.semantics p) :=
    let ⟨receptive, traces⟩ := Cstrategy.semantics_strongly_receptive p
    ⟨receptive, fun s t s' h => traces s t s' h⟩
  have back : BackwardSimulation (atomic (Cstrategy.semantics p)) code :=
    forward_to_backward_simulation _ _ (factor_forward_simulation sim target.sd_traces)
      (atomic_receptive source) target
  have same := atomic_behaviors source.ssr_well_behaved
  have refines := Refines.of_backward back
  exact ⟨fun _ h => forward_simulation_behavior_improves sim h,
    { preservation := fun beh h =>
        let ⟨beh', h', improves⟩ := refines.preservation beh h
        ⟨beh', (same beh').mpr h', improves⟩
      is_refinement := fun safe beh h =>
        (same beh).mpr (refines.is_refinement (fun b hb => safe b ((same b).mpr hb)) beh h)
      preserves_spec := fun spec enforcing sat =>
        refines.preserves_spec spec enforcing fun b hb => sat b ((same b).mpr hb)
      preserves_initial_trace := fun t sat =>
        refines.preserves_initial_trace t fun b hb => sat b ((same b).mpr hb) },
    fun _ defined h => forward_simulation_same_safe_behavior sim h defined⟩

/-- `bigstep_cstrategy_preservation`. -/
theorem bigstep_preservation (sim : ForwardSimulation (Cstrategy.semantics p) code) :
    (∀ t r, Cstrategy.bigstep_program_terminates p t r →
      ProgramBehaves code (.Terminates t r)) ∧
    (∀ T, Cstrategy.bigstep_program_diverges p T →
      ProgramBehaves code (.Reacts T) ∨
        ∃ t, ProgramBehaves code (.Diverges t) ∧ traceinf_prefix t T) := by
  let B := Cstrategy.bigstep_semantics p
  have sound : BigstepSound ⟨B.terminates, B.diverges⟩ (Cstrategy.semantics p) :=
    ⟨(Cstrategy.bigstep_semantics_sound p).terminates_sound,
      (Cstrategy.bigstep_semantics_sound p).diverges_sound⟩
  have keep := fun beh d h => forward_simulation_same_safe_behavior (beh := beh) sim h d
  refine ⟨fun t r h => keep _ trivial (behavior_bigstep_terminates sound h), fun T h => ?_⟩
  exact (behavior_bigstep_diverges sound h).imp (keep _ trivial)
    fun ⟨t, silent, pre⟩ => ⟨t, keep _ trivial silent, pre⟩

end Strategy

/-! ## The compilers -/

variable [abi : ABI] [CompilerOptions] [SimplExpr.FreshIdentOracle]
  [Selection.IfConversionHeuristic] [RTLgen.BranchPredictionOracle] [Inlining.InliningOracle]
  [Linearize.EnumerationOracle] [Allocation.RegallocOracle] [ExternalCalls]
  {syms : Asmgen.Symbols} {N : Int} (rel : Asm.Relocation)
  (p : Csyntax.program)

/-- C to unexpanded assembly. -/
theorem transf_c_program (tp : Asm.Program) (h : Compiler.transf_c_program syms p = .ok tp) :
    Refines (Csem.semantics p) (Asm.semantics abi.kind rel tp) :=
  .of_backward (Compiler.transf_c_program_correct rel p tp h)

/-- C to expanded assembly in a stack of `N` bytes. -/
theorem transf_c_program_expanded [Caller] (tp : Asm.Program)
    (h : ExpandedCompiler.transf_c_program syms N p = .ok tp) :
    Refines (Csem.semantics p) (Expanded.semantics abi.kind rel N tp) :=
  .of_backward (ExpandedCompiler.transf_c_program_correct rel p tp h)

/-- Units compiled one by one: the assembly units link, and the behaviors of
    the result refine those of the linked C program. -/
theorem separate_transf_c_program {ps : NList Csyntax.program} {ts : NList Asm.Program}
    (ok : compileUnits (Compiler.transf_c_program syms) ps = .ok ts)
    (linked : link_list ps = some p) :
    ∃ tp, link_list ts = some tp ∧
      Refines (Csem.semantics p) (Asm.semantics abi.kind rel tp) :=
  let ⟨tp, lt, sim⟩ := Compiler.separate_transf_c_program_correct rel p ok linked
  ⟨tp, lt, .of_backward sim⟩

/-- The same for expanded assembly, with a check of the stack bound after
    linking. -/
theorem transf_c_units [Caller] {ps : NList Csyntax.program} (tp : Asm.Program)
    (ok : ExpandedCompiler.transf_c_units syms N ps = .ok tp) (linked : link_list ps = some p) :
    Refines (Csem.semantics p) (Expanded.semantics abi.kind rel N tp) :=
  .of_backward (ExpandedCompiler.transf_c_units_correct rel p ok linked)

end LCC.AArch64.Complements
