/-
  LCC — Lean C Compiler
  Port of CompCert `driver/Complements.v`.

  Corollaries of the main semantic preservation theorem.
-/
import LCC.Driver.Compiler

namespace LCC
namespace Complements

open Smallstep

/-! ## Preservation of whole-program behaviors

    From the simulation diagrams proved in `Driver/Compiler.lean` it follows
    that whole-program observable behaviors are preserved. -/

/-- Bridge from `Cstrategy`'s private copies of the big-step records
    (`Cstrategy.BigstepSemantics` / `Cstrategy.BigstepSound`, fields
    `terminates` / `diverges`) to the `Smallstep` originals against which
    `behavior_bigstep_terminates` / `behavior_bigstep_diverges` are stated
    in `LCC/Common/Behaviors.lean`. -/
private theorem cstrategy_bigstep_sound {B : Cstrategy.BigstepSemantics}
    {L : Semantics} (sound : Cstrategy.BigstepSound B L) :
    BigstepSound ⟨B.terminates, B.diverges⟩ L :=
  ⟨sound.terminates_sound, sound.diverges_sound⟩

section WholeProgram

variable [ExternalCalls] [Compiler.CompilerPrinters] [CompilerOptions]
  [SimplExpr.FreshIdentOracle] [SelectOp.SymbolRelocationOracle]
  [Selection.IfConversionHeuristic] [RTLgen.BranchPredictionOracle]
  [Inlining.InliningOracle] [Linearize.EnumerationOracle]
  [Allocation.RegallocOracle]

/-- `Complements.transf_c_program_preservation`: every behavior of the
    generated assembly code is matched by a behavior of the source C code
    that it improves upon. -/
theorem transf_c_program_preservation (p : Csyntax.program) (tp : Asm.program)
    [Cstrategy.StrategyDecisions (Csem.globalenv p)] {beh : ProgramBehavior}
    (htrans : Compiler.transf_c_program p = .ok tp)
    (hbeh : ProgramBehaves (Asm.semantics tp) beh) :
    ∃ beh', ProgramBehaves (Csem.semantics p) beh' ∧
      behavior_improves beh' beh :=
  backward_simulation_behavior_improves
    (Compiler.transf_c_program_correct p tp htrans) hbeh

/-- `Complements.transf_c_program_is_refinement`: if the source C code cannot
    go wrong, the behavior of the generated assembly code is one of the
    possible behaviors of the source C code. -/
theorem transf_c_program_is_refinement (p : Csyntax.program)
    (tp : Asm.program) [Cstrategy.StrategyDecisions (Csem.globalenv p)]
    (htrans : Compiler.transf_c_program p = .ok tp)
    (hsafe : ∀ beh, ProgramBehaves (Csem.semantics p) beh → not_wrong beh)
    {beh : ProgramBehavior}
    (hbeh : ProgramBehaves (Asm.semantics tp) beh) :
    ProgramBehaves (Csem.semantics p) beh :=
  backward_simulation_same_safe_behavior
    (Compiler.transf_c_program_correct p tp htrans) hsafe hbeh

/-- `Complements.transf_cstrategy_program_preservation`: for the C evaluation
    strategy implemented by the compiler, the preservation results are
    stronger — behaviors are preserved in both directions. -/
theorem transf_cstrategy_program_preservation (p : Csyntax.program)
    (tp : Asm.program) [Cstrategy.StrategyDecisions (Csem.globalenv p)]
    (htrans : Compiler.transf_c_program p = .ok tp) :
    (∀ beh, ProgramBehaves (Cstrategy.semantics p) beh →
        ∃ beh', ProgramBehaves (Asm.semantics tp) beh' ∧
          behavior_improves beh beh') ∧
    (∀ beh, ProgramBehaves (Asm.semantics tp) beh →
        ∃ beh', ProgramBehaves (Cstrategy.semantics p) beh' ∧
          behavior_improves beh' beh) ∧
    (∀ beh, not_wrong beh → ProgramBehaves (Cstrategy.semantics p) beh →
        ProgramBehaves (Asm.semantics tp) beh) ∧
    (∀ beh, (∀ beh', ProgramBehaves (Cstrategy.semantics p) beh' →
          not_wrong beh') →
        ProgramBehaves (Asm.semantics tp) beh →
        ProgramBehaves (Cstrategy.semantics p) beh) := by
  have WBT : well_behaved_traces (Cstrategy.semantics p) :=
    (Cstrategy.semantics_strongly_receptive p).ssr_well_behaved
  obtain ⟨hfwd, hbwd⟩ := Compiler.cstrategy_semantic_preservation p tp
    (Compiler.transf_c_program_match htrans)
  refine ⟨fun _ h => forward_simulation_behavior_improves hfwd h, ?_,
    fun _ hnw h => forward_simulation_same_safe_behavior hfwd h hnw, ?_⟩
  · intro beh h
    rcases backward_simulation_behavior_improves hbwd h with ⟨beh₁, hb₁, himp⟩
    exact ⟨beh₁, (atomic_behaviors WBT beh₁).mpr hb₁, himp⟩
  · intro beh hsafe h
    exact (atomic_behaviors WBT beh).mpr
      (backward_simulation_same_safe_behavior hbwd
        (fun b hb => hsafe b ((atomic_behaviors WBT b).mpr hb)) h)

/-- `Complements.bigstep_cstrategy_preservation`: the alternate big-step
    semantics for `Cstrategy` also establishes behaviors of the generated
    assembly code. -/
theorem bigstep_cstrategy_preservation (p : Csyntax.program)
    (tp : Asm.program) [Cstrategy.StrategyDecisions (Csem.globalenv p)]
    (htrans : Compiler.transf_c_program p = .ok tp) :
    (∀ t r, Cstrategy.bigstep_program_terminates p t r →
        ProgramBehaves (Asm.semantics tp) (.Terminates t r)) ∧
    (∀ T, Cstrategy.bigstep_program_diverges p T →
        ProgramBehaves (Asm.semantics tp) (.Reacts T) ∨
        ∃ t, ProgramBehaves (Asm.semantics tp) (.Diverges t) ∧
          traceinf_prefix t T) := by
  obtain ⟨-, -, hsafe, -⟩ := transf_cstrategy_program_preservation p tp htrans
  refine ⟨fun t r hterm => ?_, fun T hdiv => ?_⟩
  · exact hsafe _ trivial
      (behavior_bigstep_terminates
        (cstrategy_bigstep_sound (Cstrategy.bigstep_semantics_sound p)) hterm)
  · rcases behavior_bigstep_diverges
      (cstrategy_bigstep_sound (Cstrategy.bigstep_semantics_sound p))
      hdiv with hr | ⟨t, hd, hpref⟩
    · exact Or.inl (hsafe _ trivial hr)
    · exact Or.inr ⟨t, hsafe _ trivial hd, hpref⟩

end WholeProgram

/-! ## Satisfaction of specifications -/

/-- `Complements.specification`: a set of observable behaviors. -/
def specification : Type := ProgramBehavior → Prop

/-- `Complements.c_program_satisfies_spec`. -/
def c_program_satisfies_spec [ExternalCalls] (p : Csyntax.program)
    (spec : specification) : Prop :=
  ∀ beh, ProgramBehaves (Csem.semantics p) beh → spec beh

/-- `Complements.asm_program_satisfies_spec`. -/
def asm_program_satisfies_spec [ExternalCalls] (p : Asm.program)
    (spec : specification) : Prop :=
  ∀ beh, ProgramBehaves (Asm.semantics p) beh → spec beh

/-- `Complements.safety_enforcing_specification`: a specification that
    excludes ``going wrong'' behaviors. -/
def safety_enforcing_specification (spec : specification) : Prop :=
  ∀ beh, spec beh → not_wrong beh

/-- `Complements.c_program_has_initial_trace`. -/
def c_program_has_initial_trace [ExternalCalls] (p : Csyntax.program)
    (t : Trace) : Prop :=
  ∀ beh, ProgramBehaves (Csem.semantics p) beh → behavior_prefix t beh

/-- `Complements.asm_program_has_initial_trace`. -/
def asm_program_has_initial_trace [ExternalCalls] (p : Asm.program)
    (t : Trace) : Prop :=
  ∀ beh, ProgramBehaves (Asm.semantics p) beh → behavior_prefix t beh

/-- Shared endgame of the four ``property preservation'' corollaries: a
    source behavior `beh'` improving to `beh` is either `beh` itself, or
    goes wrong on a prefix of `beh`. -/
private theorem improves_cases {beh beh' : ProgramBehavior}
    (himp : behavior_improves beh' beh) :
    beh' = beh ∨ ∃ t b, beh' = .GoesWrong t ∧ beh = behavior_app t b := by
  rcases himp with heq | ⟨t, hwrong, b, heqb⟩
  · exact Or.inl heq
  · exact Or.inr ⟨t, b, hwrong, heqb⟩

section Specifications

variable [ExternalCalls] [Compiler.CompilerPrinters] [CompilerOptions]
  [SimplExpr.FreshIdentOracle] [SelectOp.SymbolRelocationOracle]
  [Selection.IfConversionHeuristic] [RTLgen.BranchPredictionOracle]
  [Inlining.InliningOracle] [Linearize.EnumerationOracle]
  [Allocation.RegallocOracle]

/-- `Complements.transf_c_program_preserves_spec`: CompCert compilation
    preserves safety-enforcing specifications. -/
theorem transf_c_program_preserves_spec (p : Csyntax.program)
    (tp : Asm.program) [Cstrategy.StrategyDecisions (Csem.globalenv p)]
    (spec : specification)
    (htrans : Compiler.transf_c_program p = .ok tp)
    (hses : safety_enforcing_specification spec)
    (hcsat : c_program_satisfies_spec p spec) :
    asm_program_satisfies_spec tp spec := by
  intro beh hbeh
  rcases transf_c_program_preservation p tp htrans hbeh with
    ⟨beh', hcexec, himp⟩
  have hspec := hcsat beh' hcexec
  rcases improves_cases himp with heq | ⟨t, b, hwrong, _⟩
  · exact heq ▸ hspec
  · rw [hwrong] at hspec
    have hnw : not_wrong (ProgramBehavior.GoesWrong t) := hses _ hspec
    simp [not_wrong] at hnw

/-- `Complements.transf_c_program_preserves_initial_trace`: the ``initial
    trace'' liveness property is preserved by compilation. -/
theorem transf_c_program_preserves_initial_trace (p : Csyntax.program)
    (tp : Asm.program) [Cstrategy.StrategyDecisions (Csem.globalenv p)]
    (t : Trace) (htrans : Compiler.transf_c_program p = .ok tp)
    (hctrace : c_program_has_initial_trace p t) :
    asm_program_has_initial_trace tp t := by
  intro beh hbeh
  rcases transf_c_program_preservation p tp htrans hbeh with
    ⟨beh', hcexec, himp⟩
  have hpref := hctrace beh' hcexec
  rcases improves_cases himp with heq | ⟨t', b, hwrong, heqb⟩
  · exact heq ▸ hpref
  · rcases hpref with ⟨beh₁', heq'⟩
    rw [heq'] at hwrong
    cases beh₁' with
    | Terminates _ _ => simp [behavior_app] at hwrong
    | Diverges _ => simp [behavior_app] at hwrong
    | Reacts _ => simp [behavior_app] at hwrong
    | GoesWrong t₀ =>
      simp only [behavior_app, ProgramBehavior.GoesWrong.injEq] at hwrong
      subst hwrong
      exact ⟨behavior_app t₀ b, heqb.trans (behavior_app_assoc t t₀ b)⟩

end Specifications

/-! ## Extension to separate compilation

    CompCert's `SEPARATE_COMPILATION` section.  Coq defines `asm_program`
    as `proj1_sig compiled_linking_succeeds`; here the linked assembly
    program and its defining equation are taken as parameters, which is
    equivalent and avoids a `Type`-valued choice. -/

section SeparateCompilation

variable [ExternalCalls] [Compiler.CompilerPrinters] [CompilerOptions]
  [SimplExpr.FreshIdentOracle] [SelectOp.SymbolRelocationOracle]
  [Selection.IfConversionHeuristic] [RTLgen.BranchPredictionOracle]
  [Inlining.InliningOracle] [Linearize.EnumerationOracle]
  [Allocation.RegallocOracle]

/-- `Complements.compiled_linking_succeeds`: linking the assembly units
    obtained by separate compilation succeeds. -/
theorem compiled_linking_succeeds (c_units : NList Csyntax.program)
    (asm_units : NList Asm.program) (c_program : Csyntax.program)
    [Cstrategy.StrategyDecisions (Csem.globalenv c_program)]
    (hsep : NListForall2
      (fun cu tcu => Compiler.transf_c_program cu = .ok tcu) c_units asm_units)
    (hlink : link_list c_units = some c_program) :
    ∃ asm_program, link_list asm_units = some asm_program := by
  rcases Compiler.separate_transf_c_program_correct c_units asm_units
    c_program hsep hlink with ⟨a, hA, _⟩
  exact ⟨a, hA⟩

/-- `Complements.separate_transf_c_program_preservation`: every behavior of
    the linked assembly program improves upon a behavior of the linked C
    program. -/
theorem separate_transf_c_program_preservation
    (c_units : NList Csyntax.program) (asm_units : NList Asm.program)
    (c_program : Csyntax.program) (asm_program : Asm.program)
    [Cstrategy.StrategyDecisions (Csem.globalenv c_program)]
    (hsep : NListForall2
      (fun cu tcu => Compiler.transf_c_program cu = .ok tcu) c_units asm_units)
    (hlink : link_list c_units = some c_program)
    (hasm : link_list asm_units = some asm_program)
    {beh : ProgramBehavior}
    (hbeh : ProgramBehaves (Asm.semantics asm_program) beh) :
    ∃ beh', ProgramBehaves (Csem.semantics c_program) beh' ∧
      behavior_improves beh' beh := by
  rcases Compiler.separate_transf_c_program_correct c_units asm_units
    c_program hsep hlink with ⟨a, hA, hsim⟩
  have heq : a = asm_program := Option.some.inj (hA.symm.trans hasm)
  subst heq
  exact backward_simulation_behavior_improves hsim hbeh

/-- `Complements.separate_transf_c_program_is_refinement`. -/
theorem separate_transf_c_program_is_refinement
    (c_units : NList Csyntax.program) (asm_units : NList Asm.program)
    (c_program : Csyntax.program) (asm_program : Asm.program)
    [Cstrategy.StrategyDecisions (Csem.globalenv c_program)]
    (hsep : NListForall2
      (fun cu tcu => Compiler.transf_c_program cu = .ok tcu) c_units asm_units)
    (hlink : link_list c_units = some c_program)
    (hasm : link_list asm_units = some asm_program)
    (hsafe : ∀ beh, ProgramBehaves (Csem.semantics c_program) beh →
      not_wrong beh)
    {beh : ProgramBehavior}
    (hbeh : ProgramBehaves (Asm.semantics asm_program) beh) :
    ProgramBehaves (Csem.semantics c_program) beh := by
  rcases separate_transf_c_program_preservation c_units asm_units c_program
    asm_program hsep hlink hasm hbeh with ⟨beh', hcexec, himp⟩
  rcases improves_cases himp with heq | ⟨t, b, hwrong, _⟩
  · exact heq ▸ hcexec
  · have hnw := hsafe beh' hcexec
    rw [hwrong] at hnw
    simp [not_wrong] at hnw

/-- `Complements.separate_transf_c_program_preserves_spec`. -/
theorem separate_transf_c_program_preserves_spec
    (c_units : NList Csyntax.program) (asm_units : NList Asm.program)
    (c_program : Csyntax.program) (asm_program : Asm.program)
    [Cstrategy.StrategyDecisions (Csem.globalenv c_program)]
    (spec : specification)
    (hsep : NListForall2
      (fun cu tcu => Compiler.transf_c_program cu = .ok tcu) c_units asm_units)
    (hlink : link_list c_units = some c_program)
    (hasm : link_list asm_units = some asm_program)
    (hses : safety_enforcing_specification spec)
    (hcsat : c_program_satisfies_spec c_program spec) :
    asm_program_satisfies_spec asm_program spec := by
  intro beh hbeh
  rcases separate_transf_c_program_preservation c_units asm_units c_program
    asm_program hsep hlink hasm hbeh with ⟨beh', hcexec, himp⟩
  have hspec := hcsat beh' hcexec
  rcases improves_cases himp with heq | ⟨t, b, hwrong, _⟩
  · exact heq ▸ hspec
  · rw [hwrong] at hspec
    have hnw : not_wrong (ProgramBehavior.GoesWrong t) := hses _ hspec
    simp [not_wrong] at hnw

/-- `Complements.separate_transf_c_program_preserves_initial_trace`. -/
theorem separate_transf_c_program_preserves_initial_trace
    (c_units : NList Csyntax.program) (asm_units : NList Asm.program)
    (c_program : Csyntax.program) (asm_program : Asm.program)
    [Cstrategy.StrategyDecisions (Csem.globalenv c_program)]
    (t : Trace)
    (hsep : NListForall2
      (fun cu tcu => Compiler.transf_c_program cu = .ok tcu) c_units asm_units)
    (hlink : link_list c_units = some c_program)
    (hasm : link_list asm_units = some asm_program)
    (hctrace : c_program_has_initial_trace c_program t) :
    asm_program_has_initial_trace asm_program t := by
  intro beh hbeh
  rcases separate_transf_c_program_preservation c_units asm_units c_program
    asm_program hsep hlink hasm hbeh with ⟨beh', hcexec, himp⟩
  have hpref := hctrace beh' hcexec
  rcases improves_cases himp with heq | ⟨t', b, hwrong, heqb⟩
  · exact heq ▸ hpref
  · rcases hpref with ⟨beh₁', heq'⟩
    rw [heq'] at hwrong
    cases beh₁' with
    | Terminates _ _ => simp [behavior_app] at hwrong
    | Diverges _ => simp [behavior_app] at hwrong
    | Reacts _ => simp [behavior_app] at hwrong
    | GoesWrong t₀ =>
      simp only [behavior_app, ProgramBehavior.GoesWrong.injEq] at hwrong
      subst hwrong
      exact ⟨behavior_app t₀ b, heqb.trans (behavior_app_assoc t t₀ b)⟩

end SeparateCompilation

end Complements
end LCC
