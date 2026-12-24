/- The theorems of Compiler and ExpandedCompiler for the executable compiler.
   They hold for every oracle, so for those that Pipeline takes from the
   options and from the tables of C2C. -/
import LCC.AArch64.Complements
import LCC.AArch64.Pipeline

namespace LCC.AArch64.Pipeline
open Smallstep Target Complements

variable {o : Options} {s : Source} {N : Int} {p q : Asm.Program}

/-- The expanded program with the checks that its proof needs: every builtin
    function is covered and `N` bytes of stack are enough. -/
def expanded (o : Options) (s : Source) (N : Int) : Except String Asm.Program :=
  withOracles o s fun syms p => ExpandedCompiler.transf_c_program syms N p

/-- The same without a bound for the stack. -/
def unbounded (o : Options) (s : Source) : Except String Asm.Program :=
  withOracles o s ExpandedCompiler.compile

/-- No execution of the unit before Stacking uses more than `N` bytes of
    stack. -/
def FitsStack [Caller] [ExternalCalls] (o : Options) (s : Source) (N : Int) : Prop :=
  ∀ linear, withOracles o s Compiler.lower = .ok linear →
    ExpandedBackend.FitsStack o.abi (symbols o s) N linear

section
variable {T U : Type}
  {stage : [ABI] → [CompilerOptions] → [SimplExpr.FreshIdentOracle] →
    [Selection.IfConversionHeuristic] → [Inlining.InliningOracle] →
    [Allocation.RegallocOracle] → Asmgen.Symbols → Csyntax.program → Res T}
  {stage' : [ABI] → [CompilerOptions] → [SimplExpr.FreshIdentOracle] →
    [Selection.IfConversionHeuristic] → [Inlining.InliningOracle] →
    [Allocation.RegallocOracle] → Asmgen.Symbols → Csyntax.program → Res U}

/-- What holds for all oracles holds for those of the unit. -/
theorem withOracles_inv {t : T} {P : Prop} (h : withOracles o s stage = .ok t)
    (step : ∀ (_ : CompilerOptions) (_ : SimplExpr.FreshIdentOracle)
      (_ : Selection.IfConversionHeuristic) (_ : Inlining.InliningOracle)
      (_ : Allocation.RegallocOracle),
      @stage ⟨o.abi⟩ _ _ _ _ _ (symbols o s) s.program = .ok t → P) : P := by
  unfold withOracles at h
  split at h
  · rename_i ok
    cases h
    exact step _ _ _ _ _ ok
  · contradiction

/-- The same, where `step` may use that another stage has the same oracles. -/
theorem withOracles_both {t : T} {P : Prop} (h : withOracles o s stage = .ok t)
    (step : ∀ (_ : CompilerOptions) (_ : SimplExpr.FreshIdentOracle)
      (_ : Selection.IfConversionHeuristic) (_ : Inlining.InliningOracle)
      (_ : Allocation.RegallocOracle),
      @stage ⟨o.abi⟩ _ _ _ _ _ (symbols o s) s.program = .ok t →
      (∀ u, @stage' ⟨o.abi⟩ _ _ _ _ _ (symbols o s) s.program = .ok u →
        withOracles o s stage' = .ok u) → P) : P := by
  unfold withOracles at h
  split at h
  · rename_i ok
    cases h
    refine step _ _ _ _ _ ok fun u hu => ?_
    unfold withOracles
    simp only [hu]
  · contradiction

theorem withOracles_map {t : T} {P : U → Prop} (h : withOracles o s stage = .ok t)
    (step : ∀ (_ : CompilerOptions) (_ : SimplExpr.FreshIdentOracle)
      (_ : Selection.IfConversionHeuristic) (_ : Inlining.InliningOracle)
      (_ : Allocation.RegallocOracle),
      @stage ⟨o.abi⟩ _ _ _ _ _ (symbols o s) s.program = .ok t →
      ∃ u, @stage' ⟨o.abi⟩ _ _ _ _ _ (symbols o s) s.program = .ok u ∧ P u) :
    ∃ u, withOracles o s stage' = .ok u ∧ P u := by
  unfold withOracles at h ⊢
  split at h
  · rename_i ok
    cases h
    obtain ⟨u, hu, prop⟩ := step _ _ _ _ _ ok
    exact ⟨u, by simp only [hu], prop⟩
  · contradiction

end

/-- The checks only refuse programs: the expansion is that of the program
    before them. -/
theorem expanded_inv (h : expanded o s N = .ok q) :
    ∃ p, compile o s = .ok p ∧ Expand.expand_program o.abi p = .ok q := by
  refine withOracles_map h fun _ _ _ _ _ ok => ?_
  obtain ⟨linear, lowered, ok⟩ := bind_ok.mp ok
  unfold ExpandedBackend.compileBounded at ok
  split at ok <;> try contradiction
  unfold ExpandedBackend.compile at ok
  obtain ⟨p, compiled, ok⟩ := bind_ok.mp ok
  unfold ExpandedBackend.expand at ok
  split at ok
  · exact ⟨p, bind_ok.mpr ⟨linear, lowered, compiled⟩, ok⟩
  · contradiction

theorem unbounded_inv (h : unbounded o s = .ok q) :
    ∃ p, compile o s = .ok p ∧ Expand.expand_program o.abi p = .ok q := by
  refine withOracles_map h fun _ _ _ _ _ ok => ?_
  obtain ⟨linear, lowered, ok⟩ := bind_ok.mp ok
  unfold ExpandedBackend.compile at ok
  obtain ⟨p, compiled, ok⟩ := bind_ok.mp ok
  unfold ExpandedBackend.expand at ok
  split at ok
  · exact ⟨p, bind_ok.mpr ⟨linear, lowered, compiled⟩, ok⟩
  · contradiction

/-- The printed text is that of the expanded program. -/
theorem expanded_text (compiled : compile o s = .ok p) (ok : Expand.expand_program o.abi p = .ok q) :
    assembly o s = match PrintAsm.print_program (printer o s) q with
      | .ok text => Except.ok text
      | .error m => Except.error (message s.atoms m) := by
  have : PrintAsm.emit (printer o s) p = PrintAsm.print_program (printer o s) q := by
    change (Expand.expand_program o.abi p).bind _ = _
    rw [ok]
    rfl
  unfold assembly
  rw [compiled]
  change (match PrintAsm.emit (printer o s) p with
    | .ok text => Except.ok text
    | .error m => Except.error (message s.atoms m)) = _
  rw [this]

theorem expanded_assembly (h : expanded o s N = .ok q) :
    assembly o s = match PrintAsm.print_program (printer o s) q with
      | .ok text => Except.ok text
      | .error m => Except.error (message s.atoms m) :=
  let ⟨_, compiled, ok⟩ := expanded_inv h
  expanded_text compiled ok

variable [ExternalCalls] (rel : Asm.Relocation)

theorem compile_refines (h : compile o s = .ok p) :
    Refines (Csem.semantics s.program) (Asm.semantics o.abi rel p) :=
  withOracles_inv h fun _ _ _ _ _ ok =>
    Complements.transf_c_program (abi := ⟨o.abi⟩) rel s.program p ok

theorem expanded_refines [Caller] (h : expanded o s N = .ok q) :
    Refines (Csem.semantics s.program) (Expanded.semantics o.abi rel N q) :=
  withOracles_inv h fun _ _ _ _ _ ok =>
    Complements.transf_c_program_expanded (abi := ⟨o.abi⟩) rel s.program q ok

attribute [local instance] strategyDecisions in
/-- For programs without a bound, such as recursive ones. -/
theorem unbounded_refines [Caller] (h : unbounded o s = .ok q) (al : N % 16 = 0) (pos : 0 ≤ N)
    (small : N ≤ POfs.max_unsigned) (fits : FitsStack o s N) :
    Refines (Csem.semantics s.program) (Expanded.semantics o.abi rel N q) :=
  withOracles_both (stage' := Compiler.lower) h fun _ _ _ _ _ ok same =>
    .of_backward (ExpandedCompiler.compile_correct (abi := ⟨o.abi⟩) rel s.program q ok al pos small
      fun linear lowered => fits linear (same linear lowered))

end LCC.AArch64.Pipeline
