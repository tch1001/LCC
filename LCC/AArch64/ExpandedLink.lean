/- Separate compilation down to expanded assembly. Expansion works on one
   function at a time, so it commutes with linking. The stack bound concerns
   the whole program and is checked, or assumed, after linking. -/
import LCC.AArch64.ExpandedCompiler

namespace LCC.AArch64.ExpandedBackend
open Smallstep Target

variable {a : Archi.AbiKind} {syms : Asmgen.Symbols}

/-- `expand` as a translation of single functions. -/
def expandCovered (a : Archi.AbiKind) (f : Asm.Function) : Res Asm.Function :=
  if f.fn_code.all Expand.covered then Expand.expand_function a f
  else .error (msg "AArch64 expansion: a builtin function has no expansion proof")

private abbrev Matched (f : Asm.Function → Res Asm.Function) (p q : Asm.Program) : Prop :=
  match_program (fun _ x y => transf_partial_fundef f x = .ok y) Eq p q

private theorem expandCovered_ok {f : Asm.Fundef} {tf : Asm.Fundef} :
    transf_partial_fundef (expandCovered a) f = .ok tf ↔
      (match f with | .Internal f => f.fn_code.all Expand.covered | _ => true) = true ∧
        transf_partial_fundef (Expand.expand_function a) f = .ok tf := by
  cases f with
  | External => simp [transf_partial_fundef]
  | Internal f =>
    by_cases h : f.fn_code.all Expand.covered = true
    · simp only [transf_partial_fundef, expandCovered, h, if_true, true_and]
    · simp only [transf_partial_fundef, expandCovered, h, if_false, Res.bind_def, Res.bind,
        false_and, reduceCtorEq, Bool.false_eq_true]

private theorem matched_covered {p : Asm.Program} {ds es : List (Ident × Globdef Asm.Fundef Unit)}
    (h : ListForall2 (match_ident_globdef
      (fun _ x y => transf_partial_fundef (expandCovered a) x = .ok y) Eq p) ds es) :
    (ds.all fun
      | (_, .Gfun (.Internal f)) => f.fn_code.all Expand.covered
      | _ => true) = true ∧
    ListForall2 (match_ident_globdef
      (fun _ x y => transf_partial_fundef (Expand.expand_function a) x = .ok y) Eq p) ds es := by
  induction h with
  | nil => exact ⟨rfl, .nil⟩
  | @cons d e ds es head _ ih =>
    rcases d with ⟨i, g⟩
    rcases e with ⟨i', g'⟩
    obtain ⟨name, head⟩ := head
    cases head with
    | @fun_def _ f _ order translated =>
      obtain ⟨cov, translated⟩ := expandCovered_ok.mp translated
      refine ⟨?_, .cons ⟨name, .fun_def order translated⟩ ih.2⟩
      rw [List.all_cons, Bool.and_eq_true]
      cases f <;> exact ⟨cov, ih.1⟩
    | var_def same => exact ⟨ih.1, .cons ⟨name, .var_def same⟩ ih.2⟩

private theorem covered_matched {p : Asm.Program} {ds es : List (Ident × Globdef Asm.Fundef Unit)}
    (h : ListForall2 (match_ident_globdef
      (fun _ x y => transf_partial_fundef (Expand.expand_function a) x = .ok y) Eq p) ds es)
    (cov : (ds.all fun
      | (_, .Gfun (.Internal f)) => f.fn_code.all Expand.covered
      | _ => true) = true) :
    ListForall2 (match_ident_globdef
      (fun _ x y => transf_partial_fundef (expandCovered a) x = .ok y) Eq p) ds es := by
  induction h with
  | nil => exact .nil
  | @cons d e ds es head _ ih =>
    rcases d with ⟨i, g⟩
    rcases e with ⟨i', g'⟩
    obtain ⟨name, head⟩ := head
    rw [List.all_cons, Bool.and_eq_true] at cov
    refine .cons ⟨name, ?_⟩ (ih cov.2)
    cases head with
    | @fun_def _ f _ order translated =>
      refine .fun_def order (expandCovered_ok.mpr ⟨?_, translated⟩)
      cases f
      · exact cov.1
      · rfl
    | var_def same => exact .var_def same

theorem expand_matched {p q : Asm.Program} :
    expand a p = .ok q ↔ Matched (expandCovered a) p q := by
  unfold expand
  constructor
  · intro h
    split at h
    · rename_i cov
      obtain ⟨defs, same⟩ := match_transform_partial_program (Expand.expand_fundef a) p q h
      exact ⟨covered_matched defs cov, same⟩
    · contradiction
  · intro ⟨defs, same⟩
    obtain ⟨cov, defs⟩ := matched_covered defs
    rw [if_pos (show coveredProgram p = true from cov)]
    exact matched_translation (Expand.expand_fundef a) ⟨defs, same⟩

/-- Compilation to expanded assembly commutes with linking. -/
instance link_compile (a : Archi.AbiKind) (syms : Asmgen.Symbols) :
    TransfLink (Graph (compile a syms)) where
  transf_link := by
    intro p₁ p₂ x₁ x₂ p linked h₁ h₂
    obtain ⟨t₁, g₁, e₁⟩ := bind_ok.mp h₁
    obtain ⟨t₂, g₂, e₂⟩ := bind_ok.mp h₂
    obtain ⟨t, lt, g⟩ := (LinearBackend.link_translation a syms).transf_link linked g₁ g₂
    obtain ⟨x, lx, e⟩ := (TransfPartialLink (V := Unit) (expandCovered a)).transf_link lt
      (expand_matched.mp e₁) (expand_matched.mp e₂)
    exact ⟨x, lx, bind_ok.mpr ⟨t, g, expand_matched.mpr e⟩⟩

end LCC.AArch64.ExpandedBackend

namespace LCC.AArch64.ExpandedCompiler
open Smallstep Target

variable [abi : ABI] [CompilerOptions] [SimplExpr.FreshIdentOracle]
  [Selection.IfConversionHeuristic] [RTLgen.BranchPredictionOracle] [Inlining.InliningOracle]
  [Linearize.EnumerationOracle] [Allocation.RegallocOracle] {syms : Asmgen.Symbols} {N : Int}

/-- `link_list` as a phase of the compiler. -/
def link {A : Type} [Linker A] (ps : NList A) : Res A :=
  match link_list ps with
  | some p => .ok p
  | none => .error (msg "the units do not link")

theorem link_ok {A : Type} [Linker A] {ps : NList A} {p : A} :
    link ps = .ok p ↔ link_list ps = some p := by
  unfold link
  split <;> simp_all

/-- The link of the units after the passes in front of Stacking. It serves
    only to check the stack bound. -/
def linkLinear (syms : Asmgen.Symbols) (ps : NList Csyntax.program) : Res Linear.program :=
  (compileUnits (Compiler.lower syms) ps).bind link

variable [Caller] [ExternalCalls] (rel : Asm.Relocation) {ps : NList Csyntax.program}
  {ts : NList Asm.Program} (p : Csyntax.program)

omit [Caller] in
theorem units_link (ok : compileUnits (compile syms) ps = .ok ts) (linked : link_list ps = some p) :
    ∃ q tp, linkLinear syms ps = .ok q ∧ link_list ts = some tp ∧
      ExpandedBackend.compile abi.kind syms q = .ok tp ∧
      ForwardSimulation (Cstrategy.semantics p) (Linear.semantics q) := by
  obtain ⟨qs, lowered, compiled⟩ := compileUnits_bind ok
  obtain ⟨q, lq, sim⟩ := (Compiler.lower_sound syms).separate_forward lowered linked
  obtain ⟨tp, lt, h⟩ := link_list_match _ (compileUnits_match compiled) lq
  exact ⟨q, tp, bind_ok.mpr ⟨qs, lowered, link_ok.mpr lq⟩, lt, h, sim⟩

variable [Cstrategy.StrategyDecisions (Csem.globalenv p)]

/-- C units compiled one by one to expanded assembly link, and every behavior
    of the result is one that the linked C program allows. The premise is that
    the executions of the linked program fit in the stack. -/
theorem separate_compile_correct (ok : compileUnits (compile syms) ps = .ok ts)
    (linked : link_list ps = some p) (al : N % 16 = 0) (pos : 0 ≤ N) (small : N ≤ POfs.max_unsigned)
    (fits : ∀ q, linkLinear syms ps = .ok q → ExpandedBackend.FitsStack abi.kind syms N q) :
    ∃ tp, link_list ts = some tp ∧
      BackwardSimulation (Csem.semantics p) (Expanded.semantics abi.kind rel N tp) := by
  obtain ⟨q, tp, lowered, lt, h, sim⟩ := units_link p ok linked
  exact ⟨tp, lt, Compiler.c_backward p (Expanded.semantics_determinate abi.kind rel N tp)
    (compose_forward_simulations sim
      (ExpandedBackend.compile_forward rel h al pos small (fits q lowered)))⟩

/-- Compile units one by one, link them, and check that `N` bytes of stack are
    enough for the linked program. -/
def transf_c_units (syms : Asmgen.Symbols) (N : Int) (ps : NList Csyntax.program) :
    Res Asm.Program :=
  (compileUnits (compile syms) ps).bind fun ts => (linkLinear syms ps).bind fun q =>
    (ExpandedBackend.compileBounded abi.kind syms N q).bind fun _ => link ts

/-- Separate compilation without a premise on executions. -/
theorem transf_c_units_correct {tp : Asm.Program} (ok : transf_c_units syms N ps = .ok tp)
    (linked : link_list ps = some p) :
    BackwardSimulation (Csem.semantics p) (Expanded.semantics abi.kind rel N tp) := by
  obtain ⟨ts, units, ok⟩ := bind_ok.mp ok
  obtain ⟨q, lowered, ok⟩ := bind_ok.mp ok
  obtain ⟨xp, bounded, ok⟩ := bind_ok.mp ok
  obtain ⟨q', tp', lowered', lt, h, sim⟩ := units_link p units linked
  cases lowered.symm.trans lowered'
  cases (link_ok.mp ok).symm.trans lt
  cases (ExpandedBackend.compileBounded_inv bounded).1.symm.trans h
  exact Compiler.c_backward p (Expanded.semantics_determinate abi.kind rel N tp)
    (compose_forward_simulations sim (ExpandedBackend.bounded_forward rel bounded))

end LCC.AArch64.ExpandedCompiler
