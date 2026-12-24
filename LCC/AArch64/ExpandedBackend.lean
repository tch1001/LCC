/-
  Verified AArch64 lowering from Linear to expanded assembly.

  `compile` accepts programs whose expansion is covered by the proof; it is
  correct for executions that fit in the stack. `compileBounded` also
  checks a static stack bound, which removes that premise.
-/
import LCC.AArch64.LinearBackend
import LCC.AArch64.StackBound

namespace LCC.AArch64.ExpandedBackend
open Smallstep Expand

/-- Is every instruction covered by the expansion proof? -/
def coveredProgram (p : Asm.Program) : Bool :=
  p.prog_defs.all fun
    | (_, .Gfun (.Internal f)) => f.fn_code.all covered
    | _ => true

def expand (a : Archi.AbiKind) (p : Asm.Program) : Res Asm.Program :=
  if coveredProgram p then expand_program a p
  else .error (msg "AArch64 expansion: a builtin function has no expansion proof")

def compile (a : Archi.AbiKind) (syms : Asmgen.Symbols) (p : Linear.program) : Res Asm.Program := do
  expand a (← LinearBackend.compile a syms p)

/-- `N` bytes of stack are enough for the program that Stacking makes from `p`
    and a library function that it calls. -/
def bounded (a : Archi.AbiKind) (N : Int) (p : Linear.program) : Bool :=
  match Stacking.transf_program (abi := ⟨a⟩) p with
  | .ok mp => boundedStack a mp (N - Expanded.libraryStack)
  | .error _ => false

def compileBounded (a : Archi.AbiKind) (syms : Asmgen.Symbols) (N : Int) (p : Linear.program) :
    Res Asm.Program :=
  if N % 16 = 0 ∧ N ≤ POfs.max_unsigned ∧ bounded a N p then compile a syms p
  else .error (msg "AArch64: no static bound for the stack of this program")

attribute [local instance] undefinedOrigin

variable [Caller]

variable {a : Archi.AbiKind} {syms : Asmgen.Symbols} {N : Int} {p : Linear.program}
    {xp : Asm.Program}

omit [Caller] in
theorem compile_inv (translated : compile a syms p = .ok xp) :
    ∃ mp tp, Stacking.transf_program (abi := ⟨a⟩) p = .ok mp ∧ Asmgen.transf_program syms mp = .ok tp ∧
      coveredProgram tp = true ∧ expand_program a tp = .ok xp := by
  simp only [compile, Res.bind_def] at translated
  cases h : LinearBackend.compile a syms p <;> simp only [h, Res.bind] at translated
  · obtain ⟨mp, stacked, generated⟩ := LinearBackend.compile_inv h
    unfold expand at translated
    split at translated
    · exact ⟨mp, _, stacked, generated, by assumption, translated⟩
    · contradiction
  · contradiction

omit [Caller] in
theorem covered_functions {mp : Mach.program} {tp : Asm.Program}
    (generated : Asmgen.transf_program syms mp = .ok tp) (cover : coveredProgram tp = true) :
    ∀ fb f tf, LCC.Genv.find_funct_ptr (LCC.Genv.globalenv mp) fb = some (.Internal f) →
      Asmgen.transf_function syms f = .ok tf → ∀ i ∈ tf.fn_code, covered i = true := by
  intro fb f tf fn trf
  obtain ⟨tf', h, e⟩ := Asmgen.functions_translated (Asmgen.transf_program_match generated) fn
  simp only [Asmgen.transf_fundef, transf_partial_fundef, trf, Res.bind_def, Res.bind, Res.pure_def] at e
  cases e
  obtain ⟨id, mem⟩ := LCC.Genv.find_funct_ptr_inversion tp h
  exact List.all_eq_true.mp (List.all_eq_true.mp cover _ mem)

variable [ExternalCalls]

/-- Stacking for return addresses in expanded code. -/
theorem stacking_correct (syms : Asmgen.Symbols) {mp : Mach.program}
    (stacked : Stacking.transf_program (abi := ⟨a⟩) p = .ok mp) :
    ForwardSimulation (Linear.semantics (abi := ⟨a⟩) p) (mach a syms mp) := by
  letI : ABI := ⟨a⟩
  exact Stackingproof.transf_program_correct p mp (Stackingproof.transf_program_match stacked)
    (return_address syms a) (fun _ _ _ _ h => return_address_exists' syms a h)

/-- In any execution of its Mach form the compiled program leaves
    `Expanded.libraryStack` of `N` bytes of stack to library functions. -/
def FitsStack (a : Archi.AbiKind) (syms : Asmgen.Symbols) (N : Int) (p : Linear.program) : Prop :=
  ∀ mp, Stacking.transf_program (abi := ⟨a⟩) p = .ok mp → Fits a syms (N - Expanded.libraryStack) mp

theorem compile_forward (rel : Asm.Relocation) (translated : compile a syms p = .ok xp)
    (al : N % 16 = 0) (pos : 0 ≤ N) (small : N ≤ POfs.max_unsigned) (fits : FitsStack a syms N p) :
    ForwardSimulation (Linear.semantics (abi := ⟨a⟩) p) (Expanded.semantics a rel N xp) := by
  obtain ⟨mp, tp, stacked, generated, cover, expanded⟩ := compile_inv translated
  exact compose_forward_simulations (stacking_correct syms stacked)
    (compose_forward_simulations (limited_forward (fits mp stacked))
      (expand_limited rel (linked generated expanded) (covered_functions generated cover) al pos small))

theorem compile_backward (rel : Asm.Relocation) (translated : compile a syms p = .ok xp)
    (al : N % 16 = 0) (pos : 0 ≤ N) (small : N ≤ POfs.max_unsigned) (fits : FitsStack a syms N p) :
    BackwardSimulation (Linear.semantics (abi := ⟨a⟩) p) (Expanded.semantics a rel N xp) :=
  forward_to_backward_simulation _ _ (compile_forward rel translated al pos small fits)
    (Linear.semantics_receptive (abi := ⟨a⟩) p) (Expanded.semantics_determinate a rel N xp)

/-! ## Without premises on executions -/

theorem compileBounded_inv (h : compileBounded a syms N p = .ok xp) :
    compile a syms p = .ok xp ∧ N % 16 = 0 ∧ 0 ≤ N ∧ N ≤ POfs.max_unsigned ∧ FitsStack a syms N p := by
  unfold compileBounded at h
  split at h
  · rename_i ok
    obtain ⟨al, small, b⟩ := ok
    unfold bounded at b
    split at b
    · rename_i mp stacked
      have := boundedStack_nonneg b
      have := show 0 ≤ Expanded.libraryStack by decide
      refine ⟨h, al, by omega, small, fun mp' stacked' => ?_⟩
      cases stacked.symm.trans stacked'
      exact boundedStack_fits b
    · contradiction
  · contradiction

theorem bounded_forward (rel : Asm.Relocation) (translated : compileBounded a syms N p = .ok xp) :
    ForwardSimulation (Linear.semantics (abi := ⟨a⟩) p) (Expanded.semantics a rel N xp) := by
  obtain ⟨h, al, pos, small, fits⟩ := compileBounded_inv translated
  exact compile_forward rel h al pos small fits

theorem bounded_backward (rel : Asm.Relocation) (translated : compileBounded a syms N p = .ok xp) :
    BackwardSimulation (Linear.semantics (abi := ⟨a⟩) p) (Expanded.semantics a rel N xp) := by
  obtain ⟨h, al, pos, small, fits⟩ := compileBounded_inv translated
  exact compile_backward rel h al pos small fits

/-- Every behavior of the expanded program improves a behavior of the
    Linear program, which may be unsafe or run forever. -/
theorem behavior_improves (rel : Asm.Relocation) (translated : compileBounded a syms N p = .ok xp)
    {b : ProgramBehavior} (target : ProgramBehaves (Expanded.semantics a rel N xp) b) :
    ∃ b', ProgramBehaves (Linear.semantics (abi := ⟨a⟩) p) b' ∧ LCC.behavior_improves b' b :=
  backward_simulation_behavior_improves (bounded_backward rel translated) target

theorem same_behaviors (rel : Asm.Relocation) (translated : compileBounded a syms N p = .ok xp)
    (safe : ∀ b, ProgramBehaves (Linear.semantics (abi := ⟨a⟩) p) b → not_wrong b)
    (b : ProgramBehavior) :
    ProgramBehaves (Linear.semantics (abi := ⟨a⟩) p) b ↔
      ProgramBehaves (Expanded.semantics a rel N xp) b :=
  ⟨fun h => forward_simulation_same_safe_behavior (bounded_forward rel translated) h (safe b h),
   backward_simulation_same_safe_behavior (bounded_backward rel translated) safe⟩

end LCC.AArch64.ExpandedBackend
