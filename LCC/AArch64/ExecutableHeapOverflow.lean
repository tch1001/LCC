/-
  Programs that call `malloc` and `free`, with any stack.

  `executable_heap` wants a stack that is large enough, `executable_overflow`
  has no heap. Here nothing is assumed about the stack or the arena. Each
  behavior of the process is one of the C program, up to undefined behavior,
  or the process has done the beginning of such a behavior and faults: it
  needs memory just below its stack (`Overflows`), or `malloc` has no memory
  left (`HeapFull`). See `executable_heap_overflow`.
-/
import LCC.AArch64.ExecutableHeap

namespace LCC.AArch64.Executable
open Smallstep Target Machine Expand Follow

attribute [local instance] SystemCalls.externalCalls Complements.strategyDecisions Elf.caller undefinedOrigin

variable {f : ByteArray} {size N : Nat} {s : MState}
variable [abi : ABI] [CompilerOptions] [SimplExpr.FreshIdentOracle]
  [Selection.IfConversionHeuristic] [RTLgen.BranchPredictionOracle] [Inlining.InliningOracle]
  [Linearize.EnumerationOracle] [Allocation.RegallocOracle]
variable {syms : Asmgen.Symbols} {G : Nat} {p : Csyntax.program} {q : Linear.program} {check : Bool}

omit [CompilerOptions] [SimplExpr.FreshIdentOracle] [Selection.IfConversionHeuristic] [RTLgen.BranchPredictionOracle]
  [Inlining.InliningOracle] [Linearize.EnumerationOracle] [Allocation.RegallocOracle] in
/-- The file is the same for each size of the stack. -/
theorem heap_resize (h : ofLinearHeap syms size q check = .ok f) (al : N % 16 = 0) (started : Elf.Started f N s) :
    ofLinearHeap syms N q false = .ok f := by
  obtain ⟨xp, r, compiled, only, written⟩ := ofLinearHeap_ok.mp h
  obtain ⟨s', -, -, -, -, launch⟩ := Elf.started_launch written started
  have := launch.room
  exact ofLinearHeap_ok.mpr ⟨xp, r.resize N, MachineBackend.compile_resize compiled al (by omega), only, written⟩

/-- The process and the Mach program. -/
theorem heap_mach (h : ofLinearHeap syms size q check = .ok f) (free : linearMargin abi.kind q = some G)
    (room : N + G ≤ size) (started : Elf.Started f size s) (symbols : Senv.T) :
    ∃ mp, Stacking.transf_program (abi := ⟨abi.kind⟩) q = .ok mp ∧
      ∀ b, ProgramBehaves (running (Elf.zones f N s.sp) symbols s) b →
        ∃ b', ProgramBehaves (ending (mach abi.kind syms mp)) b' ∧
          Cut (Elf.zones f N s.sp) symbols s (Exhausted f N size s.sp) b b' := by
  -- the parts of the compiler
  obtain ⟨xp, r, h, only, written⟩ := ofLinearHeap_ok.mp h
  obtain ⟨code, al, small, -, loads⟩ := MachineBackend.compile_parts h
  obtain ⟨mp, tp, stacked, generated, cover, expanded⟩ := ExpandedBackend.compile_inv code
  have link := linked generated expanded
  have cover := ExpandedBackend.covered_functions generated cover
  obtain ⟨F, frames, enough⟩ := linearMargin_frames free stacked
  have bytes := show Expanded.libraryStack = 65536 from rfl
  have le : N ≤ size := by omega
  have above : BackwardSimulation (ending (limited abi.kind syms (size - Expanded.libraryStack) mp))
      (ending (counted abi.kind r.image.relocation size xp fun _ => True)) :=
    ending_backward (forward_to_backward_simulation _ _ (compose_forward_simulations
      (expand_limited r.image.relocation link cover al (Int.natCast_nonneg _) small) expanded_counted) limited_receptive counted_determinate) counted_exits
  refine ⟨mp, stacked, fun b hb => ?_⟩
  obtain ⟨b₃, long, cut⟩ := heap_counted (a := abi.kind) written started le loads only hb
  obtain ⟨b₄, short, improves⟩ := backward_simulation_behavior_improves above long
  have cut := cut.improves improves
  rcases limited_behaves short with enough | ⟨s₀, t, w, t', w', rfl, init, run, step, over⟩
  · exact ⟨b₄, enough, cut⟩
  · have quiet := ending_quiet run
    have touch : ∀ w, (mach abi.kind syms mp).Star s₀ t w → N + F < usage abi.kind mp w → ∃ t₁ t₂ u, t = t₁ ** t₂ ∧
        (running (Elf.zones f N s.sp) symbols s).Star s t₁ u ∧ Exhausted f N size s.sp u := by
      intro w run over
      have used : usage abi.kind mp s₀ = 0 := by cases init; rfl
      obtain ⟨rs, m, stk, begins, sp₁, m₁⟩ := Expand.matches_initial (N := size) link init
      obtain ⟨s', first, matched⟩ := heap_start written started le loads
      obtain ⟨K, _, _, stk', e, sp₂, place, m₂⟩ := matched _ begins
      cases e
      cases sp₁.symm.trans sp₂
      rcases touches_run r.image.relocation link cover al (Int.natCast_nonneg _) small frames (Int.natCast_nonneg _) (g := size - N)
        (by omega) run m₁ (by omega) with ⟨low, -⟩ | ⟨t₁, t₂, u, x, rfl, run₁, storing, x0, xg⟩
      · omega
      rcases heap_reaches written started le (load_stub loads) only m₂ first run₁ (fun e he => quiet e (List.mem_append_left _ he)) with
        ⟨v, n, goes, h'⟩ | ⟨t₃, t₄, v, rfl, goes, bad⟩
      · obtain ⟨A, kept, m₃, -⟩ := h'.matched
        exact ⟨t₁, t₂, v, rfl, goes, .inl (storing_overflows (zones := (r.zones size s.sp).withHeap n) started (below written started)
          (fun x h => (heap_meet written started (Nat.le_refl size)).le.executable x h) (m₃.imp (K' := Extends K) fun _ e => e ▸ kept) storing place x0 (by omega))⟩
      · exact ⟨t₃, t₄ ** t₂, v, Eapp_assoc _ _ _, goes, bad⟩
    obtain ⟨t₁, t₂, u, rfl, goes, bad⟩ : ∃ t₁ t₂ u, t = t₁ ** t₂ ∧
        (running (Elf.zones f N s.sp) symbols s).Star s t₁ u ∧ Exhausted f N size s.sp u := by
      by_cases already : N + F < usage abi.kind mp w
      · exact touch w (star_ending run) already
      · rcases usage_step frames step with h | ⟨-, rfl, -⟩
        · omega
        · exact touch w' (star_right _ (star_ending run) step (E0_right _).symm) (by omega)
    have wrong := cut.stop (fun _ h => h.faults) (running_behaves hb) goes bad.faults ⟨.GoesWrong t₂, rfl⟩
    obtain ⟨b₅, h₅⟩ := state_behaves_exists (L := ending (mach abi.kind syms mp)) w
    exact ⟨_, .program_runs (L := ending (mach abi.kind syms mp)) s₀ _ init (state_behaves_app (ending (mach abi.kind syms mp)) run h₅),
      .inr ⟨t₁, u, wrong, ⟨_, behavior_app_assoc _ _ _⟩, goes, bad⟩⟩

theorem linear_heap_overflow (source : ForwardSimulation (Cstrategy.semantics p) (Linear.semantics (abi := ⟨abi.kind⟩) q))
    (h : ofLinearHeap syms size q check = .ok f) (free : linearMargin abi.kind q = some G)
    (al : N % 16 = 0) (started : Elf.Started f (N + G) s) (symbols : Senv.T) {b : ProgramBehavior}
    (hb : ProgramBehaves (running (Elf.zones f N s.sp) symbols s) b) :
    ∃ b', ProgramBehaves (ending (Csem.semantics p)) b' ∧ Cut (Elf.zones f N s.sp) symbols s (Exhausted f N (N + G) s.sp) b b' := by
  obtain ⟨mp, stacked, all⟩ := heap_mach (heap_resize h (by have := linearMargin_aligned free; omega) started) free
    (Nat.le_refl _) started symbols
  have sim : BackwardSimulation (Csem.semantics p) (mach abi.kind syms mp) :=
    Compiler.c_backward p mach_determinate (compose_forward_simulations source (ExpandedBackend.stacking_correct syms stacked))
  obtain ⟨b₁, h₁, cut⟩ := all b hb
  obtain ⟨b₂, h₂, improves⟩ := backward_simulation_behavior_improves (ending_backward sim mach_exits) h₁
  exact ⟨b₂, h₂, cut.improves improves⟩

/-- **Programs with a heap and any stack.** The process has `N` bytes of
    stack, and there are `G` bytes below without segments of the file. Nothing
    is assumed about the memory that the program needs. Each behavior of the
    process is a behavior of the C program, up to undefined behavior of the
    program, or its beginning, up to a point at which the process faults since
    it needs more stack or since `malloc` has no memory left. The file may
    have been compiled for a stack of another size. -/
theorem executable_heap_overflow (h : transf_c_heap syms size p check = .ok f) (free : margin syms p = some G)
    (al : N % 16 = 0) (started : Elf.Started f (N + G) s) (symbols : Senv.T) {b : ProgramBehavior}
    (hb : ProgramBehaves (running (Elf.zones f N s.sp) symbols s) b) :
    ∃ b', ProgramBehaves (ending (Csem.semantics p)) b' ∧ Cut (Elf.zones f N s.sp) symbols s (Exhausted f N (N + G) s.sp) b b' := by
  obtain ⟨q, lowered, h⟩ := bind_ok.mp h
  exact linear_heap_overflow ((Compiler.lower_sound syms).forward lowered) h (margin_ok free lowered) al started symbols hb

/-- **The same for units that are compiled one by one.** -/
theorem units_heap_overflow {ps : NList Csyntax.program} (h : transf_c_units_heap syms size ps check = .ok f) (linked : link_list ps = some p)
    (free : unitsMargin syms ps = some G) (al : N % 16 = 0) (started : Elf.Started f (N + G) s) (symbols : Senv.T)
    {b : ProgramBehavior} (hb : ProgramBehaves (running (Elf.zones f N s.sp) symbols s) b) :
    ∃ b', ProgramBehaves (ending (Csem.semantics p)) b' ∧ Cut (Elf.zones f N s.sp) symbols s (Exhausted f N (N + G) s.sp) b b' := by
  obtain ⟨q, lowered, h, source⟩ := units_linear_heap h linked
  exact linear_heap_overflow source h (by simpa only [unitsMargin, lowered] using free) al started symbols hb

/-- If the program has no undefined behavior, the process does what the
    program does, or the beginning of it until its memory is used up. -/
theorem heap_overflow_defined (h : transf_c_heap syms size p check = .ok f) (free : margin syms p = some G)
    (al : N % 16 = 0) (started : Elf.Started f (N + G) s) (safe : Complements.Satisfies (Csem.semantics p) not_wrong)
    (symbols : Senv.T) {b : ProgramBehavior} (hb : ProgramBehaves (running (Elf.zones f N s.sp) symbols s) b) :
    ProgramBehaves (ending (Csem.semantics p)) b ∨ ∃ b' t u, ProgramBehaves (ending (Csem.semantics p)) b' ∧ behavior_prefix t b' ∧
      b = .GoesWrong t ∧ (running (Elf.zones f N s.sp) symbols s).Star s t u ∧ Exhausted f N (N + G) s.sp u := by
  obtain ⟨b', source, (rfl | ⟨t, rfl, -⟩) | ⟨t, u, e, begins, run, bad⟩⟩ := executable_heap_overflow h free al started symbols hb
  · exact .inl source
  · exact (csem_safe safe _ source).elim
  · exact .inr ⟨b', t, u, source, begins, e, run, bad⟩

end LCC.AArch64.Executable
