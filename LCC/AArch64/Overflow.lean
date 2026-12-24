/-
  Executables with any stack.

  `Executable.executable_correct` wants a stack that is large enough for every
  execution. Here the stack has `N` bytes, for any `N`, and the process may
  need more, for example since the program is recursive. Then it faults before
  it does anything wrong (`executable_overflow`): each behavior of the process
  is one of the C program, up to undefined behavior, or the process has done
  the beginning of such a behavior and then used memory to which it has no
  rights.

  For this there has to be some room without segments below the stack, as
  Linux leaves it: `margin` computes how much, two times the largest frame and
  `Expanded.libraryStack`.

  The proof runs the program with a stack that includes the room, of which the
  process has only the upper part (`Machine.less_rights`). A program that
  needs still more stores the back link of some frame in the room
  (`Expand.touches_run`).
-/
import LCC.AArch64.Executable
import LCC.AArch64.ExpandOverflow

namespace LCC.AArch64.Executable
open Smallstep Target Machine Expand

/-! ## Frames -/

/-- The stack bytes of the largest function. -/
def largestFrame (a : Archi.AbiKind) (p : Mach.program) : Option Nat :=
  p.prog_defs.foldr (fun d n => match d.2 with
    | .Gfun (.Internal f) => if 0 ≤ f.fn_stacksize + extra a f.fn_sig then n.map (max (f.fn_stacksize + extra a f.fn_sig).toNat) else none
    | _ => n) (some 0)

theorem largestFrame_frames {a : Archi.AbiKind} {p : Mach.program} {F : Nat} (h : largestFrame a p = some F) : Frames a p F := by
  have all : ∀ id f, (id, .Gfun (.Internal f)) ∈ p.prog_defs →
      0 ≤ f.fn_stacksize + extra a f.fn_sig ∧ f.fn_stacksize + extra a f.fn_sig ≤ F := by
    unfold largestFrame at h
    generalize p.prog_defs = l at h
    intro id f mem
    induction l generalizing F with
    | nil => cases mem
    | cons d l ih =>
      rw [List.foldr_cons] at h
      rcases List.mem_cons.mp mem with rfl | mem
      · dsimp only at h
        split at h <;> try contradiction
        obtain ⟨n, -, rfl⟩ := Option.map_eq_some_iff.mp h
        omega
      · split at h
        · split at h <;> try contradiction
          obtain ⟨n, hn, rfl⟩ := Option.map_eq_some_iff.mp h
          have := ih hn mem
          omega
        · exact ih h mem
  intro fb
  unfold frameBytes
  split
  · rename_i f fn
    obtain ⟨id, mem⟩ := LCC.Genv.find_funct_ptr_inversion p fn
    exact all id f mem
  · omega

/-! ## Executions that need too much stack -/

section Mach
attribute [local instance] SystemCalls.externalCalls Elf.caller undefinedOrigin

variable {a : Archi.AbiKind} {syms : Asmgen.Symbols} {mp : Mach.program} {xp : Asm.Program}

/-- `exit` in Mach. -/
theorem mach_exits : PlainExit (mach a syms mp) := by
  intro s t s' h
  cases h with
  | exec_Mbuiltin _ _ _ _ _ ef _ _ _ _ _ _ _ _ ha hc hr => exact call_exits hc
  | exec_function_external _ _ _ _ _ _ ef _ _ _ fn ha hc hr => exact call_exits hc
  | _ => intro e he; cases he

/-- Up to a limit of the stack, the behaviors are those without a limit. -/
theorem limited_behaves {K : Int} {b : ProgramBehavior} (h : ProgramBehaves (ending (limited a syms K mp)) b) :
    ProgramBehaves (ending (mach a syms mp)) b ∨ ∃ s₀ t w t' w', b = .GoesWrong t ∧ Mach.InitialState mp s₀ ∧
      (ending (mach a syms mp)).Star s₀ t w ∧ (mach a syms mp).Step w t' w' ∧ K < usage a mp w' := by
  have sub : ∀ s t s', (ending (limited a syms K mp)).Step s t s' → (ending (mach a syms mp)).Step s t s' :=
    fun _ _ _ h => ⟨h.1.1, h.2⟩
  have last : ∀ s r, (ending (limited a syms K mp)).final_state s r → (ending (mach a syms mp)).final_state s r := by
    rintro s r (h | ⟨answer, s', h⟩)
    · exact .inl h
    · exact .inr ⟨answer, s', h.1⟩
  cases h with
  | program_goes_initially_wrong no => exact .inl (.program_goes_initially_wrong no)
  | program_runs s b init h =>
    have make : StateBehaves (ending (mach a syms mp)) s b → ProgramBehaves (ending (mach a syms mp)) b :=
      .program_runs (L := ending (mach a syms mp)) s _ init
    cases h with
    | state_terminates t u r run final =>
      exact .inl (make (.state_terminates (L := ending (mach a syms mp)) t u r (run.imp sub) (last _ _ final)))
    | state_diverges t u run silent =>
      exact .inl (make (.state_diverges (L := ending (mach a syms mp)) t u (run.imp sub) (forever_silent_imp sub silent)))
    | state_reacts T react =>
      exact .inl (make (.state_reacts (L := ending (mach a syms mp)) T (forever_reactive_imp sub react)))
    | state_goes_wrong t u run stuck unfinished =>
      by_cases over : ∃ t' u', (mach a syms mp).Step u t' u' ∧ K < usage a mp u'
      · obtain ⟨t', u', step, over⟩ := over
        exact .inr ⟨s, t, u, t', u', rfl, init, run.imp sub, step, over⟩
      · have fit : ∀ t' u', (mach a syms mp).Step u t' u' → usage a mp u' ≤ K := fun t' u' step =>
          Int.not_lt.mp fun h => over ⟨t', u', step, h⟩
        refine .inl (make (.state_goes_wrong (L := ending (mach a syms mp)) t u (run.imp sub)
          (fun t' u' step => stuck t' u' ⟨⟨step.1, fit _ _ step.1⟩, step.2⟩) fun r final => unfinished r ?_))
        rcases final with h | ⟨answer, u', h⟩
        · exact .inl h
        · exact .inr ⟨answer, u', h, fit _ _ h⟩

variable {f : ByteArray} {r : Loading} {size N : Nat} {F : Nat} {s : MState} {symbols : Senv.T}

/-- A process with `N` bytes of stack, and an execution that needs more: the
    process faults on the way. -/
theorem overflow_faults (link : Linked syms a mp xp)
    (cover : ∀ fb f tf, LCC.Genv.find_funct_ptr (LCC.Genv.globalenv mp) fb = some (.Internal f) →
      Asmgen.transf_function syms f = .ok tf → ∀ i ∈ tf.fn_code, covered i = true)
    (al : (size : Int) % 16 = 0) (small : (size : Int) ≤ POfs.max_unsigned) (frames : Frames a mp F)
    (room : N + 2 * F + Expanded.libraryStack ≤ size) (loads : load xp Elf.codeStart size Machine.stub = some r)
    (only : onlyStubs xp = true) (written : Elf.write r = some f) (started : Elf.Started f size s)
    {s₀ w : Mach.State} {t : Trace} (init : Mach.InitialState mp s₀) (run : (mach a syms mp).Star s₀ t w)
    (over : N + F < usage a mp w) (no : ∀ e ∈ t, isExit e = false) :
    ∃ t₁ t₂ v, t = t₁ ** t₂ ∧ (running (Elf.zones f N s.sp) symbols s).Star s t₁ v ∧ Faults (Elf.zones f N s.sp) v := by
  have lib := show 0 ≤ Expanded.libraryStack by decide
  obtain ⟨s', first, sp, -, -, launch⟩ := Elf.started_launch written started
  have library := stubs_faithful (load_stub loads) a (r.zones size s'.sp) size only
  have loaded := load_launch (lib := stubLibrary (r.zones size s'.sp) r) loads rfl launch
  obtain ⟨rs, m, stk, begins, sp₁, m₁⟩ := Expand.matches_initial (N := size) link init
  obtain ⟨K, _, _, stk', e, sp₂, place, m₂⟩ := Machine.matches_initial loaded begins
  cases e
  cases sp₁.symm.trans sp₂
  have zero : usage a mp s₀ = 0 := by cases init; rfl
  rcases touches_run r.image.relocation link cover al (Int.natCast_nonneg _) small frames (Int.natCast_nonneg _) (g := size - N)
    (by omega) run m₁ (by omega) with ⟨low, -⟩ | ⟨t₁, t₂, u, x, rfl, run₁, storing, x0, xg⟩
  · omega
  · obtain ⟨v, run₂, m₃⟩ := Machine.machine_star library run₁ ⟨_, E0, begins, .refl _⟩ m₂
    have rights : (r.zones size s'.sp).Le (Elf.zones f size s.sp) := sp ▸ Elf.written_zones written s'.sp
    have run₃ := library_star rights run₂
    have run₄ := running_star (symbols := symbols) (start := s) (.step first run₃ rfl)
      fun e he => no e (List.mem_append_left _ he)
    obtain ⟨t₃, t₄, v', e, run₅, fault⟩ := faults_before (zones := Elf.zones f N s.sp) run₄ fun allowed => by
      have own := m₃.storing storing place allowed
      obtain ⟨⟨e, he, -, segments⟩, -⟩ := started
      have top : (s'.sp - POfs.repr size + POfs.repr x).toNat = s.sp.toNat - size + x.toNat := by
        rw [sp]
        have := launch.room
        rw [sp] at this
        simp only [POfs.repr, I64.repr, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofInt]
        omega
      have := launch.room
      rw [sp] at this
      rcases own with ⟨e', he', g, hg, -, h₁, h₂⟩ | ⟨h₁, h₂⟩
      · cases he.symm.trans he'
        have := (segments g hg).1
        rw [top] at h₁ h₂
        omega
      · rw [top] at h₁ h₂
        omega
    exact ⟨t₃, t₄ ** t₂, v', by rw [show t₁ = t₃ ** t₄ from e, Eapp_assoc], run₅, fault⟩

end Mach

/-! ## The file -/

variable [abi : ABI] [CompilerOptions] [SimplExpr.FreshIdentOracle]
  [Selection.IfConversionHeuristic] [RTLgen.BranchPredictionOracle] [Inlining.InliningOracle]
  [Linearize.EnumerationOracle] [Allocation.RegallocOracle]

/-- How many bytes without segments the program needs below its stack. -/
def margin (syms : Asmgen.Symbols) (p : Csyntax.program) : Option Nat :=
  match Compiler.lower syms p with
  | .ok q => match Stacking.transf_program (abi := ⟨abi.kind⟩) q with
    | .ok mp => (largestFrame abi.kind mp).map fun F => (2 * F + 15) / 16 * 16 + 65536
    | .error _ => none
  | .error _ => none

theorem margin_frames {syms : Asmgen.Symbols} {p : Csyntax.program} {G : Nat} (h : margin syms p = some G) {q : Linear.program}
    {mp : Mach.program} (lowered : Compiler.lower syms p = .ok q) (stacked : Stacking.transf_program (abi := ⟨abi.kind⟩) q = .ok mp) :
    ∃ F : Nat, Frames abi.kind mp F ∧ 2 * F + 65536 ≤ G ∧ G % 16 = 0 := by
  simp only [margin, lowered, stacked] at h
  obtain ⟨F, hF, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨F, largestFrame_frames hF, by omega, by omega⟩

attribute [local instance] SystemCalls.externalCalls Complements.strategyDecisions Elf.caller undefinedOrigin

variable {syms : Asmgen.Symbols} {N size G : Nat} {p : Csyntax.program} {f : ByteArray} {check : Bool} {s : MState}

/-- The file is the same for each size of the stack. -/
theorem executable_resize (h : transf_c_executable syms size p check = .ok f) (al : N % 16 = 0) (started : Elf.Started f N s) :
    transf_c_executable syms N p false = .ok f := by
  obtain ⟨⟨xp, r⟩, compiled, h⟩ := bind_ok.mp h
  dsimp only at h
  split at h <;> try contradiction
  rename_i only
  split at h <;> cases h
  rename_i written
  obtain ⟨q, lowered, h⟩ := bind_ok.mp compiled
  obtain ⟨s', -, -, -, -, launch⟩ := Elf.started_launch written started
  have := launch.room
  refine bind_ok.mpr ⟨(xp, r.resize N), bind_ok.mpr ⟨q, lowered, MachineBackend.compile_resize h al (by omega)⟩, ?_⟩
  dsimp only
  rw [if_pos only, show Elf.write (r.resize N) = Elf.write r from rfl, written]

private theorem overflow_sized (h : transf_c_executable syms size p check = .ok f) (free : margin syms p = some G)
    (room : N + G ≤ size) (started : Elf.Started f size s) :
    ∃ symbols, ∀ b, ProgramBehaves (running (Elf.zones f N s.sp) symbols s) b →
      ∃ b', ProgramBehaves (ending (Csem.semantics p)) b' ∧ (behavior_improves b' b ∨
        ∃ t u, b = .GoesWrong t ∧ behavior_prefix t b' ∧
          (running (Elf.zones f N s.sp) symbols s).Star s t u ∧ Faults (Elf.zones f N s.sp) u) := by
  -- the parts of the compiler
  obtain ⟨⟨xp, r⟩, compiled, h⟩ := bind_ok.mp h
  dsimp only at h
  split at h <;> try contradiction
  rename_i only
  split at h <;> cases h
  rename_i written
  obtain ⟨q, lowered, h⟩ := bind_ok.mp compiled
  obtain ⟨code, al, small, -, loads⟩ := MachineBackend.compile_parts h
  obtain ⟨mp, tp, stacked, generated, cover, expanded⟩ := ExpandedBackend.compile_inv code
  have link := linked generated expanded
  have cover := ExpandedBackend.covered_functions generated cover
  obtain ⟨F, frames, enough, -⟩ := margin_frames free lowered stacked
  have bytes := show Expanded.libraryStack = 65536 from rfl
  obtain ⟨s', first, sp, ne, ne', launch⟩ := Elf.started_launch written started
  -- the simulations
  have source : BackwardSimulation (Csem.semantics p) (mach abi.kind syms mp) :=
    Compiler.c_backward p mach_determinate
      (compose_forward_simulations ((Compiler.lower_sound syms).forward lowered) (ExpandedBackend.stacking_correct syms stacked))
  have source := ending_backward source mach_exits
  have library := stubs_faithful (load_stub loads) abi.kind (r.zones size s'.sp) size only
  have rights : (r.zones size s'.sp).Le (Elf.zones f size s.sp) := sp ▸ Elf.written_zones written s'.sp
  have forward := process_forward r (LCC.Genv.to_senv (LCC.Genv.globalenv xp)) s' rights launch.outside
  have before := process_before first ne ne' (LCC.Genv.to_senv (LCC.Genv.globalenv xp))
  rw [← launch.link] at before
  have target : BackwardSimulation (limited abi.kind syms (size - Expanded.libraryStack) mp)
      (process (Elf.zones f size s.sp) (LCC.Genv.to_senv (LCC.Genv.globalenv xp)) s (s'.x 30)) :=
    forward_to_backward_simulation _ _
      (compose_forward_simulations (expand_limited r.image.relocation link cover al (Int.natCast_nonneg _) small)
        (compose_forward_simulations (Machine.machine_forward library (load_launch loads rfl launch))
          (compose_forward_simulations forward before)))
      limited_receptive (process_determinate _ _ _ _)
  rw [launch.link] at target
  have target := running_backward target fun _ _ => Elf.returned written started
  refine ⟨LCC.Genv.to_senv (LCC.Genv.globalenv xp), fun b hb => ?_⟩
  -- the process with all of the room
  have le : (Elf.zones f N s.sp).Le (Elf.zones f size s.sp) := by
    refine ⟨fun x h => h.imp_right fun ⟨h, h'⟩ => ⟨by omega, h'⟩, fun x h => h.imp_right fun ⟨h, h'⟩ => ⟨by omega, h'⟩, fun x h => h⟩
  obtain ⟨b₁, large, same⟩ := less_rights le hb
  obtain ⟨b₂, short, improves⟩ := backward_simulation_behavior_improves target large
  rcases limited_behaves short with enough | ⟨s₀, t, w, t', w', rfl, init, run, step, over⟩
  · -- the stack is enough, or the process faults before the end
    obtain ⟨b₃, c, improves'⟩ := backward_simulation_behavior_improves source enough
    have improves := behavior_improves_trans improves' improves
    refine ⟨b₃, c, ?_⟩
    rcases same with rfl | ⟨t, u, rfl, begins, run, fault⟩
    · exact .inl improves
    · rcases beginning improves begins with begins | ⟨t', u', wrong, e⟩
      · exact .inr ⟨t, u, rfl, begins, run, fault⟩
      · exact .inl (.inr ⟨t', wrong, .GoesWrong u', by rw [e]; rfl⟩)
  · -- an execution that needs too much
    have no : ∀ {t : Trace} {s w}, (ending (mach abi.kind syms mp)).Star s t w → ∀ e ∈ t, isExit e = false := by
      intro t s w run
      induction run with
      | refl => intro e he; cases he
      | step h _ e ih =>
        subst e
        intro e he
        rcases List.mem_append.mp he with he | he
        · exact h.2 e he
        · exact ih e he
    have touch := fun w (run : (mach abi.kind syms mp).Star s₀ t w) (over : N + F < usage abi.kind mp w) =>
      overflow_faults (symbols := LCC.Genv.to_senv (LCC.Genv.globalenv xp)) link cover al small frames (by omega) loads only written
        started init run over (no ‹_›)
    obtain ⟨t₁, t₂, v, rfl, run₁, fault⟩ : ∃ t₁ t₂ v, t = t₁ ** t₂ ∧
        (running (Elf.zones f N s.sp) (LCC.Genv.to_senv (LCC.Genv.globalenv xp)) s).Star s t₁ v ∧ Faults (Elf.zones f N s.sp) v := by
      by_cases already : N + F < usage abi.kind mp w
      · exact touch w (star_ending run) already
      · rcases usage_step frames step with h | ⟨-, rfl, -⟩
        · omega
        · exact touch w' (star_right _ (star_ending run) step (E0_right _).symm) (by omega)
    -- the process does no more than `t₁`
    have begins : behavior_prefix (t₁ ** t₂) b₁ := by
      rcases improves with rfl | ⟨_, e, h⟩
      · exact ⟨.GoesWrong E0, by simp [behavior_app]⟩
      · cases e; exact h
    obtain ⟨b₄, h₄⟩ := state_behaves_exists (L := ending (mach abi.kind syms mp)) w
    have long := state_behaves_app (ending (mach abi.kind syms mp)) run h₄
    obtain ⟨b₃, c, improves'⟩ := backward_simulation_behavior_improves source
      (.program_runs (L := ending (mach abi.kind syms mp)) s₀ _ init long)
    refine ⟨b₃, c, ?_⟩
    obtain ⟨t₃, u, rfl, begins', run₃, fault₃⟩ : ∃ t₃ u, b = .GoesWrong t₃ ∧ behavior_prefix t₃ (behavior_app (t₁ ** t₂) b₄) ∧
        (running (Elf.zones f N s.sp) (LCC.Genv.to_senv (LCC.Genv.globalenv xp)) s).Star s t₃ u ∧ Faults (Elf.zones f N s.sp) u := by
      have only : behavior_prefix t₁ b → b = .GoesWrong t₁ := by
        intro h
        cases hb with
        | program_goes_initially_wrong no => exact absurd rfl (no s)
        | program_runs _ _ init hb =>
          cases init
          exact stuck_only (running_determinate _ _ _) run₁ (fun _ _ step => fault.stuck step.1) (fun _ => fault.unfinished) hb h
      have mine : behavior_prefix t₁ (behavior_app (t₁ ** t₂) b₄) := ⟨_, behavior_app_assoc _ _ _⟩
      rcases same with rfl | ⟨t₃, u, rfl, begins₃, run₃, fault₃⟩
      · exact ⟨t₁, v, only (prefix_trans begins), mine, run₁, fault⟩
      · obtain ⟨b₅, e₅⟩ := prefix_trans begins
        obtain ⟨b₆, e₆⟩ := begins₃
        rcases prefixes (e₅.symm.trans e₆) with ⟨u', e⟩ | ⟨u', e⟩
        · refine ⟨t₃, u, rfl, ⟨behavior_app u' (behavior_app t₂ b₄), ?_⟩, run₃, fault₃⟩
          rw [e, show t₃ ++ u' = t₃ ** u' from rfl, behavior_app_assoc, behavior_app_assoc]
        · exact ⟨t₁, v, only ⟨.GoesWrong u', by rw [e]; rfl⟩, mine, run₁, fault⟩
    rcases beginning improves' begins' with begins | ⟨t', u', wrong, e⟩
    · exact .inr ⟨t₃, u, rfl, begins, run₃, fault₃⟩
    · exact .inl (.inr ⟨t', wrong, .GoesWrong u', by rw [e]; rfl⟩)

theorem margin_aligned (h : margin syms p = some G) : G % 16 = 0 := by
  unfold margin at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  obtain ⟨F, -, rfl⟩ := Option.map_eq_some_iff.mp h
  omega

/-- **Executables with any stack.** The process has `N` bytes of stack, and
    there are `G` bytes below without segments of the file. Nothing is assumed
    about the stack that the program needs. Each behavior of the process is a
    behavior of the C program, up to undefined behavior of the program, or its
    beginning, up to a point at which the process faults. The file may have
    been compiled for a stack of another size. -/
theorem executable_overflow (h : transf_c_executable syms size p check = .ok f) (free : margin syms p = some G)
    (al : N % 16 = 0) (started : Elf.Started f (N + G) s) :
    ∃ symbols, ∀ b, ProgramBehaves (running (Elf.zones f N s.sp) symbols s) b →
      ∃ b', ProgramBehaves (ending (Csem.semantics p)) b' ∧ (behavior_improves b' b ∨
        ∃ t u, b = .GoesWrong t ∧ behavior_prefix t b' ∧
          (running (Elf.zones f N s.sp) symbols s).Star s t u ∧ Faults (Elf.zones f N s.sp) u) :=
  overflow_sized (executable_resize h (by have := margin_aligned free; omega) started) free (Nat.le_refl _) started

/-- What the process has done so far is the beginning of an execution of the
    C program, or that execution has gone wrong before. -/
theorem overflow_run (h : transf_c_executable syms size p check = .ok f) (free : margin syms p = some G)
    (al : N % 16 = 0) (started : Elf.Started f (N + G) s) :
    ∃ symbols, ∀ t s', (running (Elf.zones f N s.sp) symbols s).Star s t s' →
      ∃ b, ProgramBehaves (ending (Csem.semantics p)) b ∧ (behavior_prefix t b ∨ ∃ t' u, b = .GoesWrong t' ∧ t = t' ++ u) := by
  obtain ⟨symbols, all⟩ := executable_overflow h free al started
  refine ⟨symbols, fun t s' run => ?_⟩
  obtain ⟨b, hb⟩ := state_behaves_exists (L := running (Elf.zones f N s.sp) symbols s) s'
  obtain ⟨b', source, improves | ⟨t', u, e, begins, -⟩⟩ := all _ (.program_runs (L := running (Elf.zones f N s.sp) symbols s) s _ rfl
    (state_behaves_app (running (Elf.zones f N s.sp) symbols s) run hb))
  · exact ⟨b', source, beginning improves ⟨b, rfl⟩⟩
  · obtain ⟨b₁, rfl⟩ := begins
    have : ∃ v, t' = t ** v := by
      cases b <;> cases e
      exact ⟨_, rfl⟩
    obtain ⟨v, rfl⟩ := this
    exact ⟨_, source, .inl ⟨_, behavior_app_assoc _ _ _⟩⟩

end LCC.AArch64.Executable
