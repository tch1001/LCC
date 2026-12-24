/-
  Executables with any stack.

  `Executable.executable_correct` wants a stack that is large enough for every
  execution. Here the stack has `N` bytes, for any `N`, and the process may
  need more, for example since the program is recursive. Then it faults before
  it does anything wrong (`executable_overflow`): each behavior of the process
  is one of the C program, up to undefined behavior, or the process has done
  the beginning of such a behavior and is about to use an address in the `G`
  bytes just below its stack (`Overflows`). There it gets a signal and ends.

  For this there has to be some room without segments below the stack, as
  Linux leaves it: `margin` computes how much, two times the largest frame and
  `Expanded.libraryStack`.

  The proof runs the program with a stack that includes the room, of which the
  process has only the upper part (`Machine.less_rights`). A program that
  needs still more stores the back link of some frame in the room
  (`Expand.touches_run`). A program that needs only some of the room does the
  same in both stacks up to the first use of the room (`Follow`).
-/
import LCC.AArch64.Executable
import LCC.AArch64.ExpandOverflow
import LCC.AArch64.Follow

namespace LCC.AArch64.Executable
open Smallstep Target Machine Expand Follow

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

/-- The next instruction of the process needs memory that it does not have
    with `N` bytes of stack, and that it would have with `size` bytes. So it
    uses an address between `N` and `size` bytes below the first stack
    pointer `sp`. -/
def Overflows (f : ByteArray) (N size : Nat) (sp : Address) (u : MState) : Prop :=
  Allowed (Elf.zones f size sp) u ∧ ¬ Allowed (Elf.zones f N sp) u

/-- The rights that the program needs with `size` bytes of stack, in a process
    that has `N` bytes. -/
theorem written_meet (written : Elf.write r = some f) (started : Elf.Started f size s) (le : N ≤ size) {sp : Address} (same : sp = s.sp) :
    Meet (r.zones N sp) (r.zones size sp) (Elf.zones f N s.sp) := by
  subst same
  obtain ⟨⟨e, he, -, segments⟩, -⟩ := started
  have outside : ∀ {bit : Nat} {x : Address}, (∃ e, Elf.parse f = some e ∧ ∃ g ∈ e.segments, g.permits bit x) → x.toNat + size < s.sp.toNat := by
    rintro bit x ⟨e', he', g, hg, -, h₁, h₂⟩
    cases he.symm.trans he'
    have := (segments g hg).1
    omega
  refine ⟨⟨⟨?_, ?_, fun x h => h⟩, fun x h => h, ?_⟩, Elf.written_zones written _, ?_, ?_⟩
  · rintro x (h | h | ⟨h₁, h₂⟩)
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr ⟨by omega, h₂⟩)
  · rintro x (h | ⟨h₁, h₂⟩)
    · exact .inl h
    · exact .inr ⟨by omega, h₂⟩
  · rintro x (h | h)
    · exact .inr (.inl h)
    · exact .inr (.inr h)
  · rintro x (h | h | ⟨h₁, h₂⟩) own
    · exact .inl h
    · exact .inr (.inl h)
    · rcases own with own | own
      · have := outside own; omega
      · exact .inr (.inr own)
  · rintro x (h | ⟨h₁, h₂⟩) own
    · exact .inl h
    · rcases own with own | own
      · have := outside own; omega
      · exact .inr own

theorem started_less (started : Elf.Started f size s) (le : N ≤ size) : Elf.Started f N s := by
  obtain ⟨⟨e, he, pc, segments⟩, al⟩ := started
  exact ⟨⟨e, he, pc, fun g hg => ⟨by have := (segments g hg).1; omega, (segments g hg).2⟩⟩, al⟩

theorem below (written : Elf.write r = some f) (started : Elf.Started f size s) : size ≤ s.sp.toNat :=
  let ⟨_, _, sp, _, _, launch⟩ := Elf.started_launch written started
  sp ▸ Nat.le_trans (Nat.le_add_left _ _) launch.room

/-- The process at the start of the program, and the Mach program. -/
theorem started_joint (link : Linked syms a mp xp)
    (cover : ∀ fb f tf, LCC.Genv.find_funct_ptr (LCC.Genv.globalenv mp) fb = some (.Internal f) →
      Asmgen.transf_function syms f = .ok tf → ∀ i ∈ tf.fn_code, covered i = true)
    (al : (size : Int) % 16 = 0) (small : (size : Int) ≤ POfs.max_unsigned) (le : N ≤ size)
    {align : Ident → Nat} (loads : load xp align Elf.codeStart size Machine.stub = some r) (only : onlyStubs xp = true) (written : Elf.write r = some f)
    (started : Elf.Started f size s) {s₀ : Mach.State} (init : Mach.InitialState mp s₀) :
    ∃ zones less, zones.Le (Elf.zones f size s.sp) ∧ Meet less zones (Elf.zones f N s.sp) ∧ Setting a syms mp xp size r less zones ∧
      ∃ K stk st v, Joint a syms mp xp size r K stk zones s₀ st v ∧ K stk = some (s.sp - POfs.repr size) ∧
        ProcessStep (Elf.zones f N s.sp) s E0 v := by
  obtain ⟨s', first, sp, -, -, launch⟩ := Elf.started_launch written started
  obtain ⟨s'', first', -⟩ := Elf.started_launch written (started_less started le)
  have wide : (Elf.zones f N s.sp).Le (Elf.zones f size s.sp) :=
    ⟨fun x h => h.imp_right fun ⟨h, h'⟩ => ⟨by omega, h'⟩, fun x h => h.imp_right fun ⟨h, h'⟩ => ⟨by omega, h'⟩, fun x h => h⟩
  cases ((first'.mono wide).determ (symbols := LCC.Genv.to_senv (LCC.Genv.globalenv xp)) first).2 rfl
  have meet := written_meet written started le sp
  have library := stubs_faithful (load_stub loads) a (r.zones size s'.sp) size only
  have loaded := load_launch (lib := stubLibrary (r.zones size s'.sp) r) loads rfl launch
  obtain ⟨rs, m, stk, begins, sp₁, m₁⟩ := Expand.matches_initial (N := size) link init
  obtain ⟨K, _, _, stk', e, sp₂, place, m₂⟩ := Machine.matches_initial loaded begins
  cases e
  cases sp₁.symm.trans sp₂
  exact ⟨_, _, sp ▸ Elf.written_zones written _, meet, ⟨link, cover, al, Int.natCast_nonneg _, small, load_stub loads, meet.part, library⟩, K, stk, _, s',
    ⟨⟨_, E0, begins, .refl _⟩, m₁, m₂⟩, sp ▸ place, first'⟩

/-- A process with `N` bytes of stack, and an execution that needs more: the
    process faults on the way. -/
theorem overflow_faults (link : Linked syms a mp xp)
    (cover : ∀ fb f tf, LCC.Genv.find_funct_ptr (LCC.Genv.globalenv mp) fb = some (.Internal f) →
      Asmgen.transf_function syms f = .ok tf → ∀ i ∈ tf.fn_code, covered i = true)
    (al : (size : Int) % 16 = 0) (small : (size : Int) ≤ POfs.max_unsigned) (frames : Frames a mp F)
    (room : N + 2 * F + Expanded.libraryStack ≤ size) {align : Ident → Nat} (loads : load xp align Elf.codeStart size Machine.stub = some r)
    (only : onlyStubs xp = true) (written : Elf.write r = some f) (started : Elf.Started f size s)
    {s₀ w : Mach.State} {t : Trace} (init : Mach.InitialState mp s₀) (run : (mach a syms mp).Star s₀ t w)
    (over : N + F < usage a mp w) (no : ∀ e ∈ t, isExit e = false) :
    ∃ t₁ t₂ v, t = t₁ ** t₂ ∧ (running (Elf.zones f N s.sp) symbols s).Star s t₁ v ∧ Overflows f N size s.sp v := by
  have lib := show 0 ≤ Expanded.libraryStack by decide
  obtain ⟨zones, less, wide, meet, set, K, stk, st, v, j, place, first⟩ :=
    started_joint (N := N) link cover al small (by omega) loads only written started init
  have zero : usage a mp s₀ = 0 := by cases init; rfl
  rcases touches_run r.image.relocation link cover al (Int.natCast_nonneg _) small frames (Int.natCast_nonneg _) (g := size - N)
    (by omega) run j.mach (by omega) with ⟨low, -⟩ | ⟨t₁, t₂, u, x, rfl, run₁, storing, x0, xg⟩
  · omega
  · have halt : (∃ v', Star (fun _ : Unit => ProcessStep less) () v t₁ v' ∧
        Machine.Matches (Extends K) zones r.image (stubLibrary zones r) (LCC.Genv.globalenv xp) u v') ∨ Stops less zones v t₁ := by
      rcases star_inv _ run₁ with ⟨rfl, rfl⟩ | plus
      · exact .inl ⟨v, .refl _, j.machine⟩
      · exact (plus_restrict set.stubs set.part set.library plus j.reach j.machine).imp_left fun ⟨v', goes, m⟩ => ⟨v', goes.star, m⟩
    have done : ∃ t₃ t₄ v', t₁ = t₃ ** t₄ ∧ Star (fun _ : Unit => ProcessStep (Elf.zones f N s.sp)) () v t₃ v' ∧
        Overflows f N size s.sp v' := by
      rcases halt with ⟨v', run₂, m⟩ | stops
      · obtain ⟨code, i, hi, touch⟩ := m.storing storing place
        have room' := below written started
        have top : ∀ j < 16, (s.sp - POfs.repr size + POfs.repr x + BitVec.ofNat 64 j).toNat = s.sp.toNat - size + x.toNat + j := by
          intro j hj
          simp only [POfs.repr, I64.repr, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofInt, BitVec.toNat_ofNat]
          omega
        refine ⟨t₁, E0, v', (E0_right _).symm, run₂.imp fun _ _ _ h => h.mono meet.le,
          ⟨fun k hk => wide.executable _ (code k hk), fun i' hi' => ?_⟩, fun allowed => ?_⟩
        · cases hi.symm.trans hi'
          have inside : ∀ j < 16, (Elf.zones f size s.sp).writable (s.sp - POfs.repr size + POfs.repr x + BitVec.ofNat 64 j) := by
            intro j hj
            refine .inr ⟨?_, ?_⟩ <;> rw [top j hj] <;> omega
          intro t ht k hk
          rw [touch] at ht
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl
          · exact inside k (by have : k < 8 := hk; omega)
          · have := inside (8 + k) (by have : k < 8 := hk; omega)
            rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this
        have own := allowed.safe i hi _ (by rw [touch]; exact List.mem_cons_self) 0 (show 0 < 8 by decide)
        have top := top 0 (by decide)
        rw [Nat.add_zero] at top
        obtain ⟨⟨e, he, -, segments⟩, -⟩ := started
        rcases own with ⟨e', he', g, hg, -, h₁, h₂⟩ | ⟨h₁, h₂⟩
        · cases he.symm.trans he'
          have := (segments g hg).1
          rw [top] at h₁ h₂
          omega
        · rw [top] at h₁ h₂
          omega
      · obtain ⟨t₃, t₄, v', e, run, own, bad⟩ := meet.stops stops
        exact ⟨t₃, t₄, v', e, run, own.mono wide, bad⟩
    obtain ⟨t₃, t₄, v', rfl, run₂, bad⟩ := done
    refine ⟨t₃, t₄ ** t₂, v', Eapp_assoc _ _ _, running_star (.step first run₂ rfl) fun e he => no e ?_, bad⟩
    exact List.mem_append_left _ (List.mem_append_left _ he)

end Mach

/-! ## The file -/

variable [abi : ABI] [CompilerOptions] [SimplExpr.FreshIdentOracle]
  [Selection.IfConversionHeuristic] [RTLgen.BranchPredictionOracle] [Inlining.InliningOracle]
  [Linearize.EnumerationOracle] [Allocation.RegallocOracle]

/-- How many bytes without segments a Linear program needs below its stack. -/
def linearMargin (a : Archi.AbiKind) (q : Linear.program) : Option Nat :=
  match Stacking.transf_program (abi := ⟨a⟩) q with
  | .ok mp => (largestFrame a mp).map fun F => (2 * F + 15) / 16 * 16 + 65536
  | .error _ => none

/-- The same for a C program. -/
def margin (syms : Asmgen.Symbols) (p : Csyntax.program) : Option Nat :=
  match Compiler.lower syms p with
  | .ok q => linearMargin abi.kind q
  | .error _ => none

theorem margin_ok {syms : Asmgen.Symbols} {p : Csyntax.program} {G : Nat} (h : margin syms p = some G) {q : Linear.program}
    (lowered : Compiler.lower syms p = .ok q) : linearMargin abi.kind q = some G := by
  simpa only [margin, lowered] using h

theorem linearMargin_frames {a : Archi.AbiKind} {q : Linear.program} {G : Nat} (h : linearMargin a q = some G) {mp : Mach.program}
    (stacked : Stacking.transf_program (abi := ⟨a⟩) q = .ok mp) : ∃ F : Nat, Frames a mp F ∧ 2 * F + 65536 ≤ G := by
  simp only [linearMargin, stacked] at h
  obtain ⟨F, hF, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨F, largestFrame_frames hF, by omega⟩

theorem linearMargin_aligned {a : Archi.AbiKind} {q : Linear.program} {G : Nat} (h : linearMargin a q = some G) : G % 16 = 0 := by
  unfold linearMargin at h
  split at h <;> try contradiction
  obtain ⟨F, -, rfl⟩ := Option.map_eq_some_iff.mp h
  omega

attribute [local instance] SystemCalls.externalCalls Complements.strategyDecisions Elf.caller undefinedOrigin

variable {syms : Asmgen.Symbols} {N size G : Nat} {p : Csyntax.program} {q : Linear.program} {f : ByteArray}
  {check : Bool} {s : MState}

/-- The file is the same for each size of the stack. -/
theorem linear_resize (h : ofLinear syms size q check = .ok f) (al : N % 16 = 0) (started : Elf.Started f N s) :
    ofLinear syms N q false = .ok f := by
  obtain ⟨xp, r, compiled, only, written⟩ := ofLinear_ok.mp h
  obtain ⟨s', -, -, -, -, launch⟩ := Elf.started_launch written started
  have := launch.room
  exact ofLinear_ok.mpr ⟨xp, r.resize N, MachineBackend.compile_resize compiled al (by omega), only, written⟩

theorem executable_resize (h : transf_c_executable syms size p check = .ok f) (al : N % 16 = 0) (started : Elf.Started f N s) :
    transf_c_executable syms N p false = .ok f :=
  let ⟨q, lowered, h⟩ := bind_ok.mp h
  bind_ok.mpr ⟨q, lowered, linear_resize h al started⟩

omit abi [CompilerOptions] [SimplExpr.FreshIdentOracle] [Selection.IfConversionHeuristic] [RTLgen.BranchPredictionOracle]
  [Inlining.InliningOracle] [Linearize.EnumerationOracle] [Allocation.RegallocOracle] in
/-- The behaviors of a process do not depend on the addresses of symbols,
    which are only for the reader of its events. -/
theorem running_symbols {zones : Zones} {symbols symbols' : Senv.T} {b : ProgramBehavior}
    (h : ProgramBehaves (running zones symbols s) b) : ProgramBehaves (running zones symbols' s) b := by
  cases h with
  | program_goes_initially_wrong no => exact absurd rfl (no s)
  | program_runs s₀ _ init h =>
    refine .program_runs (L := running zones symbols' s) s₀ _ init ?_
    cases h with
    | state_terminates t u r run final => exact .state_terminates (L := running zones symbols' s) t u r run final
    | state_diverges t u run silent => exact .state_diverges (L := running zones symbols' s) t u run silent
    | state_reacts T react => exact .state_reacts (L := running zones symbols' s) T react
    | state_goes_wrong t u run stuck last => exact .state_goes_wrong (L := running zones symbols' s) t u run stuck last

/-- The behavior `b` of a process that has `N` bytes of stack, from the state
    `s`, and `b'` of its program: `b` is `b'` up to undefined behavior, or the
    beginning of `b'` up to a point at which the process needs one of the
    bytes between `N` and `size` bytes below its first stack pointer. -/
def Until (f : ByteArray) (N size : Nat) (symbols : Senv.T) (s : MState) (b b' : ProgramBehavior) : Prop :=
  behavior_improves b' b ∨ ∃ t u, b = .GoesWrong t ∧ behavior_prefix t b' ∧
    (running (Elf.zones f N s.sp) symbols s).Star s t u ∧ Overflows f N size s.sp u

theorem Until.improves {symbols : Senv.T} {b b' b'' : ProgramBehavior} (h : Until f N size symbols s b b')
    (improves : behavior_improves b'' b') : Until f N size symbols s b b'' := by
  rcases h with h | ⟨t, u, rfl, begins, run, bad⟩
  · exact .inl (behavior_improves_trans improves h)
  · rcases beginning improves begins with begins | ⟨t', u', wrong, e⟩
    · exact .inr ⟨t, u, rfl, begins, run, bad⟩
    · exact .inl (.inr ⟨t', wrong, .GoesWrong u', by rw [e]; rfl⟩)

/-- The process and the Mach program. -/
theorem overflow_mach (h : ofLinear syms size q check = .ok f) (free : linearMargin abi.kind q = some G)
    (room : N + G ≤ size) (started : Elf.Started f size s) (symbols : Senv.T) :
    ∃ mp, Stacking.transf_program (abi := ⟨abi.kind⟩) q = .ok mp ∧
      ∀ b, ProgramBehaves (running (Elf.zones f N s.sp) symbols s) b →
        ∃ b', ProgramBehaves (ending (mach abi.kind syms mp)) b' ∧ Until f N size symbols s b b' := by
  -- the parts of the compiler
  obtain ⟨xp, r, h, only, written⟩ := ofLinear_ok.mp h
  obtain ⟨code, al, small, -, loads⟩ := MachineBackend.compile_parts h
  obtain ⟨mp, tp, stacked, generated, cover, expanded⟩ := ExpandedBackend.compile_inv code
  have link := linked generated expanded
  have cover := ExpandedBackend.covered_functions generated cover
  obtain ⟨F, frames, enough⟩ := linearMargin_frames free stacked
  have bytes := show Expanded.libraryStack = 65536 from rfl
  obtain ⟨s', first, sp, ne, ne', launch⟩ := Elf.started_launch written started
  -- the simulations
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
  refine ⟨mp, stacked, fun b hb => ?_⟩
  -- the process with all of the room
  have le : (Elf.zones f N s.sp).Le (Elf.zones f size s.sp) := by
    refine ⟨fun x h => h.imp_right fun ⟨h, h'⟩ => ⟨by omega, h'⟩, fun x h => h.imp_right fun ⟨h, h'⟩ => ⟨by omega, h'⟩, fun x h => h⟩
  obtain ⟨b₁, large, same⟩ := less_rights le hb
  obtain ⟨b₂, short, improves⟩ := backward_simulation_behavior_improves target (running_symbols large)
  have behaves : StateBehaves (running (Elf.zones f N s.sp) symbols s) s b := by
    cases hb with
    | program_goes_initially_wrong no => exact absurd rfl (no s)
    | program_runs _ _ init hb => cases init; exact hb
  -- a fault on the way is the end of the process
  have halted : ∀ t u bm, (running (Elf.zones f N s.sp) symbols s).Star s t u →
      Overflows f N size s.sp u → behavior_prefix t b₁ → ProgramBehaves (ending (mach abi.kind syms mp)) bm → behavior_prefix t bm →
      ∃ b', ProgramBehaves (ending (mach abi.kind syms mp)) b' ∧ Until f N size symbols s b b' := by
    intro t u bm run bad begins hm begins'
    have fault : Faults (Elf.zones f N s.sp) u := .access bad.2
    obtain rfl : b = .GoesWrong t := by
      rcases same with rfl | ⟨t₃, u₃, rfl, begins₃, run₃, fault₃⟩
      · exact stuck_only (running_determinate _ _ _) run (fun _ _ step => fault.stuck step.1) (fun _ => fault.unfinished) behaves begins
      · obtain ⟨b₅, e₅⟩ := begins
        obtain ⟨b₆, e₆⟩ := begins₃
        rcases prefixes (e₅.symm.trans e₆) with ⟨u', e⟩ | ⟨u', e⟩
        · refine (stuck_only (running_determinate _ _ _) run₃ (fun _ _ step => fault₃.stuck step.1) (fun _ => fault₃.unfinished)
            (.state_goes_wrong (L := running (Elf.zones f N s.sp) symbols s) t u run
              (fun _ _ step => fault.stuck step.1) (fun _ => fault.unfinished)) ⟨.GoesWrong u', by rw [e]; rfl⟩).symm
        · exact stuck_only (running_determinate _ _ _) run (fun _ _ step => fault.stuck step.1) (fun _ => fault.unfinished) behaves
            ⟨.GoesWrong u', by rw [e]; rfl⟩
    exact ⟨bm, hm, .inr ⟨t, u, rfl, begins', run, bad⟩⟩
  rcases limited_behaves short with enough | ⟨s₀, t, w, t', w', rfl, init, run, step, over⟩
  · -- the stack with the room is enough
    have follow : (∃ b', StateBehaves (running (Elf.zones f N s.sp) symbols s) s b' ∧ behavior_improves b₂ b') ∨
        ∃ t u, (running (Elf.zones f N s.sp) symbols s).Star s t u ∧ Overflows f N size s.sp u ∧
          behavior_prefix t b₂ := by
      cases short with
      | program_goes_initially_wrong no =>
        obtain ⟨b', h⟩ := state_behaves_exists (L := running (Elf.zones f N s.sp) symbols s) s
        exact .inl ⟨b', h, .inr ⟨E0, rfl, b', (behavior_app_E0 _).symm⟩⟩
      | program_runs s₀ _ init h =>
        obtain ⟨zones, less, wide, meet, set, K, stk, st, v, j, -, first⟩ := started_joint (N := N) link cover al small (by omega) loads only written started init
        have first' := star_one (fun _ : Unit => ProcessStep (Elf.zones f N s.sp)) (ge := ()) first
        have first := running_star (symbols := symbols) (start := s) first' (by simp [E0])
        rcases follow_behaves (symbols := symbols) set meet h j first' (fun _ _ => Elf.returned written (started_less started (by omega))) with
          ⟨b', h, i⟩ | ⟨t, u, run, bad, begins⟩
        · exact .inl ⟨b', by simpa using state_behaves_app _ first h, i⟩
        · exact .inr ⟨t, u, star_trans _ first run rfl, ⟨bad.1.mono wide, bad.2⟩, begins⟩
    rcases follow with ⟨b₄, h₄, improves₄⟩ | ⟨t, u, run, bad, begins⟩
    · have improves : behavior_improves b₂ b := by
        rcases same with rfl | ⟨t, u, rfl, begins, run, fault⟩
        · exact improves
        · rcases beginning improves begins with h | ⟨t', u', rfl, e⟩
          · obtain rfl := stuck_only (running_determinate _ _ _) run (fun _ _ step => fault.stuck step.1) (fun _ => fault.unfinished) h₄
              (beginning_kept improves₄ h)
            exact improves₄
          · exact .inr ⟨t', rfl, .GoesWrong u', by rw [e]; rfl⟩
      exact ⟨b₂, enough, .inl improves⟩
    · exact halted t u b₂ run bad (beginning_kept improves begins) enough begins
  · -- an execution that needs too much
    have touch := fun w (run : (mach abi.kind syms mp).Star s₀ t w) (over : N + F < usage abi.kind mp w) =>
      overflow_faults (symbols := symbols) link cover al small frames (by omega) loads only written
        started init run over (ending_quiet ‹_›)
    obtain ⟨t₁, t₂, v, rfl, run₁, bad⟩ : ∃ t₁ t₂ v, t = t₁ ** t₂ ∧
        (running (Elf.zones f N s.sp) symbols s).Star s t₁ v ∧ Overflows f N size s.sp v := by
      by_cases already : N + F < usage abi.kind mp w
      · exact touch w (star_ending run) already
      · rcases usage_step frames step with h | ⟨-, rfl, -⟩
        · omega
        · exact touch w' (star_right _ (star_ending run) step (E0_right _).symm) (by omega)
    obtain ⟨b₄, h₄⟩ := state_behaves_exists (L := ending (mach abi.kind syms mp)) w
    have long := state_behaves_app (ending (mach abi.kind syms mp)) run h₄
    exact halted t₁ v _ run₁ bad (beginning_kept improves ⟨.GoesWrong t₂, rfl⟩)
      (.program_runs (L := ending (mach abi.kind syms mp)) s₀ _ init long) ⟨_, behavior_app_assoc _ _ _⟩

/-- The same for the C program, where the passes in front of Stacking are given
    by their simulation. -/
theorem linear_overflow (source : ForwardSimulation (Cstrategy.semantics p) (Linear.semantics (abi := ⟨abi.kind⟩) q))
    (h : ofLinear syms size q check = .ok f) (free : linearMargin abi.kind q = some G)
    (al : N % 16 = 0) (started : Elf.Started f (N + G) s) (symbols : Senv.T) {b : ProgramBehavior}
    (hb : ProgramBehaves (running (Elf.zones f N s.sp) symbols s) b) :
    ∃ b', ProgramBehaves (ending (Csem.semantics p)) b' ∧ Until f N (N + G) symbols s b b' := by
  obtain ⟨mp, stacked, all⟩ := overflow_mach (linear_resize h (by have := linearMargin_aligned free; omega) started) free
    (Nat.le_refl _) started symbols
  have sim : BackwardSimulation (Csem.semantics p) (mach abi.kind syms mp) :=
    Compiler.c_backward p mach_determinate (compose_forward_simulations source (ExpandedBackend.stacking_correct syms stacked))
  obtain ⟨b₁, h₁, same⟩ := all b hb
  obtain ⟨b₂, h₂, improves⟩ := backward_simulation_behavior_improves (ending_backward sim mach_exits) h₁
  exact ⟨b₂, h₂, same.improves improves⟩

/-- **Executables with any stack.** The process has `N` bytes of stack, and
    there are `G` bytes below without segments of the file. Nothing is assumed
    about the stack that the program needs. Each behavior of the process is a
    behavior of the C program, up to undefined behavior of the program, or its
    beginning, up to a point at which the process faults. The file may have
    been compiled for a stack of another size. -/
theorem executable_overflow (h : transf_c_executable syms size p check = .ok f) (free : margin syms p = some G)
    (al : N % 16 = 0) (started : Elf.Started f (N + G) s) (symbols : Senv.T) {b : ProgramBehavior}
    (hb : ProgramBehaves (running (Elf.zones f N s.sp) symbols s) b) :
    ∃ b', ProgramBehaves (ending (Csem.semantics p)) b' ∧ Until f N (N + G) symbols s b b' := by
  obtain ⟨q, lowered, h⟩ := bind_ok.mp h
  exact linear_overflow ((Compiler.lower_sound syms).forward lowered) h (margin_ok free lowered) al started symbols hb

/-- If the program has no undefined behavior, the process does what the
    program does, or the beginning of it until it needs more stack. -/
theorem overflow_safe (h : transf_c_executable syms size p check = .ok f) (free : margin syms p = some G)
    (al : N % 16 = 0) (started : Elf.Started f (N + G) s)
    (safe : Complements.Satisfies (ending (Csem.semantics p)) not_wrong) (symbols : Senv.T) {b : ProgramBehavior}
    (hb : ProgramBehaves (running (Elf.zones f N s.sp) symbols s) b) :
    ProgramBehaves (ending (Csem.semantics p)) b ∨ ∃ b' t u, ProgramBehaves (ending (Csem.semantics p)) b' ∧ behavior_prefix t b' ∧
      b = .GoesWrong t ∧ (running (Elf.zones f N s.sp) symbols s).Star s t u ∧ Overflows f N (N + G) s.sp u := by
  obtain ⟨b', source, (rfl | ⟨t, rfl, -⟩) | ⟨t, u, e, begins, run, over⟩⟩ := executable_overflow h free al started symbols hb
  · exact .inl source
  · exact (safe _ source).elim
  · exact .inr ⟨b', t, u, source, begins, e, run, over⟩

/-- What the process has done so far is the beginning of an execution of the
    C program, or that execution has gone wrong before. -/
theorem overflow_run (h : transf_c_executable syms size p check = .ok f) (free : margin syms p = some G)
    (al : N % 16 = 0) (started : Elf.Started f (N + G) s) {symbols : Senv.T} {t : Trace} {s' : MState}
    (run : (running (Elf.zones f N s.sp) symbols s).Star s t s') :
    ∃ b, ProgramBehaves (ending (Csem.semantics p)) b ∧ (behavior_prefix t b ∨ ∃ t' u, b = .GoesWrong t' ∧ t = t' ++ u) := by
  obtain ⟨b, hb⟩ := state_behaves_exists (L := running (Elf.zones f N s.sp) symbols s) s'
  obtain ⟨b', source, improves | ⟨t', u, e, begins, -⟩⟩ := executable_overflow h free al started symbols
    (.program_runs (L := running (Elf.zones f N s.sp) symbols s) s _ rfl (state_behaves_app (running (Elf.zones f N s.sp) symbols s) run hb))
  · exact ⟨b', source, beginning improves ⟨b, rfl⟩⟩
  · obtain ⟨b₁, rfl⟩ := begins
    have : ∃ v, t' = t ** v := by
      cases b <;> cases e
      exact ⟨_, rfl⟩
    obtain ⟨v, rfl⟩ := this
    exact ⟨_, source, .inl ⟨_, behavior_app_assoc _ _ _⟩⟩

end LCC.AArch64.Executable
