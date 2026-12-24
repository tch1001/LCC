/-
  Executable files in a process as Linux makes it.

  The theorems about executables use the rights `Elf.zones f N sp`: the bytes
  of the segments, and `N` bytes of stack. Linux gives rights to whole pages,
  and it maps other things (the arguments of the program, the vDSO). So here
  the process has any rights that include those (`Elf.zones f N sp ≤ zones`).
  A program without undefined behavior does not notice. For the theorems about
  processes that need more memory, nothing may be mapped in the `G` bytes
  below the stack or at address 0 (`Rights`), which is how Linux leaves them.
-/
import LCC.AArch64.Machine.MoreRights
import LCC.AArch64.ExecutableHeapOverflow
import LCC.AArch64.OneRun

namespace LCC.AArch64.Executable
open Smallstep Machine Follow

/-! ## Rights -/

/-- The rights `zones` of a process that executes `f` with `N` bytes of stack
    below `sp`. There may be more than the file asks for, but none in the `G`
    bytes below the stack, and none at address 0. -/
structure Rights (f : ByteArray) (N G : Nat) (sp : Address) (zones : Zones) : Prop where
  le : (Elf.zones f N sp).Le zones
  room : ∀ x : Address, sp.toNat ≤ x.toNat + (N + G) → x.toNat + N < sp.toNat → ¬ zones.readable x ∧ ¬ zones.writable x
  null : ¬ zones.writable 0

variable {f : ByteArray} {N G : Nat} {s u : MState} {zones : Zones} {symbols : Senv.T} {b b' : ProgramBehavior}

/-- A process that needs more stack faults, whatever its other rights are.
    The fault is an access of an instruction, for which Linux ends the process
    with a signal. It is not a system call with a buffer that the process may
    not use: there the kernel returns an error, which the model does not
    describe. -/
theorem Rights.overflows_access (rights : Rights f N G s.sp zones) (h : Overflows f N (N + G) s.sp u) : ¬ Allowed zones u := by
  refine fun allowed => h.2 ⟨h.1.code, fun i hi t ht k hk => ?_⟩
  have big := h.1.safe i hi t ht k hk
  have own := allowed.safe i hi t ht k hk
  split at big
  · rename_i w
    rw [if_pos w] at own ⊢
    refine big.imp_right fun ⟨low, high⟩ => ⟨Nat.not_lt.mp fun below => ?_, high⟩
    exact (rights.room _ low below).2 own
  · rename_i w
    rw [if_neg w] at own ⊢
    refine big.imp_right fun ⟨low, high⟩ => ⟨Nat.not_lt.mp fun below => ?_, high⟩
    exact (rights.room _ low below).1 own

theorem Rights.overflows (rights : Rights f N G s.sp zones) (h : Overflows f N (N + G) s.sp u) : Faults zones u :=
  .access (rights.overflows_access h)

/-- The same when `malloc` has no memory left: its store at address 0 is the
    access. -/
theorem Rights.exhausted_access (rights : Rights f N G s.sp zones) (h : Exhausted f N (N + G) s.sp u) : ¬ Allowed zones u := by
  rcases h with h | h
  · exact rights.overflows_access h
  · refine fun allowed => rights.null ?_
    have := allowed.safe _ h.next ⟨true, u.x 4 + 0, 8⟩ List.mem_cons_self 0 (show 0 < 8 by decide)
    rw [h.null] at this
    exact this

theorem Rights.exhausted (rights : Rights f N G s.sp zones) (h : Exhausted f N (N + G) s.sp u) : Faults zones u :=
  .access (rights.exhausted_access h)

/-- What is true of the process with the rights of the file is true of one
    with more rights, if this one faults too where the other does. -/
theorem Cut.more_rights {small : Zones} (le : small.Le zones) {Bad : MState → Prop} (faults : ∀ u, Bad u → Faults zones u)
    (hb : ProgramBehaves (running zones symbols s) b) : ∃ b₁, ProgramBehaves (running small symbols s) b₁ ∧
      (∀ w, possible_behavior w b → possible_behavior w b₁) ∧ ∀ {b'}, Cut small symbols s Bad b₁ b' → Cut zones symbols s (fun u => Bad u ∧ Faults zones u) b b' := by
  obtain ⟨b₁, h₁, same⟩ := Machine.more_rights le hb
  refine ⟨b₁, h₁, fun w possible => ?_, fun {b'} cut => ?_⟩
  · rcases same with rfl | ⟨t, u, rfl, ⟨b₂, rfl⟩, -⟩
    · exact possible
    · obtain ⟨w', h, -⟩ := possible_behavior_app possible
      exact ⟨w', h⟩
  rcases same with rfl | ⟨t, u, rfl, begins, run, fault⟩
  · exact cut.imp_right fun ⟨t, u, e, begins, run, bad⟩ => ⟨t, u, e, begins, running_star_mono le run, bad, faults u bad⟩
  · rcases cut with improves | ⟨t', u', e, begins', run', bad⟩
    · exact .inl (behavior_improves_trans improves (.inr ⟨t, rfl, begins⟩))
    · cases e
      have fault := faults u' bad
      have run := running_star_mono le run'
      exact .inr ⟨t, u', stuck_only (running_determinate _ _ _) run (fun _ _ step => fault.stuck step.1) (fun _ => fault.unfinished)
        (running_behaves hb) begins, begins', run, bad, fault⟩

/-! ## The theorems -/

variable [abi : ABI] [CompilerOptions] [SimplExpr.FreshIdentOracle]
  [Selection.IfConversionHeuristic] [RTLgen.BranchPredictionOracle] [Inlining.InliningOracle]
  [Linearize.EnumerationOracle] [Allocation.RegallocOracle]
variable {syms : Asmgen.Symbols} {size : Nat} {p : Csyntax.program} {ps : NList Csyntax.program} {check : Bool}

attribute [local instance] SystemCalls.externalCalls Complements.strategyDecisions Elf.caller

/-- A process with at least the rights of its file does what the C program
    does, up to undefined behavior. The stack is large enough by a static
    bound, or by a premise. -/
theorem linux_correct (h : transf_c_executable syms N p check = .ok f)
    (fits : check = false → MachineCompiler.FitsStack syms N p) (started : Elf.Started f N s) (le : (Elf.zones f N s.sp).Le zones)
    (hb : ProgramBehaves (running zones symbols s) b) :
    ∃ b', ProgramBehaves (ending (Csem.semantics p)) b' ∧ behavior_improves b' b := by
  obtain ⟨b₁, h₁, -, lift⟩ := Cut.more_rights (Bad := fun _ => False) le (fun _ h => h.elim) hb
  obtain ⟨symbols', refines⟩ := executable_refines h fits started
  obtain ⟨b', source, improves⟩ := refines.preservation b₁ (running_symbols h₁)
  exact ⟨b', source, (lift (.inl improves)).elim id fun ⟨_, _, _, _, _, no, _⟩ => no.elim⟩

/-- If the C program has no undefined behavior, all that the process does is
    a behavior of it. -/
theorem linux_defined (h : transf_c_executable syms N p check = .ok f)
    (fits : check = false → MachineCompiler.FitsStack syms N p) (started : Elf.Started f N s) (le : (Elf.zones f N s.sp).Le zones)
    (safe : Complements.Satisfies (Csem.semantics p) not_wrong) (hb : ProgramBehaves (running zones symbols s) b) :
    ProgramBehaves (ending (Csem.semantics p)) b := by
  obtain ⟨b', source, rfl | ⟨t, rfl, -⟩⟩ := linux_correct h fits started le hb
  · exact source
  · exact (csem_safe safe _ source).elim

/-- With any stack. -/
theorem linux_overflow (h : transf_c_executable syms size p check = .ok f) (free : margin syms p = some G)
    (al : N % 16 = 0) (started : Elf.Started f (N + G) s) (rights : Rights f N G s.sp zones) (hb : ProgramBehaves (running zones symbols s) b) :
    ∃ b', ProgramBehaves (ending (Csem.semantics p)) b' ∧
      Cut zones symbols s (fun u => Overflows f N (N + G) s.sp u ∧ Faults zones u) b b' := by
  obtain ⟨b₁, h₁, -, lift⟩ := Cut.more_rights rights.le (fun _ => rights.overflows) hb
  obtain ⟨b', source, cut⟩ := executable_overflow h free al started symbols h₁
  exact ⟨b', source, lift cut⟩

theorem linux_units (h : transf_c_units syms size ps check = .ok f) (linked : link_list ps = some p)
    (free : unitsMargin syms ps = some G) (al : N % 16 = 0) (started : Elf.Started f (N + G) s) (rights : Rights f N G s.sp zones)
    (hb : ProgramBehaves (running zones symbols s) b) :
    ∃ b', ProgramBehaves (ending (Csem.semantics p)) b' ∧
      Cut zones symbols s (fun u => Overflows f N (N + G) s.sp u ∧ Faults zones u) b b' := by
  obtain ⟨b₁, h₁, -, lift⟩ := Cut.more_rights rights.le (fun _ => rights.overflows) hb
  obtain ⟨b', source, cut⟩ := units_overflow h linked free al started symbols h₁
  exact ⟨b', source, lift cut⟩

/-- With any stack and a heap. -/
theorem linux_heap (h : transf_c_heap syms size p check = .ok f) (free : margin syms p = some G)
    (al : N % 16 = 0) (started : Elf.Started f (N + G) s) (rights : Rights f N G s.sp zones) (hb : ProgramBehaves (running zones symbols s) b) :
    ∃ b', ProgramBehaves (ending (Csem.semantics p)) b' ∧
      Cut zones symbols s (fun u => Exhausted f N (N + G) s.sp u ∧ Faults zones u) b b' := by
  obtain ⟨b₁, h₁, -, lift⟩ := Cut.more_rights rights.le (fun _ => rights.exhausted) hb
  obtain ⟨b', source, cut⟩ := executable_heap_overflow h free al started symbols h₁
  exact ⟨b', source, lift cut⟩

theorem linux_units_heap (h : transf_c_units_heap syms size ps check = .ok f) (linked : link_list ps = some p)
    (free : unitsMargin syms ps = some G) (al : N % 16 = 0) (started : Elf.Started f (N + G) s) (rights : Rights f N G s.sp zones)
    (hb : ProgramBehaves (running zones symbols s) b) :
    ∃ b', ProgramBehaves (ending (Csem.semantics p)) b' ∧
      Cut zones symbols s (fun u => Exhausted f N (N + G) s.sp u ∧ Faults zones u) b b' := by
  obtain ⟨b₁, h₁, -, lift⟩ := Cut.more_rights rights.le (fun _ => rights.exhausted) hb
  obtain ⟨b', source, cut⟩ := units_heap_overflow h linked free al started symbols h₁
  exact ⟨b', source, lift cut⟩

/-! ## The signal

In the theorems above, `Faults` leaves open how the process stops early: by an
access without the right, or by a system call with a buffer that it may not
use. It is always the first. So a process with too little memory is ended by
a signal at the instruction that needs the memory, and the kernel never has
to answer a call in a way that the model does not describe. -/

theorem linux_overflow_signal (h : transf_c_executable syms size p check = .ok f) (free : margin syms p = some G)
    (al : N % 16 = 0) (started : Elf.Started f (N + G) s) (rights : Rights f N G s.sp zones) (hb : ProgramBehaves (running zones symbols s) b) :
    ∃ b', ProgramBehaves (ending (Csem.semantics p)) b' ∧
      Cut zones symbols s (fun u => Overflows f N (N + G) s.sp u ∧ ¬ Allowed zones u) b b' := by
  obtain ⟨b', source, cut⟩ := linux_overflow h free al started rights hb
  exact ⟨b', source, cut.imp fun _ bad => ⟨bad.1, rights.overflows_access bad.1⟩⟩

theorem linux_units_signal (h : transf_c_units syms size ps check = .ok f) (linked : link_list ps = some p)
    (free : unitsMargin syms ps = some G) (al : N % 16 = 0) (started : Elf.Started f (N + G) s) (rights : Rights f N G s.sp zones)
    (hb : ProgramBehaves (running zones symbols s) b) :
    ∃ b', ProgramBehaves (ending (Csem.semantics p)) b' ∧
      Cut zones symbols s (fun u => Overflows f N (N + G) s.sp u ∧ ¬ Allowed zones u) b b' := by
  obtain ⟨b', source, cut⟩ := linux_units h linked free al started rights hb
  exact ⟨b', source, cut.imp fun _ bad => ⟨bad.1, rights.overflows_access bad.1⟩⟩

theorem linux_heap_signal (h : transf_c_heap syms size p check = .ok f) (free : margin syms p = some G)
    (al : N % 16 = 0) (started : Elf.Started f (N + G) s) (rights : Rights f N G s.sp zones) (hb : ProgramBehaves (running zones symbols s) b) :
    ∃ b', ProgramBehaves (ending (Csem.semantics p)) b' ∧
      Cut zones symbols s (fun u => Exhausted f N (N + G) s.sp u ∧ ¬ Allowed zones u) b b' := by
  obtain ⟨b', source, cut⟩ := linux_heap h free al started rights hb
  exact ⟨b', source, cut.imp fun _ bad => ⟨bad.1, rights.exhausted_access bad.1⟩⟩

theorem linux_units_heap_signal (h : transf_c_units_heap syms size ps check = .ok f) (linked : link_list ps = some p)
    (free : unitsMargin syms ps = some G) (al : N % 16 = 0) (started : Elf.Started f (N + G) s) (rights : Rights f N G s.sp zones)
    (hb : ProgramBehaves (running zones symbols s) b) :
    ∃ b', ProgramBehaves (ending (Csem.semantics p)) b' ∧
      Cut zones symbols s (fun u => Exhausted f N (N + G) s.sp u ∧ ¬ Allowed zones u) b b' := by
  obtain ⟨b', source, cut⟩ := linux_units_heap h linked free al started rights hb
  exact ⟨b', source, cut.imp fun _ bad => ⟨bad.1, rights.exhausted_access bad.1⟩⟩

end LCC.AArch64.Executable
