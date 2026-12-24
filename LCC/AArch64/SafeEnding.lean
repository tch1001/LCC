/-
  Undefined behavior before `exit`.

  The theorems about executable files compare the process with `ending
  (Csem.semantics p)`, in which `exit` ends the program. A program without
  undefined behavior in CompCert's semantics, where `exit` returns, has none
  in this one either (`csem_safe`), so the usual premise is enough.
-/
import LCC.AArch64.Overflow

namespace LCC.AArch64.Machine
open Smallstep

/-- What never goes wrong does not go wrong before `exit`. -/
theorem ending_not_wrong {L : Semantics} (plain : PlainExit L) (safe : Complements.Satisfies L not_wrong) :
    Complements.Satisfies (ending L) not_wrong := by
  intro b h
  cases h with
  | program_goes_initially_wrong no => exact safe _ (.program_goes_initially_wrong (L := L) no)
  | program_runs s _ init h =>
    cases h with
    | state_terminates | state_diverges | state_reacts => trivial
    | state_goes_wrong t s' run stuck last =>
      refine safe (.GoesWrong t) (.program_runs (L := L) s _ init (.state_goes_wrong (L := L) t s' (star_ending run) ?_ ?_))
      · intro t' s₂ step
        by_cases no : ∀ e ∈ t', isExit e = false
        · exact stuck t' s₂ ⟨step, no⟩
        · simp only [Classical.not_forall, Bool.not_eq_false] at no
          obtain ⟨e, he, exit⟩ := no
          obtain ⟨r, answer, rfl⟩ := plain _ _ _ step e he exit
          exact last r (.inr ⟨answer, s₂, step⟩)
      · intro r final
        exact last _ (.inl ⟨r, final, rfl⟩)

attribute [local instance] SystemCalls.externalCalls

variable {ge : Csem.genv} {ty : Ctypes.type} {m m' : Mem} {b : Block} {ofs : Ptrofs} {bf : Ctypes.bitfield} {v v' : Val} {t : Trace}

theorem deref_quiet (h : Csem.deref_loc ge ty m b ofs bf t v) : ∀ e ∈ t, isExit e = false := by
  cases h with
  | deref_loc_volatile _ _ _ _ _ h => cases h <;> simp [E0, isExit]
  | _ => simp [E0]

theorem assign_quiet (h : Csem.assign_loc ge ty m b ofs bf v t m' v') : ∀ e ∈ t, isExit e = false := by
  cases h with
  | assign_loc_volatile _ _ _ _ _ _ h => cases h <;> simp [E0, isExit]
  | _ => simp [E0]

/-- `exit` in C. -/
theorem csem_exits (p : Csyntax.program) : PlainExit (Csem.semantics p) := by
  intro s t s' h e he exit
  have quiet : (∀ e ∈ t, isExit e = false) → ∃ r answer, t = [.Event_syscall "exit" [.EVint r] answer] :=
    fun no => absurd exit (by rw [no e he]; decide)
  rcases (h : Csem.step _ s t s') with h | h
  · cases h with
    | step_rred _ _ _ _ _ _ _ _ _ red =>
      cases red with
      | red_rvalof _ _ _ _ _ _ _ h => exact quiet (deref_quiet h)
      | red_assign _ _ _ _ _ _ _ _ _ _ _ _ h => exact quiet (assign_quiet h)
      | red_assignop _ _ _ _ _ _ _ _ _ _ _ h => exact quiet (deref_quiet h)
      | red_postincr _ _ _ _ _ _ _ _ _ h => exact quiet (deref_quiet h)
      | red_builtin _ _ _ _ _ _ _ _ _ _ h => exact call_exits h e he exit
      | _ => cases he
    | _ => cases he
  · cases h with
    | step_external_function _ _ _ _ _ _ _ _ _ _ h => exact call_exits h e he exit
    | _ => cases he

/-- **The usual premise is enough**: a C program without undefined behavior. -/
theorem csem_safe {p : Csyntax.program} (safe : Complements.Satisfies (Csem.semantics p) not_wrong) :
    Complements.Satisfies (ending (Csem.semantics p)) not_wrong :=
  ending_not_wrong (csem_exits p) safe

end LCC.AArch64.Machine

namespace LCC.AArch64.Executable
open Smallstep Machine

variable [abi : ABI] [CompilerOptions] [SimplExpr.FreshIdentOracle]
  [Selection.IfConversionHeuristic] [RTLgen.BranchPredictionOracle] [Inlining.InliningOracle]
  [Linearize.EnumerationOracle] [Allocation.RegallocOracle]

attribute [local instance] SystemCalls.externalCalls Elf.caller

variable {syms : Asmgen.Symbols} {N size G : Nat} {p : Csyntax.program} {f : ByteArray} {check : Bool} {s : MState}

/-- The process of a C program without undefined behavior never faults. -/
theorem executable_defined (h : transf_c_executable syms N p check = .ok f)
    (fits : check = false → MachineCompiler.FitsStack syms N p) (started : Elf.Started f N s)
    (safe : Complements.Satisfies (Csem.semantics p) not_wrong) :
    ∃ symbols, ∀ t s', (running (Elf.zones f N s.sp) symbols s).Star s t s' →
      (∃ status, Ends (Elf.zones f N s.sp) s' status) ∨ ∃ t' s'', ProcessStep (Elf.zones f N s.sp) s' t' s'' :=
  executable_safe h fits started (csem_safe safe)

/-- For any stack: it does what the program does, or the beginning of it until
    it needs more stack. -/
theorem overflow_defined (h : transf_c_executable syms size p check = .ok f) (free : margin syms p = some G)
    (al : N % 16 = 0) (started : Elf.Started f (N + G) s) (safe : Complements.Satisfies (Csem.semantics p) not_wrong)
    (symbols : Senv.T) {b : ProgramBehavior} (hb : ProgramBehaves (running (Elf.zones f N s.sp) symbols s) b) :
    ProgramBehaves (ending (Csem.semantics p)) b ∨ ∃ b' t u, ProgramBehaves (ending (Csem.semantics p)) b' ∧ behavior_prefix t b' ∧
      b = .GoesWrong t ∧ (running (Elf.zones f N s.sp) symbols s).Star s t u ∧ Overflows f N (N + G) s.sp u :=
  overflow_safe h free al started (csem_safe safe) symbols hb

end LCC.AArch64.Executable
