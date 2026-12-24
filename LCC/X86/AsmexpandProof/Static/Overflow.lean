/-
  Programs without a static stack bound. The expanded code simulates Mach
  until a function starts whose frame does not leave two words of the stack.
  So for every covered program the expansion is correct, or its execution
  reaches such a state: it is out of stack.
-/
import LCC.X86.AsmexpandProof.Static.Bound

namespace LCC.AsmexpandProof
open Asm Smallstep Ireg

namespace Open

/-- A function starts, and after the allocation of its frame less than two
    words of the stack are left. -/
def Exhausted (q : Asm.program) : Asm.State → Prop
  | .State rs _ => ∃ fb f n k stk o, rs .PC = .Vptr fb POfs.zero ∧
      Genv.find_funct_ptr (Genv.globalenv q) fb = some (.Internal f) ∧ f.fn_code = .Psubq_ri RSP n :: k ∧
      rs (.IR RSP) = .Vptr stk o ∧ POfs.unsigned o < I64.unsigned n + 16

/-- The execution of `q` runs out of stack after the events `t`. -/
def Overflows (F : Meaning) (q : Asm.program) (t : Trace) : Prop :=
  ∃ s₀ s, start q = some s₀ ∧ Star (Step F) (Genv.globalenv q) s₀ t s ∧ Exhausted q s

end Open

/-- The same with copies of bytes at the marked positions. -/
def Raw.Overflows (F : Open.Meaning) (H : Raw.Marks) (q : Asm.program) (t : Trace) : Prop :=
  ∃ s₀ s, start q = some s₀ ∧ Star (Raw.Step F H) (Genv.globalenv q) s₀ t s ∧ Open.Exhausted q s

/-- The execution runs out of stack, or `free` gets a pointer which does not
    come from `malloc`. -/
def Raw.Stops (F : Open.Meaning) (H : Raw.Marks) (q : Asm.program) (t : Trace) : Prop :=
  ∃ s₀ s, start q = some s₀ ∧ Star (Raw.Step F H) (Genv.globalenv q) s₀ t s ∧ (Open.Exhausted q s ∨ Open.Misused q s)

theorem Raw.overflows_nowhere {F : Open.Meaning} {q : Asm.program} {t : Trace} :
    Raw.Overflows F Raw.nowhere q t ↔ Open.Overflows F q t := by
  have : Raw.Step F Raw.nowhere = Open.Step F := by
    funext ge s t s'
    exact congrArg (· = some (s', t)) (Raw.tick_nowhere s)
  unfold Raw.Overflows Open.Overflows
  rw [this]

namespace Static
open Asmgen Asmgenproof

attribute [local instance] origin

variable {p : Mach.program} {H : Raw.Marks} {tp xp : Asm.program}

theorem frameBytes_nonneg [ExternalCalls] (link : Linked p H xp) (fb : Block) : 0 ≤ frameBytes p fb := by
  unfold frameBytes
  split
  · rename_i f hf
    obtain ⟨tf, xf, trf, c, _, _⟩ := link.internal _ _ hf
    obtain ⟨s8, al8, _⟩ := frameOk_spec (covered_spec trf c).1
    have := extent_spec s8 al8
    omega
  · exact Int.le_refl _

/-- Only the start of a function needs more stack. -/
theorem usage_step [ExternalCalls] (link : Linked p H xp) {s s' : Mach.State} {t : Trace}
    (step : Mach.Step returns (Genv.globalenv p) s t s') (small : usage p s ≤ stackLimit)
    (large : ¬ usage p s' ≤ stackLimit) :
    ∃ st fb ms m f, s = .Callstate st fb ms m ∧ Genv.find_funct_ptr (Genv.globalenv p) fb = some (.Internal f) ∧
      stackLimit < extent f.fn_stacksize + stackBytes p st := by
  cases step with
  | exec_function_internal s fb ms m f m₁ m₂ m₃ b ms' hfun =>
    simp only [usage, frameBytes_eq hfun] at large
    exact ⟨_, _, _, _, f, rfl, hfun, by omega⟩
  | exec_Mtailcall s fb =>
    have := frameBytes_nonneg link fb
    simp only [usage] at small large
    omega
  | exec_Mreturn s fb =>
    have := frameBytes_nonneg link fb
    simp only [usage] at small large
    omega
  | _ => exact absurd small (by simpa only [usage, stackBytes] using large)

/-- A state at the start of a function that does not fit. -/
theorem exhausted [ExternalCalls] (link : Linked p H xp) {s : List Mach.Stackframe} {fb : Block} {ms : Mach.regset}
    {m : Mem} {t : Asm.State} {f : Mach.Function} (match_ : Matches p H xp (.Callstate s fb ms m) t)
    (fn : Genv.find_funct_ptr (Genv.globalenv p) fb = some (.Internal f))
    (large : stackLimit < extent f.fn_stacksize + stackBytes p s) : Open.Exhausted xp t := by
  cases match_ with
  | @entry stk _ q j _ tm _ _ rs world room pass sp pc held known =>
    obtain ⟨tf, xf, trf, c, code, fn', _⟩ := link.internal _ _ fn
    obtain ⟨layout, _, _⟩ := covered_spec trf c
    obtain ⟨s8, al8, range, _, _⟩ := frameOk_spec layout
    have ext := extent_spec s8 al8
    obtain ⟨ac, _, _, shape⟩ := transf_shape trf
    obtain ⟨_, q0, qN⟩ := world.stack.bounds (by decide) (by decide)
    have used := world.stack.usage
    have limit : stackLimit = stackSize - 16 := rfl
    have top : stackSize ≤ I64.max_unsigned := by decide
    have adj : extent f.fn_stacksize = adjustment f.fn_stacksize + 8 := rfl
    refine ⟨fb, xf, I64.repr (adjustment f.fn_stacksize),
      (prologue f.fn_stacksize f.fn_link_ofs).tail ++ expandCode ac, stk, _, code_pointer world.shared fn pc, fn', ?_, sp, ?_⟩
    · rw [code.text, shape, expandCode_cons]
      rfl
    · rw [show POfs.unsigned (POfs.repr (q - 8)) = q - 8 from I64.unsigned_repr _ (by omega) (by omega),
        I64.unsigned_repr _ (by omega) ?_]
      · omega
      · have hi : adjustment f.fn_stacksize + 8 ≤ I32.max_signed := by
          simp only [offset_in_range, Bool.and_eq_true, decide_eq_true_eq] at range
          exact range.2
        have le : I32.max_signed ≤ I64.max_unsigned := by decide
        omega

/-- **The simulation of an execution**, as long as there is stack. -/
theorem star_run [ExternalCalls] {F : Open.Meaning} (allowed : Allowed F) (link : Linked p H xp)
    (proper : ProperCalls p) {s₀ s s' : Mach.State} {t₀ t : Trace} (init : Mach.InitialState p s₀)
    (reach : (mach p).Star s₀ t₀ s) (run : (mach p).Star s t s') {x : Asm.State} (match_ : Matches p H xp s x)
    (small : usage p s ≤ stackLimit) :
    (∃ x', Star (Raw.Step F H) (Genv.globalenv xp) x t x' ∧ Matches p H xp s' x' ∧ usage p s' ≤ stackLimit) ∨
      ∃ t₁ t₂ x', Star (Raw.Step F H) (Genv.globalenv xp) x t₁ x' ∧
        (Open.Exhausted xp x' ∨ Frees p ∧ Open.Misused xp x') ∧ t = t₁ ++ t₂ := by
  change Star (Mach.Step returns) (Genv.globalenv p) s t s' at run
  induction run generalizing x t₀ with
  | refl => exact .inl ⟨x, .refl _, match_, small⟩
  | @step s s₁ s₂ t₁ t₂ t step rest eq ih =>
    subst eq
    by_cases fit : usage p s₁ ≤ stackLimit
    · have reach' : (mach p).Star s₀ (t₀ ++ t₁) s₁ := star_right _ reach step rfl
      rcases step_run (F := F) allowed link step match_ fit (proper _ _ _ _ _ init reach step) with
        h | h | misused
      case inr.inr => exact .inr ⟨[], _, x, .refl _, .inr misused, rfl⟩
      all_goals
      obtain ⟨x₁, run₁, match₁⟩ : ∃ x₁, Star (Raw.Step F H) (Genv.globalenv xp) x t₁ x₁ ∧ Matches p H xp s₁ x₁ := by
        first
        | exact h.imp fun _ h => ⟨plus_star _ h.1, h.2⟩
        | (obtain ⟨_, rfl, m⟩ := h; exact ⟨x, .refl _, m⟩)
      rcases ih reach' match₁ fit with ⟨x', run', done⟩ | ⟨u₁, u₂, x', run', full, rfl⟩
      · exact .inl ⟨x', star_trans _ run₁ run' rfl, done⟩
      · exact .inr ⟨t₁ ++ u₁, u₂, x', star_trans _ run₁ run' rfl, full, (List.append_assoc _ _ _).symm⟩
    · obtain ⟨st, fb, ms, m, f, rfl, fn, large⟩ := usage_step link step small fit
      exact .inr ⟨[], _, x, .refl _, .inl (exhausted link match_ fn large), rfl⟩

theorem initial_usage {s : Mach.State} (init : Mach.InitialState p s) : usage p s ≤ stackLimit := by
  cases init with
  | initial_state_intro => exact (by decide : (0 : Int) ≤ stackLimit)

/-- An execution of the source that terminates is one of the target, or the
    target runs out of stack after a part of the events. -/
theorem terminates_or_overflows [ExternalCalls] {F : Open.Meaning} (allowed : Allowed F) (link : Linked p H xp)
    (main : InternalMain p) (proper : ProperCalls p) {t : Trace} {r : Int32}
    (h : ProgramBehaves (mach p) (.Terminates t r)) :
    ProgramBehaves (Raw.semantics F H xp) (.Terminates t r) ∨ ∃ t₁ t₂, t = t₁ ++ t₂ ∧
      (Raw.Overflows F H xp t₁ ∨ Frees p ∧ Raw.Stops F H xp t₁) := by
  cases h with
  | program_runs _ _ init h =>
    cases h with
    | state_terminates _ _ _ run final =>
      obtain ⟨x, start, match_⟩ := matches_initial link main init
      rcases star_run (F := F) allowed link proper init (.refl _) run match_ (initial_usage init) with
        ⟨x', run', m, _⟩ | ⟨t₁, t₂, x', run', full, rfl⟩
      · exact .inl (.program_runs _ _ start (.state_terminates _ _ _ run' (matches_final link m final)))
      · exact .inr ⟨t₁, t₂, rfl, full.imp (fun h => ⟨x, x', start, run', h⟩) fun h => ⟨h.1, x, x', start, run', .inr h.2⟩⟩

/-- **Without a bound on the stack** the expansion of a covered program is
    correct, or its execution runs out of stack. -/
theorem fits_or_overflows [ExternalCalls] {F : Open.Meaning} (allowed : Allowed F) (link : Linked p H xp)
    (main : InternalMain p) (kind : ¬ Frees p) (proper : ProperCalls p) : Fits p ∨ ∃ t, Raw.Overflows F H xp t := by
  refine Classical.or_iff_not_imp_right.mpr fun none s₀ t s t' s' init run step => ?_
  obtain ⟨x, start, match_⟩ := matches_initial link main init
  rcases star_run (F := F) allowed link proper init (.refl _) (star_right _ run step rfl) match_ (initial_usage init) with
    ⟨_, _, _, small⟩ | ⟨t₁, _, x', run', full, _⟩
  · exact small
  · exact absurd ⟨t₁, x, x', start, run', full.resolve_right fun h => kind h.1⟩ none

/-! ## The check without a stack bound -/

/-- What the general proof asks of a program before its expansion, except
    for the bound on its stack. -/
def codeCheck (p : Asm.program) : Bool := coveredProgram p && internalMain p && properProgram p && freeless p

theorem codeCheck_of_static (h : staticCheck tp = true) : codeCheck tp = true := by
  simp only [staticCheck, codeCheck, Bool.and_eq_true] at h ⊢
  exact h.1

/-- The same for programs that can call `free`. -/
def heapCheck (p : Asm.program) : Bool := coveredProgram p && internalMain p && properProgram p

theorem heapCheck_of_code (h : codeCheck tp = true) : heapCheck tp = true := (Bool.and_eq_true_iff.mp h).1

section
variable [ExternalCalls] [CompilerOptions] [Asmexpandaux.InternStringOracle] {F : Open.Meaning}
  (allowed : Allowed F) (quiet : debug () = false) {hooks : Asmexpandaux.DebugHooks}
  (gen : Asmgenproof.match_prog p tp) (exp : Asmexpand.expand_program hooks tp = .ok xp)
include allowed quiet gen exp

/-- **The expansion of a covered program is correct, or its execution runs
    out of stack.** -/
theorem code_forward (check : codeCheck tp = true) :
    ForwardSimulation (mach p) (Raw.semantics F (marks tp) xp) ∨ ∃ t, Raw.Overflows F (marks tp) xp t := by
  simp only [codeCheck, Bool.and_eq_true] at check
  have link := linked quiet gen check.1.1.1 exp
  have main := internalMain_spec gen check.1.1.2
  have proper := proper_calls gen check.1.2
  have kind := freeless_spec gen check.2
  exact (fits_or_overflows allowed link main kind proper).imp_left fun fits =>
    expand_forward allowed link main kind fits proper

/-- **With `malloc` and `free`**: the expanded code terminates as the source
    does, or it stops because it is out of stack or because `free` gets a
    pointer that does not come from `malloc`. -/
theorem heap_terminates (check : heapCheck tp = true) {t : Trace} {r : Int32}
    (h : ProgramBehaves (mach p) (.Terminates t r)) :
    ProgramBehaves (Raw.semantics F (marks tp) xp) (.Terminates t r) ∨
      ∃ t₁ t₂, t = t₁ ++ t₂ ∧ Raw.Stops F (marks tp) xp t₁ := by
  simp only [heapCheck, Bool.and_eq_true] at check
  refine (terminates_or_overflows allowed (linked quiet gen check.1.1 exp) (internalMain_spec gen check.1.2)
    (proper_calls gen check.2) h).imp_right ?_
  rintro ⟨t₁, t₂, e, ⟨x, x', start, run, full⟩ | h⟩
  · exact ⟨t₁, t₂, e, x, x', start, run, .inl full⟩
  · exact ⟨t₁, t₂, e, h.2⟩

theorem code_terminates (check : codeCheck tp = true) {t : Trace} {r : Int32}
    (h : ProgramBehaves (mach p) (.Terminates t r)) :
    ProgramBehaves (Raw.semantics F (marks tp) xp) (.Terminates t r) ∨
      ∃ t₁ t₂, t = t₁ ++ t₂ ∧ Raw.Overflows F (marks tp) xp t₁ := by
  simp only [codeCheck, Bool.and_eq_true] at check
  refine (terminates_or_overflows allowed (linked quiet gen check.1.1.1 exp) (internalMain_spec gen check.1.1.2)
    (proper_calls gen check.1.2) h).imp_right ?_
  rintro ⟨t₁, t₂, e, h⟩
  exact ⟨t₁, t₂, e, h.resolve_right fun h => freeless_spec gen check.2 h.1⟩
end

end Static
end LCC.AsmexpandProof
