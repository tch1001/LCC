/-
  Programs whose output is made with `putchar`, as processes of the A64
  machine. The proofs about the C text use the semantics of external
  functions in which `putchar` succeeds and shows its byte. The process
  calls the kernel, which may give other answers. A program with this
  semantics takes the same steps with the one of `SystemCalls`, for a kernel
  that writes every byte.
-/
import LCC.AArch64.MachineCompiler
import LCC.AArch64.OneRun
import LCC.AArch64.Integration.ObjectWide

namespace LCC.AArch64.Integration
open Smallstep Machine
open Cparser.CSemantics (Objects.Console.printed)

/-! ## Two meanings of external functions -/

/-- Functions with a meaning of their own that makes no events. -/
def quiet : ExternalFunction → Bool
  | .EF_builtin name sg | .EF_runtime name sg => (lookup_builtin_function name sg).isSome
  | .EF_malloc | .EF_free | .EF_memcpy .. | .EF_debug .. => true
  | _ => false

theorem quiet_call {E E' : ExternalCalls} {ef : ExternalFunction} (h : quiet ef) {ge : Senv.T} {vs : List Val}
    {m m' : Mem} {t : Trace} {v : Val} (call : @external_call E ef ge vs m t v m') :
    t = E0 ∧ @external_call E' ef ge vs m t v m' := by
  cases ef <;> try contradiction
  case EF_builtin name sg | EF_runtime name sg =>
    obtain ⟨f, hf⟩ := Option.isSome_iff_exists.mp h
    simp only [external_call, builtin_or_external_sem, hf] at call ⊢
    exact ⟨by cases call; rfl, call⟩
  all_goals exact ⟨by cases call <;> rfl, call⟩

/-- `int putchar(int)` -/
def isPutchar : ExternalFunction → Bool
  | .EF_external name sg => name == "putchar" && SystemCalls.takes sg [.Xint] .Xint
  | _ => false

/-- The program calls `putchar` and nothing else. -/
def onlyPutchar (p : Asm.Program) : Bool :=
  (functions (LCC.Genv.globalenv p)).all (fun (_, f) => f.fn_code.all fun
    | .Pbuiltin ef _ _ => quiet ef
    | _ => true) &&
  (externals (LCC.Genv.globalenv p)).all fun (_, ef) => isPutchar ef

/-- The system calls that write these bytes, one by one. -/
def writes (bytes : List Nat) : Trace :=
  bytes.map fun n : Nat => .Event_syscall "putchar" [.EVint (I32.repr n)] (.EVint 1)

theorem writes_append (a b : List Nat) : writes (a ++ b) = writes a ++ writes b := by
  unfold writes; exact List.map_append

theorem printed_append (a b : Trace) :
    Objects.Console.printed (a ++ b) = Objects.Console.printed a ++ Objects.Console.printed b := List.flatMap_append ..

theorem low_byte (n : Int32) : I32.repr (n.toNat % 256 : Nat) = SystemCalls.lowByte n ∧
    I32.repr ((I32.repr ((BitVec.ofNat 8 n.toNat).toNat : Int)).toNat : Int) = SystemCalls.lowByte n := by
  constructor <;> apply BitVec.eq_of_toNat_eq <;>
    simp only [I32.repr, SystemCalls.lowByte, BitVec.toNat_ofInt, BitVec.toNat_ofNat, BitVec.toNat_setWidth] <;> omega

variable [abi : ABI]

theorem putchar_call {ef : ExternalFunction} (h : isPutchar ef) {ge : Senv.T} {vs : List Val} {m m' : Mem}
    {t : Trace} {v : Val} (call : @external_call console.calls ef ge vs m t v m') :
    @external_call SystemCalls.externalCalls ef ge vs m (writes (Objects.Console.printed t)) v m' := by
  cases ef <;> try contradiction
  rename_i name sg
  simp only [isPutchar, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨rfl, ty⟩ := h
  obtain ⟨hargs, hres, _⟩ := SystemCalls.takes_ok ty
  obtain ⟨Z, model, rfl⟩ := call
  obtain ⟨as, a, Y, has, run, -, rfl, rfl, rfl⟩ := Cparser.CSemantics.Objects.Library.model_iff.mp model
  have unknown : lookup_builtin_function "putchar" sg = none := by
    cases h : lookup_builtin_function "putchar" sg with
    | none => rfl
    | some f => exact absurd (Cfrontend.C2CProof.Objects.special_of_known h) (by decide)
  simp only [console, Cparser.CSemantics.Objects.Library.builtins, unknown] at run
  rw [if_neg (by decide)] at run
  match vs, as, has with
  | [.Vint n], _, rfl =>
    simp only [Cparser.CSemantics.Objects.Console.library, Cparser.CSemantics.Objects.Console.answer, hres] at run
    cases run
    have e := low_byte n
    change SystemCalls.Sem "putchar" sg ge [.Vint n] m' [.Event_syscall "putchar"
      [.EVint (I32.repr ((I32.repr ((BitVec.ofNat 8 n.toNat).toNat : Int)).toNat : Int))] (.EVint 1)]
      (.Vint (I32.repr ((n.toNat % 256 : Nat) : Int))) m'
    rw [e.1, e.2]
    exact .intro SystemCalls.putchar [n] 1 m' (by simp [SystemCalls.service, ty]) (by rw [hargs]; rfl)
  | [], _, rfl => cases run
  | _ :: _ :: _, _, has =>
    rw [List.mapM_cons] at has
    obtain ⟨_, _, has⟩ := Option.bind_eq_some_iff.mp has
    obtain ⟨_, more, has⟩ := Option.bind_eq_some_iff.mp has
    cases has
    rw [List.mapM_cons] at more
    obtain ⟨_, _, more⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨_, _, more⟩ := Option.bind_eq_some_iff.mp more
    cases more
    simp [Cparser.CSemantics.Objects.Console.library] at run
    cases run
  | [.Vlong _], _, rfl | [.Vfloat _], _, rfl | [.Vsingle _], _, rfl | [.Vptr ..], _, rfl => cases run
  | [.Vundef], _, has => cases has

/-! ## Executions -/

section
variable {a : Archi.AbiKind} {rel : Asm.Relocation} {N : Int} {p : Asm.Program} {s s' : Asm.State} {t : Trace}

theorem putchar_step (only : onlyPutchar p)
    (h : @Expanded.Step console.calls a rel (LCC.Genv.globalenv p) s t s') :
    @Expanded.Step SystemCalls.externalCalls a rel (LCC.Genv.globalenv p) s
      (writes (Objects.Console.printed t)) s' := by
  simp only [onlyPutchar, Bool.and_eq_true, List.all_eq_true] at only
  letI := SystemCalls.externalCalls
  cases h with
  | internal b ofs f i rs m rs' m' h₁ h₂ h₃ h₄ h₅ => exact .internal b ofs f i rs m rs' m' h₁ h₂ h₃ h₄ h₅
  | builtin b ofs f ef args res rs m vargs t v rs' m' lbl body h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h =>
    have := only.1 _ (mem_functions h₂) (.Pbuiltin ef args res) (by
      obtain ⟨pre, suf, code, _⟩ := find_split h₃
      rw [code]
      simp)
    obtain ⟨rfl, h₉⟩ := quiet_call (E' := SystemCalls.externalCalls) this h₉
    exact .builtin b ofs f ef args res rs m vargs _ v rs' m' lbl body h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h
  | external b ef args v rs m m₁ t rs' m' h₁ h₂ h₃ h₄ h₅ h₆ h =>
    exact .external b ef args v rs m m₁ _ rs' m' h₁ h₂ h₃ h₄ h₅ (putchar_call (only.2 _ (mem_externals h₂)) h₆) h

theorem putchar_star (only : onlyPutchar p) (h : Star (@Expanded.Step console.calls a rel) (LCC.Genv.globalenv p) s t s') :
    Star (@Expanded.Step SystemCalls.externalCalls a rel) (LCC.Genv.globalenv p) s
      (writes (Objects.Console.printed t)) s' := by
  induction h with
  | refl => exact .refl _
  | step h _ e ih =>
    subst e
    refine .step (putchar_step only h) ih ?_
    exact (congrArg writes (printed_append ..)).trans (writes_append ..)

/-- The program terminates with the bytes that it printed as system calls. -/
theorem putchar_terminates (only : onlyPutchar p) {r : Int32}
    (h : ProgramBehaves (@Expanded.semantics console.calls a rel N p) (.Terminates t r)) :
    ProgramBehaves (@Expanded.semantics SystemCalls.externalCalls a rel N p)
      (.Terminates (writes (Objects.Console.printed t)) r) := by
  cases h with
  | program_runs s _ init run =>
    cases run with
    | state_terminates _ _ _ run final => exact .program_runs _ _ init (.state_terminates _ _ _ (putchar_star only run) final)
end

/-! ## The process -/

/-- A kernel that writes every byte. -/
def writing : World where
  io _ name _ := if name = "putchar" then some (.EVint 1) else none
  vload _ _ _ _ := none
  vstore _ _ _ _ _ := none
  history := []

omit abi in
theorem writes_possible (bytes : List Nat) : ∀ w : World, w.io = writing.io → ∃ w', PossibleTrace w (writes bytes) w' := by
  induction bytes with
  | nil => exact fun w _ => ⟨w, .possible_trace_nil w⟩
  | cons b bytes ih =>
    intro w hw
    cases h : nextworld_io w "putchar" [.EVint (I32.repr b)] with
    | none => simp [nextworld_io, hw, writing] at h
    | some x =>
      obtain ⟨v, w₁⟩ := x
      have hv : v = .EVint 1 ∧ w₁.io = writing.io := by
        unfold nextworld_io at h
        rw [hw] at h
        cases h
        exact ⟨rfl, hw⟩
      obtain ⟨rfl, hw₁⟩ := hv
      obtain ⟨w', h'⟩ := ih w₁ hw₁
      exact ⟨w', .possible_trace_cons (.possible_event_syscall _ _ _ _ _ h) h'⟩

/-- **The words in memory as a process.** With a kernel that writes every
    byte, the process has exactly one behavior: it writes the bytes that
    `putchar` prints, one by one, and `main` returns `r`. -/
theorem process_exact {a : Archi.AbiKind} {N lo : Nat} {p : Asm.Program} {i : Loading} {t : Trace} {r : Int32}
    (exact_ : ∀ rel, ProgramBehaves (@Expanded.semantics console.calls a rel N p) (.Terminates t r))
    (only : onlyPutchar p) (loads : load p lo N Machine.stub = some i) (stubs : onlyStubs p)
    {s : MState} (launch : Launch i N s) (b : ProgramBehavior) :
    ProgramBehaves (process (LCC.Genv.to_senv (LCC.Genv.globalenv p)) s) b ∧ possible_behavior writing b ↔
      b = .Terminates (writes (Objects.Console.printed t)) r := by
  letI := SystemCalls.externalCalls
  have library := stubs_faithful (load_stub loads) a (Reserved i.lo i.mid) N stubs
  have sim := compose_forward_simulations (Machine.machine_forward library (load_launch loads rfl launch))
    (process_forward i _ s)
  have run := forward_simulation_same_safe_behavior sim (putchar_terminates only (exact_ _)) trivial
  obtain ⟨w', possible⟩ := writes_possible (Objects.Console.printed t) writing rfl
  constructor
  · rintro ⟨h, allowed⟩
    exact terminates_only (process_determinate _ s) run possible h allowed
  · rintro rfl
    exact ⟨run, w', possible⟩

end LCC.AArch64.Integration
