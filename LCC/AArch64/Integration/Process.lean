/-
  Programs that use `putchar` and `exit`, as processes of the A64 machine.

  The proofs about the C text use the semantics of external functions in which
  `putchar` succeeds and shows its byte. The process calls the kernel, which
  may give other answers. A program with this semantics takes the same steps
  with the one of `SystemCalls`, for a kernel that writes every byte.

  In all languages before the machine `exit` returns, as the semantics of
  external functions cannot say otherwise. `Machine.running` describes the
  process as Linux runs it: it ends with the system call, and what the program
  would do afterwards does not matter. If `main` returns, the start-up code
  calls `exit_group` with its result.
-/
import LCC.AArch64.MachineCompiler
import LCC.AArch64.Machine.Elf
import LCC.AArch64.OneRun
import LCC.AArch64.Cfrontend.C2CObjectWiden
import LCC.AArch64.Cparser.ObjectBuiltin
import LCC.AArch64.Integration.ExtraCall

namespace LCC.AArch64.Integration
open Smallstep Machine
open Cparser.CSemantics (Objects.Library)

/-! ## The library -/

/-- `putchar` with success, and `exit`. -/
def system : Objects.Library := fun name _ args =>
  match name, args with
  | "putchar", [.int n] => .done ⟨.Vint (SystemCalls.lowByte n), some (name, [.EVint (SystemCalls.lowByte n)])⟩
  | "exit", [.int n] => .done ⟨.Vundef, some (name, [.EVint (SystemCalls.lowByte n)])⟩
  | _, _ => .fail

/-- The same with all builtin functions. -/
def device : Objects.Library := system.builtins

theorem agrees_device [ABI] : @Cfrontend.C2CProof.Objects.Agrees device.calls device.model := .builtins _

/-- What a program does up to its first `exit`, or up to the return of `main`
    with the value `r`: the bytes that it writes, and the status. -/
def outcome (r : Int32) : Trace → Option (List Int32 × Int32)
  | [] => some ([], SystemCalls.lowByte r)
  | .Event_annot "putchar" [.EVint n] :: t => (outcome r t).map fun (l, r) => (n :: l, r)
  | .Event_annot "exit" [.EVint n] :: _ => some ([], n)
  | _ => none

/-! ## Two meanings of external functions -/

/-- The event of a function of the library as a system call that succeeds. -/
def asCall : Event → Event
  | .Event_annot name args => .Event_syscall name args (.EVint 1)
  | e => e

/-- The system calls that write these bytes, one by one. -/
def writes (bytes : List Int32) : Trace := bytes.map fun n => .Event_syscall "putchar" [.EVint n] (.EVint 1)

theorem outcome_calls {r : Int32} {t : Trace} {bytes : List Int32} {status : Int32} (h : outcome r t = some (bytes, status)) :
    (∃ rest, t.map asCall = writes bytes ++ .Event_syscall "exit" [.EVint status] (.EVint 1) :: rest) ∨
      t.map asCall = writes bytes ∧ status = SystemCalls.lowByte r := by
  induction t generalizing bytes with
  | nil => cases h; exact .inr ⟨rfl, rfl⟩
  | cons e t ih =>
    unfold outcome at h
    split at h <;> try contradiction
    · rename_i eq
      cases eq
      obtain ⟨⟨l, r⟩, h, eq⟩ := Option.map_eq_some_iff.mp h
      cases eq
      rcases ih h with ⟨rest, e⟩ | ⟨e, last⟩
      · exact .inl ⟨rest, by rw [List.map_cons, e]; rfl⟩
      · exact .inr ⟨by rw [List.map_cons, e]; rfl, last⟩
    · rename_i eq
      cases eq
      cases h
      exact .inl ⟨_, rfl⟩

/-- Functions with a meaning of their own that makes no system calls. -/
def quiet : ExternalFunction → Bool
  | .EF_builtin name sg | .EF_runtime name sg => (lookup_builtin_function name sg).isSome || (ExtraBuiltin.lookup name sg).isSome
  | .EF_malloc | .EF_free | .EF_memcpy .. | .EF_debug .. | .EF_vload _ | .EF_vstore _ => true
  | _ => false

theorem system_plain : Plain system := by
  intro name h sg args
  simp only [extraBuiltins, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem quiet_call [ABI] {ef : ExternalFunction} (h : quiet ef) {ge : Senv.T} {vs : List Val}
    {m m' : Mem} {t : Trace} {v : Val} (call : @external_call device.calls ef ge vs m t v m') :
    @external_call SystemCalls.externalCalls ef ge vs m (t.map asCall) v m' := by
  cases ef <;> try contradiction
  case EF_vload | EF_vstore =>
    have e : t.map asCall = t := by cases call; rename_i h; cases h <;> rfl
    rw [e]
    exact call
  case EF_builtin name sg | EF_runtime name sg =>
    simp only [external_call, builtin_or_external_sem] at call ⊢
    cases hf : lookup_builtin standard_builtin_sig name sg standard_builtin_table with
    | some f =>
      rw [hf] at call
      have e : t = E0 := by cases call; rfl
      subst e
      exact call
    | none =>
      rw [hf] at call
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (show (ExtraBuiltin.lookup name sg).isSome = true by simpa [quiet, hf] using h)
      obtain ⟨Z, model, rfl⟩ := call
      obtain ⟨rfl, rfl, value⟩ := extra_call system_plain hb model
      change SystemCalls.function name sg ge vs _ _ _ _
      rw [SystemCalls.function_extra hb]
      exact .intro _ _ _ value
  all_goals
    have e : t = E0 := by cases call <;> rfl
    subst e
    exact call

/-- `putchar` and `exit` with their types. -/
def isService : ExternalFunction → Bool
  | .EF_external name sg => (name == "putchar" || name == "exit") && (SystemCalls.service name sg).isSome
  | _ => false

/-- All that the program calls has a meaning in `SystemCalls`. -/
def onlyServices (p : Asm.Program) : Bool :=
  (functions (LCC.Genv.globalenv p)).all (fun (_, f) => f.fn_code.all fun
    | .Pbuiltin ef _ _ => quiet ef
    | _ => true) &&
  (externals (LCC.Genv.globalenv p)).all fun (_, ef) => isService ef

variable [abi : ABI]

theorem service_call {ef : ExternalFunction} (h : isService ef) {ge : Senv.T} {vs : List Val} {m m' : Mem}
    {t : Trace} {v : Val} (call : @external_call device.calls ef ge vs m t v m') :
    @external_call SystemCalls.externalCalls ef ge vs m (t.map asCall) v m' := by
  cases ef <;> try contradiction
  rename_i name sg
  simp only [isService, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨names, h⟩ := h
  obtain ⟨sv, service⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨len, -, -⟩ := SystemCalls.service_args service
  obtain ⟨Z, model, rfl⟩ := call
  obtain ⟨as, answer, Y, has, run, -, rfl, rfl, rfl⟩ := Cparser.CSemantics.Objects.Library.model_iff.mp model
  have unknown : lookup_builtin_function name sg = none := by
    cases known : lookup_builtin_function name sg with
    | none => rfl
    | some f =>
      have := Cfrontend.C2CProof.Objects.special_of_known known
      rcases names with rfl | rfl <;> exact absurd this (by decide)
  have other : Cparser.CSemantics.Objects.builtinNames.contains name = false := by
    rcases names with rfl | rfl <;> decide
  simp only [device, Cparser.CSemantics.Objects.Library.builtins, unknown, other] at run
  have one : ∃ n, vs = [.Vint n] ∧ as = [.int n] := by
    cases as with
    | nil => rcases names with rfl | rfl <;> cases run
    | cons a as =>
      cases as with
      | cons => rcases names with rfl | rfl <;> cases a <;> cases run
      | nil =>
        cases a with
        | int n =>
          cases vs with
          | nil => cases has
          | cons v vs =>
            rw [List.mapM_cons] at has
            obtain ⟨a, ha, has⟩ := Option.bind_eq_some_iff.mp has
            obtain ⟨as, more, has⟩ := Option.bind_eq_some_iff.mp has
            cases has
            cases vs with
            | cons w vs =>
              rw [List.mapM_cons] at more
              obtain ⟨_, _, more⟩ := Option.bind_eq_some_iff.mp more
              obtain ⟨_, _, more⟩ := Option.bind_eq_some_iff.mp more
              cases more
            | nil => cases v <;> cases ha; exact ⟨n, rfl, rfl⟩
        | _ => rcases names with rfl | rfl <;> cases run
  obtain ⟨n, rfl, rfl⟩ := one
  rcases names with rfl | rfl
  · cases run
    simp only [SystemCalls.service, if_true] at service
    split at service <;> cases service
    rename_i ty
    exact .intro SystemCalls.putchar [n] 1 m' (by simp [SystemCalls.service, ty]) (by rw [(SystemCalls.takes_ok ty).1]; rfl)
  · cases run
    have ty : SystemCalls.takes sg [.Xint] .Xvoid = true := by
      by_contra no
      simp [SystemCalls.service, no] at service
    exact .intro SystemCalls.exit [n] 1 m' (by simp [SystemCalls.service, ty]) (by rw [(SystemCalls.takes_ok ty).1]; rfl)

/-! ## Executions -/

section
variable {a : Archi.AbiKind} {rel : Asm.Relocation} {N : Int} {p : Asm.Program} {s s' : Asm.State} {t : Trace}

theorem service_step (only : onlyServices p)
    (h : @Expanded.Step device.calls a rel (LCC.Genv.globalenv p) s t s') :
    @Expanded.Step SystemCalls.externalCalls a rel (LCC.Genv.globalenv p) s (t.map asCall) s' := by
  simp only [onlyServices, Bool.and_eq_true, List.all_eq_true] at only
  letI := SystemCalls.externalCalls
  cases h with
  | internal b ofs f i rs m rs' m' h₁ h₂ h₃ h₄ h₅ => exact .internal b ofs f i rs m rs' m' h₁ h₂ h₃ h₄ h₅
  | builtin b ofs f ef args res rs m vargs t v rs' m' lbl body h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h =>
    have := only.1 _ (mem_functions h₂) (.Pbuiltin ef args res) (by
      obtain ⟨pre, suf, code, _⟩ := find_split h₃
      rw [code]
      simp)
    exact .builtin b ofs f ef args res rs m vargs _ v rs' m' lbl body h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ (quiet_call this h₉) h
  | external b ef args v rs m m₁ t rs' m' h₁ h₂ h₃ h₄ h₅ h₆ h =>
    exact .external b ef args v rs m m₁ _ rs' m' h₁ h₂ h₃ h₄ h₅ (service_call (only.2 _ (mem_externals h₂)) h₆) h

theorem service_star (only : onlyServices p) (h : Star (@Expanded.Step device.calls a rel) (LCC.Genv.globalenv p) s t s') :
    Star (@Expanded.Step SystemCalls.externalCalls a rel) (LCC.Genv.globalenv p) s (t.map asCall) s' := by
  induction h with
  | refl => exact .refl _
  | step h _ e ih =>
    subst e
    exact .step (service_step only h) ih List.map_append

/-- The program terminates with system calls as its events. -/
theorem service_terminates [Caller] (only : onlyServices p) {r : Int32}
    (h : ProgramBehaves (@Expanded.semantics _ device.calls a rel N p) (.Terminates t r)) :
    ProgramBehaves (@Expanded.semantics _ SystemCalls.externalCalls a rel N p) (.Terminates (t.map asCall) r) := by
  cases h with
  | program_runs s _ init run =>
    cases run with
    | state_terminates _ _ _ run final =>
      exact .program_runs _ _ init (.state_terminates _ _ _ (service_star only run) final)
end

/-! ## The process -/

omit abi in
/-- A run of the process with a call of `exit`, up to this call. -/
theorem run_until_exit {zones : Zones} {s s' : MState} {t : Trace} (h : Star (fun _ : Unit => ProcessStep zones) () s t s')
    {bytes : List Int32} {status answer : Int32} {rest : Trace}
    (e : t = writes bytes ++ .Event_syscall "exit" [.EVint status] (.EVint answer) :: rest) (symbols : Senv.T) (start : MState) :
    ∃ s₁, (running zones symbols start).Star s (writes bytes) s₁ ∧ Ends zones s₁ status := by
  induction h generalizing bytes with
  | refl => cases bytes <;> contradiction
  | step h _ eq ih =>
    subst eq
    cases h with
    | instruction allowed h =>
      obtain ⟨s₁, run, final⟩ := ih e
      refine ⟨s₁, .step ⟨.instruction allowed h, ?_⟩ run rfl, final⟩
      rintro _ ⟨_, word, _⟩
      rw [advance_svc word] at h
      contradiction
    | service allowed word h =>
      have step := ProcessStep.service allowed word h
      cases h with
      | read => cases bytes <;> simp [writes, Eapp] at e
      | write r number =>
        cases bytes with
        | nil => simp [writes, Eapp] at e
        | cons n bytes =>
          rw [show ∀ (e : Event) (t : Trace), [e] ** t = e :: t from fun _ _ => rfl] at e
          injection e with head tail
          obtain ⟨s₁, run, final⟩ := ih tail
          cases head
          refine ⟨s₁, .step ⟨step, ?_⟩ run rfl, final⟩
          rintro _ ⟨_, _, exit⟩
          exact absurd (number.symm.trans exit) (by decide)
      | exit r number =>
        cases bytes with
        | cons => simp [writes, Eapp] at e
        | nil =>
          injection e with head
          cases head
          exact ⟨_, .refl _, .intro allowed word number⟩

omit abi in
/-- A run without `exit`. -/
theorem run_until_return {zones : Zones} {s s' : MState} {t : Trace} (h : Star (fun _ : Unit => ProcessStep zones) () s t s')
    {bytes : List Int32} (e : t = writes bytes) (symbols : Senv.T) (start : MState) :
    (running zones symbols start).Star s (writes bytes) s' := by
  subst e
  have no : ∀ e ∈ writes bytes, isExit e = false := by
    intro e h
    obtain ⟨n, -, rfl⟩ := List.mem_map.mp h
    rfl
  generalize writes bytes = t at h no
  induction h with
  | refl => exact .refl _
  | step h _ e ih =>
    subst e
    refine .step ⟨h, fun r ends => ?_⟩ (ih fun e he => no e (List.mem_append_right _ he)) rfl
    cases ends with
    | intro allowed word number =>
      cases h with
      | instruction _ h => rw [advance_svc word] at h; contradiction
      | service _ _ h =>
        cases h with
        | write _ other => exact absurd (number.symm.trans other) (by decide)
        | read _ other => exact absurd (number.symm.trans other) (by decide)
        | exit => exact absurd (no _ (List.mem_append_left _ (List.mem_singleton.mpr rfl))) (by simp [isExit])

/-- A kernel that writes every byte. -/
def writing : World where
  io _ name _ := if name = "putchar" then some (.EVint 1) else none
  vload _ _ _ _ := none
  vstore _ _ _ _ _ := none
  history := []

omit abi in
theorem writes_possible (bytes : List Int32) : ∀ w : World, w.io = writing.io → ∃ w', PossibleTrace w (writes bytes) w' := by
  induction bytes with
  | nil => exact fun w _ => ⟨w, .possible_trace_nil w⟩
  | cons b bytes ih =>
    intro w hw
    cases h : nextworld_io w "putchar" [.EVint b] with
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

attribute [local instance] Elf.caller in
/-- **The file as a process.** With a kernel that writes every byte, the
    process has exactly one behavior: it writes the bytes that the program
    gives to `putchar`, one by one, and ends with the status that the program
    gives to `exit` or returns from `main`. -/
theorem process_exact {a : Archi.AbiKind} {N lo : Nat} {p : Asm.Program} {i : Loading} {f : ByteArray} {t : Trace} {r : Int32}
    (exact_ : ∀ rel, ProgramBehaves (@Expanded.semantics _ device.calls a rel N p) (.Terminates t r))
    {bytes : List Int32} {status : Int32} (out : outcome r t = some (bytes, status))
    (only : onlyServices p) {align : Ident → Nat} (loads : load p align lo N Machine.stub = some i) (stubs : onlyStubs p) (written : Elf.write i = some f)
    {s : MState} (started : Elf.Started f N s) (symbols : Senv.T) (b : ProgramBehavior) :
    ProgramBehaves (running (Elf.zones f N s.sp) symbols s) b ∧ possible_behavior writing b ↔
      b = .Terminates (writes bytes) status := by
  letI := SystemCalls.externalCalls
  obtain ⟨s', step, sp, ne, ne', launch⟩ := Elf.started_launch written started
  have library := stubs_faithful (load_stub loads) a (i.zones N s'.sp) N stubs
  have start := process_before step ne ne' (LCC.Genv.to_senv (LCC.Genv.globalenv p))
  rw [← launch.link] at start
  have sim := compose_forward_simulations (Machine.machine_forward library (load_launch loads rfl launch))
    (compose_forward_simulations (process_forward i _ s' (sp ▸ Elf.written_zones written _) launch.outside) start)
  rw [launch.link] at sim
  have run := forward_simulation_same_safe_behavior sim (service_terminates only (exact_ _)) trivial
  have run : ProgramBehaves (running (Elf.zones f N s.sp) symbols s) (.Terminates (writes bytes) status) := by
    cases run with
    | program_runs _ _ init run =>
      cases init
      cases run with
      | state_terminates _ s₁ _ run final =>
        have run : Star (fun _ : Unit => ProcessStep (Elf.zones f N s.sp)) () s (t.map asCall) s₁ :=
          Star.imp run fun _ _ _ h => h.1
        rcases outcome_calls out with ⟨rest, trace⟩ | ⟨trace, rfl⟩
        · obtain ⟨s₁, run, final⟩ := run_until_exit run trace symbols s
          exact .program_runs (L := running (Elf.zones f N s.sp) symbols s) s _ rfl (.state_terminates _ _ _ run final)
        · obtain ⟨s₂, no, step, ends⟩ := Elf.returned written started run final.pc
          rw [← final.value] at ends
          have run : (running (Elf.zones f N s.sp) symbols s).Star s (writes bytes) s₂ :=
            star_right _ (run_until_return run trace symbols s) ⟨step, no⟩ (E0_right _).symm
          exact .program_runs (L := running (Elf.zones f N s.sp) symbols s) s _ rfl (.state_terminates _ _ _ run ends)
  obtain ⟨w', possible⟩ := writes_possible bytes writing rfl
  constructor
  · rintro ⟨h, allowed⟩
    exact terminates_only (running_determinate _ _ s) run possible h allowed
  · rintro rfl
    exact ⟨run, w', possible⟩

end LCC.AArch64.Integration
