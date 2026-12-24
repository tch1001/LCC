/- A complete program as a Linux process that writes and reads.

   Next to the functions for 64-bit integers, the library has `putchar` and
   `getchar`, whose code asks the kernel (`Kernel.lean`). The process is the
   one of `Process.lean` with one more kind of step: at `svc #0` with the
   number of `write` or `read` in R7, the kernel answers, and the answer is
   an event. -/
import LCC.ARM.Machine.Kernel

namespace LCC.ARM.A32
open Asm Preg LCC.Smallstep
open Expanded (Regs)
open Asmexpand (fixup_result fixup_arguments)

attribute [local instance] byteOffsets

variable {t : Target} {Z : Zones} {cfg : Config} {s s' q : MState} {l : List Item} {base buffer : Address} {nr file : BitVec 8}
  {ok ok' : Eventval → Prop} {tr tr' : ARM.Trace} {soft : Bool} {entry : Address → Option ExternalFunction}
  {name : String} {sg : Signature}

/-! ## The library -/

/-- The number of the request and the file descriptor: `write` to standard
    output for `putchar`, `read` from standard input for `getchar`. -/
def request (name : String) (sg : Signature) : Option (BitVec 8 × BitVec 8) :=
  if name = "putchar" ∧ sg = Service.putchar.sg then some (4, 1)
  else if name = "getchar" ∧ sg = Service.getchar.sg then some (3, 0)
  else none

theorem request_cases (h : request name sg = some (nr, file)) :
    Service.find name sg = some Service.putchar ∧ sg = Service.putchar.sg ∧ nr = 4 ∧ file = 1 ∨
    Service.find name sg = some Service.getchar ∧ sg = Service.getchar.sg ∧ nr = 3 ∧ file = 0 := by
  unfold request at h
  unfold Service.find
  split at h
  · next e => cases h; exact .inl ⟨if_pos e, e.2, rfl, rfl⟩
  · next ne =>
    split at h
    · next e => cases h; exact .inr ⟨by rw [if_neg ne, if_pos e], e.2, rfl, rfl⟩
    · cases h

/-- The code of a function that asks the kernel. -/
def routineOf (buffer : Address) : ExternalFunction → Option (List Item)
  | .EF_external name sg => (request name sg).map fun x => routine x.1 x.2 buffer
  | _ => none

/-- The code of a function that the program does not define. -/
def provided (soft : Bool) (buffer : Address) (ef : ExternalFunction) : Option (List Item) :=
  match stub soft ef with
  | some st => some st.code
  | none => routineOf buffer ef

/-- Which functions have code does not depend on the address of the byte. -/
theorem provided_some {ef : ExternalFunction} (b b' : Address) (h : provided soft b ef ≠ none) : provided soft b' ef ≠ none := by
  unfold provided at h ⊢
  cases hst : stub soft ef with
  | some st => simp
  | none =>
    rw [hst] at h
    cases ef with
    | EF_external name sg =>
      simp only [routineOf, ne_eq, Option.map_eq_none_iff] at h ⊢
      exact h
    | _ => exact absurd rfl h

/-- The library of a process: the functions of `Stubs.lean` run as machine
    code, and `putchar` and `getchar` do what their code does, with the answer
    of the kernel in the middle. `ok` says which answers there are. -/
def hosted (soft : Bool) (t : Target) (ok : Eventval → Prop) (buffer : Address) (Z : Zones)
    (entry : Address → Option ExternalFunction) : Library where
  entry := entry
  run ef s tr s' := (runtime soft t Z entry).run ef s tr s' ∨
    ∃ name sg nr file q, ef = .EF_external name sg ∧ request name sg = some (nr, file) ∧
      Kernel ok Z (ask nr file buffer s) tr q ∧ s' = back q

variable [Caller] {size : Int} {p : Asm.Program} {address : Ident → Option Address}

omit [Caller] in
/-- After a call, the registers that it must keep stand for what they stood for. -/
theorem Core.kept {A : Place} {rs : Regset} (h : Core A rs s) (keeps : Keeps s s') : Core A (undef_caller_save_regs rs) s' := by
  refine ⟨fun i => ?_, fun f => ?_, fun c => ?_⟩
  · cases i <;> first
      | exact (congrArg (Rep A _) (keeps.x _ (by decide))).mpr (h.x _)
      | exact trivial
  · cases f <;> first
      | exact (congrArg (RepD A _) (keeps.d _ (by decide))).mpr (h.d _)
      | exact trivial
  · cases c <;> exact .undef _

omit [Caller] in
/-- A result of type `int` is in R0. -/
theorem returned_int (little : cfg.big_endian = false) {sg : Signature} (res : sg.sig_res = .Xint) (v : Val) (r : Regs) :
    returned cfg sg v r = .of (set (undef_caller_save_regs r.rs) (.IR .IR0) v) := by
  have e : proj_sig_res sg = .Tint := by rw [proj_sig_res, res]; rfl
  unfold returned fixup_result Asmexpand.resultCopies loc_external_result loc_result useHF
  rw [little, e]
  split <;> rfl

omit [Caller] in
/-- Arguments of type `int`, at most one, are in R0, and nothing is moved. -/
theorem passed_int (little : cfg.big_endian = false) {sg : Signature} (h : sg = Service.putchar.sg ∨ sg = Service.getchar.sg) :
    fixup_arguments cfg .incoming sg = [] ∧ loc_arguments cfg sg = sg.sig_args.map fun _ => .One (.R .R0) := by
  unfold fixup_arguments Asmexpand.argumentCopies loc_arguments useHF
  rw [little]
  rcases h with rfl | rfl <;> cases cfg.abi <;> exact ⟨rfl, rfl⟩

theorem hosted_faithful (little : cfg.big_endian = false) (free : ¬ Z.fixed buffer) (seen : Z.readable buffer)
    (known : ∀ b ef, (Genv.globalenv p).find_funct_ptr b = some (.External ef) → provided cfg.soft buffer ef ≠ none) :
    Faithful cfg (Events.external_call cfg Events.hosted) size p Z address
      (hosted cfg.soft cfg.target (Typed (Genv.globalenv p).toSenv) buffer Z entry) where
  determ := by
    rintro ef s s₁ s₂ t₁ t₂ (⟨rfl, st, h₁, w₁⟩ | ⟨name, sg, nr, file, q, rfl, hr, k, rfl⟩)
      (⟨rfl, st', h₂, w₂⟩ | ⟨name', sg', nr', file', q', e, hr', k', rfl⟩)
    · cases h₁.symm.trans h₂
      exact ⟨.silent, fun _ => w₁.determ w₂ (stub_small h₁).1⟩
    · subst e; cases h₁
    · cases h₂
    · cases e
      cases hr.symm.trans hr'
      obtain ⟨m, eq⟩ := k.determ k'
      exact ⟨m, fun e => congrArg back (eq e)⟩
  events := by
    rintro ef s s' tr (⟨rfl, -⟩ | ⟨name, sg, nr, file, q, rfl, hr, k, rfl⟩)
    · exact Nat.zero_le _
    · exact k.single
  simulates := by
    intro A r r' m m' s b ef args v tr _ start world hpc func ha hr hargs he
    cases hst : stub cfg.soft ef with
    | some st =>
      obtain ⟨s', run, pc, keep, st'⟩ := runtime_simulates (entry := entry) little hst start hr hargs he
      exact ⟨A, s', fun _ _ h => h, .inl run, pc, keep, st'⟩
    | none =>
      have hp := known b ef func
      unfold provided at hp
      rw [hst] at hp
      cases ef with
      | EF_external name sg =>
        obtain ⟨⟨nr, file⟩, hreq⟩ := Option.ne_none_iff_exists'.mp (fun e => hp (by simp only [routineOf, e, Option.map_none]) : request name sg ≠ none)
        have he : (match Service.find name sg with | some s => s.sem | none => Events.syscall name sg)
            (Genv.globalenv p).toSenv args m tr v m' := he
        have done : ∀ {ev : Eventval} {v₀ : Val} {q : MState} {x : Int32}, Events.EventvalMatch (Genv.globalenv p).toSenv ev .Tint v₀ →
            sg.sig_res = .Xint → r' = r → Kernel (Typed (Genv.globalenv p).toSenv) Z (ask nr file buffer s) tr q → (back q).x 0 = x →
            ∃ A' s', (∀ b a, A b = some a → A' b = some a) ∧
              (hosted cfg.soft cfg.target (Typed (Genv.globalenv p).toSenv) buffer Z entry).run (.EF_external name sg) s tr s' ∧
              s'.pc = s.x 14 ∧ (∀ x, Z.fixed x → s'.mem x = s.mem x) ∧ Start A' Z (returned cfg sg (.Vint x) r') m s' := by
          intro ev v₀ q x match_ res same k value
          obtain ⟨pc, keeps⟩ := back_keeps k
          refine ⟨A, back q, fun _ _ h => h, .inr ⟨name, sg, nr, file, q, rfl, hreq, k, rfl⟩, pc, fun x _ => by rw [keeps.mem],
            ?_, by rw [keeps.mem]; exact start.mem, start.layout⟩
          rw [returned_int little res, same]
          exact Core.of ((start.regs.core.kept keeps).hold .IR0 value)
        rcases request_cases hreq with ⟨find, rfl, rfl, rfl⟩ | ⟨find, rfl, rfl, rfl⟩ <;> rw [find] at he
        · obtain ⟨copies, locs⟩ := passed_int (cfg := cfg) little (.inl rfl)
          change r' = Expanded.moves (fixup_arguments cfg .incoming Service.putchar.sg) r at hr
          rw [copies] at hr
          obtain rfl : r' = r := hr
          cases he with
          | intro shown match_ =>
            obtain ⟨n, rfl, rfl⟩ := Service.putchar_shown shown
            change (loc_arguments cfg Service.putchar.sg).mapM (extcall_arg_pair cfg r'.rs m) = some [.Vint n] at hargs
            rw [locs] at hargs
            have arg : r'.rs (.IR .IR0) = .Vint n := by
              have : some [r'.rs (.IR .IR0)] = some [Val.Vint n] := hargs
              exact (List.cons.inj (Option.some.inj this)).1
            have x0 : s.x 0 = n := by
              have := start.regs.core.x .IR0
              rw [arg] at this
              exact this
            obtain ⟨q, k, value⟩ := put_request (ok := Typed (Genv.globalenv p).toSenv) (Z := Z) (s := s) (buffer := buffer)
              ⟨match_.valid, match_.eventval_type⟩ seen
            rw [x0] at k value
            exact done match_ rfl rfl k (value.trans (by rw [answer_of match_]; rfl))
        · obtain ⟨copies, locs⟩ := passed_int (cfg := cfg) little (.inr rfl)
          change r' = Expanded.moves (fixup_arguments cfg .incoming Service.getchar.sg) r at hr
          rw [copies] at hr
          obtain rfl : r' = r := hr
          cases he with
          | intro shown match_ =>
            obtain ⟨rfl, rfl⟩ := Service.getchar_shown shown
            obtain ⟨q, k, value⟩ := get_request (ok := Typed (Genv.globalenv p).toSenv) (Z := Z) (s := s) (buffer := buffer)
              ⟨match_.valid, match_.eventval_type⟩ free
            exact done match_ rfl rfl k (value.trans (by rw [answer_of match_]; rfl))
      | _ => exact absurd rfl hp

/-! ## The machine with the kernel -/

omit [Caller] in
theorem svc_stuck (al : aligned s.pc 4 = true) (word : fetch s = svc) : advance t s = none := by
  have : decode svc = none := by decide
  rw [advance, if_pos al, word, this]
  rfl

/-- What a process does next: an instruction, or at `svc #0` the kernel
    answers a request. -/
inductive Turn (t : Target) (ok : Eventval → Prop) (Z : Zones) : MState → ARM.Trace → MState → Prop where
  | instruction {s s' : MState} (code : Z.runs s) (h : advance t s = some s') (quiet : Z.allows s s') : Turn t ok Z s [] s'
  | request {s s' : MState} {tr : ARM.Trace} (al : aligned s.pc 4 = true) (code : Z.runs s) (word : fetch s = svc)
      (h : Kernel ok Z s tr s') : Turn t ok Z s tr s'

omit [Caller] in
theorem Turn.keep (h : Turn t ok Z s tr s') : ∀ x, Z.fixed x → s'.mem x = s.mem x := by
  cases h with
  | instruction _ h quiet => exact quiet.keep h
  | request _ _ _ h => exact h.keep

omit [Caller] in
theorem Turn.single (h : Turn t ok Z s tr s') : tr.length ≤ 1 := by
  cases h with
  | instruction => exact Nat.zero_le _
  | request _ _ _ h => exact h.single

omit [Caller] in
/-- The request to end the process is neither of the two. -/
theorem Ends.rests {n : Int32} (h : Ends Z s n) : ¬ Turn t ok Z s tr s' := by
  intro turn
  cases turn with
  | instruction _ h' => rw [h.stuck] at h'; contradiction
  | request _ _ _ k =>
    cases k with
    | write _ request => exact absurd (h.2.2.1.symm.trans request) (by decide)
    | read _ request => exact absurd (h.2.2.1.symm.trans request) (by decide)

/-- The machine that runs the words in its memory and asks the kernel, up to
    the return of `main`. -/
def served (t : Target) (Z : Zones) (symbols : Senv.T) (start : MState) : Semantics where
  State := MState
  Genv := Unit
  step := fun _ s tr s' => (∃ e, Turn t Numbers Z s e s' ∧ Adapter.trace e = tr) ∧ s.pc ≠ Caller.address
  initial_state := (· = start)
  final_state := fun s n => s.pc = Caller.address ∧ n = s.x 0
  globalenv := ()
  symbolenv := symbols

/-- A process with the rights `Z`, which may write to its standard output and
    read from its standard input. An instruction that does not respect the
    rights has no step, and neither has another request to the kernel. -/
def conversing (t : Target) (Z : Zones) (symbols : Senv.T) (start : MState) : Semantics where
  State := MState
  Genv := Unit
  step := fun _ s tr s' => ∃ e, Turn t Numbers Z s e s' ∧ Adapter.trace e = tr
  initial_state := (· = start)
  final_state := Ends Z
  globalenv := ()
  symbolenv := symbols

/-- Two answers of the kernel to the same request. -/
inductive Competing : ARM.Trace → ARM.Trace → Prop where
  | silent : Competing [] []
  | answers (name : String) (args : List Eventval) (a b : Int32) :
      Competing [.Event_syscall name args (.EVint a)] [.Event_syscall name args (.EVint b)]

def Rival (t₁ t₂ : LCC.Trace) : Prop := ∃ a b, Adapter.trace a = t₁ ∧ Adapter.trace b = t₂ ∧ Competing a b

omit [Caller] in
theorem Kernel.competing (h₁ : Kernel Numbers Z s tr q) (h₂ : Kernel Numbers Z s tr' s') : Competing tr tr' ∧ (tr = tr' → q = s') := by
  cases h₁ with
  | write h request descriptor count seen =>
    cases h₂ with
    | write h' =>
      obtain ⟨a, rfl⟩ := h
      obtain ⟨b, rfl⟩ := h'
      exact ⟨.answers _ _ a b, fun e => by cases e; rfl⟩
    | read h' request' => rw [request] at request'; cases request'
  | read h request descriptor count free =>
    cases h₂ with
    | write h' request' => rw [request] at request'; cases request'
    | read h' =>
      obtain ⟨a, rfl⟩ := h
      obtain ⟨b, rfl⟩ := h'
      exact ⟨.answers _ _ a b, fun e => by cases e; rfl⟩

omit [Caller] in
/-- The kernel may give any number as its answer. -/
theorem Kernel.receptive (h : Kernel Numbers Z s tr q) (c : Competing tr tr') : ∃ q', Kernel Numbers Z s tr' q' := by
  cases h with
  | write h request descriptor count seen =>
    cases c with
    | answers _ _ a b => exact ⟨_, .write ⟨b, rfl⟩ request descriptor count seen⟩
  | read h request descriptor count free =>
    cases c with
    | answers _ _ a b => exact ⟨_, .read ⟨b, rfl⟩ request descriptor count free⟩

theorem served_single {symbols : Senv.T} {start : MState} : single_events (served t Z symbols start) := by
  rintro s _ s' ⟨⟨e, h, rfl⟩, -⟩
  simp only [Adapter.trace, List.length_map]
  exact h.single

theorem served_determinate {symbols : Senv.T} {start : MState} : Backward.Determinate Rival (served t Z symbols start) where
  sd_determ := by
    rintro s _ s₁ _ s₂ ⟨⟨t₁, h₁, rfl⟩, -⟩ ⟨⟨t₂, h₂, rfl⟩, -⟩
    have : Competing t₁ t₂ ∧ (t₁ = t₂ → s₁ = s₂) := by
      cases h₁ with
      | instruction _ ex _ =>
        cases h₂ with
        | instruction _ ex' _ => exact ⟨.silent, fun _ => Option.some.inj (ex.symm.trans ex')⟩
        | request al _ word _ => rw [svc_stuck al word] at ex; contradiction
      | request al _ word k =>
        cases h₂ with
        | instruction _ ex _ => rw [svc_stuck al word] at ex; contradiction
        | request _ _ _ k' => exact k.competing k'
    exact ⟨⟨t₁, t₂, rfl, rfl, this.1⟩, fun e => this.2 (Adapter.trace_injective e)⟩
  silent_right := by
    rintro t ⟨a, b, ea, rfl, c⟩
    cases Adapter.trace_nil ea
    cases c
    rfl
  silent_left := by
    rintro t ⟨a, b, rfl, eb, c⟩
    cases Adapter.trace_nil eb
    cases c
    rfl
  sd_initial_determ _ _ h₁ h₂ := h₁.trans h₂.symm
  sd_final_nostep := fun s _ h _ _ h' => h'.2 h.1
  sd_final_determ _ _ _ h₁ h₂ := h₁.2.trans h₂.2.symm

theorem hosted_receptive {symbols : Senv.T} {start : MState} :
    Backward.Receptive Rival (semantics t (hosted soft t Numbers buffer Z entry) Z symbols start) where
  sr_receptive := by
    rintro s _ s₁ t₂ ⟨⟨e, h, rfl⟩, ne⟩ ⟨a, b, ea, rfl, c⟩
    cases Adapter.trace_injective ea
    cases h with
    | instruction own code ex quiet =>
      cases c
      exact ⟨s₁, ⟨[], .instruction own code ex quiet, rfl⟩, ne⟩
    | library en run keep =>
      rcases run with ⟨rfl, run⟩ | ⟨name, sg, nr, file, q, rfl, hreq, k, rfl⟩
      · cases c
        exact ⟨s₁, ⟨[], .library en (.inl ⟨rfl, run⟩) keep, rfl⟩, ne⟩
      · obtain ⟨q', k'⟩ := k.receptive c
        exact ⟨back q', ⟨b, .library en (.inr ⟨name, sg, nr, file, q', rfl, hreq, k', rfl⟩)
          (fun x _ => by rw [(back_keeps k').2.mem]), rfl⟩, ne⟩
  sr_traces := by
    rintro s _ s' ⟨⟨tr, h, rfl⟩, -⟩
    simp only [Adapter.trace, List.length_map]
    cases h with
    | instruction => exact Nat.zero_le _
    | library _ run _ =>
      rcases run with ⟨rfl, -⟩ | ⟨name, sg, nr, file, q, rfl, hreq, k, rfl⟩
      · exact Nat.zero_le _
      · exact k.single

/-- A kernel answers with numbers only. The semantics of external calls has
    to admit more answers, and what holds with all of them holds with these. -/
theorem narrow_backward {se : Senv} {symbols : Senv.T} {start : MState} :
    BackwardSimulation (semantics t (hosted soft t (Typed se) buffer Z entry) Z symbols start)
      (semantics t (hosted soft t Numbers buffer Z entry) Z symbols start) := by
  have up : ∀ {s tr s'}, (semantics t (hosted soft t Numbers buffer Z entry) Z symbols start).Step s tr s' →
      (semantics t (hosted soft t (Typed se) buffer Z entry) Z symbols start).Step s tr s' := by
    rintro s _ s' ⟨⟨e, h, rfl⟩, ne⟩
    refine ⟨⟨e, ?_, rfl⟩, ne⟩
    cases h with
    | instruction own code ex quiet => exact .instruction own code ex quiet
    | library en run keep =>
      refine .library en ?_ keep
      rcases run with run | ⟨name, sg, nr, file, q, rfl, hreq, k, rfl⟩
      · exact .inl run
      · exact .inr ⟨name, sg, nr, file, q, rfl, hreq, k.imp fun _ h => h.typed, rfl⟩
  have down : ∀ {s tr s'}, (semantics t (hosted soft t (Typed se) buffer Z entry) Z symbols start).Step s tr s' →
      ∃ tr' s'', (semantics t (hosted soft t Numbers buffer Z entry) Z symbols start).Step s tr' s'' := by
    rintro s _ s' ⟨⟨e, h, rfl⟩, ne⟩
    cases h with
    | instruction own code ex quiet => exact ⟨_, s', ⟨[], .instruction own code ex quiet, rfl⟩, ne⟩
    | library en run keep =>
      rcases run with run | ⟨name, sg, nr, file, q, rfl, hreq, k, rfl⟩
      · exact ⟨_, s', ⟨e, .library en (.inl run) keep, rfl⟩, ne⟩
      · obtain ⟨tr', q', k'⟩ := k.numbers
        exact ⟨_, back q', ⟨tr', .library en (.inr ⟨name, sg, nr, file, q', rfl, hreq, k', rfl⟩)
          (fun x _ => by rw [(back_keeps k').2.mem]), rfl⟩, ne⟩
  refine ⟨Unit, fun _ _ => False, fun _ s q => s = q, ⟨⟨fun _ => ⟨_, fun _ h => h.elim⟩⟩, fun _ _ => ⟨start, rfl⟩, ?_, ?_, ?_, ?_, fun _ => rfl⟩⟩
  · intro s q h h'
    exact ⟨(), s, h, h.trans h'.symm⟩
  · rintro _ s q r rfl _ final
    exact ⟨s, .refl _, final⟩
  · rintro _ s q rfl hs
    rcases hs s (.refl _) with ⟨r, final⟩ | ⟨tr, s', step⟩
    · exact .inl ⟨r, final⟩
    · exact .inr (down step)
  · rintro q tr q' step _ s rfl _
    exact ⟨(), q', .inl (plus_one _ (up step)), rfl⟩

/-! ## The code of the library in memory -/

/-- The code of every library function is at its address. -/
def Supplied (soft : Bool) (buffer : Address) (Z : Zones) (entry : Address → Option ExternalFunction) (mem : Memory) : Prop :=
  ∀ a ef, entry a = some ef → ∃ l, provided soft buffer ef = some l ∧ a.toNat % 4 = 0 ∧ Holds mem a l ∧
    ∀ k < 4 * l.length, Z.text (a + BitVec.ofNat 32 k) ∧ a + BitVec.ofNat 32 k ≠ Caller.address

theorem alone_step {symbols symbols' : Senv.T} {start start' : MState} {e : LCC.Trace}
    (h : (semantics t alone Z symbols start).Step s e s') : (served t Z symbols' start').Step s e s' := by
  obtain ⟨⟨e, h, rfl⟩, ne⟩ := h
  cases h with
  | instruction _ code h quiet => exact ⟨⟨[], .instruction code h quiet, rfl⟩, ne⟩
  | library entry => contradiction

theorem alone_star {symbols symbols' : Senv.T} {start start' : MState} {e : LCC.Trace}
    (h : (semantics t alone Z symbols start).Star s e s') : (served t Z symbols' start').Star s e s' := by
  induction h with
  | refl => exact .refl _
  | step h _ e ih => exact .step (alone_step h) ih e

theorem alone_plus {symbols symbols' : Senv.T} {start start' : MState} {e : LCC.Trace}
    (h : (semantics t alone Z symbols start).Plus s e s') : (served t Z symbols' start').Plus s e s' := by
  cases h with
  | left h star e => exact .left (alone_step h) (alone_star star) e

/-- With the code of the library in memory, the machine and the kernel do what
    the library does. -/
theorem served_forward {symbols : Senv.T} {start : MState} (supplied : Supplied soft buffer Z entry start.mem)
    (free : ¬ Z.fixed buffer) (seen : Z.readable buffer) :
    ForwardSimulation (semantics t (hosted soft t Numbers buffer Z entry) Z symbols start) (served t Z symbols start) := by
  refine forward_simulation_plus (fun _ => rfl) (fun s₁ s₂ => s₁ = s₂ ∧ ∀ x, Z.fixed x → s₂.mem x = start.mem x) ?_ ?_ ?_
  · intro s e
    exact ⟨s, e, rfl, fun _ _ => by rw [show s = start from e]⟩
  · rintro s _ r ⟨rfl, -⟩ h
    exact h
  · rintro s tr s' h _ ⟨rfl, same⟩
    obtain ⟨⟨e, h, rfl⟩, ne⟩ := h
    cases h with
    | instruction own code ex quiet =>
      exact ⟨s', plus_one _ ⟨⟨[], .instruction code ex quiet, rfl⟩, ne⟩, rfl, fun x hx => (quiet.keep ex x hx).trans (same x hx)⟩
    | library en run keep =>
      obtain ⟨l, hl, al, code, text⟩ := supplied _ _ en
      have holds : ∀ {q : MState}, (∀ x, Z.fixed x → q.mem x = start.mem x) → Holds q.mem s.pc l := fun {q} same k x hx => by
        have lt := (List.getElem?_eq_some_iff.mp hx).1
        rw [readBytes_congr (mem := start.mem) fun j hj => ?_]
        · exact code k x hx
        · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
          exact same _ (text _ (by omega)).1.2.1
      rcases run with ⟨rfl, st, hst, walk⟩ | ⟨name, sg, nr, file, q, rfl, hreq, k, rfl⟩
      · have : l = st.code := by
          unfold provided at hl
          rw [hst] at hl
          exact (Option.some.inj hl).symm
        subst this
        obtain ⟨plus, keep'⟩ := walk.plus (symbols := symbols) (start := start) (stub_small hst).2 al (holds same) text
        exact ⟨s', alone_plus plus, rfl, fun x hx => (keep' x hx).trans (same x hx)⟩
      · have : l = routine nr file buffer := by
          have : provided soft buffer (.EF_external name sg) = some (routine nr file buffer) := by
            change (request name sg).map _ = _
            rw [hreq]
            rfl
          exact Option.some.inj (hl.symm.trans this)
        subst this
        have len : (routine nr file buffer).length = 15 := rfl
        have word : BitVec.ofNat 32 (readBytes s.mem (s.pc + 56) 4) = buffer := holds same 14 (.data buffer) rfl
        obtain ⟨walk₁, pc₁⟩ := ask_walk (t := t) (Z := Z) (nr := nr) (file := file) (s := s) rfl rfl al word (fun j hj => by
          rw [BitVec.add_assoc, show (56 : BitVec 32) = BitVec.ofNat 32 56 from rfl, ← BitVec.ofNat_add]
          exact (text _ (by rw [len]; omega)).1.2.2) free seen
        obtain ⟨plus₁, keep₁⟩ := walk₁.plus (symbols := symbols) (start := start) (by decide) al (holds same) text
        have same₁ : ∀ x, Z.fixed x → (ask nr file buffer s).mem x = start.mem x := fun x hx => (keep₁ x hx).trans (same x hx)
        have al₁ : aligned (ask nr file buffer s).pc 4 = true := by
          rw [pc₁]
          simp only [aligned, beq_iff_eq, BitVec.toNat_add]
          have : (28 : BitVec 32).toNat = 28 := rfl
          omega
        have runs₁ : Z.runs (ask nr file buffer s) := fun j hj => by
          rw [pc₁, BitVec.add_assoc, show (28 : BitVec 32) = BitVec.ofNat 32 28 from rfl, ← BitVec.ofNat_add]
          exact (text _ (by rw [len]; omega)).1.1
        have word₁ : fetch (ask nr file buffer s) = svc := by
          rw [fetch, pc₁]
          exact holds same₁ 7 (.data svc) rfl
        have ne₁ : (ask nr file buffer s).pc ≠ Caller.address := by
          rw [pc₁]
          exact (text 28 (by rw [len]; omega)).2
        have turn : (served t Z symbols start).Step (ask nr file buffer s) (Adapter.trace e) q :=
          ⟨⟨e, .request al₁ runs₁ word₁ k, rfl⟩, ne₁⟩
        obtain ⟨pc₂, regs, -⟩ := k.rest
        have same₂ : ∀ x, Z.fixed x → q.mem x = start.mem x := fun x hx => (k.keep x hx).trans (same₁ x hx)
        have walk₂ : Walk t Z (routine nr file buffer) s.pc 6 q (back q) :=
          back_walk rfl (by rw [pc₂, pc₁, BitVec.add_assoc]; rfl) ((regs 1 (by decide)).trans ask_address) free seen
        obtain ⟨plus₂, keep₂⟩ := walk₂.plus (symbols := symbols) (start := start) (by decide) al (holds same₂) text
        refine ⟨back q, plus_star_trans _ (alone_plus plus₁) (.step turn (plus_star _ (alone_plus plus₂)) rfl) ?_, rfl,
          fun x hx => (keep₂ x hx).trans (same₂ x hx)⟩
        simp

/-- Every behaviour of the machine with the kernel is one of the library. -/
theorem served_backward {symbols : Senv.T} {start : MState} (supplied : Supplied soft buffer Z entry start.mem)
    (free : ¬ Z.fixed buffer) (seen : Z.readable buffer) :
    BackwardSimulation (semantics t (hosted soft t Numbers buffer Z entry) Z symbols start) (served t Z symbols start) :=
  Backward.forward_to_backward_simulation (M := Rival) _ _ (served_forward supplied free seen) hosted_receptive served_determinate

/-! ## From the program to the process -/

theorem conversing_single {symbols : Senv.T} {start : MState} : single_events (conversing t Z symbols start) := by
  rintro s _ s' ⟨e, h, rfl⟩
  simp only [Adapter.trace, List.length_map]
  exact h.single

/-- What holds of the program in memory, up to the return of `main`, holds of
    the process. This is `process_backward` with the requests to the kernel. -/
theorem conversing_backward {L : Semantics} {symbols : Senv.T} {s₀ s₁ : MState}
    (sim : BackwardSimulation L (served t Z symbols s₁)) (w : Wrapped t Z s₀ s₁) :
    BackwardSimulation (status L) (conversing t Z L.symbolenv s₀) := by
  obtain ⟨I, order, m, P⟩ := sim
  have inner : ∀ {s tr s'}, (served t Z symbols s₁).Step s tr s' → (conversing t Z L.symbolenv s₀).Step s tr s' := fun h => h.1
  have outer : ∀ {s tr s'}, (conversing t Z L.symbolenv s₀).Step s tr s' → s.pc ≠ Caller.address →
      (served t Z symbols s₁).Step s tr s' := fun h ne => ⟨h, ne⟩
  have moved : ∀ {q : MState}, q.pc = Caller.address → (∀ x, Z.fixed x → q.mem x = s₀.mem x) →
      (conversing t Z L.symbolenv s₀).Step q E0 (numbered q) :=
    fun pc same => ⟨[], .instruction (w.may pc) (w.moves pc same).1 (w.moves pc same).2, rfl⟩
  have first : (conversing t Z L.symbolenv s₀).Step s₀ E0 s₁ := ⟨[], .instruction w.runs w.enter w.quiet, rfl⟩
  have stuck : ∀ {q : MState} {r : Int32} {tr : LCC.Trace} {q' : MState}, Ends Z q r → ¬ (conversing t Z L.symbolenv s₀).Step q tr q' :=
    fun final ⟨_, turn, _⟩ => final.rests turn
  have progress : ∀ p s q, Around L m Z s₀ s₁ p s q → safe (status L) s →
      (∃ r, Ends Z q r) ∨ (∃ tr q', (conversing t Z L.symbolenv s₀).Step q tr q') := by
    intro p s q h hs
    rcases p with _ | i | _
    · obtain ⟨n, -, h⟩ := h
      exact .inl ⟨_, h⟩
    · obtain ⟨h, same⟩ := h
      rcases P.bsim_progress i s q h (safe_status hs) with ⟨r, pc, -⟩ | ⟨tr, q', h⟩
      · exact .inr ⟨E0, _, moved pc same⟩
      · exact .inr ⟨tr, q', inner h⟩
    · obtain ⟨rfl, -⟩ := h
      exact .inr ⟨E0, _, first⟩
  refine ⟨Phase I, Phase.lt order, Around L m Z s₀ s₁, Phase.wf P.bsim_order_wf, fun _ _ => ⟨s₀, rfl⟩, ?_, ?_, progress, ?_, fun _ => rfl⟩
  · intro s q init (e : q = s₀)
    obtain ⟨i, s', init', h⟩ := P.bsim_match_initial_states s s₁ init rfl
    exact ⟨.before, s', init', e, i, h⟩
  · intro p s q r h hs final
    rcases p with _ | i | _
    · obtain ⟨n, h, e⟩ := h
      exact ⟨s, .refl _, ⟨n, h, final.2.2.2.trans e.2.2.2.symm⟩⟩
    · obtain ⟨h, same⟩ := h
      rcases P.bsim_progress i s q h (safe_status hs) with ⟨n, pc, -⟩ | ⟨tr, q', h⟩
      · exact absurd (moved pc same) (stuck final)
      · exact absurd (inner h) (stuck final)
    · obtain ⟨e, -⟩ := h
      rw [e] at final
      exact absurd first (stuck final)
  · intro q tr q' step p s h hs
    rcases p with _ | i | _
    · obtain ⟨n, -, final⟩ := h
      exact absurd step (stuck final)
    · obtain ⟨h, same⟩ := h
      by_cases pc : q.pc = Caller.address
      · obtain ⟨e, turn, rfl⟩ := step
        obtain ⟨s', run, final⟩ := P.bsim_match_final_states i s q (q.x 0) h (safe_status hs) ⟨pc, rfl⟩
        cases turn with
        | instruction _ h' _ =>
          cases (w.moves pc same).1.symm.trans h'
          exact ⟨.after, s', .inr ⟨run, .leave i⟩, q.x 0, (show L.final_state s' _ from final), w.ends pc same⟩
        | request al _ word _ =>
          have := (w.moves (t := t) pc same).1
          rw [svc_stuck al word] at this
          contradiction
      · obtain ⟨i', s', run, h'⟩ := P.bsim_simulation q tr q' (outer step pc) i s h (safe_status hs)
        obtain ⟨e, turn, -⟩ := step
        refine ⟨.inside i', s', run.imp id (fun h => ⟨h.1, .inside h.2⟩), h', fun x hx => ?_⟩
        exact (turn.keep x hx).trans (same x hx)
    · obtain ⟨e, i, h⟩ := h
      obtain ⟨e', turn, rfl⟩ := step
      cases turn with
      | instruction _ h' _ =>
        rw [e] at h'
        cases w.enter.symm.trans h'
        exact ⟨.inside i, s, .inr ⟨.refl _, .enter i⟩, h, fun x _ => by rw [w.same]⟩
      | request al _ word _ =>
        have := w.enter
        rw [← e, svc_stuck al word] at this
        contradiction

end LCC.ARM.A32
