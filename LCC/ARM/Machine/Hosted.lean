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

end LCC.ARM.A32
