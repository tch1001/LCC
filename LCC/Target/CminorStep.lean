/-
  Correctness and completeness of the target-dependent step function at the
  deployed target. No assumptions about which external calls can be made.
-/
import LCC.Target.CminorRun

namespace LCC.Target.Cminor

open LCC.Cminor

theorem boolValue_iff (v : Val) (b : Bool) :
    boolValue v = some b ↔ Val.bool_of_val v b := by
  constructor
  · cases v <;> intro h <;> cases h
    exact .bool_of_val_int _
  · intro h; cases h; rfl

theorem switchArg_iff (isLong : Bool) (v : Val) (n : Int) :
    switchArg isLong v = some n ↔ switch_argument isLong v n := by
  constructor
  · cases isLong <;> cases v <;> intro h <;> cases h <;> constructor
  · intro h; cases h <;> rfl

theorem popFrame_iff (m : Mem) (sp : Val) (sz : Int) (m' : Mem) :
    popFrame m sp sz = some m' ↔
    ∃ b, sp = Vptr b POfs.zero ∧ Mem.free m b 0 sz = some m' := by
  cases sp <;> simp [popFrame]
  constructor
  · rintro ⟨hd, hm⟩; exact ⟨_, ⟨rfl, hd⟩, hm⟩
  · rintro ⟨_, ⟨rfl, hd⟩, hm⟩; exact ⟨hd, hm⟩

theorem lookupCall_target_iff (t : Target) (ge : genv) (sg : Signature) (vf : Val) (fd : fundef) :
    lookupCall t ge sg vf = some fd ↔
    Genv.find_funct ge vf = some fd ∧ t.cminorSig fd = sg := by
  simp only [lookupCall, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨fd', hf, h⟩
    split at h <;> cases h
    exact ⟨hf, by assumption⟩
  · rintro ⟨hf, hs⟩
    exact ⟨fd, hf, if_pos hs⟩

theorem lookupCall_iff (ge : genv) (sg : Signature) (vf : Val) (fd : fundef) :
    lookupCall built ge sg vf = some fd ↔
    Genv.find_funct ge vf = some fd ∧ funsig fd = sg := by
  rw [lookupCall_target_iff, cminorSig_built]

private theorem completes_none (r : Effects) (tr : Trace) (s : State) :
    ¬ Completes r none tr s := by
  intro h; cases h

private theorem completes_bind {α : Type} (r : Effects) (a : Option α)
    (f : α → Option Request) (tr : Trace) (s : State) :
    Completes r (a.bind f) tr s ↔
      ∃ x, a = some x ∧ Completes r (f x) tr s := by
  cases a <;> simp [completes_none]

private theorem completes_silent (r : Effects) (next : State) (tr : Trace) (s : State) :
    Completes r (some (.silent next)) tr s ↔ tr = E0 ∧ s = next := by
  constructor
  · intro h; cases h; exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩; exact .silent _

private theorem completes_external (r : Effects) (ef : ExternalFunction)
    (vs : List Val) (m : Mem) (k : Val → Mem → State) (tr : Trace) (s : State) :
    Completes r (some (.external ef vs m k)) tr s ↔
    ∃ v m', r ef vs m tr v m' ∧ s = k v m' := by
  constructor
  · intro h
    cases h with
    | external _ hr => exact ⟨_, _, hr, rfl⟩
  · rintro ⟨v, m', hr, rfl⟩
    exact .external _ hr

theorem prepare_sound [ExternalCalls] {ge : genv} {s : State} {tr : Trace} {next : State}
    (h : Completes (effectsBuilt ge) (prepare built ge s) tr next) :
    LCC.Cminor.Step ge s tr next := by
  cases s with
  | State f st k sp e m =>
    cases st <;>
      simp only [prepare, Option.bind_eq_bind, completes_bind, completes_silent,
        completes_external, evalIn_built, run_iff, evalList_iff, storeIn_built, popFrame_iff,
        boolValue_iff, switchArg_iff, lookupCall_iff] at h
    case Sskip =>
      cases k <;> simp only [completes_bind, completes_silent, popFrame_iff] at h
      case Kseq | Kblock => obtain ⟨rfl,rfl⟩ := h; constructor
      case Kstop | Kcall =>
        obtain ⟨m', ⟨b, rfl, hf⟩, rfl, rfl⟩ := h
        exact .step_skip_call _ _ _ _ _ _ trivial hf
    case Sassign =>
      obtain ⟨_, hx, rfl, rfl⟩ := h
      exact .step_assign _ _ _ _ _ _ _ _ hx
    case Sstore =>
      obtain ⟨_, hx, _, hy, _, hs, rfl, rfl⟩ := h
      exact .step_store _ _ _ _ _ _ _ _ _ _ _ hx hy hs
    case Scall =>
      obtain ⟨_, hx, _, hxs, _, ⟨hf, hs⟩, rfl, rfl⟩ := h
      exact .step_call _ _ _ _ _ _ _ _ _ _ _ _ hx hxs hf hs
    case Stailcall =>
      obtain ⟨_, hx, _, hxs, _, ⟨hf, hs⟩, _, ⟨_, rfl, hfree⟩, rfl, rfl⟩ := h
      exact .step_tailcall _ _ _ _ _ _ _ _ _ _ _ _ hx hxs hf hs hfree
    case Sbuiltin =>
      obtain ⟨_, hxs, _, _, hext, rfl⟩ := h
      exact .step_builtin _ _ _ _ _ _ _ _ _ _ _ _ hxs hext
    case Sseq | Sloop | Sblock | Slabel => obtain ⟨rfl, rfl⟩ := h; constructor
    case Sifthenelse =>
      obtain ⟨_, hx, _, hb, rfl, rfl⟩ := h
      exact .step_ifthenelse _ _ _ _ _ _ _ _ _ _ hx hb
    case Sexit depth =>
      cases k <;> simp only [completes_silent, completes_none] at h
      case Kseq => obtain ⟨rfl,rfl⟩ := h; constructor
      case Kblock =>
        cases depth <;> obtain ⟨rfl, rfl⟩ := (completes_silent ..).mp h <;> constructor
    case Sswitch =>
      obtain ⟨_, hx, _, hn, rfl, rfl⟩ := h
      exact .step_switch _ _ _ _ _ _ _ _ _ _ _ hx hn
    case Sreturn x =>
      cases x <;> simp only [completes_bind, completes_silent,
        run_iff, popFrame_iff] at h
      case none =>
        obtain ⟨_, ⟨_, rfl, hf⟩, rfl, rfl⟩ := h
        exact .step_return_0 _ _ _ _ _ _ hf
      case some =>
        obtain ⟨_, hx, _, ⟨_, rfl, hf⟩, rfl, rfl⟩ := h
        exact .step_return_1 _ _ _ _ _ _ _ _ hx hf
    case Sgoto =>
      obtain ⟨⟨body,k'⟩, hf, hc⟩ := h
      obtain ⟨rfl, rfl⟩ := hc
      exact .step_goto _ _ _ _ _ _ _ _ hf
  | Callstate fd vs k m =>
    cases fd with
    | Internal f =>
      simp only [prepare] at h
      split at h
      · rename_i ha
        cases hm : Mem.alloc m 0 f.fn_stackspace with
        | mk m' b =>
          rw [hm] at h
          obtain ⟨rfl, rfl⟩ := (completes_silent ..).mp h
          exact .step_internal_function _ _ _ _ _ _ _ ((acceptArgs_iff ..).mp ha) hm rfl
      · cases h
    | External ef =>
      obtain ⟨_, _, hext, rfl⟩ := (completes_external ..).mp h
      exact .step_external_function _ _ _ _ _ _ _ hext
  | Returnstate v k m =>
    cases k <;> simp only [prepare, completes_none, completes_silent] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .step_return _ _ _ _ _ _ _

theorem prepare_complete [ExternalCalls] {ge : genv} {s : State} {tr : Trace} {next : State}
    (h : LCC.Cminor.Step ge s tr next) :
    Completes (effectsBuilt ge) (prepare built ge s) tr next := by
  cases h <;>
    simp only [prepare, Option.bind_eq_bind, completes_bind, completes_silent,
      completes_external, evalIn_built, run_iff, evalList_iff, storeIn_built, popFrame_iff,
      boolValue_iff, switchArg_iff, lookupCall_iff] <;>
    try exact ⟨trivial, trivial⟩
  case step_skip_call f k b e m m' hcall hfree =>
    cases k <;> simp [is_call_cont] at hcall <;>
      simp only [completes_bind, completes_silent, popFrame_iff] <;>
      exact ⟨_, ⟨_, rfl, hfree⟩, trivial, rfl⟩
  case step_assign heval => exact ⟨_, heval, trivial, rfl⟩
  case step_store haddr hrhs hstore => exact ⟨_, haddr, _, hrhs, _, hstore, trivial, rfl⟩
  case step_call hfn hargs hfind hsig =>
    exact ⟨_, hfn, _, hargs, _, ⟨hfind, hsig⟩, trivial, rfl⟩
  case step_tailcall hfn hargs hfind hsig hfree =>
    exact ⟨_, hfn, _, hargs, _, ⟨hfind, hsig⟩, _, ⟨_, rfl, hfree⟩, trivial, rfl⟩
  case step_builtin hargs hext => exact ⟨_, hargs, _, _, hext, rfl⟩
  case step_ifthenelse heval hbool => exact ⟨_, heval, _, hbool, trivial, rfl⟩
  case step_switch heval harg => exact ⟨_, heval, _, harg, trivial, rfl⟩
  case step_return_0 hfree => exact ⟨_, ⟨_, rfl, hfree⟩, trivial, rfl⟩
  case step_return_1 heval hfree => exact ⟨_, heval, _, ⟨_, rfl, hfree⟩, trivial, rfl⟩
  case step_goto hfind => exact ⟨_, hfind, trivial, rfl⟩
  case step_internal_function hargs halloc henv =>
    rw [if_pos ((acceptArgs_iff ..).mpr hargs), halloc, ← henv]
    exact .silent _
  case step_external_function hext => exact ⟨_, _, hext, rfl⟩

/-- The deployed target reproduces *exactly* the existing Cminor step
    relation, for any external-call instance, trace and successor state. -/
theorem prepare_iff [ExternalCalls] (ge : genv) (s : State) (tr : Trace) (next : State) :
    Completes (effectsBuilt ge) (prepare built ge s) tr next ↔
      LCC.Cminor.Step ge s tr next :=
  ⟨prepare_sound, prepare_complete⟩

/-- Executable final-state test. -/
def result : State → Option (Int32 × Mem)
  | .Returnstate (Vint n) .Kstop m => some (n, m)
  | _ => none

theorem result_iff (s : State) (n : Int32) (m : Mem) :
    result s = some (n, m) ↔ s = .Returnstate (Vint n) .Kstop m := by
  constructor
  · unfold result
    split <;> intro h <;> cases h
    rfl
  · rintro rfl; rfl

/-- Stop at an external action, a stuck state or exhaustion of the step
    budget. Success records both the return code and final memory. -/
def runSilent (t : Target) (ge : genv) : Nat → State → Option (Int32 × Mem)
  | 0, s => result s
  | fuel + 1, s =>
    match prepare t ge s with
    | some (.silent next) => runSilent t ge fuel next
    | _ => result s

theorem runSilent_sound [ExternalCalls] (ge : genv) (fuel : Nat)
    (s : State) (n : Int32) (m : Mem)
    (h : runSilent built ge fuel s = some (n, m)) :
    Smallstep.Star LCC.Cminor.Step ge s E0 (.Returnstate (Vint n) .Kstop m) := by
  induction fuel generalizing s with
  | zero =>
    obtain rfl := (result_iff ..).mp h
    exact .refl _
  | succ fuel ih =>
    simp only [runSilent] at h
    split at h
    · rename_i next hp
      have hs : LCC.Cminor.Step ge s E0 next :=
        (prepare_iff ..).mp (by rw [hp]; exact .silent _)
      exact .step hs (ih next h) rfl
    · obtain rfl := (result_iff ..).mp h
      exact .refl _

end LCC.Target.Cminor
