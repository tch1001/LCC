/- A complete program as a Linux process.

   Every instruction comes from memory, also the start-up code

       bl main; mov r7, #248; svc #0

   which calls `main` and ends the process with its result. The only thing
   outside the program is the kernel, and the only system call is exit_group.
   The program itself calls no library. -/
import LCC.ARM.Machine.Program

namespace LCC.ARM.A32
open LCC.Smallstep

/-- `svc #0` -/
def svc : Word := 0xef000000#32

/-- `mov r7, #248` -/
def moveNumber : Inst := .alu .mov false 0 7 (.imm 0 248)

/-- The status of a process as its parent sees it. -/
def lowByte (n : Int32) : Int32 := (n.setWidth 8).setWidth 32

/-- The process may execute the word at its program counter. -/
def Zones.runs (Z : Zones) (s : MState) : Prop := ∀ k < 4, Z.code (s.pc + BitVec.ofNat 32 k)

/-- The process is about to end itself with this status. -/
def Ends (Z : Zones) (s : MState) (n : Int32) : Prop :=
  (aligned s.pc 4 = true ∧ Z.runs s) ∧ fetch s = svc ∧ s.x 7 = 248 ∧ n = lowByte (s.x 0)

/-- A process with the rights `Z`. An instruction that does not respect them
    has no step, as if the kernel had stopped the process. -/
def process (t : Target) (Z : Zones) (symbols : Senv.T) (start : MState) : Semantics where
  State := MState
  Genv := Unit
  step := fun _ s tr s' => tr = E0 ∧ advance t s = some s' ∧ Z.allows s s' ∧ Z.runs s
  initial_state := (· = start)
  final_state := Ends Z
  globalenv := ()
  symbolenv := symbols

/-- The same executions, with one byte of the result. -/
def status (L : Semantics) : Semantics :=
  { L with final_state := fun s r => ∃ n, L.final_state s n ∧ r = lowByte n }

variable {t : Target} {Z : Zones} {symbols : Senv.T} {start s s' : MState} {n : Int32}

theorem Ends.stuck (h : Ends Z s n) : advance t s = none := by
  have : decode svc = none := by decide
  rw [advance, if_pos h.1.1, h.2.1, this]
  rfl

theorem process_single : single_events (process t Z symbols start) := by
  rintro s tr s' ⟨rfl, -⟩
  exact Nat.zero_le _

/-- A process does one thing only. -/
theorem process_determinate : Determinate (process t Z symbols start) := by
  constructor
  · rintro s t₁ s₁ t₂ s₂ ⟨rfl, h₁, -⟩ ⟨rfl, h₂, -⟩
    exact ⟨.match_traces_E0, fun _ => Option.some.inj (h₁.symm.trans h₂)⟩
  · exact process_single
  · exact fun _ _ h₁ h₂ => h₁.trans h₂.symm
  · rintro s r final _ _ ⟨-, h, -⟩
    rw [final.stuck] at h
    contradiction
  · exact fun _ _ _ h₁ h₂ => h₁.2.2.2.trans h₂.2.2.2.symm

/-! ## From the program to the process -/

/-- Where the process is: before the call of `main`, in the program, or after
    the return of `main`. -/
inductive Phase (I : Type) where
  | after
  | inside (i : I)
  | before

inductive Phase.lt {I : Type} (order : I → I → Prop) : Phase I → Phase I → Prop where
  | leave (i : I) : Phase.lt order .after (.inside i)
  | inside {i j : I} (h : order i j) : Phase.lt order (.inside i) (.inside j)
  | enter (i : I) : Phase.lt order (.inside i) .before

theorem Phase.wf {I : Type} {order : I → I → Prop} (h : WellFounded order) : WellFounded (Phase.lt order) := by
  have after : Acc (Phase.lt order) .after := ⟨_, fun _ h => nomatch h⟩
  have inside : ∀ i, Acc (Phase.lt order) (.inside i) := fun i =>
    h.induction (C := fun i => Acc (Phase.lt order) (.inside i)) i fun i ih => ⟨_, fun
      | _, .leave _ => after
      | _, .inside h => ih _ h⟩
  exact ⟨fun
    | .after => after
    | .inside i => inside i
    | .before => ⟨_, fun | _, .enter i => inside i⟩⟩

/-- The state after `mov r7, #248`. -/
def numbered (s : MState) : MState := (s.setR 7 248).next

theorem advance_always {i : Inst} (al : aligned s.pc 4 = true) (word : fetch s = i.encode 14) : advance t s = exec t i s := by
  rw [advance, if_pos al, word, decode_encode i (by decide)]
  change (if holds 14 s.flags = true then exec t i s else some s.next) = _
  rw [if_pos (always_holds _)]

theorem exec_moveNumber (s : MState) : exec t moveNumber s = some (numbered s) := rfl

/-- What the process does around the program: the first instruction leads to a
    state of the program, `mov` and `svc` are at the address to which `main`
    returns, and nothing changes them. -/
structure Wrapped [Caller] (t : Target) (Z : Zones) (s₀ s₁ : MState) : Prop where
  enter : advance t s₀ = some s₁
  same : s₁.mem = s₀.mem
  runs : Z.runs s₀
  quiet : Z.allows s₀ s₁
  aligned : aligned Caller.address 4 = true ∧ aligned (Caller.address + 4) 4 = true
  move : BitVec.ofNat 32 (readBytes s₀.mem Caller.address 4) = moveNumber.encode 14
  svc : BitVec.ofNat 32 (readBytes s₀.mem (Caller.address + 4) 4) = svc
  text : ∀ k < 8, Z.text (Caller.address + BitVec.ofNat 32 k)

theorem Wrapped.moves [Caller] {s₀ s₁ : MState} (h : Wrapped t Z s₀ s₁) (pc : s.pc = Caller.address)
    (same : ∀ x, Z.fixed x → s.mem x = s₀.mem x) : advance t s = some (numbered s) ∧ Z.allows s (numbered s) := by
  have word : fetch s = moveNumber.encode 14 := by
    rw [fetch, pc, readBytes_congr (mem := s₀.mem), h.move]
    exact fun k hk => same _ (h.text k (by omega)).2.1
  refine ⟨by rw [advance_always (by rw [pc]; exact h.aligned.1) word, exec_moveNumber], fun c i e => ?_⟩
  rw [word, decode_encode moveNumber (by decide)] at e
  cases e
  exact ⟨fun _ _ => rfl, .none rfl⟩

theorem Wrapped.may [Caller] {s₀ s₁ : MState} (h : Wrapped t Z s₀ s₁) (pc : s.pc = Caller.address) : Z.runs s := by
  intro k hk
  rw [pc]
  exact (h.text k (by omega)).1

theorem Wrapped.ends [Caller] {s₀ s₁ : MState} (h : Wrapped t Z s₀ s₁) (pc : s.pc = Caller.address)
    (same : ∀ x, Z.fixed x → s.mem x = s₀.mem x) : Ends Z (numbered s) (lowByte (s.x 0)) := by
  have pc' : (numbered s).pc = Caller.address + 4 := congrArg (· + 4) pc
  have at_ : ∀ k < 4, Z.text (Caller.address + 4 + BitVec.ofNat 32 k) := fun k hk => by
    have := h.text (4 + k) (by omega)
    rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this
  refine ⟨⟨by rw [pc']; exact h.aligned.2, fun k hk => by rw [pc']; exact (at_ k hk).1⟩, ?_, rfl, rfl⟩
  rw [fetch, pc', readBytes_congr (mem := s₀.mem), h.svc]
  exact fun k hk => same _ (at_ k hk).2.1

theorem safe_status {L : Semantics} {s : L.State} (h : safe (status L) s) : safe L s := by
  intro s' run
  rcases h s' run with ⟨r, n, final, -⟩ | next
  · exact .inl ⟨n, final⟩
  · exact .inr next

/-- How a state of the process corresponds to one of the source. -/
def Around (L : Semantics) {I : Type} (m : I → L.State → MState → Prop) (Z : Zones) (s₀ s₁ : MState) :
    Phase I → L.State → MState → Prop
  | .after, s, q => ∃ n, L.final_state s n ∧ Ends Z q (lowByte n)
  | .inside i, s, q => m i s q ∧ ∀ x, Z.fixed x → q.mem x = s₀.mem x
  | .before, s, q => q = s₀ ∧ ∃ i, m i s s₁

/-- What holds of the program in memory, up to the return of `main`, holds of
    the process. -/
theorem process_backward [Caller] {L : Semantics} {lib : Library} {s₀ s₁ : MState}
    (sim : BackwardSimulation L (semantics t lib Z symbols s₁)) (closed : ∀ a, lib.entry a = none)
    (w : Wrapped t Z s₀ s₁) : BackwardSimulation (status L) (process t Z L.symbolenv s₀) := by
  obtain ⟨I, order, m, P⟩ := sim
  have inner : ∀ {s tr s'}, (semantics t lib Z symbols s₁).Step s tr s' → (process t Z L.symbolenv s₀).Step s tr s' := by
    rintro s tr s' ⟨⟨e, h, rfl⟩, -⟩
    cases h with
    | instruction _ code h keep => exact ⟨rfl, h, keep, code⟩
    | library entry => cases (closed _).symm.trans entry
  have outer : ∀ {s tr s'}, (process t Z L.symbolenv s₀).Step s tr s' → s.pc ≠ Caller.address →
      (semantics t lib Z symbols s₁).Step s tr s' := by
    rintro s tr s' ⟨rfl, h, keep, code⟩ ne
    exact ⟨⟨[], .instruction (closed _) code h keep, rfl⟩, ne⟩
  have progress : ∀ p s q, Around L m Z s₀ s₁ p s q → safe (status L) s →
      (∃ r, Ends Z q r) ∨ (∃ tr q', (process t Z L.symbolenv s₀).Step q tr q') := by
    intro p s q h hs
    rcases p with _ | i | _
    · obtain ⟨n, -, h⟩ := h
      exact .inl ⟨_, h⟩
    · obtain ⟨h, same⟩ := h
      rcases P.bsim_progress i s q h (safe_status hs) with ⟨r, pc, -⟩ | ⟨tr, q', h⟩
      · exact .inr ⟨E0, _, rfl, (w.moves pc same).1, (w.moves pc same).2, w.may pc⟩
      · exact .inr ⟨tr, q', inner h⟩
    · obtain ⟨rfl, -⟩ := h
      exact .inr ⟨E0, _, rfl, w.enter, w.quiet, w.runs⟩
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
      · have := (w.moves pc same).1
        rw [final.stuck] at this
        contradiction
      · have := (inner h).2.1
        rw [final.stuck] at this
        contradiction
    · have := w.enter
      rw [← h.1, final.stuck] at this
      contradiction
  · intro q tr q' step p s h hs
    rcases p with _ | i | _
    · obtain ⟨n, -, final⟩ := h
      have := step.2.1
      rw [final.stuck] at this
      contradiction
    · obtain ⟨h, same⟩ := h
      by_cases pc : q.pc = Caller.address
      · obtain ⟨rfl, h', -⟩ := step
        obtain ⟨s', run, final⟩ := P.bsim_match_final_states i s q (q.x 0) h (safe_status hs) ⟨pc, rfl⟩
        cases (w.moves pc same).1.symm.trans h'
        exact ⟨.after, s', .inr ⟨run, .leave i⟩, q.x 0, (show L.final_state s' _ from final), w.ends pc same⟩
      · obtain ⟨i', s', run, h'⟩ := P.bsim_simulation q tr q' (outer step pc) i s h (safe_status hs)
        refine ⟨.inside i', s', run.imp id (fun h => ⟨h.1, .inside h.2⟩), h', fun x hx => ?_⟩
        exact (step.2.2.1.keep step.2.1 x hx).trans (same x hx)
    · obtain ⟨e, i, h⟩ := h
      obtain ⟨rfl, h', -⟩ := step
      rw [e] at h'
      cases w.enter.symm.trans h'
      exact ⟨.inside i, s, .inr ⟨.refl _, .enter i⟩, h, fun x _ => by rw [w.same]⟩

end LCC.ARM.A32
