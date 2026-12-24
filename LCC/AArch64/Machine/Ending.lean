/-
  How a process ends.

  In CompCert `exit` is an external function like any other: it makes an
  event and returns. `ending` is the same semantics with `exit` as the end of
  the execution, and with the status as the parent process sees it, which is
  one byte. `running` describes a process as Linux runs it: it ends with the
  system call `exit_group`, from `exit` or from the start-up code after the
  return of `main`.

  `running_backward` turns a simulation of the process up to the return of
  `main` (`Machine.process`) into one of the whole process.
-/
import LCC.AArch64.Machine.Process

namespace LCC.AArch64.Machine
open Smallstep SystemCalls

/-! ## Programs that end with `exit` -/

def isExit : Event → Bool
  | .Event_syscall name _ _ => name == "exit"
  | _ => false

/-- Final states are those after the return of `main`, and those in which the
    program calls `exit`. -/
def ending (L : Semantics) : Semantics where
  State := L.State
  Genv := L.Genv
  step := fun g s t s' => L.step g s t s' ∧ ∀ e ∈ t, isExit e = false
  initial_state := L.initial_state
  final_state := fun s r => (∃ n, L.final_state s n ∧ r = lowByte n) ∨
    ∃ answer s', L.Step s [.Event_syscall "exit" [.EVint r] answer] s'
  globalenv := L.globalenv
  symbolenv := L.symbolenv

variable {L : Semantics} {s s' : L.State} {t : Trace}

theorem ending_star (h : L.Star s t s') (no : ∀ e ∈ t, isExit e = false) : (ending L).Star s t s' := by
  induction h with
  | refl => exact .refl _
  | step h _ e ih =>
    subst e
    exact .step ⟨h, fun e he => no e (List.mem_append_left _ he)⟩ (ih fun e he => no e (List.mem_append_right _ he)) rfl

theorem ending_plus (h : L.Plus s t s') (no : ∀ e ∈ t, isExit e = false) : (ending L).Plus s t s' := by
  cases h with
  | left h rest e =>
    subst e
    exact .left ⟨h, fun e he => no e (List.mem_append_left _ he)⟩ (ending_star rest fun e he => no e (List.mem_append_right _ he)) rfl

theorem star_ending (h : (ending L).Star s t s') : L.Star s t s' := by
  induction h with
  | refl => exact .refl _
  | step h _ e ih => exact .step h.1 ih e

theorem safe_ending {s : L.State} (h : safe (ending L) s) : safe L s := by
  intro s' run
  rcases h s' (ending_star run (by simp [E0])) with ⟨r, ⟨n, final, -⟩ | ⟨v, s'', step⟩⟩ | ⟨t, s'', step, -⟩
  · exact .inl ⟨n, final⟩
  · exact .inr ⟨_, s'', step⟩
  · exact .inr ⟨t, s'', step⟩

/-- An execution with one event has one step with this event. -/
theorem star_event {e : Event} (h : L.Star s [e] s') : ∃ a b, L.Star s E0 a ∧ L.Step a [e] b := by
  generalize ht : [e] = t at h
  induction h with
  | refl => cases ht
  | @step s₁ s₂ _ t₁ _ _ h _ eq ih =>
    subst eq
    match t₁, h with
    | [], h =>
      obtain ⟨a, b, run, last⟩ := ih ht
      exact ⟨a, b, .step h run rfl, last⟩
    | e' :: t₁, h =>
      simp only [Eapp, List.cons_append, List.cons.injEq, List.nil_eq, List.append_eq_nil_iff] at ht
      obtain ⟨rfl, rfl, rfl⟩ := ht
      exact ⟨s₁, s₂, .refl _, h⟩

/-! ## The process -/

/-- The process is about to end itself with this status. -/
inductive Ends (zones : Zones) : MState → Int32 → Prop where
  | intro {s : MState} (allowed : Allowed zones s) (word : fetch s = svc) (number : s.x 8 = 94) :
      Ends zones s (((s.x 0).setWidth 8).setWidth 32)

/-- A process as Linux runs it, with these rights to memory. It terminates
    with `exit_group`. If it uses memory without the right to do so, it goes
    wrong. -/
def running (zones : Zones) (symbols : Senv.T) (start : MState) : Semantics where
  State := MState
  Genv := Unit
  step := fun _ s t s' => ProcessStep zones s t s' ∧ ∀ r, ¬ Ends zones s r
  initial_state := (· = start)
  final_state := Ends zones
  globalenv := ()
  symbolenv := symbols

theorem Ends.value {zones : Zones} {s : MState} {r : Int32} (h : Ends zones s r) : r = ((s.x 0).setWidth 8).setWidth 32 := by
  cases h; rfl

theorem running_determinate (zones : Zones) (symbols : Senv.T) (start : MState) : Determinate (running zones symbols start) where
  sd_determ _ _ _ _ _ h₁ h₂ := h₁.1.determ h₂.1
  sd_traces _ _ _ h := h.1.length
  sd_initial_determ _ _ h₁ h₂ := h₁.trans h₂.symm
  sd_final_nostep _ r h _ _ h' := h'.2 r h
  sd_final_determ _ _ _ h₁ h₂ := h₁.value.trans h₂.value.symm

variable {zones : Zones} {symbols : Senv.T} {start : MState}

theorem Ends.step {s : MState} {r : Int32} (h : Ends zones s r) (answer : Int32) :
    ProcessStep zones s [.Event_syscall "exit" [.EVint r] (.EVint answer)] { s with pc := s.pc + 4 } := by
  cases h with
  | intro allowed word number => exact .service allowed word (.exit answer number)

/-- The end is the only place with the event of `exit`. -/
theorem ProcessStep.goes {s s' : MState} {t : Trace} (h : ProcessStep zones s t s') (no : ∀ r, ¬ Ends zones s r) :
    ∀ e ∈ t, isExit e = false := by
  cases h with
  | instruction => intro e he; cases he
  | service allowed word h =>
    cases h with
    | write | read => intro e he; cases List.mem_singleton.mp he; rfl
    | exit r number => exact absurd (.intro allowed word number) (no _)

inductive EndingOrder {Index : Type} (order : Index → Index → Prop) : Option Index → Option Index → Prop where
  | tail (i : Index) : EndingOrder order none (some i)
  | main {i j : Index} (h : order i j) : EndingOrder order (some i) (some j)

theorem EndingOrder.wf {Index : Type} {order : Index → Index → Prop} (h : WellFounded order) : WellFounded (EndingOrder order) := by
  have base : Acc (EndingOrder order) none := ⟨_, fun _ h => by cases h⟩
  refine ⟨fun i => ?_⟩
  cases i with
  | none => exact base
  | some i =>
    induction h.apply i with
    | intro i _ ih =>
      refine ⟨_, fun j h => ?_⟩
      cases h with
      | tail => exact base
      | main h => exact ih _ h

/-- `tail` is about the start-up code: after the return of `main` it comes to
    `exit_group` with one more instruction, with the result of `main` as the
    status. -/
theorem running_backward {ret : Address} (sim : BackwardSimulation L (process zones symbols start ret))
    (tail : ∀ t s, Star (fun _ : Unit => ProcessStep zones) () start t s → s.pc = ret →
      ∃ s', (∀ r, ¬ Ends zones s r) ∧ ProcessStep zones s E0 s' ∧ Ends zones s' (lowByte ((s.x 0).setWidth 32))) :
    BackwardSimulation (ending L) (running zones symbols start) := by
  obtain ⟨Index, order, R, P⟩ := sim
  refine ⟨Option Index, EndingOrder order, fun i s u => match i with
    | some i => R i s u ∧ ∃ t, Star (fun _ : Unit => ProcessStep zones) () start t u
    | none => ∃ r, L.final_state s r ∧ Ends zones u (lowByte r), ?_⟩
  refine ⟨EndingOrder.wf P.bsim_order_wf, fun s h => ⟨start, rfl⟩, ?_, ?_, ?_, ?_, P.bsim_public_preserved⟩
  · intro s u h e
    obtain ⟨i, s', init, m⟩ := P.bsim_match_initial_states s u h e
    exact ⟨some i, s', init, m, E0, e ▸ .refl _⟩
  · intro i s u r m ok final
    cases i with
    | none =>
      obtain ⟨n, last, ends⟩ := m
      exact ⟨s, .refl _, .inl ⟨n, last, final.value.trans ends.value.symm⟩⟩
    | some i =>
      obtain ⟨m, t, reach⟩ := m
      by_cases pc : u.pc = ret
      · obtain ⟨_, no, -⟩ := tail t u reach pc
        exact absurd final (no r)
      · obtain ⟨i', s', run, -⟩ := P.bsim_simulation u _ _ ⟨final.step 0, pc⟩ i s m (safe_ending ok)
        have run := run.elim (plus_star _) (·.1)
        obtain ⟨a, b, run, last⟩ := star_event run
        exact ⟨a, ending_star run (by simp [E0]), .inr ⟨_, b, last⟩⟩
  · intro i s u m ok
    cases i with
    | none =>
      obtain ⟨n, -, ends⟩ := m
      exact .inl ⟨_, ends⟩
    | some i =>
      obtain ⟨m, t, reach⟩ := m
      by_cases ends : ∃ r, Ends zones u r
      · exact .inl ends
      · have ends : ∀ r, ¬ Ends zones u r := fun r h => ends ⟨r, h⟩
        rcases P.bsim_progress i s u m (safe_ending ok) with ⟨r, final⟩ | ⟨t', u', step, -⟩
        · obtain ⟨u', -, step, -⟩ := tail t u reach final.pc
          exact .inr ⟨_, u', step, ends⟩
        · exact .inr ⟨t', u', step, ends⟩
  · rintro u t' u' ⟨step, ends⟩ i s m ok
    cases i with
    | none =>
      obtain ⟨n, -, last⟩ := m
      exact absurd last (ends _)
    | some i =>
      obtain ⟨m, t, reach⟩ := m
      by_cases pc : u.pc = ret
      · obtain ⟨u₁, -, step₁, last⟩ := tail t u reach pc
        obtain ⟨tr, same⟩ := step₁.determ (symbols := symbols) step
        cases tr
        cases same rfl
        obtain ⟨s', run, final⟩ := P.bsim_match_final_states i s u _ m (safe_ending ok) (.intro u pc)
        exact ⟨none, s', .inr ⟨ending_star run (by simp), .tail i⟩, _, final, last⟩
      · obtain ⟨i', s', run, m'⟩ := P.bsim_simulation u t' u' ⟨step, pc⟩ i s m (safe_ending ok)
        have no := step.goes ends
        refine ⟨some i', s', ?_, m', _, star_right _ reach step rfl⟩
        rcases run with run | ⟨run, less⟩
        · exact .inl (ending_plus run no)
        · exact .inr ⟨ending_star run no, .main less⟩

end LCC.AArch64.Machine
