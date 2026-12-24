/-
  From Mach to a process with less stack.

  `ExpandCorrect` and `Machine.Simulation` say that expanded code in a process
  does what the Mach program does, if there is enough stack. Here the process
  has the rights `real`, which may lack a part of this stack. It still does
  what the Mach program does, or it comes to an instruction that needs the
  missing part (`follow_behaves`).
-/
import LCC.AArch64.ExpandCorrect
import LCC.AArch64.Machine.Restrict
import LCC.AArch64.Machine.Behaviors

namespace LCC.AArch64.Follow
open Smallstep Machine Expand

/-! ## Rights -/

/-- `zones` are the rights that the program needs, `real` those of the process,
    and `less` those in both. -/
structure Meet (less zones real : Zones) : Prop where
  part : Part less zones
  le : less.Le real
  readable : ∀ x, zones.readable x → real.readable x → less.readable x
  writable : ∀ x, zones.writable x → real.writable x → less.writable x

variable {less zones real : Zones}

theorem Meet.allowed (meet : Meet less zones real) {s : MState} (h : Allowed zones s) (h' : Allowed real s) : Allowed less s := by
  refine ⟨fun k hk => meet.part.executable _ (h.code k hk), fun i hi t ht k hk => ?_⟩
  have h := h.safe i hi t ht k hk
  have h' := h'.safe i hi t ht k hk
  split at h
  · rename_i w
    rw [if_pos w] at h' ⊢
    exact meet.writable _ h h'
  · rename_i w
    rw [if_neg w] at h' ⊢
    exact meet.readable _ h h'

/-- The process gets to an instruction for which it has no rights. -/
theorem Meet.stops (meet : Meet less zones real) {s : MState} {t : Trace} (h : Stops less zones s t) :
    ∃ t₁ t₂ u, t = t₁ ** t₂ ∧ Star (fun _ : Unit => ProcessStep real) () s t₁ u ∧ Allowed zones u ∧ ¬ Allowed real u := by
  obtain ⟨t₁, t₂, u, e, run, own, no⟩ := h
  exact ⟨t₁, t₂, u, e, run.imp fun _ _ _ h => h.mono meet.le, own, fun h => no (meet.allowed own h)⟩

/-- A step with the event of `exit` ends the process. -/
theorem ends_of_step {s s' : MState} {r : Int32} {answer : Eventval}
    (h : ProcessStep zones s [.Event_syscall "exit" [.EVint r] answer] s') : Ends zones s r := by
  generalize e : [Event.Event_syscall "exit" [.EVint r] answer] = t at h
  cases h with
  | instruction => cases e
  | service allowed word h =>
    cases h with
    | write | read => simp at e
    | exit _ number =>
      simp only [List.cons.injEq, Event.Event_syscall.injEq, Eventval.EVint.injEq, and_true, true_and] at e
      rw [e.1]
      exact .intro allowed word number

/-- The steps of a process, as a semantics. -/
def steps (zones : Zones) : Semantics where
  State := MState
  Genv := Unit
  step := fun _ => ProcessStep zones
  initial_state := fun _ => False
  final_state := fun _ _ => False
  globalenv := ()
  symbolenv := LCC.Genv.to_senv (LCC.Genv.empty_genv (F := Unit) (V := Unit) [])

theorem exit_reached {s s' : MState} {r : Int32} {answer : Eventval}
    (h : Star (fun _ : Unit => ProcessStep zones) () s [.Event_syscall "exit" [.EVint r] answer] s') :
    ∃ u, Star (fun _ : Unit => ProcessStep zones) () s E0 u ∧ Ends zones u r :=
  let ⟨a, _, run, last⟩ := star_event (L := steps zones) h
  ⟨a, run, ends_of_step last⟩

/-! ## Steps -/

/-- The semantics `L` does with fewer rights `less` what it does with `zones`,
    up to an instruction that needs the missing ones. `J e w v` relates a
    state of `L` and one of the process, with some more data `e`. -/
structure Follows [Caller] (less zones : Zones) (L : Semantics) {E : Type} (J : E → L.State → MState → Prop) (measure : E → L.State → Nat) : Prop where
  step : ∀ {w w' : L.State} {t : Trace} {e : E} {v : MState}, L.Step w t w' → J e w v →
    (∃ e' v', J e' w' v' ∧ (Plus (fun _ : Unit => ProcessStep less) () v t v' ∨ t = E0 ∧ v' = v ∧ measure e' w' < measure e w)) ∨
      Stops less zones v t
  final : ∀ {w : L.State} {k : Int32} {e : E} {v : MState}, L.final_state w k → J e w v →
    v.pc = Caller.address ∧ (v.x 0).setWidth 32 = k

section
variable [Caller] {L : Semantics} {E : Type} {J : E → L.State → MState → Prop} {measure : E → L.State → Nat}
  (F : Follows less zones L J measure)
include F

theorem follow_star {w w' : L.State} {t : Trace} {st : E} {v : MState} (run : L.Star w t w') (j : J st w v) :
    (∃ st' v', J st' w' v' ∧ Star (fun _ : Unit => ProcessStep less) () v t v') ∨ Stops less zones v t := by
  induction run generalizing st v with
  | refl => exact .inl ⟨st, v, j, .refl _⟩
  | @step _ _ _ t₁ _ _ step _ e ih =>
    subst e
    rcases F.step step j with ⟨st₁, v₁, j₁, goes⟩ | stops
    · have first : Star (fun _ : Unit => ProcessStep less) () v t₁ v₁ := by
        rcases goes with goes | ⟨rfl, rfl, -⟩
        · exact plus_star _ goes
        · exact .refl _
      rcases ih j₁ with ⟨st', v', j', rest⟩ | stops
      · exact .inl ⟨st', v', j', star_trans _ first rest rfl⟩
      · exact .inr (stops.before first)
    · exact .inr (stops.more _)

/-! ## Behaviors -/

variable (meet : Meet less zones real) {symbols : Senv.T} {start : MState}

omit F [Caller] in
theorem ending_quiet {L : Semantics} {w w' : L.State} {t : Trace} (run : (ending L).Star w t w') : ∀ e ∈ t, isExit e = false := by
  induction run with
  | refl => intro e he; cases he
  | step h _ e ih =>
    subst e
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact h.2 e he
    · exact ih e he

include meet

omit F [Caller] in
theorem real_star {s s' : MState} {t : Trace} (h : Star (fun _ : Unit => ProcessStep less) () s t s') (no : ∀ e ∈ t, isExit e = false) :
    (running real symbols start).Star s t s' :=
  running_star (h.imp fun _ _ _ h => h.mono meet.le) no

theorem follow_silent {w : L.State} {st : E} {v : MState}
    (silent : (ending L).ForeverSilent w)
    (j : J st w v) (on : ¬ Stops less zones v E0) :
    (running real symbols start).ForeverSilent v := by
  -- the process comes to a step
  have progress : ∀ n w st v, measure st w = n → (ending L).ForeverSilent w →
      J st w v → ¬ Stops less zones v E0 →
      ∃ w' st' v', Plus (fun _ : Unit => ProcessStep less) () v E0 v' ∧
        (ending L).ForeverSilent w' ∧
        J st' w' v' ∧ ¬ Stops less zones v' E0 := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro w st v hn silent j on
      obtain ⟨w₁, step, rest⟩ := foreverSilent_inv silent
      rcases F.step step.1 j with ⟨st₁, v₁, j₁, goes⟩ | stops
      · rcases goes with goes | ⟨-, rfl, fewer⟩
        · exact ⟨w₁, st₁, v₁, goes, rest, j₁, fun stops => on (stops.before (plus_star _ goes))⟩
        · exact ih _ (hn ▸ fewer) w₁ st₁ v₁ rfl rest j₁ on
      · exact absurd stops on
  apply ForeverSilent.coinduct (running real symbols start).step (running real symbols start).globalenv fun u =>
    ∃ w st v, (running real symbols start).Star u E0 v ∧ (ending L).ForeverSilent w ∧
      J st w v ∧ ¬ Stops less zones v E0
  · rintro u ⟨w, st, v, run, silent, j, on⟩
    obtain ⟨w', st', v', more, silent', j', on'⟩ := progress _ w st v rfl silent j on
    have more : (running real symbols start).Plus v E0 v' := by
      cases more with
      | left first rest e =>
        obtain ⟨rfl, rfl⟩ := Eapp_E0_inv e.symm
        exact .left (running_step (first.mono meet.le) (by simp [E0])) (real_star meet rest (by simp [E0])) rfl
    have all : (running real symbols start).Plus u E0 v' := star_plus_trans _ run more rfl
    cases all with
    | left first rest e =>
      obtain ⟨rfl, rfl⟩ := Eapp_E0_inv e.symm
      exact ⟨_, first, w', st', v', rest, silent', j', on'⟩
  · exact ⟨w, st, v, .refl _, silent, j, on⟩

theorem follow_reactive {w : L.State} {st : E} {v : MState} {T : TraceInf}
    (react : (ending L).ForeverReactive w T)
    (j : J st w v)
    (on : ¬ ∃ t w' T', (ending L).Star w t w' ∧ T = t *** T' ∧ Stops less zones v t) :
    (running real symbols start).ForeverReactive v T := by
  apply ForeverReactive.coinduct (running real symbols start).step (running real symbols start).globalenv fun v T =>
    ∃ w st, (ending L).ForeverReactive w T ∧ J st w v ∧
      ¬ ∃ t w' T', (ending L).Star w t w' ∧ T = t *** T' ∧ Stops less zones v t
  · rintro v T ⟨w, st, react, j, on⟩
    obtain ⟨w₁, t, T₁, run, ne, rest, rfl⟩ := foreverReactive_inv react
    rcases follow_star F (star_ending run) j with ⟨st₁, v₁, j₁, first⟩ | stops
    · refine ⟨v₁, t, T₁, real_star meet first (ending_quiet run), ne, ⟨w₁, st₁, rest, j₁, ?_⟩, rfl⟩
      rintro ⟨t', w', T', run', rfl, stops⟩
      exact on ⟨t ** t', w', T', star_trans _ run run' rfl, (Eappinf_assoc _ _ _).symm, stops.before first⟩
    · exact absurd ⟨t, w₁, T₁, run, rfl, stops⟩ on
  · exact ⟨w, st, react, j, on⟩

/-- The process does what the Mach program does, or it comes to an instruction
    for which it has no rights. -/
theorem follow_behaves {w : L.State} {st : E} {v : MState} {b : ProgramBehavior}
    (h : StateBehaves (ending L) w b)
    (j : J st w v) {t₀ : Trace} (before : Star (fun _ : Unit => ProcessStep real) () start t₀ v)
    (tail : ∀ t s, Star (fun _ : Unit => ProcessStep real) () start t s → s.pc = Caller.address →
      ∃ s', (∀ r, ¬ Ends real s r) ∧ ProcessStep real s E0 s' ∧ Ends real s' (SystemCalls.lowByte ((s.x 0).setWidth 32))) :
    (∃ b', StateBehaves (running real symbols start) v b' ∧ behavior_improves b b') ∨
      ∃ t u, (running real symbols start).Star v t u ∧ (Allowed zones u ∧ ¬ Allowed real u) ∧ behavior_prefix t b := by
  have halts : ∀ {t} b', (∀ e ∈ t, isExit e = false) → Stops less zones v t →
      ∃ t₁ u, (running real symbols start).Star v t₁ u ∧ (Allowed zones u ∧ ¬ Allowed real u) ∧ behavior_prefix t₁ (behavior_app t b') := by
    intro t b' no stops
    obtain ⟨t₁, t₂, u, rfl, run, bad⟩ := meet.stops stops
    exact ⟨t₁, u, running_star run (fun e he => no e (List.mem_append_left _ he)), bad, _, behavior_app_assoc _ _ _⟩
  cases h with
  | state_terminates t w' n run final =>
    have quiet := ending_quiet run
    rcases follow_star F (star_ending run) j with ⟨st', v', j', done⟩ | stops
    · have done' := real_star (symbols := symbols) (start := start) meet done quiet
      rcases final with ⟨k, final, rfl⟩ | ⟨answer, w'', step⟩
      · -- the return of `main`
        left
        obtain ⟨back, value⟩ := F.final final j'
        obtain ⟨u, no, step, ends⟩ := tail _ v' (star_trans _ before (done.imp fun _ _ _ h => h.mono meet.le) rfl) back
        rw [value] at ends
        exact ⟨_, .state_terminates (L := running real symbols start) t u _
          (star_right (running real symbols start).step done' ⟨step, no⟩ (E0_right _).symm) ends, .inl rfl⟩
      · -- a call of `exit`
        have over : ∀ u, Star (fun _ : Unit => ProcessStep real) () v' E0 u → Ends real u n →
            ∃ b', StateBehaves (running real symbols start) v b' ∧ behavior_improves (.Terminates t n) b' := fun u run ends =>
          ⟨_, .state_terminates (L := running real symbols start) t u n
            (star_trans (running real symbols start).step done' (running_star run (by simp [E0])) (E0_right _).symm) ends, .inl rfl⟩
        rcases F.step step j' with ⟨st'', v'', -, goes⟩ | stops
        · rcases goes with goes | ⟨e, -⟩
          · obtain ⟨u, run, ends⟩ := exit_reached ((plus_star _ goes).imp fun _ _ _ h => h.mono meet.le)
            exact .inl (over u run ends)
          · cases e
        · obtain ⟨t₁, t₂, u, e, run, bad⟩ := meet.stops stops
          cases t₁ with
          | nil =>
            exact .inr ⟨t, u, star_trans (running real symbols start).step done' (running_star run (by simp)) (E0_right _).symm, bad,
              .Terminates E0 n, by simp [behavior_app]⟩
          | cons e₁ t₁ =>
            simp only [Eapp, List.cons_append, List.cons.injEq, List.nil_eq, List.append_eq_nil_iff] at e
            obtain ⟨rfl, rfl, rfl⟩ := e
            obtain ⟨u, run, ends⟩ := exit_reached run
            exact .inl (over u run ends)
    · have := halts (.Terminates E0 n) quiet stops
      simpa [behavior_app] using Or.inr this
  | state_diverges t w' run silent =>
    have quiet := ending_quiet run
    rcases follow_star F (star_ending run) j with ⟨st', v', j', done⟩ | stops
    · by_cases on : Stops less zones v' E0
      · have := halts (.Diverges E0) (by rw [E0_right]; exact quiet) (on.before done)
        exact .inr (by simpa [behavior_app] using this)
      · exact .inl ⟨_, .state_diverges (L := running real symbols start) t v' (real_star meet done quiet)
          (follow_silent F meet silent j' on), .inl rfl⟩
    · exact .inr (by simpa [behavior_app] using halts (.Diverges E0) quiet stops)
  | state_reacts T react =>
    by_cases on : ∃ t w' T', (ending L).Star w t w' ∧ T = t *** T' ∧ Stops less zones v t
    · obtain ⟨t, w', T', run, rfl, stops⟩ := on
      exact .inr (halts (.Reacts T') (ending_quiet run) stops)
    · exact .inl ⟨_, .state_reacts (L := running real symbols start) T (follow_reactive F meet react j on), .inl rfl⟩
  | state_goes_wrong t w' run =>
    have quiet := ending_quiet run
    rcases follow_star F (star_ending run) j with ⟨st', v', j', done⟩ | stops
    · obtain ⟨b', hb⟩ := state_behaves_exists (L := running real symbols start) v'
      exact .inl ⟨_, state_behaves_app (running real symbols start) (real_star meet done quiet) hb, .inr ⟨t, rfl, b', rfl⟩⟩
    · exact .inr (by simpa [behavior_app] using halts (.GoesWrong E0) quiet stops)

end

/-! ## Processes -/

/-- The behavior `b` of a process from the state `s`, and a behavior `b'` that
    it should have: `b` is `b'` up to undefined behavior, or the beginning of
    `b'` up to a state for which `Bad` holds. -/
def Cut (real : Zones) (symbols : Senv.T) (s : MState) (Bad : MState → Prop) (b b' : ProgramBehavior) : Prop :=
  behavior_improves b' b ∨ ∃ t u, b = .GoesWrong t ∧ behavior_prefix t b' ∧ (running real symbols s).Star s t u ∧ Bad u

section
variable {real big : Zones} {symbols symbols' : Senv.T} {s : MState} {Bad Bad' : MState → Prop} {b b' b'' : ProgramBehavior}

theorem Cut.improves (h : Cut real symbols s Bad b b') (improves : behavior_improves b'' b') : Cut real symbols s Bad b b'' := by
  rcases h with h | ⟨t, u, rfl, begins, run, bad⟩
  · exact .inl (behavior_improves_trans improves h)
  · rcases beginning improves begins with begins | ⟨t', u', wrong, e⟩
    · exact .inr ⟨t, u, rfl, begins, run, bad⟩
    · exact .inl (.inr ⟨t', wrong, .GoesWrong u', by rw [e]; rfl⟩)

theorem Cut.imp (h : Cut real symbols s Bad b b') (sub : ∀ u, Bad u → Bad' u) : Cut real symbols s Bad' b b' :=
  h.imp_right fun ⟨t, u, e, begins, run, bad⟩ => ⟨t, u, e, begins, run, sub u bad⟩

/-- A fault on the way is the end of the process. -/
theorem Cut.stop (h : Cut real symbols s Bad b b') (faults : ∀ u, Bad u → Faults real u)
    (behaves : StateBehaves (running real symbols s) s b) {t : Trace} {u : MState} (run : (running real symbols s).Star s t u)
    (fault : Faults real u) (begins : behavior_prefix t b') : b = .GoesWrong t := by
  have only := fun (b : ProgramBehavior) => stuck_only (b := b) (running_determinate real symbols s) run (fun _ _ step => fault.stuck step.1)
    (fun _ => fault.unfinished)
  rcases h with h | ⟨t₃, u₃, rfl, begins₃, run₃, bad₃⟩
  · exact only _ behaves (beginning_kept h begins)
  · have fault₃ := faults u₃ bad₃
    obtain ⟨b₅, e₅⟩ := begins
    obtain ⟨b₆, e₆⟩ := begins₃
    rcases prefixes (e₅.symm.trans e₆) with ⟨u', e⟩ | ⟨u', e⟩
    · exact (stuck_only (running_determinate _ _ _) run₃ (fun _ _ step => fault₃.stuck step.1) (fun _ => fault₃.unfinished)
        (.state_goes_wrong (L := running real symbols s) t u run (fun _ _ step => fault.stuck step.1) (fun _ => fault.unfinished))
        ⟨.GoesWrong u', by rw [e]; rfl⟩).symm
    · exact only _ behaves ⟨.GoesWrong u', by rw [e]; rfl⟩

/-- The behaviors of a process do not depend on the addresses of symbols,
    which are only for the reader of its events. -/
theorem running_symbols (h : ProgramBehaves (running real symbols s) b) : ProgramBehaves (running real symbols' s) b := by
  cases h with
  | program_goes_initially_wrong no => exact absurd rfl (no s)
  | program_runs s₀ _ init h =>
    refine .program_runs (L := running real symbols' s) s₀ _ init ?_
    cases h with
    | state_terminates t u r run final => exact .state_terminates (L := running real symbols' s) t u r run final
    | state_diverges t u run silent => exact .state_diverges (L := running real symbols' s) t u run silent
    | state_reacts T react => exact .state_reacts (L := running real symbols' s) T react
    | state_goes_wrong t u run stuck last => exact .state_goes_wrong (L := running real symbols' s) t u run stuck last

theorem running_behaves (h : ProgramBehaves (running real symbols s) b) : StateBehaves (running real symbols s) s b := by
  cases h with
  | program_goes_initially_wrong no => exact absurd rfl (no s)
  | program_runs _ _ init h => cases init; exact h

/-- **A process with fewer rights.** With the rights `big`, it does what `L`
    does. With the rights `real` it does the same, or it comes to an
    instruction that needs the missing ones. -/
theorem follow_process [Caller] {less zones : Zones} {L : Semantics} {E : Type} {J : E → L.State → MState → Prop} {measure : E → L.State → Nat}
    (F : Follows less zones L J measure) (meet : Meet less zones real) (le : real.Le big) (wide : zones.Le big)
    (target : BackwardSimulation (ending L) (running big symbols' s))
    (begins : ∀ w, L.initial_state w → ∃ e v, J e w v ∧ ProcessStep real s E0 v)
    (tail : ∀ t s', Star (fun _ : Unit => ProcessStep real) () s t s' → s'.pc = Caller.address →
      ∃ s'', (∀ r, ¬ Ends real s' r) ∧ ProcessStep real s' E0 s'' ∧ Ends real s'' (SystemCalls.lowByte ((s'.x 0).setWidth 32)))
    (hb : ProgramBehaves (running real symbols s) b) :
    ∃ b', ProgramBehaves (ending L) b' ∧ Cut real symbols s (fun u => Allowed big u ∧ ¬ Allowed real u) b b' := by
  obtain ⟨b₁, large, same⟩ := less_rights le hb
  obtain ⟨b₂, short, improves⟩ := backward_simulation_behavior_improves target (running_symbols large)
  refine ⟨b₂, short, ?_⟩
  have follow : (∃ b', StateBehaves (running real symbols s) s b' ∧ behavior_improves b₂ b') ∨
      ∃ t u, (running real symbols s).Star s t u ∧ (Allowed big u ∧ ¬ Allowed real u) ∧ behavior_prefix t b₂ := by
    cases short with
    | program_goes_initially_wrong no =>
      obtain ⟨b', h⟩ := state_behaves_exists (L := running real symbols s) s
      exact .inl ⟨b', h, .inr ⟨E0, rfl, b', (behavior_app_E0 _).symm⟩⟩
    | program_runs w _ init h =>
      obtain ⟨e, v, j, first⟩ := begins w init
      have first' := star_one (fun _ : Unit => ProcessStep real) (ge := ()) first
      have first := running_star (symbols := symbols) (start := s) first' (by simp [E0])
      rcases follow_behaves F meet (symbols := symbols) h j first' tail with ⟨b', h, i⟩ | ⟨t, u, run, bad, begins⟩
      · exact .inl ⟨b', by simpa using state_behaves_app _ first h, i⟩
      · exact .inr ⟨t, u, star_trans _ first run rfl, ⟨bad.1.mono wide, bad.2⟩, begins⟩
  have cut : Cut real symbols s (Faults real) b b₂ :=
    Cut.improves (b' := b₁) (same.imp (fun h => .inl h.symm) fun h => h) improves
  rcases follow with ⟨b₄, h₄, improves₄⟩ | ⟨t, u, run, bad, begins⟩
  · rcases cut with h | ⟨t, u, rfl, begins, run, fault⟩
    · exact .inl h
    · obtain rfl := stuck_only (running_determinate _ _ _) run (fun _ _ step => fault.stuck step.1) (fun _ => fault.unfinished) h₄
        (beginning_kept improves₄ begins)
      exact .inl improves₄
  · exact .inr ⟨t, u, cut.stop (fun _ h => h) (running_behaves hb) run (.access bad.2) begins, begins, run, bad⟩

end

/-! ## Mach -/

section
variable [Caller] [ExternalCalls]
attribute [local instance] undefinedOrigin

variable {a : Archi.AbiKind} {syms : Asmgen.Symbols} {mp : Mach.program} {xp : Asm.Program} {size : Int} {r : Loading}
  {K : Place} {stk : Block}

/-- A state of the Mach program, one of expanded assembly and one of the
    process that belong together. -/
structure Joint (a : Archi.AbiKind) (syms : Asmgen.Symbols) (mp : Mach.program) (xp : Asm.Program) (size : Int) (r : Loading)
    (K : Place) (stk : Block) (zones : Zones) (w : Mach.State) (st : Asm.State) (v : MState) : Prop where
  reach : Reachable a r.image.relocation size xp st
  mach : Expand.Matches syms a mp xp size stk w st
  machine : Machine.Matches (Extends K) zones r.image (stubLibrary zones r) (LCC.Genv.globalenv xp) st v

/-- The static facts about the program. -/
structure Setting (a : Archi.AbiKind) (syms : Asmgen.Symbols) (mp : Mach.program) (xp : Asm.Program) (size : Int) (r : Loading)
    (less zones : Zones) : Prop where
  link : Linked syms a mp xp
  cover : ∀ fb f tf, LCC.Genv.find_funct_ptr (LCC.Genv.globalenv mp) fb = some (.Internal f) →
    Asmgen.transf_function syms f = .ok tf → ∀ i ∈ tf.fn_code, covered i = true
  aligned : size % 16 = 0
  nonneg : 0 ≤ size
  small : size ≤ POfs.max_unsigned
  stubs : r.image.stub = Machine.stub
  part : Part less zones
  library : Faithful a zones r.image (stubLibrary zones r) size xp

variable (set : Setting a syms mp xp size r less zones)

omit [Caller] [ExternalCalls] in
theorem waits_le (w : Mach.State) : waits w ≤ 1 := by cases w <;> simp [waits]

include set

theorem follow_step {w w' : Mach.State} {t : Trace} {st : Asm.State} {v : MState}
    (step : (limited a syms (size - Expanded.libraryStack) mp).Step w t w') (j : Joint a syms mp xp size r K stk zones w st v) :
    (∃ st' v', Joint a syms mp xp size r K stk zones w' st' v' ∧ (Plus (fun _ : Unit => ProcessStep less) () v t v' ∨
      t = E0 ∧ v' = v ∧ 2 * distance st' + waits w' < 2 * distance st + waits w)) ∨ Stops less zones v t := by
  rcases step_run r.image.relocation set.link set.cover set.aligned set.nonneg set.small step.1 j.mach step.2 with
    ⟨st', run, m⟩ | ⟨fewer, e, m⟩
  · rcases plus_restrict set.stubs set.part set.library run j.reach j.machine with ⟨v', goes, h⟩ | stops
    · refine .inl ⟨st', v', ⟨?_, m, h⟩, goes.imp_right fun ⟨e, e', d⟩ => ⟨e, e', ?_⟩⟩
      · obtain ⟨st₀, t₀, init, before⟩ := j.reach
        exact ⟨st₀, t₀ ** t, init, star_trans _ before (plus_star _ run) rfl⟩
      · have := waits_le w'
        omega
    · exact .inr stops
  · exact .inl ⟨st, v, ⟨j.reach, m, j.machine⟩, .inr ⟨e, rfl, by omega⟩⟩

/-- The process follows the Mach program with a limit for its stack. -/
theorem joint_follows : Follows less zones (limited a syms (size - Expanded.libraryStack) mp)
    (fun (e : Place × Block × Asm.State) w v => Joint a syms mp xp size r e.1 e.2.1 zones w e.2.2 v) fun e w => 2 * distance e.2.2 + waits w := by
  refine ⟨fun {_ _ _ e _} step j => (follow_step set step j).imp_left fun ⟨st', v', h⟩ => ⟨(e.1, e.2.1, st'), v', h⟩, fun {_ _ e _} final j => ?_⟩
  obtain ⟨K, stk, st⟩ := e
  have last := Expand.matches_final j.mach final
  cases last with
  | intro _ _ _ hpc hresult =>
    cases j.machine with
    | intro st' world pc stack kept =>
      exact ⟨pc.outside _ hpc, (show Rep _ (.Vint _) _ from hresult ▸ st'.regs.x .X0)⟩

end
end LCC.AArch64.Follow
