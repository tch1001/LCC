/-
  The machine that `machine_forward` describes, in a process with less stack.

  `Step.restrict` compares one step of the machine with rights `zones` with a
  process that has the rights `less` only: the process takes the step too, or
  it gets to an instruction for which it has no rights. For the system calls
  this depends on `Machine.Stubs`, where each routine writes its buffer
  before it calls the kernel. So the kernel never gets the address of a byte
  that the process may not use.
-/
import LCC.AArch64.Machine.Overflow
import LCC.AArch64.Machine.Stubs

namespace LCC.AArch64.Machine
open Asm Smallstep SystemCalls

variable {zones less : Zones}

/-- The process comes to an instruction for which it has no rights, after some
    beginning of the trace `t`. -/
def Stops (less zones : Zones) (s : MState) (t : Trace) : Prop :=
  ∃ t₁ t₂ v, t = t₁ ** t₂ ∧ Star (fun _ : Unit => ProcessStep less) () s t₁ v ∧ Allowed zones v ∧ ¬ Allowed less v

theorem Stops.before {s s' : MState} {t t' : Trace} (run : Star (fun _ : Unit => ProcessStep less) () s t s')
    (h : Stops less zones s' t') : Stops less zones s (t ** t') := by
  obtain ⟨t₁, t₂, v, rfl, run', h⟩ := h
  exact ⟨t ** t₁, t₂, v, (Eapp_assoc _ _ _).symm, star_trans _ run run' rfl, h⟩

theorem Stops.more {s : MState} {t : Trace} (h : Stops less zones s t) (t' : Trace) : Stops less zones s (t ** t') := by
  obtain ⟨t₁, t₂, v, rfl, h⟩ := h
  exact ⟨t₁, t₂ ** t', v, Eapp_assoc _ _ _, h⟩

/-- What `less` must have in common with `zones`. -/
structure Part (less zones : Zones) : Prop where
  le : less.Le zones
  executable : ∀ x, zones.executable x → less.executable x
  both : ∀ x, less.writable x → less.readable x

theorem Stub.restrict (part : Part less zones) {mem : Memory} {a : Address} {l : List Word} (h : Stub zones mem a l) :
    Stub less mem a l :=
  ⟨h.word, h.place, fun k hk w => h.fixed k hk (part.le.writable _ w), fun k hk => part.executable _ (h.runs k hk)⟩

theorem ProcessStep.allowed {s s' : MState} {t : Trace} (h : ProcessStep zones s t s') : Allowed zones s := by
  cases h <;> assumption

theorem Steps.succ_inv {n : Nat} {s s' : MState} {t : Trace} (h : Steps zones (n + 1) s t s') :
    ∃ t₁ t₂ s₁, ProcessStep zones s t₁ s₁ ∧ Steps zones n s₁ t₂ s' ∧ t = t₁ ++ t₂ := by
  cases h with
  | succ h rest => exact ⟨_, _, _, h, rest, rfl⟩

/-- A routine that writes its buffer first. -/
theorem buffered {r : Routine} {name : String} {args : List Eventval} {src : Reg} {rest : List Inst} {n : Nat} {s s' : MState}
    {t : Trace} (part : Part less zones) (shape : r.before = buffer :: .memImm .strb 0 1 src :: rest) (hn : n = r.words.length)
    (one : t.length ≤ 1) (run : Steps zones n s t s') (code : Stub zones s.mem s.pc r.words)
    (serves : less.readable (slot s) ∧ less.writable (slot s) → ∀ k : Int32, ∃ s₁,
      Steps less r.words.length s [.Event_syscall name args (.EVint k)] s₁) :
    Steps less n s t s' ∨ Stops less zones s t := by
  subst hn
  by_cases own : less.writable (slot s)
  · left
    have own := And.intro (part.both _ own) own
    obtain ⟨s₀, run₀⟩ := serves own 0
    let symbols : Senv.T := LCC.Genv.to_senv (LCC.Genv.empty_genv (F := Unit) (V := Unit) [])
    obtain ⟨m, -⟩ := (run₀.mono part.le).determ (symbols := symbols) run (Nat.le_refl _) one
    cases m with
    | match_traces_syscall _ _ _ k _ _ ty =>
      cases k with
      | EVint k =>
        obtain ⟨s₁, run₁⟩ := serves own k
        cases ((run₁.mono part.le).determ (symbols := symbols) run (Nat.le_refl _) (Nat.le_refl _)).2 rfl
        exact run₁
      | _ => contradiction
  · right
    have word : ∀ (k : Nat) (x : Inst), r.before[k]? = some x → r.words[k]? = some x.encode := by
      intro k x h
      rw [Routine.words, List.getElem?_append_left (by rw [List.length_map]; exact (List.getElem?_eq_some_iff.mp h).1), List.getElem?_map, h]
      rfl
    have step : ProcessStep less s E0 { s with x := upd s.x 1 (slot s), pc := s.pc + 4 } :=
      (code.restrict part).instruction (k := 0) (word 0 _ (by rw [shape]; rfl)) (by simp) (buffer_exec s) (.quiet rfl)
    have len : r.words.length = (rest.length + r.after.length + 1) + 1 + 1 := by
      simp only [Routine.words, shape, List.length_append, List.length_map, List.length_cons]
      omega
    rw [len] at run
    obtain ⟨t₁, t₂, s₁, first, run, rfl⟩ := run.succ_inv
    let symbols : Senv.T := LCC.Genv.to_senv (LCC.Genv.empty_genv (F := Unit) (V := Unit) [])
    obtain ⟨m, same⟩ := (step.mono part.le).determ (symbols := symbols) first
    cases m
    cases same rfl
    obtain ⟨_, _, _, second, -, -⟩ := run.succ_inv
    refine ⟨E0, _, _, rfl, star_one (fun _ : Unit => ProcessStep less) step, second.allowed, fun allowed => own ?_⟩
    have fetched : fetch { s with x := upd s.x 1 (slot s), pc := s.pc + 4 } = (Inst.memImm .strb 0 1 src).encode :=
      code.word 1 _ (word 1 _ (by rw [shape]; rfl))
    have := allowed.safe (.memImm .strb 0 1 src) (by rw [fetched, decode_encode]) _ List.mem_cons_self 0 (show 0 < 1 by decide)
    have e : ({ s with x := upd s.x 1 (slot s), pc := s.pc + 4 } : MState).rsp 1 + BitVec.setWidth 64 0#12 <<< Access.strb.scale +
        BitVec.ofNat 64 0 = slot s := by
      change slot s + _ + _ = _
      simp
    exact e ▸ this

/-- The routines of `Machine.Stubs`. -/
theorem stub_restrict {ef : ExternalFunction} (ne : stub ef ≠ []) (part : Part less zones) {s s' : MState} {t : Trace} (one : t.length ≤ 1)
    (run : Steps zones (stub ef).length s t s') (code : Stub zones s.mem s.pc (stub ef)) :
    Plus (fun _ : Unit => ProcessStep less) () s t s' ∨ Stops less zones s t := by
  have done : Steps less (stub ef).length s t s' ∨ Stops less zones s t := by
    cases ef <;> try exact absurd rfl ne
    rename_i name sg
    have less := code.restrict part
    rcases stub_cases ne with rfl | rfl | rfl
    · exact buffered (r := putcharCode) part rfl rfl one run code fun own k =>
        let ⟨s₁, served⟩ := putchar_served less own k; ⟨s₁, served.steps⟩
    · exact buffered (r := getcharCode) part rfl rfl one run code fun own k =>
        let ⟨s₁, served⟩ := getchar_served less own k; ⟨s₁, served.steps⟩
    · left
      let symbols : Senv.T := LCC.Genv.to_senv (LCC.Genv.empty_genv (F := Unit) (V := Unit) [])
      have run : Steps zones exitCode.words.length s t s' := run
      obtain ⟨s₀, served⟩ := exit_served less 0
      obtain ⟨m, -⟩ := (served.steps.mono part.le).determ (symbols := symbols) run (Nat.le_refl _) one
      cases m with
      | match_traces_syscall _ _ _ k _ _ ty =>
        cases k with
        | EVint k =>
          obtain ⟨s₁, served⟩ := exit_served less k
          cases ((served.steps.mono part.le).determ (symbols := symbols) run (Nat.le_refl _) (Nat.le_refl _)).2 rfl
          exact served.steps
        | _ => contradiction
  refine done.imp_left fun h => ?_
  match hl : stub ef, ne, h with
  | _ :: l, _, h => exact h.plus

theorem Step.restrict {r : Loading} (hr : r.image.stub = stub) (part : Part less zones) {s s' : MState} {t : Trace}
    (h : Step zones (stubLibrary zones r) s t s') :
    Plus (fun _ : Unit => ProcessStep less) () s t s' ∨ Stops less zones s t := by
  cases h with
  | instruction _ allowed h =>
    by_cases ok : Allowed less s
    · exact .inl (plus_one (fun _ : Unit => ProcessStep less) (.instruction ok h))
    · exact .inr ⟨E0, E0, s, rfl, .refl _, allowed, ok⟩
  | @library _ _ ef _ h =>
    obtain ⟨ne, one, run, code⟩ := h
    rw [hr] at ne run code
    exact stub_restrict ne part one run code

/-- The process with the rights `zones` gets from `s` to `s'`, and one with
    fewer rights does so too, or it comes to an instruction that needs the
    missing ones. -/
structure Crosses (zones : Zones) (s : MState) (t : Trace) (s' : MState) : Prop where
  plus : Plus (fun _ : Unit => ProcessStep zones) () s t s'
  less : ∀ {less : Zones}, Part less zones → Plus (fun _ : Unit => ProcessStep less) () s t s' ∨ Stops less zones s t

/-- Without system calls. -/
theorem Crosses.silent {s s' : MState} (h : Plus (fun _ : Unit => ProcessStep zones) () s E0 s') : Crosses zones s E0 s' := by
  refine ⟨h, fun {less} _ => ?_⟩
  have one : ∀ {s s'}, ProcessStep zones s E0 s' → ProcessStep less s E0 s' ∨ Stops less zones s E0 := by
    intro s s' h
    generalize e : E0 = t at h
    cases h with
    | instruction allowed h =>
      by_cases ok : Allowed less s
      · exact .inl (.instruction ok h)
      · exact .inr ⟨E0, E0, s, rfl, .refl _, allowed, ok⟩
    | service _ _ h => cases h <;> cases e
  have star : ∀ {s s'}, Star (fun _ : Unit => ProcessStep zones) () s E0 s' → Star (fun _ : Unit => ProcessStep less) () s E0 s' ∨ Stops less zones s E0 := by
    intro s s' h
    generalize e : E0 = t at h
    induction h with
    | refl => exact .inl (.refl _)
    | step h _ e' ih =>
      subst e
      obtain ⟨rfl, rfl⟩ := Eapp_E0_inv e'.symm
      rcases one h with h | stops
      · exact (ih rfl).imp (fun rest => .step h rest rfl) (.before (star_one (fun _ : Unit => ProcessStep less) h))
      · exact .inr stops
  generalize e : E0 = t at h
  cases h with
  | left h rest e' =>
    subst e
    obtain ⟨rfl, rfl⟩ := Eapp_E0_inv e'.symm
    rcases one h with h | stops
    · exact (star rest).imp (fun rest => .left h rest rfl) (.before (star_one (fun _ : Unit => ProcessStep less) h))
    · exact .inr stops

/-! ## Expanded assembly in the process -/

variable [Caller] [ExternalCalls] {K : Place} {r : Loading} {abi : Archi.AbiKind} {size : Int} {p : Asm.Program}

/-- The process moves on, or the program does without the process, which it
    cannot do for ever. -/
def Goes (less : Zones) (st : State) (s : MState) (t : Trace) (st' : State) (s' : MState) : Prop :=
  Plus (fun _ : Unit => ProcessStep less) () s t s' ∨ t = E0 ∧ s' = s ∧ distance st' < distance st

omit [Caller] [ExternalCalls] in
theorem Goes.star {st st' : State} {s s' : MState} {t : Trace} (h : Goes less st s t st' s') :
    Star (fun _ : Unit => ProcessStep less) () s t s' := by
  rcases h with h | ⟨rfl, rfl, -⟩
  · exact plus_star _ h
  · exact .refl _

omit [Caller] [ExternalCalls] in
theorem Goes.trans {st st₁ st₂ : State} {s s₁ s₂ : MState} {t t' : Trace} (h : Goes less st s t st₁ s₁) (h' : Goes less st₁ s₁ t' st₂ s₂) :
    Goes less st s (t ** t') st₂ s₂ := by
  rcases h with h | ⟨rfl, rfl, d⟩
  · exact .inl (plus_star_trans _ h h'.star rfl)
  · rcases h' with h' | ⟨rfl, rfl, d'⟩
    · exact .inl h'
    · exact .inr ⟨rfl, rfl, by omega⟩

theorem plus_restrict (hr : r.image.stub = stub) (part : Part less zones)
    (lib_ok : Faithful abi zones r.image (stubLibrary zones r) size p) {st st' : State} {t : Trace}
    (run : Plus (Expanded.Step abi r.image.relocation) (LCC.Genv.globalenv p) st t st') {s : MState}
    (reach : Reachable abi r.image.relocation size p st) (h : Matches (Extends K) zones r.image (stubLibrary zones r) (LCC.Genv.globalenv p) st s) :
    (∃ s', Goes less st s t st' s' ∧ Matches (Extends K) zones r.image (stubLibrary zones r) (LCC.Genv.globalenv p) st' s') ∨ Stops less zones s t := by
  have plus : ∀ {s s' : MState} {t : Trace}, Plus (Step zones) (stubLibrary zones r) s t s' →
      Plus (fun _ : Unit => ProcessStep less) () s t s' ∨ Stops less zones s t := by
    have star : ∀ {s s' : MState} {t : Trace}, Star (Step zones) (stubLibrary zones r) s t s' →
        Star (fun _ : Unit => ProcessStep less) () s t s' ∨ Stops less zones s t := by
      intro s s' t h
      induction h with
      | refl => exact .inl (.refl _)
      | step h _ e ih =>
        subst e
        rcases h.restrict hr part with first | stops
        · exact ih.imp (fun rest => star_trans _ (plus_star _ first) rest rfl) (.before (plus_star _ first))
        · exact .inr (stops.more _)
    intro s s' t h
    cases h with
    | left h rest e =>
      subst e
      rcases h.restrict hr part with first | stops
      · exact (star rest).imp (fun rest => plus_star_trans _ first rest rfl) (.before (plus_star _ first))
      · exact .inr (stops.more _)
  have one : ∀ {st st' : State} {t : Trace} {s : MState}, Expanded.Step abi r.image.relocation (LCC.Genv.globalenv p) st t st' →
      Reachable abi r.image.relocation size p st → Matches (Extends K) zones r.image (stubLibrary zones r) (LCC.Genv.globalenv p) st s →
      (∃ s', Goes less st s t st' s' ∧ Matches (Extends K) zones r.image (stubLibrary zones r) (LCC.Genv.globalenv p) st' s') ∨ Stops less zones s t := by
    intro st st' t s step reach h
    rcases simulation lib_ok reach step h with ⟨s', run, h'⟩ | ⟨less, rfl, h'⟩
    · exact (plus run).imp_left fun run => ⟨s', .inl run, h'⟩
    · exact .inl ⟨s, .inr ⟨rfl, rfl, less⟩, h'⟩
  have next : ∀ {st st' : State} {t : Trace}, Expanded.Step abi r.image.relocation (LCC.Genv.globalenv p) st t st' →
      Reachable abi r.image.relocation size p st → Reachable abi r.image.relocation size p st' := by
    rintro st st' t step ⟨st₀, t₀, init, before⟩
    exact ⟨st₀, t₀ ** t, init, star_right _ before step rfl⟩
  have star : ∀ {st st' : State} {t : Trace} {s : MState}, Star (Expanded.Step abi r.image.relocation) (LCC.Genv.globalenv p) st t st' →
      Reachable abi r.image.relocation size p st → Matches (Extends K) zones r.image (stubLibrary zones r) (LCC.Genv.globalenv p) st s →
      (∃ s', (t = E0 ∧ st' = st ∧ s' = s ∨ Goes less st s t st' s') ∧
        Matches (Extends K) zones r.image (stubLibrary zones r) (LCC.Genv.globalenv p) st' s') ∨ Stops less zones s t := by
    intro st st' t s run reach h
    induction run generalizing s with
    | refl => exact .inl ⟨s, .inl ⟨rfl, rfl, rfl⟩, h⟩
    | step step _ e ih =>
      subst e
      rcases one step reach h with ⟨s₁, goes, h₁⟩ | stops
      · rcases ih (next step reach) h₁ with ⟨s', rest, h'⟩ | stops
        · refine .inl ⟨s', .inr ?_, h'⟩
          rcases rest with ⟨rfl, rfl, rfl⟩ | rest
          · rwa [E0_right]
          · exact goes.trans rest
        · exact .inr (stops.before goes.star)
      · exact .inr (stops.more _)
  cases run with
  | left step rest e =>
    subst e
    rcases one step reach h with ⟨s₁, goes, h₁⟩ | stops
    · rcases star rest (next step reach) h₁ with ⟨s', rest, h'⟩ | stops
      · refine .inl ⟨s', ?_, h'⟩
        rcases rest with ⟨rfl, rfl, rfl⟩ | rest
        · rwa [E0_right]
        · exact goes.trans rest
      · exact .inr (stops.before goes.star)
    · exact .inr (stops.more _)

end LCC.AArch64.Machine
