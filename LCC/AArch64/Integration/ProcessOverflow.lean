/-
  Programs that use `putchar` and `exit`, as processes with any stack.

  `Integration.process_exact` is about a process whose stack is large enough.
  Here nothing is known about the stack that the program needs. The process
  writes the bytes that the program writes and ends with its status, or it
  writes the first ones of them and then needs memory just below its stack
  (`linear_any`, `process_any`).

  The proof goes through Mach, whose steps are the same for the two meanings
  of external functions (`mach_services`).
-/
import LCC.AArch64.Integration.Process
import LCC.AArch64.LinuxProcess

/-! ## One world -/

namespace LCC
open Smallstep

variable {L : Semantics} {s s' : L.State} {b : ProgramBehavior} {t t₁ : Trace} {r : Int32} {w w' w₁ : World}

/-- In one world, two executions of a determinate program begin in the same
    way. -/
theorem Star.begins (D : Determinate L) (run : L.Star s t s') (final : L.final_state s' r)
    (possible : PossibleTrace w t w') (h : StateBehaves L s b) (begins : behavior_prefix t₁ b) (allowed : PossibleTrace w t₁ w₁) :
    ∃ u, t = t₁ ++ u := by
  induction run generalizing w b t₁ with
  | refl s =>
    rcases h.first with ⟨r', final', rfl⟩ | ⟨_, no, _⟩ | ⟨_, _, _, step, _⟩
    · obtain ⟨b', e⟩ := begins
      cases t₁ with
      | nil => exact ⟨[], rfl⟩
      | cons => cases b' <;> simp [behavior_app, E0, Eapp] at e
    · exact absurd final (no r)
    · exact absurd step (D.sd_final_nostep _ _ final _ _)
  | @step s s₂ _ t₂ t₃ _ step rest e ih =>
    subst e
    obtain ⟨w₂, here, later⟩ := possible_trace_app_inv possible
    rcases h.first with ⟨r', final', _⟩ | ⟨no, _⟩ | ⟨t', s₂', b', step', h', rfl⟩
    · exact absurd step (D.sd_final_nostep _ _ final' _ _)
    · exact absurd step (no _ _)
    · obtain ⟨b₁, e⟩ := begins
      obtain ⟨m, same⟩ := D.sd_determ _ _ _ _ _ step step'
      have one := D.sd_traces _ _ _ step'
      cases t₁ with
      | nil => exact ⟨_, rfl⟩
      | cons e₁ t₁ =>
        match t', step', m, e, one, same with
        | [], _, m, e, _, same =>
          have : t₂ = [] := by cases m; rfl
          subst this
          cases same rfl
          cases here
          exact ih final later h' ⟨b₁, (behavior_app_E0 _).symm.trans e⟩ allowed
        | [e₂], step', m, e, _, same =>
          obtain ⟨rfl, same_rest⟩ := AArch64.Machine.app_cons e
          have same_rest := (behavior_app_E0 b').symm.trans same_rest
          obtain ⟨w₃, here', later'⟩ := possible_trace_app_inv (t₁ := [e₂]) (t₂ := t₁) allowed
          obtain ⟨rfl, rfl⟩ := match_possible_traces m here here'
          cases same rfl
          obtain ⟨u, rfl⟩ := ih final later h' ⟨b₁, same_rest⟩ later'
          exact ⟨u, rfl⟩
        | _ :: _ :: _, _, _, _, one, _ => simp at one

end LCC

namespace LCC.AArch64.Integration
open Smallstep Machine Expand

/-! ## Mach -/

/-- All that the code calls directly has a meaning of its own. -/
def quietCode (c : Mach.code) : Bool := c.all fun
  | .Mbuiltin ef _ _ => quiet ef
  | _ => true

/-- `onlyServices` for a Mach program, with the external functions `ok`. -/
def machServices (p : Mach.program) (ok : ExternalFunction → Bool := isService) : Bool := p.prog_defs.all fun
  | (_, .Gfun (.Internal f)) => quietCode f.fn_code
  | (_, .Gfun (.External ef)) => ok ef
  | _ => true

/-- The functions `ok` do the same as system calls. -/
abbrev AsCalls [ABI] (ok : ExternalFunction → Bool) : Prop := ∀ {ef : ExternalFunction} {ge : Senv.T} {vs : List Val} {m m' : Mem} {t : Trace} {v : Val},
  ok ef → @external_call device.calls ef ge vs m t v m' → @external_call SystemCalls.externalCalls ef ge vs m (t.map asCall) v m'

theorem quietCode_tail {i : Mach.Instruction} {c : Mach.code} (q : quietCode (i :: c)) : quietCode c := by
  rw [quietCode, List.all_cons, Bool.and_eq_true] at q
  exact q.2

theorem quietCode_label {lbl : Mach.label} {c c' : Mach.code} (q : quietCode c) (h : Mach.find_label lbl c = some c') : quietCode c' := by
  obtain ⟨pre, rfl⟩ := Mach.find_label_tail lbl c c' h
  simp only [quietCode, List.all_append, Bool.and_eq_true] at q ⊢
  exact q.2

def quietFrames (s : List Mach.Stackframe) : Prop := ∀ fb sp ra c, .Stackframe fb sp ra c ∈ s → quietCode c

/-- The code that the state still runs is quiet. -/
def Quiet : Mach.State → Prop
  | .State s _ _ c _ _ => quietCode c ∧ quietFrames s
  | .Callstate s _ _ _ | .Returnstate s _ _ => quietFrames s

section
variable [abi : ABI] [Caller] {a : Archi.AbiKind} {syms : Asmgen.Symbols} {p : Mach.program} {s s' : Mach.State} {t : Trace} {r : Int32}
  {ok : ExternalFunction → Bool}

attribute [local instance] undefinedOrigin

/-- The same step with system calls as its events. -/
theorem mach_service_step (calls : AsCalls ok) (only : machServices p ok) (q : Quiet s) (h : (@mach _ device.calls a syms p).Step s t s') :
    (@mach _ SystemCalls.externalCalls a syms p).Step s (t.map asCall) s' ∧ Quiet s' := by
  have code : ∀ {fb f}, LCC.Genv.find_funct_ptr (LCC.Genv.globalenv p) fb = some (.Internal f) → quietCode f.fn_code := by
    intro fb f h
    obtain ⟨id, mem⟩ := LCC.Genv.find_funct_ptr_inversion p h
    exact List.all_eq_true.mp only _ mem
  letI := SystemCalls.externalCalls
  cases h with
  | exec_Mbuiltin s f sp rs m ef args res c vargs t v rs' m' h₁ h₂ h₃ =>
    obtain ⟨q, frames⟩ := q
    simp only [quietCode, List.all_cons, Bool.and_eq_true] at q
    exact ⟨@Mach.Step.exec_Mbuiltin SystemCalls.externalCalls _ _ _ _ s f sp rs m ef args res c vargs _ v rs' m' h₁ (quiet_call q.1 h₂) h₃, q.2, frames⟩
  | exec_Mlabel _ _ _ _ _ _ _  => exact ⟨.exec_Mlabel _ _ _ _ _ _ _ , ⟨quietCode_tail q.1, q.2⟩⟩
  | exec_Mgetstack _ _ _ _ _ _ _ _ _ _ h₁ => exact ⟨.exec_Mgetstack _ _ _ _ _ _ _ _ _ _ h₁, ⟨quietCode_tail q.1, q.2⟩⟩
  | exec_Msetstack _ _ _ _ _ _ _ _ _ _ _ h₁ h₂ => exact ⟨.exec_Msetstack _ _ _ _ _ _ _ _ _ _ _ h₁ h₂, ⟨quietCode_tail q.1, q.2⟩⟩
  | exec_Mgetparam _ _ _ _ _ _ _ _ _ _ _ _ h₁ h₂ h₃ h₄ => exact ⟨.exec_Mgetparam _ _ _ _ _ _ _ _ _ _ _ _ h₁ h₂ h₃ h₄, ⟨quietCode_tail q.1, q.2⟩⟩
  | exec_Mop _ _ _ _ _ _ _ _ _ _ _ h₁ h₂ => exact ⟨.exec_Mop _ _ _ _ _ _ _ _ _ _ _ h₁ h₂, ⟨quietCode_tail q.1, q.2⟩⟩
  | exec_Mload _ _ _ _ _ _ _ _ _ _ _ _ _ h₁ h₂ h₃ => exact ⟨.exec_Mload _ _ _ _ _ _ _ _ _ _ _ _ _ h₁ h₂ h₃, ⟨quietCode_tail q.1, q.2⟩⟩
  | exec_Mstore _ _ _ _ _ _ _ _ _ _ _ _ _ h₁ h₂ h₃ => exact ⟨.exec_Mstore _ _ _ _ _ _ _ _ _ _ _ _ _ h₁ h₂ h₃, ⟨quietCode_tail q.1, q.2⟩⟩
  | exec_Mcall _ _ _ _ _ _ _ _ _ _ _ h₁ h₂ h₃ => exact ⟨.exec_Mcall _ _ _ _ _ _ _ _ _ _ _ h₁ h₂ h₃, fun _ _ _ _ h => (List.mem_cons.mp h).elim (fun e => by cases e; exact quietCode_tail q.1) (q.2 _ _ _ _)⟩
  | exec_Mtailcall _ _ _ _ _ _ _ _ _ _ _ _ h₁ h₂ h₃ h₄ h₅ => exact ⟨.exec_Mtailcall _ _ _ _ _ _ _ _ _ _ _ _ h₁ h₂ h₃ h₄ h₅, q.2⟩
  | exec_Mgoto _ _ _ _ _ _ _ _ _ h₁ h₂ => exact ⟨.exec_Mgoto _ _ _ _ _ _ _ _ _ h₁ h₂, quietCode_label (code h₁) h₂, q.2⟩
  | exec_Mcond_true _ _ _ _ _ _ _ _ _ _ _ _ h₁ h₂ h₃ h₄ => exact ⟨.exec_Mcond_true _ _ _ _ _ _ _ _ _ _ _ _ h₁ h₂ h₃ h₄, quietCode_label (code h₂) h₃, q.2⟩
  | exec_Mcond_false _ _ _ _ _ _ _ _ _ _ h₁ h₂ => exact ⟨.exec_Mcond_false _ _ _ _ _ _ _ _ _ _ h₁ h₂, ⟨quietCode_tail q.1, q.2⟩⟩
  | exec_Mjumptable _ _ _ _ _ _ _ _ _ _ _ _ _ h₁ h₂ h₃ h₄ h₅ => exact ⟨.exec_Mjumptable _ _ _ _ _ _ _ _ _ _ _ _ _ h₁ h₂ h₃ h₄ h₅, quietCode_label (code h₃) h₄, q.2⟩
  | exec_Mreturn _ _ _ _ _ _ _ _ _ h₁ h₂ h₃ h₄ => exact ⟨.exec_Mreturn _ _ _ _ _ _ _ _ _ h₁ h₂ h₃ h₄, q.2⟩
  | exec_function_internal _ _ _ _ _ _ _ _ _ _ h₁ h₂ h₃ h₄ h₅ => exact ⟨.exec_function_internal _ _ _ _ _ _ _ _ _ _ h₁ h₂ h₃ h₄ h₅, code h₁, q⟩
  | exec_function_external _ _ _ _ _ _ ef _ _ _ h₁ h₂ h₃ h₄ =>
    obtain ⟨id, mem⟩ := LCC.Genv.find_funct_ptr_inversion p h₁
    exact ⟨.exec_function_external _ _ _ _ _ _ _ _ _ _ h₁ h₂ (calls (List.all_eq_true.mp only _ mem) h₃) h₄, q⟩
  | exec_return => exact ⟨.exec_return _ _ _ _ _ _ _, q _ _ _ _ List.mem_cons_self, fun _ _ _ _ h => q _ _ _ _ (List.mem_cons_of_mem _ h)⟩

theorem mach_service_star (calls : AsCalls ok) (only : machServices p ok) (q : Quiet s) (h : (@mach _ device.calls a syms p).Star s t s') :
    (@mach _ SystemCalls.externalCalls a syms p).Star s (t.map asCall) s' := by
  induction h with
  | refl => exact .refl _
  | step h _ e ih =>
    subst e
    obtain ⟨h, q⟩ := mach_service_step calls only q h
    exact .step h (ih q) List.map_append

theorem mach_services (calls : AsCalls ok) (only : machServices p ok) (h : ProgramBehaves (@mach _ device.calls a syms p) (.Terminates t r)) :
    ProgramBehaves (@mach _ SystemCalls.externalCalls a syms p) (.Terminates (t.map asCall) r) := by
  cases h with
  | program_runs s _ init run =>
    cases run with
    | state_terminates _ s' _ run final =>
      have q : Quiet s := by cases init; exact fun _ _ _ _ h => by cases h
      exact .program_runs (L := @mach _ SystemCalls.externalCalls a syms p) _ _ init
        (.state_terminates (L := @mach _ SystemCalls.externalCalls a syms p) _ _ _ (mach_service_star calls only q run) final)
end

/-! ## Up to `exit` -/

/-- An execution with an event `e` in its trace has a step with this event. -/
theorem star_cut {L : Semantics} (single : single_events L) {s s' : L.State} {t₁ t₂ : Trace} {e : Event}
    (h : L.Star s (t₁ ++ e :: t₂) s') : ∃ a b, L.Star s t₁ a ∧ L.Step a [e] b := by
  generalize ht : t₁ ++ e :: t₂ = t at h
  induction h generalizing t₁ with
  | refl => simp [E0] at ht
  | @step s s₁ _ t₃ t₄ _ h _ eq ih =>
    subst eq
    have one := single _ _ _ h
    match t₃, h, one with
    | [], h, _ =>
      obtain ⟨a, b, run, last⟩ := ih ht
      exact ⟨a, b, .step h run rfl, last⟩
    | [e₁], h, _ =>
      cases t₁ with
      | nil =>
        cases ht
        exact ⟨s, s₁, .refl _, h⟩
      | cons e₂ t₁ =>
        cases ht
        obtain ⟨a, b, run, last⟩ := ih rfl
        exact ⟨a, b, .step h run rfl, last⟩
    | _ :: _ :: _, _, one => simp at one

theorem no_exit (bytes : List Int32) : ∀ e ∈ writes bytes, isExit e = false := by
  intro e h
  obtain ⟨n, -, rfl⟩ := List.mem_map.mp h
  rfl

/-- A program that terminates writes these bytes and ends with this status. -/
theorem ending_outcome {L : Semantics} (single : single_events L) {t : Trace} {r status : Int32} {bytes : List Int32}
    (h : ProgramBehaves L (.Terminates (t.map asCall) r)) (out : outcome r t = some (bytes, status)) :
    ProgramBehaves (ending L) (.Terminates (writes bytes) status) := by
  cases h with
  | program_runs s _ init run =>
    refine .program_runs (L := ending L) s _ init ?_
    cases run with
    | state_terminates _ s' _ run final =>
      rcases outcome_calls out with ⟨rest, trace⟩ | ⟨trace, rfl⟩
      · rw [trace] at run
        obtain ⟨a, b, run, last⟩ := star_cut single run
        exact .state_terminates (L := ending L) _ a _ (ending_star run (no_exit bytes)) (.inr ⟨_, b, last⟩)
      · rw [trace] at run
        exact .state_terminates (L := ending L) _ s' _ (ending_star run (no_exit bytes)) (.inl ⟨r, final, rfl⟩)

theorem ending_determinate {L : Semantics} (D : Determinate L) : Determinate (ending L) := by
  have exit_match : ∀ {r : Int32} {answer : Eventval} {t : Trace}, MatchTraces L.symbolenv [.Event_syscall "exit" [.EVint r] answer] t →
      ∃ answer', t = [.Event_syscall "exit" [.EVint r] answer'] := by
    intro r answer t m
    cases m
    exact ⟨_, rfl⟩
  refine ⟨fun _ _ _ _ _ h₁ h₂ => D.sd_determ _ _ _ _ _ h₁.1 h₂.1, fun _ _ _ h => D.sd_traces _ _ _ h.1, D.sd_initial_determ, ?_, ?_⟩
  · rintro s r (⟨n, final, -⟩ | ⟨answer, s', h⟩) t s₂ ⟨step, no⟩
    · exact D.sd_final_nostep _ _ final _ _ step
    · obtain ⟨_, rfl⟩ := exit_match (D.sd_determ _ _ _ _ _ h step).1
      exact absurd (no _ List.mem_cons_self) (by simp [isExit])
  · rintro s r₁ r₂ (⟨n, final, rfl⟩ | ⟨answer, s', h⟩) (⟨n', final', rfl⟩ | ⟨answer', s'', h'⟩)
    · rw [D.sd_final_determ _ _ _ final final']
    · exact absurd h' (D.sd_final_nostep _ _ final _ _)
    · exact absurd h (D.sd_final_nostep _ _ final' _ _)
    · obtain ⟨_, e⟩ := exit_match (D.sd_determ _ _ _ _ _ h h').1
      cases e
      rfl

/-! ## The process -/

/-- A behavior of a process from the state `s`: it writes `bytes`, one by one,
    ends with `status` and does nothing else, or it writes the first of these
    bytes and is then in a state `Bad`, where it ends. -/
def WritesUntil (zones : Zones) (symbols : Senv.T) (s : MState) (Bad : MState → Prop) (bytes : List Int32) (status : Int32)
    (b : ProgramBehavior) : Prop :=
  b = .Terminates (writes bytes) status ∨ ∃ first rest u, bytes = first ++ rest ∧ b = .GoesWrong (writes first) ∧
    (running zones symbols s).Star s (writes first) u ∧ Bad u

section
variable {small zones : Zones} {symbols : Senv.T} {s : MState} {Bad : MState → Prop} {bytes : List Int32} {status : Int32}

theorem possible_improves {b b' : ProgramBehavior} {w : World} (h : behavior_improves b' b) (possible : possible_behavior w b) :
    possible_behavior w b' := by
  rcases h with rfl | ⟨t, rfl, b₁, rfl⟩
  · exact possible
  · obtain ⟨w', h, -⟩ := possible_behavior_app possible
    exact ⟨w', h⟩

/-- A process behaves like a program, or like its beginning up to a state
    `Bad`. If the program writes `bytes` and ends with `status`, the process
    does so too, or it writes the first bytes only and comes to such a state. -/
theorem cut_outcome {L : Semantics} (D : Determinate (ending L)) {b b' : ProgramBehavior}
    (source : ProgramBehaves (ending L) (.Terminates (writes bytes) status))
    (hb' : ProgramBehaves (ending L) b') (cut : Follow.Cut zones symbols s Bad b b') (possible : possible_behavior writing b) :
    WritesUntil zones symbols s Bad bytes status b := by
  obtain ⟨w, writes⟩ := writes_possible bytes writing rfl
  rcases cut with improves | ⟨t', u, rfl, begins, run, bad⟩
  · cases terminates_only D source writes hb' (possible_improves improves possible)
    rcases improves with rfl | ⟨_, no, _⟩
    · exact .inl rfl
    · cases no
  · obtain ⟨w', possible⟩ := possible
    obtain ⟨rest, e⟩ : ∃ rest, Integration.writes bytes = t' ++ rest := by
      cases source with
      | program_runs s₁ _ init run =>
        cases run with
        | state_terminates _ s₂ _ run final =>
          cases hb' with
          | program_goes_initially_wrong no => exact absurd init (no _)
          | program_runs s₁' _ init' h =>
            cases D.sd_initial_determ _ _ init init'
            exact LCC.Star.begins D run final writes h begins possible
    obtain ⟨first, rest, rfl, rfl, -⟩ := List.map_eq_append_iff.mp e
    exact .inr ⟨first, rest, u, rfl, rfl, run, bad⟩

/-- A process with more rights does the same, if it faults too where the other
    one does. -/
theorem WritesUntil.more_rights (le : small.Le zones) (faults : ∀ u, Bad u → Faults zones u)
    (all : ∀ b, ProgramBehaves (running small symbols s) b → possible_behavior writing b → WritesUntil small symbols s Bad bytes status b)
    {b : ProgramBehavior} (hb : ProgramBehaves (running zones symbols s) b) (possible : possible_behavior writing b) :
    WritesUntil zones symbols s (fun u => Bad u ∧ Faults zones u) bytes status b := by
  obtain ⟨b₁, h₁, keep, lift⟩ := Executable.Cut.more_rights le faults hb
  have cut : Follow.Cut small symbols s Bad b₁ (.Terminates (writes bytes) status) := by
    rcases all b₁ h₁ (keep _ possible) with rfl | ⟨first, rest, u, rfl, rfl, run, over⟩
    · exact .inl (.inl rfl)
    · exact .inr ⟨_, u, rfl, ⟨.Terminates (writes rest) status, by simp [behavior_app, writes, Eapp]⟩, run, over⟩
  rcases lift cut with (rfl | ⟨_, no, _⟩) | ⟨t', u, rfl, ⟨b₂, e⟩, run, over, fault⟩
  · exact .inl rfl
  · cases no
  · obtain ⟨rest, e⟩ : ∃ rest, writes bytes = t' ++ rest := by
      cases b₂ <;> simp only [behavior_app, ProgramBehavior.Terminates.injEq, reduceCtorEq] at e
      exact ⟨_, e.1⟩
    obtain ⟨first, rest, rfl, rfl, -⟩ := List.map_eq_append_iff.mp e
    exact .inr ⟨first, rest, u, rfl, rfl, run, over, fault⟩

/-- The same for a process that always has enough memory. -/
theorem only_more_rights (le : small.Le zones)
    (all : ∀ b, ProgramBehaves (running small symbols s) b ∧ possible_behavior writing b ↔ b = .Terminates (writes bytes) status)
    (b : ProgramBehavior) :
    ProgramBehaves (running zones symbols s) b ∧ possible_behavior writing b ↔ b = .Terminates (writes bytes) status := by
  constructor
  · rintro ⟨hb, possible⟩
    rcases WritesUntil.more_rights (Bad := fun _ => False) le (fun _ h => h.elim) (fun b h possible => .inl ((all b).mp ⟨h, possible⟩))
      hb possible with h | ⟨_, _, _, _, _, _, no, _⟩
    · exact h
    · exact no.elim
  · rintro rfl
    obtain ⟨h, possible⟩ := (all _).mpr rfl
    obtain ⟨b', h', rfl | ⟨_, _, no, _⟩⟩ := less_rights le h
    · exact ⟨h', possible⟩
    · cases no
end

section
variable [abi : ABI] [CompilerOptions] [SimplExpr.FreshIdentOracle]
  [Selection.IfConversionHeuristic] [RTLgen.BranchPredictionOracle] [Inlining.InliningOracle]
  [Linearize.EnumerationOracle] [Allocation.RegallocOracle]

open Executable Target

/-- An executable file of a program that needs nothing but `putchar` and
    `exit`, for a stack of `N` bytes, whether they are enough or not. The number is
    `margin`, the bytes that have to be free below the stack. -/
def anyLinear (syms : Asmgen.Symbols) (N : Nat) (q : Linear.program) : Res (ByteArray × Nat) :=
  (Stacking.transf_program (abi := ⟨abi.kind⟩) q).bind fun mp =>
  (ofLinear syms N q false).bind fun f =>
    if machServices mp then
      match linearMargin abi.kind q with
      | some G => .ok (f, G)
      | none => .error (msg "AArch64: frames")
    else .error (msg "AArch64: undefined functions")

def anyStack (syms : Asmgen.Symbols) (N : Nat) (p : Csyntax.program) : Res (ByteArray × Nat) :=
  (Compiler.lower syms p).bind (anyLinear syms N)

variable {syms : Asmgen.Symbols} {N G : Nat} {p : Csyntax.program} {q : Linear.program} {f : ByteArray} {s : MState}
  {t : Trace} {r status : Int32} {bytes : List Int32} {b : ProgramBehavior}

omit [CompilerOptions] [SimplExpr.FreshIdentOracle] [Selection.IfConversionHeuristic] [RTLgen.BranchPredictionOracle]
  [Inlining.InliningOracle] [Linearize.EnumerationOracle] [Allocation.RegallocOracle] in
theorem anyLinear_inv (h : anyLinear syms N q = .ok (f, G)) :
    ofLinear syms N q false = .ok f ∧ linearMargin abi.kind q = some G ∧
      ∀ mp, Stacking.transf_program (abi := ⟨abi.kind⟩) q = .ok mp → machServices mp := by
  obtain ⟨mp, stacked, h⟩ := bind_ok.mp h
  obtain ⟨f', written, h⟩ := bind_ok.mp h
  split at h <;> try contradiction
  rename_i services
  split at h <;> try contradiction
  rename_i free
  cases h
  exact ⟨written, free, fun mp' h' => by cases stacked.symm.trans h'; exact services⟩

attribute [local instance] Elf.caller undefinedOrigin Complements.strategyDecisions in
/-- **A process with any stack.** The program writes `bytes` and ends with
    `status`. The process has `N` bytes of stack, and there are `G` bytes
    below that belong to nobody. With a kernel that writes every byte, the
    process does the same as the program, or it writes the first bytes only
    and ends where it needs more stack. -/
theorem linear_any (front : ForwardSimulation (@Cstrategy.semantics device.calls p) (@Linear.semantics ⟨abi.kind⟩ device.calls q))
    (h : anyLinear syms N q = .ok (f, G)) (al : N % 16 = 0)
    (csem : ∀ b, ProgramBehaves (@Csem.semantics device.calls p) b ↔ b = .Terminates t r)
    (out : outcome r t = some (bytes, status)) (started : Elf.Started f (N + G) s) (symbols : Senv.T)
    (hb : ProgramBehaves (running (Elf.zones f N s.sp) symbols s) b) (possible : possible_behavior writing b) :
    WritesUntil (Elf.zones f N s.sp) symbols s (Overflows f N (N + G) s.sp) bytes status b := by
  obtain ⟨compiled, free, services⟩ := anyLinear_inv h
  obtain ⟨mp, stacked, all⟩ := overflow_mach (linear_resize compiled (by have := linearMargin_aligned free; omega) started) free
    (Nat.le_refl _) started symbols
  have source : ProgramBehaves (@mach _ device.calls abi.kind syms mp) (.Terminates t r) := by
    letI := device.calls
    have sim : BackwardSimulation (Csem.semantics p) (mach abi.kind syms mp) :=
      Compiler.c_backward p mach_determinate (compose_forward_simulations front (ExpandedBackend.stacking_correct syms stacked))
    exact ((Complements.Refines.of_backward sim).exact (beh := .Terminates t r) trivial csem _).mpr rfl
  letI := SystemCalls.externalCalls
  have D := ending_determinate (mach_determinate (abi := abi.kind) (syms := syms) (p := mp))
  have source := ending_outcome mach_determinate.sd_traces (mach_services (fun h c => service_call h c) (services mp stacked) source) out
  obtain ⟨b', hb', cut⟩ := all b hb
  exact cut_outcome D source hb' cut possible

theorem process_any (h : anyStack syms N p = .ok (f, G)) (al : N % 16 = 0)
    (csem : ∀ b, ProgramBehaves (@Csem.semantics device.calls p) b ↔ b = .Terminates t r)
    (out : outcome r t = some (bytes, status)) (started : Elf.Started f (N + G) s) (symbols : Senv.T)
    (hb : ProgramBehaves (running (Elf.zones f N s.sp) symbols s) b) (possible : possible_behavior writing b) :
    WritesUntil (Elf.zones f N s.sp) symbols s (Overflows f N (N + G) s.sp) bytes status b :=
  let ⟨_, lowered, h⟩ := bind_ok.mp h
  letI := device.calls
  linear_any ((Compiler.lower_sound syms).forward lowered) h al csem out started symbols hb possible

attribute [local instance] Elf.caller undefinedOrigin Complements.strategyDecisions in
/-- **As Linux runs it.** The process may have more rights than its file asks
    for (whole pages, the arguments of the program), but none in the `G` bytes
    below its stack. -/
theorem linear_linux {zones : Zones}
    (front : ForwardSimulation (@Cstrategy.semantics device.calls p) (@Linear.semantics ⟨abi.kind⟩ device.calls q))
    (h' : anyLinear syms N q = .ok (f, G)) (al : N % 16 = 0)
    (csem : ∀ b, ProgramBehaves (@Csem.semantics device.calls p) b ↔ b = .Terminates t r)
    (out : outcome r t = some (bytes, status)) (started : Elf.Started f (N + G) s) (rights : Rights f N G s.sp zones) (symbols : Senv.T)
    (hb : ProgramBehaves (running zones symbols s) b) (possible : possible_behavior writing b) :
    WritesUntil zones symbols s (fun u => Overflows f N (N + G) s.sp u ∧ Faults zones u) bytes status b :=
  .more_rights rights.le (fun _ => rights.overflows) (fun _ h possible => linear_any front h' al csem out started symbols h possible) hb possible

theorem process_linux {zones : Zones} (h : anyStack syms N p = .ok (f, G)) (al : N % 16 = 0)
    (csem : ∀ b, ProgramBehaves (@Csem.semantics device.calls p) b ↔ b = .Terminates t r)
    (out : outcome r t = some (bytes, status)) (started : Elf.Started f (N + G) s) (rights : Rights f N G s.sp zones) (symbols : Senv.T)
    (hb : ProgramBehaves (running zones symbols s) b) (possible : possible_behavior writing b) :
    WritesUntil zones symbols s (fun u => Overflows f N (N + G) s.sp u ∧ Faults zones u) bytes status b :=
  let ⟨_, lowered, h⟩ := bind_ok.mp h
  letI := device.calls
  linear_linux ((Compiler.lower_sound syms).forward lowered) h al csem out started rights symbols hb possible
end

end LCC.AArch64.Integration
