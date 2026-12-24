/-
  The expanded program with a limit for its blocks.

  `counted room` counts the bytes that `malloc` takes, and stops when they
  would be too many. The machine simulates it (`heap_forward`). It has the
  behaviors of the program itself, or an execution comes to a request for
  which there is no room (`counted_behaves`). There the machine faults.
-/
import LCC.AArch64.Machine.HeapStep
import LCC.AArch64.Machine.Behaviors

namespace LCC.AArch64.Machine
open Asm Smallstep SystemCalls

section Counted
variable [Caller] [ExternalCalls]

/-- The expanded program, with the number of bytes in use. All of them satisfy
    `room`. -/
def counted (abi : Archi.AbiKind) (rel : Relocation) (size : Int) (p : Asm.Program) (room : Nat → Prop) : Semantics where
  State := State × Nat
  Genv := Genv
  step ge w t w' := Expanded.Step abi rel ge w.1 t w'.1 ∧ w'.2 = w.2 + request ge w.1 ∧ room w'.2
  initial_state w := Expanded.InitialState size p w.1 ∧ w.2 = 0
  final_state w r := Expanded.FinalState w.1 r
  globalenv := LCC.Genv.globalenv p
  symbolenv := LCC.Genv.to_senv (LCC.Genv.globalenv p)

variable {abi : Archi.AbiKind} {rel : Relocation} {size : Int} {p : Asm.Program} {room : Nat → Prop}

theorem counted_receptive : Receptive (counted abi rel size p room) := by
  constructor
  · rintro ⟨st, n⟩ t₁ ⟨st₁, n₁⟩ t₂ ⟨step, count, ok⟩ hm
    suffices ∃ st₂, Expanded.Step abi rel (LCC.Genv.globalenv p) st t₂ st₂ from
      let ⟨st₂, h⟩ := this
      ⟨(st₂, n₁), h, count, ok⟩
    cases step with
    | internal b ofs f i rs m rs' m' hpc hfun hinstr haligned hexec =>
      cases hm
      exact ⟨_, .internal b ofs f i rs m rs' m' hpc hfun hinstr haligned hexec⟩
    | builtin b ofs f ef args res rs m vargs t vres rs' m' lbl body hpc hfun hinstr hkept hbody hcode haligned hargs hext hrs =>
      obtain ⟨v, m₂, h⟩ := (external_call_spec ef).ec_receptive _ _ _ _ _ _ _ hext hm
      exact ⟨_, .builtin b ofs f ef args res rs m vargs _ v _ m₂ lbl body hpc hfun hinstr hkept hbody hcode haligned hargs h rfl⟩
    | external b ef args result rs m m₁ t rs' m' hpc hfun haligned hargs hstack hext hrs =>
      obtain ⟨v, m₂, h⟩ := (external_call_spec ef).ec_receptive _ _ _ _ _ _ _ hext hm
      exact ⟨_, .external b ef args v rs m m₁ _ _ m₂ hpc hfun haligned hargs hstack h rfl⟩
  · rintro ⟨st, n⟩ t ⟨st₁, n₁⟩ ⟨step, -⟩
    exact (Expanded.semantics_determinate abi rel size p).sd_traces _ _ _ step

theorem counted_determinate : Determinate (counted abi rel size p room) := by
  have det := Expanded.semantics_determinate abi rel size p
  constructor
  · rintro ⟨st, n⟩ t₁ ⟨st₁, n₁⟩ t₂ ⟨st₂, n₂⟩ ⟨h₁, c₁, -⟩ ⟨h₂, c₂, -⟩
    obtain ⟨m, same⟩ := det.sd_determ _ _ _ _ _ h₁ h₂
    exact ⟨m, fun e => Prod.ext (same e) (c₁.trans c₂.symm)⟩
  · rintro ⟨st, n⟩ t ⟨st₁, n₁⟩ ⟨step, -⟩
    exact det.sd_traces _ _ _ step
  · rintro ⟨st, n⟩ ⟨st', n'⟩ ⟨h, e⟩ ⟨h', e'⟩
    exact Prod.ext (det.sd_initial_determ _ _ h h') (e.trans e'.symm)
  · rintro ⟨st, n⟩ r final t ⟨st', n'⟩ ⟨step, -⟩
    exact det.sd_final_nostep _ _ final _ _ step
  · rintro ⟨st, n⟩ r r' h h'
    exact det.sd_final_determ _ _ _ h h'

/-- Counting alone changes nothing. -/
theorem expanded_counted : ForwardSimulation (Expanded.semantics abi rel size p) (counted abi rel size p fun _ => True) := by
  refine forward_simulation_step (fun _ => rfl) (fun st w => w.1 = st) (fun st init => ⟨(st, 0), ⟨init, rfl⟩, rfl⟩)
    (fun _ _ _ e final => by cases e; exact final) ?_
  rintro _ t st' step ⟨st, n⟩ rfl
  exact ⟨(st', _), ⟨step, rfl, trivial⟩, rfl⟩

end Counted

attribute [local instance] externalCalls

variable {abi : Archi.AbiKind} {rel : Relocation} {size : Int} {p : Asm.Program} {room : Nat → Prop}

theorem counted_exits [Caller] : PlainExit (counted abi rel size p room) := by
  rintro ⟨st, n⟩ t ⟨st₁, n₁⟩ ⟨step, -⟩
  cases step with
  | internal => intro e he; cases he
  | builtin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hext => exact call_exits hext
  | external _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hext => exact call_exits hext

/-- With a limit, the behaviors are those without one, up to a request that
    is too large. -/
theorem counted_behaves [Caller] {b : ProgramBehavior} (h : ProgramBehaves (ending (counted abi rel size p room)) b) :
    ProgramBehaves (ending (counted abi rel size p fun _ => True)) b ∨ ∃ w₀ t w t' st', b = .GoesWrong t ∧
      (counted abi rel size p room).initial_state w₀ ∧ (ending (counted abi rel size p room)).Star w₀ t w ∧
      Expanded.Step abi rel (LCC.Genv.globalenv p) w.1 t' st' ∧ ¬ room (w.2 + request (LCC.Genv.globalenv p) w.1) := by
  have sub : ∀ s t s', (ending (counted abi rel size p room)).Step s t s' → (ending (counted abi rel size p fun _ => True)).Step s t s' :=
    fun _ _ _ h => ⟨⟨h.1.1, h.1.2.1, trivial⟩, h.2⟩
  have last : ∀ s r, (ending (counted abi rel size p room)).final_state s r → (ending (counted abi rel size p fun _ => True)).final_state s r := by
    rintro s r (h | ⟨answer, s', h⟩)
    · exact .inl h
    · exact .inr ⟨answer, s', h.1, h.2.1, trivial⟩
  cases h with
  | program_goes_initially_wrong no => exact .inl (.program_goes_initially_wrong no)
  | program_runs s b init h =>
    have make : StateBehaves (ending (counted abi rel size p fun _ => True)) s b → ProgramBehaves (ending (counted abi rel size p fun _ => True)) b :=
      .program_runs (L := ending (counted abi rel size p fun _ => True)) s _ init
    cases h with
    | state_terminates t u r run final =>
      exact .inl (make (.state_terminates (L := ending (counted abi rel size p fun _ => True)) t u r (run.imp sub) (last _ _ final)))
    | state_diverges t u run silent =>
      exact .inl (make (.state_diverges (L := ending (counted abi rel size p fun _ => True)) t u (run.imp sub) (forever_silent_imp sub silent)))
    | state_reacts T react =>
      exact .inl (make (.state_reacts (L := ending (counted abi rel size p fun _ => True)) T (forever_reactive_imp sub react)))
    | state_goes_wrong t u run stuck unfinished =>
      by_cases over : (∃ t' st', Expanded.Step abi rel (LCC.Genv.globalenv p) u.1 t' st') ∧ ¬ room (u.2 + request (LCC.Genv.globalenv p) u.1)
      · obtain ⟨⟨t', st', step⟩, over⟩ := over
        exact .inr ⟨s, t, u, t', st', rfl, init, run, step, over⟩
      · have fit : ∀ {t' st'}, Expanded.Step abi rel (LCC.Genv.globalenv p) u.1 t' st' → room (u.2 + request (LCC.Genv.globalenv p) u.1) :=
          fun step => Classical.byContradiction fun h => over ⟨⟨_, _, step⟩, h⟩
        refine .inl (make (.state_goes_wrong (L := ending (counted abi rel size p fun _ => True)) t u (run.imp sub)
          (fun t' u' step => stuck t' u' ⟨⟨step.1.1, step.1.2.1, step.1.2.1 ▸ fit step.1.1⟩, step.2⟩) fun r final => unfinished r ?_))
        rcases final with h | ⟨answer, u', h⟩
        · exact .inl h
        · exact .inr ⟨answer, u', h.1, h.2.1, h.2.1 ▸ fit h.1⟩

/-! ## The machine -/

/-- The program with the arena for its blocks. -/
def roomy [Caller] (abi : Archi.AbiKind) (rel : Relocation) (size : Int) (p : Asm.Program) : Semantics :=
  counted abi rel size p (· < 2 ^ 30)

variable {z zones : Zones} {r : Loading} {start s : MState} {K : Place}

/-- The first states correspond. The block of the stack is where the stack
    pointer is. -/
theorem heap_initial [Caller] (loaded : Loaded z r.image (closed r) size p start) (zero : cellOf start.mem = 0) {st : State}
    (init : Expanded.InitialState size p st) :
    ∃ K rs m stk, st = .State rs m ∧ rs .SP = .Vptr stk (POfs.repr size) ∧ K stk = some (start.sp - POfs.repr size) ∧
      HeapMatches z r (LCC.Genv.globalenv p) K st start 0 := by
  obtain ⟨A, rs, m, stk, rfl, sp, place, h, valid⟩ := matches_first loaded init
  refine ⟨A, rs, m, stk, rfl, sp, place, ⟨A, fun _ _ h => h, ?_, valid⟩, by rw [zero]; rfl, by decide, rfl⟩
  cases h with
  | intro st world pc stack kept => exact .intro ⟨st.regs, st.mem, st.layout.empty⟩ world.empty pc stack kept

/-- The machine follows the program as long as there is room. -/
theorem heap_star [Caller] (clear : Clear z) (hr : r.image.stub = heapStub) (only : onlyHeap p = true) {w w' : State × Nat} {t : Trace}
    (run : (roomy abi r.image.relocation size p).Star w t w') (h : HeapMatches z r (LCC.Genv.globalenv p) K w.1 s w.2) :
    ∃ s', Star (fun _ : Unit => ProcessStep z.withArena) () s t s' ∧ HeapMatches z r (LCC.Genv.globalenv p) K w'.1 s' w'.2 := by
  induction run generalizing s with
  | refl => exact ⟨s, .refl _, h⟩
  | step step _ e ih =>
    obtain ⟨step, count, fits⟩ := step
    rw [count] at fits ih
    rcases heap_simulation clear hr only step h fits with ⟨s₁, plus, h₁⟩ | ⟨-, e', h₁⟩
    · obtain ⟨s', rest, h'⟩ := ih h₁
      exact ⟨s', star_trans _ (plus_star _ plus.plus) rest e, h'⟩
    · obtain ⟨s', rest, h'⟩ := ih h₁
      rw [e'] at e
      exact ⟨s', e ▸ rest, h'⟩

theorem heap_forward [Caller] (clear : Clear z) (hr : r.image.stub = heapStub) (only : onlyHeap p = true)
    (loaded : Loaded z r.image (closed r) size p start) (zero : cellOf start.mem = 0) (le : z.withArena.Le zones) :
    ForwardSimulation (roomy abi r.image.relocation size p)
      (process zones (LCC.Genv.to_senv (LCC.Genv.globalenv p)) start (start.x 30)) := by
  refine forward_simulation_star (fun _ => rfl) (fun w s => ∃ K, HeapMatches z r (LCC.Genv.globalenv p) K w.1 s w.2) ?_ ?_ (fun w => distance w.1) ?_
  · rintro ⟨st, n⟩ ⟨init, e⟩
    cases (show n = 0 from e)
    obtain ⟨K, -, -, -, -, -, -, h⟩ := heap_initial loaded zero init
    exact ⟨start, rfl, K, h⟩
  · rintro ⟨st, n⟩ s r ⟨-, ⟨A, -, h, -⟩, -⟩ final
    cases h with
    | intro st world pc stack _ =>
      cases (show Expanded.FinalState _ r from final) with
      | intro _ _ _ hpc hresult =>
        have : (s.x 0).setWidth 32 = r := (show Rep _ (.Vint r) _ from hresult ▸ st.regs.x .X0)
        rw [← this]
        exact .intro s ((pc.outside _ hpc).trans loaded.link.symm)
  · rintro ⟨st, n⟩ t ⟨st', n'⟩ ⟨step, count, fits⟩ s ⟨K, h⟩
    cases (show n' = _ from count)
    rcases heap_simulation clear hr only step h fits with ⟨s', plus, h'⟩ | ⟨less, e, h'⟩
    · exact .inl ⟨s', plus.plus.imp fun _ _ _ h => ⟨h.mono le, h.ahead loaded.outside.1⟩, K, h'⟩
    · exact .inr ⟨less, e, K, h'⟩

end LCC.AArch64.Machine
