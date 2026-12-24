/-
  A process with less stack than the proof wants.

  `Matches.storing`: when the expanded program is about to store the back link
  of a new frame, the machine is about to write to the address of this block.
  If the process has no rights there, it faults.

  The rest is about two processes that differ in their rights. The one with
  fewer rights does the same as the other one, or it faults on the way
  (`less_rights`, `faults_before`), and what it does up to there is all that
  it does (`stuck_only`).
-/
import LCC.AArch64.ExpandOverflow
import LCC.AArch64.Machine.Ending
import LCC.AArch64.Machine.Simulation

namespace LCC.AArch64.Machine
open Asm Smallstep SystemCalls

/-! ## The store -/

theorem Matches.storing {K : Place} {zones z : Zones} {img : Image} {lib : Library} {ge : Genv} {st : State} {s : MState}
    {b : Block} {x : Int} {a : Address} (h : Matches K zones img lib ge st s) (store : Expand.Storing img.relocation ge b x st)
    (place : K b = some a) (allowed : Allowed z s) : z.writable (a + POfs.repr x) := by
  cases store with
  | intro pc fn instr aligned base address =>
    obtain ⟨A, _, st, here, stack, kept⟩ := internal_step h pc fn instr
    obtain ⟨l, hl, -, holds⟩ := here.lower
    obtain ⟨i, hi, rfl⟩ := one_some hl
    obtain ⟨addr, _, _, rep, -, -, -, -, touch⟩ := pair_exec (load := false) (rel := img.relocation) (ge := ge) hi st.regs
      (fun h => stack_aligned st stack (aligned (by simp only [Expanded.usesSP, Expanded.accessOf, h]; rfl)))
      (fun h => by cases h) base.1 base.2
    rw [address] at rep
    obtain ⟨a', ha, e⟩ := rep
    cases (kept _ _ place).symm.trans ha
    have word : fetch s = i.encode := by
      have := holds 0 i rfl
      rwa [Nat.mul_zero, BitVec.add_zero] at this
    have := allowed.safe i (by rw [word, decode_encode]) _ (by rw [touch]; exact List.mem_cons_self) 0 (show 0 < 8 by decide)
    simpa [e] using this

/-! ## Runs -/

variable {zones zones' : Zones}

/-- The steps of the machine are steps of the process. -/
theorem library_star {r : Loading} (le : zones.Le zones') {s s' : MState} {t : Trace}
    (h : Star (Step zones) (stubLibrary zones r) s t s') : Star (fun _ : Unit => ProcessStep zones') () s t s' := by
  induction h with
  | refl => exact .refl _
  | step h _ e ih =>
    refine star_trans _ ?_ ih e
    cases h with
    | instruction _ allowed h => exact star_one (fun _ : Unit => ProcessStep zones') (.instruction (allowed.mono le) h)
    | library _ h =>
      obtain ⟨ne, -, h⟩ := h
      match hl : r.image.stub _, ne, h with
      | _ :: l, _, h => exact plus_star _ (h.mono le).plus

/-- Without a call of `exit` this is a run of the process that ends there. -/
theorem running_star {symbols : Senv.T} {start s s' : MState} {t : Trace} (h : Star (fun _ : Unit => ProcessStep zones) () s t s')
    (no : ∀ e ∈ t, isExit e = false) : (running zones symbols start).Star s t s' := by
  induction h with
  | refl => exact .refl _
  | step h _ e ih =>
    subst e
    refine .step ⟨h, fun r ends => ?_⟩ (ih fun e he => no e (List.mem_append_right _ he)) rfl
    have no := fun e he => no e (List.mem_append_left _ he)
    cases ends with
    | intro allowed word number =>
      cases h with
      | instruction _ h => rw [advance_svc word] at h; contradiction
      | service _ _ h =>
        cases h with
        | write _ number' => exact absurd (number.symm.trans number') (by decide)
        | read _ number' => exact absurd (number.symm.trans number') (by decide)
        | exit => exact absurd (no _ List.mem_cons_self) (by simp [isExit])

/-! ## Faults -/

/-- The process cannot go on, for want of rights to memory. In the first case
    it gets a signal and ends. In the second one it asks the kernel to use a
    byte to which it has no rights. The kernel then returns an error, which the
    model does not describe. -/
inductive Faults (zones : Zones) (s : MState) : Prop where
  | access (h : ¬ Allowed zones s)
  | buffer (word : fetch s = svc)
      (h : s.x 8 = 64 ∧ ¬ zones.readable (s.x 1) ∨ s.x 8 = 63 ∧ ¬ zones.writable (s.x 1))

theorem Faults.stuck {s s' : MState} {t : Trace} (h : Faults zones s) (step : ProcessStep zones s t s') : False := by
  cases h with
  | access h => cases step <;> exact h (by assumption)
  | buffer word h =>
    cases step with
    | instruction _ step => rw [advance_svc word] at step; contradiction
    | service _ _ step =>
      cases step with
      | write _ number _ _ buffer =>
        rcases h with ⟨-, h⟩ | ⟨number', -⟩
        · exact h buffer
        · exact absurd (number.symm.trans number') (by decide)
      | read _ number _ _ buffer =>
        rcases h with ⟨number', -⟩ | ⟨-, h⟩
        · exact absurd (number.symm.trans number') (by decide)
        · exact h buffer
      | exit _ number => rcases h with ⟨number', -⟩ | ⟨number', -⟩ <;> exact absurd (number.symm.trans number') (by decide)

theorem Faults.unfinished {s : MState} {r : Int32} (h : Faults zones s) (ends : Ends zones s r) : False :=
  h.stuck (ends.step 0)

/-- With fewer rights a process takes the same step or faults. -/
theorem ProcessStep.restrict {s s' : MState} {t : Trace} (h : ProcessStep zones' s t s') : ProcessStep zones s t s' ∨ Faults zones s := by
  by_cases allowed : Allowed zones s
  · cases h with
    | instruction _ h => exact .inl (.instruction allowed h)
    | service _ word h =>
      cases h with
      | write r number file size _ =>
        by_cases buffer : zones.readable (s.x 1)
        · exact .inl (.service allowed word (.write r number file size buffer))
        · exact .inr (.buffer word (.inl ⟨number, buffer⟩))
      | read r number file size _ =>
        by_cases buffer : zones.writable (s.x 1)
        · exact .inl (.service allowed word (.read r number file size buffer))
        · exact .inr (.buffer word (.inr ⟨number, buffer⟩))
      | exit r number => exact .inl (.service allowed word (.exit r number))
  · exact .inr (.access allowed)

variable {symbols : Senv.T} {start : MState}

theorem Ends.mono {s : MState} {r : Int32} (h : Ends zones s r) (le : zones.Le zones') : Ends zones' s r := by
  cases h with
  | intro allowed word number => exact .intro (allowed.mono le) word number

theorem Ends.restrict {s : MState} {r : Int32} (h : Ends zones' s r) (allowed : Allowed zones s) : Ends zones s r := by
  cases h with
  | intro _ word number => exact .intro allowed word number

theorem running_mono (le : zones.Le zones') {s s' : MState} {t : Trace} (h : (running zones symbols start).Step s t s') :
    (running zones' symbols start).Step s t s' :=
  ⟨h.1.mono le, fun r ends => h.2 r (ends.restrict (by cases h.1 <;> assumption))⟩

theorem running_star_mono (le : zones.Le zones') {s s' : MState} {t : Trace} (h : (running zones symbols start).Star s t s') :
    (running zones' symbols start).Star s t s' :=
  h.imp fun _ _ _ => running_mono le

/-- On its way to a state in which it has no rights, a process faults, here or
    before. -/
theorem faults_before {s s' : MState} {t : Trace} (h : (running zones' symbols start).Star s t s') (last : ¬ Allowed zones s') :
    ∃ t₁ t₂ u, t = t₁ ** t₂ ∧ (running zones symbols start).Star s t₁ u ∧ Faults zones u := by
  induction h with
  | refl s => exact ⟨E0, E0, s, rfl, .refl _, .access last⟩
  | @step s _ _ t₁ _ _ h _ e ih =>
    rcases h.1.restrict (zones := zones) with step | fault
    · obtain ⟨t₂, t₃, u, rfl, rest, fault⟩ := ih last
      refine ⟨t₁ ** t₂, t₃, u, by rw [e, Eapp_assoc], .step ⟨step, fun r ends => ?_⟩ rest rfl, fault⟩
      cases ends with
      | intro allowed word number =>
        cases h.1 with
        | instruction _ h => rw [advance_svc word] at h; contradiction
        | service allowed' _ _ => exact h.2 _ (.intro allowed' word number)
    · exact ⟨E0, _, s, rfl, .refl _, fault⟩

end LCC.AArch64.Machine
