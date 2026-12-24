/-
  A program as a process.

  In `Machine.semantics` a library function is one step whose effect is
  assumed. Here every instruction comes from memory, and the only thing
  outside the program is the kernel, which is entered with `svc #0`. `Kernel`
  describes the system calls of Linux that are used: `write` and `read` of one
  byte, and `exit_group`. An instruction or system call that accesses an
  address without the necessary rights has no step, so a process that does not
  go wrong never faults.

  A library whose functions are instruction sequences in memory takes the
  same steps (`process_forward`), so what is proved for the machine with this
  library holds for the process.
-/
import LCC.AArch64.Machine.Calls

namespace LCC.AArch64.Machine
open Asm Smallstep SystemCalls

/-! ## System calls -/

/-- `svc #0` -/
def svc : Word := 0xd4000001#32

/-- X0 after a `read` of one byte. The answer is that byte, or 256 at the end
    of the file, or an error code. -/
def readResult (r : Int32) : BitVec 64 := if r.toNat < 256 then 1 else if r = 256 then 0 else r.signExtend 64

/-- Effects of the system calls. The kernel takes the number from X8 and
    arguments from X0 to X2, puts the result into X0 and changes no other
    register. The environment sees a call of `putchar`, `getchar` or `exit`
    and gives an answer. More answers are allowed than Linux gives.

    The process ends with `exit_group`; here it goes on, and it is up to the
    reader of a trace to stop at this event. -/
inductive Kernel (zones : Zones) : MState → Trace → MState → Prop where
  | write {s : MState} (r : Int32) (number : s.x 8 = 64) (file : s.x 0 = 1) (size : s.x 2 = 1)
      (buffer : zones.readable (s.x 1)) :
      Kernel zones s [.Event_syscall "putchar" [.EVint ((s.mem (s.x 1)).setWidth 32)] (.EVint r)]
        { s with x := upd s.x 0 (r.signExtend 64), pc := s.pc + 4 }
  | read {s : MState} (r : Int32) (number : s.x 8 = 63) (file : s.x 0 = 0) (size : s.x 2 = 1)
      (buffer : zones.writable (s.x 1)) :
      Kernel zones s [.Event_syscall "getchar" [] (.EVint r)]
        { s with x := upd s.x 0 (readResult r), pc := s.pc + 4
                 mem := if r.toNat < 256 then upd s.mem (s.x 1) (r.setWidth 8) else s.mem }
  | exit {s : MState} (r : Int32) (number : s.x 8 = 94) :
      Kernel zones s [.Event_syscall "exit" [.EVint (((s.x 0).setWidth 8).setWidth 32)] (.EVint r)] { s with pc := s.pc + 4 }

variable {zones zones' : Zones}

theorem Kernel.determ {symbols : Senv.T} {s s₁ s₂ : MState} {t₁ t₂ : Trace} (h₁ : Kernel zones s t₁ s₁) (h₂ : Kernel zones s t₂ s₂) :
    MatchTraces symbols t₁ t₂ ∧ (t₁ = t₂ → s₁ = s₂) := by
  cases h₁ <;> cases h₂ <;> first
    | exact ⟨match_answers, fun e => by cases e; rfl⟩
    | (rename_i h _ _ _ _ h' _ _ _; exact absurd (h.symm.trans h') (by decide))
    | (rename_i h _ _ _ _ h'; exact absurd (h.symm.trans h') (by decide))
    | (rename_i h _ h' _ _ _; exact absurd (h.symm.trans h') (by decide))

theorem Kernel.one {s s' : MState} {t : Trace} (h : Kernel zones s t s') : t.length = 1 := by cases h <;> rfl

theorem Kernel.mono {s s' : MState} {t : Trace} (h : Kernel zones s t s') (le : zones.Le zones') : Kernel zones' s t s' := by
  cases h with
  | write r number file size buffer => exact .write r number file size (le.readable _ buffer)
  | read r number file size buffer => exact .read r number file size (le.writable _ buffer)
  | exit r number => exact .exit r number

/-! ## Processes -/

/-- Address 0 is not mapped. -/
inductive ProcessStep (zones : Zones) : MState → Trace → MState → Prop where
  | instruction {s s' : MState} (mapped : s.pc ≠ 0) (allowed : Allowed zones s) (h : advance s = some s') :
      ProcessStep zones s E0 s'
  | service {s s' : MState} {t : Trace} (mapped : s.pc ≠ 0) (allowed : Allowed zones s) (word : fetch s = svc)
      (h : Kernel zones s t s') : ProcessStep zones s t s'

theorem ProcessStep.mono {s s' : MState} {t : Trace} (h : ProcessStep zones s t s') (le : zones.Le zones') :
    ProcessStep zones' s t s' := by
  cases h with
  | instruction mapped allowed h => exact .instruction mapped (allowed.mono le) h
  | service mapped allowed word h => exact .service mapped (allowed.mono le) word (h.mono le)

/-- The final states are those in which `main` has returned to address 0. A
    program that calls `exit` does not get there. -/
def process (zones : Zones) (symbols : Senv.T) (start : MState) : Semantics where
  State := MState
  Genv := Unit
  step := fun _ => ProcessStep zones
  initial_state := (· = start)
  final_state := Exit
  globalenv := ()
  symbolenv := symbols

theorem advance_svc {s : MState} (h : fetch s = svc) : advance s = none := by
  have : decode svc = none := by decide
  rw [advance, h, this]
  split <;> rfl

theorem ProcessStep.determ {symbols : Senv.T} {s s₁ s₂ : MState} {t₁ t₂ : Trace} (h₁ : ProcessStep zones s t₁ s₁)
    (h₂ : ProcessStep zones s t₂ s₂) : MatchTraces symbols t₁ t₂ ∧ (t₁ = t₂ → s₁ = s₂) := by
  cases h₁ with
  | instruction _ _ h =>
    cases h₂ with
    | instruction _ _ h' => exact ⟨.match_traces_E0, fun _ => Option.some.inj (h.symm.trans h')⟩
    | service _ _ word _ => rw [advance_svc word] at h; contradiction
  | service _ _ word h =>
    cases h₂ with
    | instruction _ _ h' => rw [advance_svc word] at h'; contradiction
    | service _ _ _ h' => exact h.determ h'

theorem ProcessStep.length {s s' : MState} {t : Trace} (h : ProcessStep zones s t s') : t.length ≤ 1 := by
  cases h with
  | instruction => exact Nat.zero_le _
  | service _ _ _ h => exact Nat.le_of_eq h.one

theorem process_determinate (zones : Zones) (symbols : Senv.T) (start : MState) : Determinate (process zones symbols start) := by
  constructor
  · intro s t₁ s₁ t₂ s₂ h₁ h₂
    exact h₁.determ h₂
  · intro s t s' h
    exact h.length
  · intro s₁ s₂ h₁ h₂
    exact h₁.trans h₂.symm
  · intro s r h t s' h'
    cases h with
    | intro h => cases h' <;> contradiction
  · intro s r₁ r₂ h₁ h₂
    cases h₁; cases h₂; rfl

/-! ## Libraries in memory -/

/-- Some number of steps. -/
inductive Steps (zones : Zones) : Nat → MState → Trace → MState → Prop where
  | zero (s : MState) : Steps zones 0 s E0 s
  | succ {n : Nat} {s s₁ s₂ : MState} {t₁ t₂ : Trace} (h : ProcessStep zones s t₁ s₁) (rest : Steps zones n s₁ t₂ s₂) :
      Steps zones (n + 1) s (t₁ ++ t₂) s₂

theorem Steps.determ {symbols : Senv.T} {n : Nat} {s s₁ s₂ : MState} {t₁ t₂ : Trace} (h₁ : Steps zones n s t₁ s₁)
    (h₂ : Steps zones n s t₂ s₂) (l₁ : t₁.length ≤ 1) (l₂ : t₂.length ≤ 1) :
    MatchTraces symbols t₁ t₂ ∧ (t₁ = t₂ → s₁ = s₂) := by
  induction h₁ generalizing t₂ s₂ with
  | zero => cases h₂; exact ⟨.match_traces_E0, fun _ => rfl⟩
  | @succ n s a b t u h rest ih =>
    cases h₂ with
    | @succ _ _ a' _ t' u' h' rest' =>
      rw [List.length_append] at l₁ l₂
      obtain ⟨m, same⟩ := h.determ (symbols := symbols) h'
      have len : t.length = t'.length := by cases m <;> rfl
      match t, t', len with
      | [], [], _ =>
        cases same rfl
        exact ih rest' (by simpa using l₁) (by simpa using l₂)
      | [e], [e'], _ =>
        cases u with
        | cons => simp at l₁; omega
        | nil =>
          cases u' with
          | cons => simp at l₂; omega
          | nil =>
            refine ⟨m, fun e => ?_⟩
            cases same (by simpa using e)
            exact (ih rest' (Nat.zero_le _) (Nat.zero_le _)).2 rfl
      | _ :: _ :: _, _, _ => simp at l₁; omega

theorem Steps.plus {n : Nat} {s s' : MState} {t : Trace} (h : Steps zones (n + 1) s t s') :
    Plus (fun _ : Unit => ProcessStep zones) () s t s' := by
  have star : ∀ {n s t s'}, Steps zones n s t s' → Star (fun _ : Unit => ProcessStep zones) () s t s' := by
    intro n s t s' h
    induction h with
    | zero => exact .refl _
    | succ h _ ih => exact .step h ih rfl
  cases h with
  | succ h rest => exact .left h (star rest) rfl

/-- The library functions that `stub` gives, as the machine runs them. They
    are straight code: a call takes as many steps as there are words. -/
def stubLibrary (zones : Zones) (r : Loading) : Library where
  entry := r.entry
  run ef s t s' := r.image.stub ef ≠ [] ∧ t.length ≤ 1 ∧ Steps zones (r.image.stub ef).length s t s'

theorem Steps.mono {n : Nat} {s s' : MState} {t : Trace} (h : Steps zones n s t s') (le : zones.Le zones') :
    Steps zones' n s t s' := by
  induction h with
  | zero => exact .zero _
  | succ h _ ih => exact .succ (h.mono le) ih

/-- The process may have more rights than the proof needs. -/
theorem process_forward (r : Loading) (symbols : Senv.T) (start : MState) (le : zones.Le zones') :
    ForwardSimulation (semantics zones (stubLibrary zones r) symbols start) (process zones' symbols start) := by
  refine forward_simulation_plus (fun _ => rfl) (· = ·) (fun s h => ⟨s, h, rfl⟩) (fun s _ r e h => e ▸ h) ?_
  rintro s t s' h _ rfl
  refine ⟨s', ?_, rfl⟩
  cases h with
  | instruction running _ allowed h => exact plus_one (fun _ : Unit => ProcessStep zones') (.instruction running (allowed.mono le) h)
  | library running _ h =>
    obtain ⟨ne, -, h⟩ := h
    match hl : r.image.stub _, ne, h with
    | _ :: l, _, h => exact (h.mono le).plus

end LCC.AArch64.Machine
