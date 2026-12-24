/-
  `Write.semantics` with the `malloc` and `free` of `Raw.semantics`, for the
  proof about machine code: `free` takes only the start of a block. A program
  that ends in `Write.semantics` ends here in the same way, unless it gives
  `free` another address.
-/
import LCC.X86.AsmexpandProof.Write

namespace LCC.AsmexpandProof.Strict
open Asm

def tick (G : Open.Change) (H : Raw.Marks) (ge : genv) : Asm.State → Option (Asm.State × Trace)
  | .State rs m =>
    match Open.entered ge rs with
    | some (name, sg) => Write.serve G name sg rs m
    | none => Raw.tick Open.silent H ge (.State rs m)

def Step (G : Open.Change) (H : Raw.Marks) (ge : genv) (s : Asm.State) (t : Trace) (s' : Asm.State) : Prop :=
  tick G H ge s = some (s', t)

/-- Startup and termination are those of `Raw.semantics`. -/
def semantics (G : Open.Change) (H : Raw.Marks) (p : Asm.program) : Smallstep.Semantics :=
  Smallstep.Semantics.ofGenv (Step G H) (fun s => start p = some s)
    (fun s r => exitAt (Genv.globalenv p).genv_next s = some r) (Genv.globalenv p)

variable {G : Open.Change} {H : Raw.Marks} {ge : genv} {rs : regset} {m : Mem} {s' : Asm.State} {t : Trace}

theorem tick_raw (h : Open.entered ge rs = none) :
    tick G H ge (.State rs m) = Raw.tick Open.silent H ge (.State rs m) := by
  simp only [tick, h]

theorem tick_inv (h : tick G H ge (.State rs m) = some (s', t)) :
    (Open.entered ge rs = none ∧ Raw.tick Open.silent H ge (.State rs m) = some (s', t)) ∨
    ∃ name sg, Open.entered ge rs = some (name, sg) ∧ Write.serve G name sg rs m = some (s', t) := by
  unfold tick at h
  dsimp only at h
  split at h
  · next name sg he => exact .inr ⟨name, sg, he, h⟩
  · exact .inl ⟨by assumption, h⟩

/-- A step here is one of `Write.semantics`. -/
theorem to_write {s : Asm.State} (h : Step G H ge s t s') : Write.Step G H ge s t s' := by
  cases s with
  | State rs m =>
  unfold Step tick at h
  unfold Write.Step Write.tick
  dsimp only at h ⊢
  split at h
  · next e => rw [e]; exact h
  · next e => rw [e]; exact Heap.of_raw h

theorem star_to_write {s u : Asm.State} (h : Smallstep.Star (Step G H) ge s t u) :
    Smallstep.Star (Write.Step G H) ge s t u := by
  induction h with
  | refl => exact .refl _
  | step h _ e ih => exact .step (to_write h) ih e

/-- **Except at a misused `free` the steps are the same.** -/
theorem of_write {s : Asm.State} (h : Write.Step G H ge s t s') : Step G H ge s t s' ∨ Heap.Misused ge s := by
  cases s with
  | State rs m =>
  rcases Write.tick_inv h with ⟨no, h⟩ | ⟨name, sg, e, h⟩
  · rcases Heap.raw_or_misused h with h | bad
    · exact .inl ((tick_raw no).trans h)
    · exact .inr bad
  · refine .inl ?_
    unfold Step tick
    dsimp only
    rw [e]
    exact h

theorem star_of_write {s u : Asm.State} (h : Smallstep.Star (Write.Step G H) ge s t u) :
    Smallstep.Star (Step G H) ge s t u ∨ ∃ t' v, Smallstep.Star (Step G H) ge s t' v ∧ Heap.Misused ge v := by
  induction h with
  | refl => exact .inl (.refl _)
  | step h _ e ih =>
    rcases of_write h with h | bad
    · rcases ih with ih | ⟨_, v, ih, bad⟩
      · exact .inl (.step h ih e)
      · exact .inr ⟨_, v, .step h ih rfl, bad⟩
    · exact .inr ⟨E0, _, .refl _, bad⟩

theorem deterministic (G : Open.Change) (H : Raw.Marks) (p : Asm.program) : SemDeterministic (semantics G H p) := by
  have other := Write.deterministic G H p
  exact ⟨fun _ _ _ _ _ h h' => other.det_step _ _ _ _ _ (to_write h) (to_write h'), other.det_initial_state,
    other.det_final_state, fun s r h t s' hn => other.det_final_nostep s r h t s' (to_write hn)⟩

/-- A program that ends here ends in `Write.semantics` in the same way. -/
theorem terminates_to_write {p : Asm.program} {r : Int32} (h : ProgramBehaves (semantics G H p) (.Terminates t r)) :
    ProgramBehaves (Write.semantics G H p) (.Terminates t r) := by
  cases h with
  | program_runs s _ init run =>
    cases run with
    | state_terminates _ _ _ star final =>
      exact .program_runs (L := Write.semantics G H p) s _ init (.state_terminates _ _ _ (star_to_write star) final)

/-- A program that ends in `Write.semantics` ends here in the same way, unless
    it gives `free` an address that is not the start of a block. -/
theorem terminates_of_write {p : Asm.program} {r : Int32} (h : ProgramBehaves (Write.semantics G H p) (.Terminates t r)) :
    ProgramBehaves (semantics G H p) (.Terminates t r) ∨
    ∃ s t' u, start p = some s ∧ Smallstep.Star (Step G H) (Genv.globalenv p) s t' u ∧ Heap.Misused (Genv.globalenv p) u := by
  cases h with
  | program_runs s _ init run =>
    cases run with
    | state_terminates _ _ _ star final =>
      rcases star_of_write star with star | ⟨t', u, star, bad⟩
      · exact .inl (.program_runs (L := semantics G H p) s _ init (.state_terminates _ _ _ star final))
      · exact .inr ⟨s, t', u, init, star, bad⟩

end LCC.AsmexpandProof.Strict
