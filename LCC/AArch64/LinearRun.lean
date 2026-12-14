/- A successful internal Linear run determines the complete source
   behavior, hence also the behavior of generated AArch64 assembly. -/
import LCC.AArch64.LinearExec
import LCC.AArch64.LinearBackend

namespace LCC.AArch64
open Smallstep

namespace Linear

def runFuel (ge : genv) : Nat → State → Option Int32
  | 0, _ => none
  | fuel + 1, s =>
    match result s with
    | some n => some n
    | none =>
      match advance ge s with
      | some s' => runFuel ge fuel s'
      | none => none

def run (p : program) (fuel : Nat) : Option Int32 :=
  match start p with
  | some s => runFuel (Genv.globalenv p) fuel s
  | none => none

variable [abi : ABI] [ExternalCalls]
    {p : program} {ge : genv} {s s' : State} {fuel : Nat} {n : Int32} {t : Trace}

private theorem step_not_final (step : Step ge s t s') : result s = none := by
  cases step <;> rfl

private theorem runFuel_step (step : Step ge s t s')
    (ok : runFuel ge (fuel + 1) s = some n) :
    t = E0 ∧ runFuel ge fuel s' = some n := by
  simp only [runFuel, step_not_final step] at ok
  split at ok <;> try contradiction
  rename_i next h
  obtain ⟨silent, rfl⟩ := advance_unique h step
  exact ⟨silent, ok⟩

private theorem runFuel_star (steps : Star Step ge s t s')
    (ok : runFuel ge fuel s = some n) :
    t = E0 ∧ ∃ k, runFuel ge k s' = some n := by
  induction steps generalizing fuel with
  | refl => exact ⟨rfl, fuel, ok⟩
  | step h _ tr ih =>
    cases fuel with
    | zero => contradiction
    | succ k =>
      obtain ⟨rfl, more⟩ := runFuel_step h ok
      obtain ⟨rfl, rest⟩ := ih more
      exact ⟨tr, rest⟩

private theorem runFuel_finite (ok : runFuel ge fuel s = some n) :
    ¬ForeverSilent Step ge s := by
  induction fuel generalizing s with
  | zero => contradiction
  | succ k ih =>
    intro inf
    obtain ⟨q, first, rest⟩ := foreverSilent_inv inf
    exact ih (runFuel_step first ok).2 rest

theorem runFuel_sound (ok : runFuel ge fuel s = some n) :
    ∃ sf, Star Step ge s E0 sf ∧ FinalState sf n := by
  induction fuel generalizing s with
  | zero => contradiction
  | succ k ih =>
    rw [runFuel] at ok
    split at ok
    · cases ok
      exact ⟨_, .refl _, result_iff.mp (by assumption)⟩
    · split at ok <;> try contradiction
      rename_i next h
      obtain ⟨sf, path, final⟩ := ih ok
      exact ⟨sf, .step (advance_sound h) path rfl, final⟩

private theorem runFuel_only (ok : runFuel (Genv.globalenv p) fuel s = some n)
    {b : ProgramBehavior} (beh : StateBehaves (semantics p) s b) :
    b = .Terminates E0 n := by
  cases beh with
  | state_terminates t sf r path final =>
    obtain ⟨rfl, k, done⟩ := runFuel_star path ok
    cases k with
    | zero => contradiction
    | succ k =>
      simp only [runFuel, result_iff.mpr final, Option.some.injEq] at done
      rw [done]
  | state_diverges t sf path inf =>
    obtain ⟨_, k, done⟩ := runFuel_star path ok
    exact (runFuel_finite done inf).elim
  | state_reacts tr inf =>
    obtain ⟨sf, t, _, path, nonempty, _⟩ := foreverReactive_inv inf
    exact (nonempty (runFuel_star path ok).1).elim
  | state_goes_wrong t sf path stuck nofinal =>
    obtain ⟨_, k, done⟩ := runFuel_star path ok
    obtain ⟨q, more, final⟩ := runFuel_sound done
    cases more with
    | refl => exact (nofinal _ final).elim
    | step h _ _ => exact (stuck _ _ h).elim

/-- The initial symbol, memory, function and signature are all checked.
    Since every evaluated step is forced, there are no other behaviors. -/
theorem run_correct (ok : run p fuel = some n) (b : ProgramBehavior) :
    ProgramBehaves (semantics p) b ↔ b = .Terminates E0 n := by
  unfold run at ok
  split at ok <;> try contradiction
  rename_i s h
  constructor
  · intro beh
    cases beh with
    | program_goes_initially_wrong bad => exact (bad _ (start_iff.mp h)).elim
    | program_runs st _ initial steps =>
      have eq := Option.some.inj (h.symm.trans (start_iff.mpr initial))
      subst st
      exact runFuel_only ok steps
  · rintro rfl
    obtain ⟨sf, path, final⟩ := runFuel_sound ok
    exact .program_runs s _ (start_iff.mp h) (StateBehaves.state_terminates (L := semantics p) (s := s) E0 sf n path final)

end Linear

namespace LinearBackend

/-- Run the source independently of the machine translation. No target
    result comparison, program safety or trace assumption is needed. -/
def check (a : Archi.AbiKind) (syms : Asmgen.Symbols) (p : Linear.program) (fuel : Nat) :
    Option (Asm.Program × Int32) :=
  match compile a syms p, Linear.run p fuel with
  | .ok tp, some n => some (tp, n)
  | _, _ => none

theorem check_correct [ExternalCalls] {a : Archi.AbiKind} {syms : Asmgen.Symbols}
    {p : Linear.program} {tp : Asm.Program} {fuel : Nat} {n : Int32}
    (rel : Asm.Relocation) (ok : check a syms p fuel = some (tp, n)) :
    compile a syms p = .ok tp ∧
    (∀ b, ProgramBehaves (Linear.semantics (abi := ⟨a⟩) p) b ↔ b = .Terminates E0 n) ∧
    (∀ b, ProgramBehaves (Asm.semantics a rel tp) b ↔ b = .Terminates E0 n) := by
  unfold check at ok
  split at ok <;> try contradiction
  rename_i q r tr source
  cases ok
  have src := Linear.run_correct (abi := ⟨a⟩) source
  have safe : ∀ b, ProgramBehaves (Linear.semantics (abi := ⟨a⟩) p) b → not_wrong b := by
    intro b hb
    rw [(src b).mp hb]
    trivial
  exact ⟨tr, src, fun b => (same_behaviors rel tr safe b).symm.trans (src b)⟩

end LinearBackend
end LCC.AArch64
