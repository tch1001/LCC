/-
  Translation validation of concrete Asmexpand output. The check is deliberately
  partial. It accepts silent closed executions if both programs finish with the
  same int and the expanded stack balances. It rejects timeouts, stuck states
  and external interactions. No bound is imposed on the semantics themselves.
-/
import LCC.X86.AsmexpandProof.Machine
import LCC.X86.AsmexpandProof.Stack
import LCC.X86.AsmexpandProof.Memcpy
import LCC.X86.AsmexpandProof.Builtins
import LCC.X86.AsmexpandProof.Relocation
import LCC.X86.AsmexpandProof.Simulation

namespace LCC.AsmexpandProof

open Asm Asmexpandaux Smallstep

/-- Each transformed function is the actual expander's output at some
    identifier. The weaker existential suffices for global layout. -/
def FunMatch [CompilerOptions] [InternStringOracle] (hooks : DebugHooks)
    (_ : Asm.program) (f tf : Asm.fundef) : Prop :=
  ∃ id, Asmexpand.expand_fundef hooks id f = .ok tf

theorem expand_program_match [CompilerOptions] [InternStringOracle]
    {hooks : DebugHooks} {p tp : Asm.program}
    (h : Asmexpand.expand_program hooks p = .ok tp) :
    match_program (FunMatch hooks) Eq p tp := by
  apply match_transform_partial_program2 (FunMatch hooks) Eq
    (Asmexpand.expand_fundef hooks) (fun _ v => .ok v) p p tp h
  · exact fun id _ _ hf => ⟨id, hf⟩
  · intro _ _ _ hv
    cases hv
    rfl

theorem symbols_preserved [CompilerOptions] [InternStringOracle]
    {hooks : DebugHooks} {p tp : Asm.program}
    (h : Asmexpand.expand_program hooks p = .ok tp) :
    Senv.equiv (Genv.to_senv (Genv.globalenv p)) (Genv.to_senv (Genv.globalenv tp)) :=
  Genv.senv_match (FunMatch hooks) Eq p p tp (expand_program_match h)

theorem init_mem_preserved [CompilerOptions] [InternStringOracle]
    {hooks : DebugHooks} {p tp : Asm.program}
    (h : Asmexpand.expand_program hooks p = .ok tp) {m : Mem}
    (hi : Genv.init_mem p = some m) : Genv.init_mem tp = some m :=
  Genv.init_mem_match (FunMatch hooks) Eq p (expand_program_match h) hi

/-- A fuel unit pays for one instruction. Testing for termination costs none. -/
def run (next : Asm.State → Option Asm.State) (finish : Asm.State → Option Int32) :
    Nat → Asm.State → Option Int32
  | 0, s => finish s
  | n + 1, s =>
    match finish s with
    | some r => some r
    | none =>
      match next s with
      | some s' => run next finish n s'
      | none => none

def sourceRun (p : Asm.program) :=
  run (tick sourceExec (Genv.globalenv p)) result

def targetRun (tp : Asm.program) :=
  run (tick exec (Genv.globalenv tp)) exitResult

/-- Fail closed even when *both* runs get stuck or exceed the bound. -/
def check (fuel : Nat) (p tp : Asm.program) : Bool :=
  match sourceStart p, start tp with
  | some s, some t =>
    match sourceRun p fuel s, targetRun tp fuel t with
    | some r, some r' => decide (r = r')
    | _, _ => false
  | _, _ => false

theorem sourceRun_sound [ExternalCalls] {p : Asm.program} {fuel : Nat}
    {s : Asm.State} {r : Int32} (h : sourceRun p fuel s = some r) :
    ∃ sf, (Asm.semantics p).Star s E0 sf ∧ FinalState sf r := by
  unfold sourceRun at h
  induction fuel generalizing s with
  | zero => exact ⟨s, .refl _, result_sound h⟩
  | succ n ih =>
    rw [run] at h
    cases hr : result s with
    | some v =>
      rw [hr] at h
      cases h
      exact ⟨s, .refl _, result_sound hr⟩
    | none =>
      rw [hr] at h
      cases ht : tick sourceExec (Genv.globalenv p) s with
      | none => simp [ht] at h
      | some s' =>
        simp only [ht] at h
        obtain ⟨sf, hs, hf⟩ := ih h
        exact ⟨sf, .step (sourceStep_sound ht) hs rfl, hf⟩

theorem exit_stops {ge : genv} {s : Asm.State} {r : Int32}
    (h : exitResult s = some r) : tick exec ge s = none := by
  cases s with
  | State rs m =>
    simp only [exitResult] at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    have hf := result_sound h
    cases hf with
    | final_state_intro _ _ _ hpc _ =>
      simp [tick, hpc, Vnullptr, Archi.ptr64]

private theorem run_cases {tp : Asm.program} {n : Nat} {s : Asm.State} {r : Int32}
    (h : targetRun tp n s = some r) :
    exitResult s = some r ∨
    ∃ k s', n = k + 1 ∧ tick exec (Genv.globalenv tp) s = some s' ∧
      targetRun tp k s' = some r := by
  cases n with
  | zero => exact .inl h
  | succ k =>
    unfold targetRun at h
    rw [run] at h
    split at h
    · cases h
      exact .inl ‹_›
    · split at h
      · exact .inr ⟨k, _, rfl, ‹_›, h⟩
      · contradiction

/-- The simulation uses a finite silent target path as its decreasing measure.
    A source path to the same result witnesses the final-state obligation.
    In particular every *possible* target step must follow the checked path. -/
theorem check_sound [ExternalCalls] {p tp : Asm.program} {fuel : Nat}
    (hpub : ∀ id, Genv.public_symbol (Genv.globalenv tp) id =
      Genv.public_symbol (Genv.globalenv p) id)
    (hc : check fuel p tp = true) :
    BackwardSimulation (Asm.semantics p) (semantics tp) := by
  unfold check at hc
  split at hc <;> try contradiction
  rename_i s t hs ht
  split at hc <;> try contradiction
  rename_i r v hr hv
  have heq : r = v := of_decide_eq_true hc
  subst v
  obtain ⟨sf, hstar, hfinal⟩ := sourceRun_sound hr
  apply BackwardSimulation.intro Nat (· < ·)
    (fun k x y => x = s ∧ targetRun tp k y = some r)
  constructor
  · exact Nat.lt_wfRel.wf
  · exact fun _ _ => ⟨t, ht⟩
  · intro _ y _ hy
    have hty : t = y := Option.some.inj (ht.symm.trans hy)
    subst y
    exact ⟨fuel, s, sourceStart_sound hs, rfl, hv⟩
  · rintro k _ y z ⟨rfl, hrun⟩ _ hy
    change exitResult y = some z at hy
    rcases run_cases hrun with hexit | ⟨_, _, _, hstep, _⟩
    · cases Option.some.inj (hexit.symm.trans hy)
      exact ⟨sf, hstar, hfinal⟩
    · rw [exit_stops hy] at hstep
      contradiction
  · rintro _ _ y ⟨_, hrun⟩ _
    rcases run_cases hrun with hexit | ⟨_, y', _, hstep, _⟩
    · exact .inl ⟨r, hexit⟩
    · exact .inr ⟨E0, y', rfl, hstep⟩
  · rintro y _ y' ⟨rfl, hstep⟩ k x ⟨hx, hrun⟩ _
    rcases run_cases hrun with hexit | ⟨j, next, rfl, hn, hj⟩
    · rw [exit_stops hexit] at hstep
      contradiction
    · cases Option.some.inj (hn.symm.trans hstep)
      exact ⟨j, x, .inr ⟨.refl _, Nat.lt_succ_self j⟩, hx, hj⟩
  · exact hpub

theorem expand_program_correct [ExternalCalls] [CompilerOptions] [InternStringOracle]
    {p tp : Asm.program} {fuel : Nat}
    (h : Asmexpand.expand_program {} p = .ok tp) (hc : check fuel p tp = true) :
    BackwardSimulation (Asm.semantics p) (semantics tp) :=
  check_sound (symbols_preserved h).2.1 hc

end LCC.AsmexpandProof
