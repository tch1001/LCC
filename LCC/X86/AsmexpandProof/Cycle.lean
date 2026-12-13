/-
  A separate checker for silent divergence. Prefixes may contain any
  supported silent code. A positive period may contain only the selected
  memory-preserving instructions. The checker compares every register,
  including the two PCs separately within their respective executions.
-/
import LCC.X86.AsmexpandProof

namespace LCC.AsmexpandProof.Cycle

open Asm Ireg Freg Crbit

def registers : List preg :=
  [.PC, .RA, .ST0, .CR CF, .CR PF, .CR ZF, .CR SF, .CR OF,
   .IR RAX, .IR RBX, .IR RCX, .IR RDX, .IR RSI, .IR RDI, .IR RBP, .IR RSP,
   .IR R8, .IR R9, .IR R10, .IR R11, .IR R12, .IR R13, .IR R14, .IR R15,
   .FR XMM0, .FR XMM1, .FR XMM2, .FR XMM3, .FR XMM4, .FR XMM5, .FR XMM6, .FR XMM7,
   .FR XMM8, .FR XMM9, .FR XMM10, .FR XMM11, .FR XMM12, .FR XMM13, .FR XMM14, .FR XMM15]

theorem registers_complete (r : preg) : r ∈ registers := by
  cases r with
  | IR i => cases i <;> decide
  | FR i => cases i <;> decide
  | CR i => cases i <;> decide
  | _ => decide

def sameRegisters : Asm.State → Asm.State → Bool
  | .State rs _, .State rs' _ => registers.all (fun r => decide (rs r = rs' r))

private theorem sameRegisters_eq {rs rs' : regset} {m : Mem}
    (h : sameRegisters (.State rs m) (.State rs' m) = true) : rs = rs' := by
  simp only [sameRegisters, List.all_eq_true, decide_eq_true_eq] at h
  exact funext (fun r => h r (registers_complete r))

def periodExec : Execute := fun ge f i rs m =>
  match i with
  | .Plabel .. | .Pjmp_l .. | .Pjcc .. | .Pmov_rr .. | .Pmovl_ri .. | .Pmovq_ri ..
  | .Paddl_ri .. | .Paddq_ri .. | .Pcmpl_ri .. | .Pcmpq_ri ..
  | .Ptestl_rr .. | .Ptestq_rr .. | .Pxorl_ri .. | .Pandl_ri .. | .Porl_ri .. =>
    exec_instr ge f i rs m
  | _ => .Stuck

private theorem goto_same {f : Asm.Function} {l : label} {rs rs' : regset} {m m' : Mem}
    (h : goto_label f l rs m = .Next rs' m') : m' = m := by
  unfold goto_label at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  cases h
  rfl

private theorem period_effect {ge : genv} {f : Asm.Function} {i : Instruction}
    {rs rs' : regset} {m m' : Mem}
    (h : periodExec ge f i rs m = .Next rs' m') :
    m' = m ∧ sourceExec ge f i rs m = .Next rs' m' ∧ exec ge f i rs m = .Next rs' m' := by
  unfold periodExec at h
  split at h <;> try contradiction
  all_goals refine ⟨?_, sourceExec_internal h, h⟩
  all_goals try (cases h; rfl)
  · exact goto_same h
  · simp only [exec_instr] at h
    split at h <;> try contradiction
    · exact goto_same h
    · cases h; rfl

def memory : Asm.State → Mem
  | .State _ m => m

theorem period_step {ge : genv} {s s' : Asm.State}
    (h : tick periodExec ge s = some s') :
    memory s' = memory s ∧ tick sourceExec ge s = some s' ∧ tick exec ge s = some s' := by
  cases s with
  | State rs m =>
    obtain ⟨b, o, f, i, rs', m', hp, hf, hi, he, rfl⟩ := tick_internal h
    obtain ⟨hm, hs, ht⟩ := period_effect he
    exact ⟨hm, by simp [tick, hp, hf, hi, hs], by simp [tick, hp, hf, hi, ht]⟩

def walk (next : Asm.State → Option Asm.State) : Nat → Asm.State → Option Asm.State
  | 0, s => some s
  | n + 1, s => (next s).bind (walk next n)

private theorem period_walk {ge : genv} {n : Nat} {s s' : Asm.State}
    (h : walk (tick periodExec ge) n s = some s') :
    memory s' = memory s ∧ walk (tick sourceExec ge) n s = some s' ∧
      walk (tick exec ge) n s = some s' := by
  induction n generalizing s with
  | zero => cases h; exact ⟨rfl, rfl, rfl⟩
  | succ n ih =>
    rw [walk, Option.bind_eq_some_iff] at h
    obtain ⟨a, ha, hrest⟩ := h
    obtain ⟨hm, hs, ht⟩ := period_step ha
    obtain ⟨hm', hs', ht'⟩ := ih hrest
    exact ⟨hm'.trans hm, by simp [walk, hs, hs'], by simp [walk, ht, ht']⟩

def repeats (ge : genv) (period : Nat) (s : Asm.State) : Bool :=
  match period with
  | 0 => false
  | k+1 =>
    match walk (tick periodExec ge) (k+1) s with
    | none => false
    | some s' => sameRegisters s s'

theorem repeats_sound {ge : genv} {period : Nat} {s : Asm.State}
    (h : repeats ge period s = true) :
    0 < period ∧ walk (tick sourceExec ge) period s = some s ∧
      walk (tick exec ge) period s = some s := by
  cases period with
  | zero => contradiction
  | succ k =>
    unfold repeats at h
    cases hw : walk (tick periodExec ge) (k+1) s with
    | none => simp only [hw] at h; contradiction
    | some s' =>
      simp only [hw] at h
      obtain ⟨hm, hs, ht⟩ := period_walk hw
      have heq : s = s' := by
        cases s
        cases s'
        unfold memory at hm
        subst_vars
        rw [sameRegisters_eq h]
      subst s'
      exact ⟨Nat.succ_pos _, hs, ht⟩

open Smallstep

/-- A finite path into a positive period can be replayed forever. The
    coinduction uses the remaining distance to the start of the period. -/
private theorem infinite_path {G : Type} (step : G → Asm.State → Trace → Asm.State → Prop)
    (ge : G) {next : Asm.State → Option Asm.State}
    (hs : ∀ {x y}, next x = some y → step ge x E0 y)
    {s t : Asm.State} {pre period : Nat}
    (hp : walk next pre s = some t) (hn : 0 < period)
    (hc : walk next period t = some t) : ForeverSilent step ge s := by
  cases period with
  | zero => contradiction
  | succ n =>
    apply ForeverSilent.coinduct step ge (fun x => ∃ k, walk next k x = some t)
    · rintro x ⟨k, h⟩
      cases k with
      | zero =>
        cases h
        rw [walk, Option.bind_eq_some_iff] at hc
        obtain ⟨a, ha, ht⟩ := hc
        exact ⟨a, hs ha, n, ht⟩
      | succ k =>
        rw [walk, Option.bind_eq_some_iff] at h
        obtain ⟨a, ha, ht⟩ := h
        exact ⟨a, hs ha, k, ht⟩
    · exact ⟨pre, hp⟩

structure Witness where
  pre : Nat
  period : Nat

def accepts (w : Witness) (init : Option Asm.State) (execute : Execute) (ge : genv) : Bool :=
  match init.bind (walk (tick execute ge) w.pre) with
  | none => false
  | some s => repeats ge w.period s

def check (w tw : Witness) (p tp : Asm.program) : Bool :=
  accepts w (sourceStart p) sourceExec (Genv.globalenv p) &&
    accepts tw (start tp) exec (Genv.globalenv tp)

theorem check_sound [ExternalCalls] {p tp : Asm.program} {w tw : Witness}
    (hc : check w tw p tp = true) :
    (∃ s, sourceStart p = some s ∧ (Asm.semantics p).ForeverSilent s) ∧
    (∃ t, start tp = some t ∧ (semantics tp).ForeverSilent t) := by
  simp only [check, Bool.and_eq_true, accepts] at hc
  obtain ⟨h, ht⟩ := hc
  constructor
  · split at h <;> try contradiction
    rename_i s hs
    obtain ⟨x, hx, hw⟩ := Option.bind_eq_some_iff.mp hs
    obtain ⟨hn, hr, _⟩ := repeats_sound h
    exact ⟨x, hx, infinite_path Asm.Step (Genv.globalenv p)
      (fun hstep => sourceStep_sound hstep) hw hn hr⟩
  · split at ht <;> try contradiction
    rename_i s hs
    obtain ⟨x, hx, hw⟩ := Option.bind_eq_some_iff.mp hs
    obtain ⟨hn, _, hr⟩ := repeats_sound ht
    exact ⟨x, hx, infinite_path AsmexpandProof.Step (Genv.globalenv tp)
      (fun hstep => ⟨rfl, hstep⟩) hw hn hr⟩

/-- Every possible target step coincides with the next step on the
    certified infinite path. Both executions can advance forever. -/
theorem expand_program_correct [ExternalCalls] [CompilerOptions]
    [Asmexpandaux.InternStringOracle] {p tp : Asm.program} {w tw : Witness}
    (he : Asmexpand.expand_program {} p = .ok tp)
    (hc : check w tw p tp = true) :
    BackwardSimulation (Asm.semantics p) (semantics tp) := by
  obtain ⟨⟨s, hs, hsInf⟩, ⟨t, ht, htInf⟩⟩ := check_sound hc
  apply backward_simulation_plus (symbols_preserved he).2.1
    (fun x y => (Asm.semantics p).ForeverSilent x ∧ (semantics tp).ForeverSilent y)
  · exact fun _ _ => ⟨_, ht⟩
  · intro _ y _ hy
    have hty : t = y := Option.some.inj (ht.symm.trans hy)
    subst y
    exact ⟨s, sourceStart_sound hs, hsInf, htInf⟩
  · rintro _ y _ ⟨_, hy⟩ hf
    unfold Semantics.ForeverSilent at hy
    cases hy with
    | intro hstep _ =>
      have hn := (show AsmexpandProof.Step _ _ _ _ from hstep).2
      rw [exit_stops hf] at hn
      contradiction
  · rintro _ _ ⟨_, hy⟩ _
    unfold Semantics.ForeverSilent at hy
    cases hy with
    | intro hstep _ => exact .inr ⟨_, _, hstep⟩
  · rintro y _ y' ⟨rfl, htarget⟩ x ⟨hx, hy⟩ _
    unfold Semantics.ForeverSilent at hy
    cases hy with
    | intro hstep htail =>
      have hnext := (show AsmexpandProof.Step _ _ _ _ from hstep).2
      cases Option.some.inj (hnext.symm.trans htarget)
      unfold Semantics.ForeverSilent at hx
      cases hx with
      | intro hsrc hrest => exact ⟨_, plus_one _ hsrc, hrest, htail⟩

end LCC.AsmexpandProof.Cycle
