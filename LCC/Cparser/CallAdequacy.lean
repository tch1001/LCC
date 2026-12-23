/-
  The evaluator and the finite derivations define the same calls and the
  same program results.
-/
import LCC.Cparser.CallFuel

namespace LCC.Cparser.CSemantics.Calls
open Loops (Flow Abrupt Again Leave sequence repeatFrom liftOutcome)

/-! ## A successful evaluation has a derivation -/

/-- Every result of the call function is a derivable call. -/
def Sound (E : Funs) (φ : Oracle) : Prop := ∀ i vs v, φ i vs = some v → Invokes E i vs v

section
variable {E : Funs} {φ : Oracle} (hφ : Sound E φ)
include hφ

theorem evalExp_args_sound (σ : Nat → Option Int32) :
    (∀ a v, evalExp φ σ a = some v → Evaluates E σ a v) ∧
    (∀ as vs, evalArgs φ σ as = some vs → EvaluatesArgs E σ as vs) := by
  apply evalExp.mutual_induct
  case case1 => intro n t v h; rw [evalExp] at h; cases h; exact .const _ _ _
  case case2 => intro id v h; rw [evalExp] at h; exact .var h
  case case3 =>
    intro op e ih v h
    rw [evalExp] at h
    obtain ⟨x, hx, hv⟩ := Option.bind_eq_some_iff.mp h
    exact .unary (ih _ hx) hv
  case case4 =>
    intro op a b iha ihb v h
    rw [evalExp] at h
    obtain ⟨x, hx, hv⟩ := Option.bind_eq_some_iff.mp h
    rcases binary_cases hv with hs | ⟨y, hy, hv⟩
    · exact .short (iha _ hx) hs
    · exact .binary (iha _ hx) (ihb _ hy) hv
  case case5 =>
    intro c t f ihc ihf iht v h
    rw [evalExp] at h
    obtain ⟨x, hx, hv⟩ := Option.bind_eq_some_iff.mp h
    split at hv
    · rename_i hz
      rw [beq_iff_eq.mp hz] at hx
      exact .condFalse (ihc _ hx) (ihf _ hv)
    · rename_i hz
      exact .condTrue (ihc _ hx) (fun he => hz (beq_iff_eq.mpr he)) (iht _ hv)
  case case6 => intro e ih v h; rw [evalExp] at h; exact .cast (ih _ h)
  case case7 =>
    intro id ps args ih v h
    rw [evalExp] at h
    obtain ⟨vs, hvs, hv⟩ := Option.bind_eq_some_iff.mp h
    exact .call (ih _ hvs) (hφ _ _ _ hv)
  case case8 =>
    intro e h₁ h₂ h₃ h₄ h₅ h₆ h₇ v h
    rw [evalExp] at h
    all_goals first | contradiction | assumption
  case case9 => intro vs h; rw [evalArgs] at h; cases h; exact .nil _
  case case10 =>
    intro a as iha ihas vs h
    rw [evalArgs] at h
    obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ws, hw, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    exact .cons (iha _ hv) (ihas _ hw)

theorem evalExp_sound {σ : Nat → Option Int32} {a : C.exp} {v : Int32}
    (h : evalExp φ σ a = some v) : Evaluates E σ a v := (evalExp_args_sound hφ σ).1 _ _ h

theorem execExp_sound {ρ τ : Store} {e : C.exp} (h : execExp φ ρ e = some τ) :
    Effects E ρ e τ := by
  unfold execExp at h
  generalize he : lowerEffect e = a at h
  unfold execCore at h
  split at h
  · obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.mp h
    exact .assign he (evalExp_sound hφ hv) h
  · obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    exact .discard (he ▸ evalExp_sound hφ hv)

theorem declare_sound {ρ τ : Store} {d : C.decl} (h : declare φ ρ d = some τ) :
    Declares E ρ d τ := by
  unfold declare guard at h
  split at h
  · rename_i id init
    split at h
    · rename_i hf
      have hn := Option.isNone_iff_eq_none.mp hf
      rcases init with _ | (e | _ | _ | _)
      · cases h; exact .slot hn
      · obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨w, hw, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp hw
        cases h
        exact .init hn (evalExp_sound hφ hv)
      all_goals simp at h
    · contradiction
  · contradiction

theorem action_sound {ρ τ : Store} {s : C.stmt} (h : action φ ρ s = some τ) :
    Clause E ρ s τ := by
  unfold action at h
  split at h
  · cases h; exact .skip _ _
  · exact .effect _ (execExp_sound hφ h)
  · contradiction

theorem runArm_sound {ops : List SwitchOp} {ρ : Store} {o : Outcome}
    (h : runArm φ ρ ops = some o) : RunsArm E ρ ops o := by
  induction ops generalizing ρ with
  | nil => cases h; exact .done _
  | cons op ops ih =>
    cases op with
    | stop => cases h; exact .stop _ _
    | caseOf n => exact .caseOf n (ih h)
    | fallback => exact .fallback (ih h)
    | ret e =>
      obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp h
      exact .ret _ (evalExp_sound hφ hv)
    | effect e =>
      obtain ⟨τ, ht, h⟩ := Option.bind_eq_some_iff.mp h
      exact .effect (execExp_sound hφ ht) (ih h)

theorem test_sound {ρ : Store} {a : C.exp} {b : Bool} (h : test φ ρ a = some b) :
    if b then ∃ x, x ≠ I32.zero ∧ Evaluates E (read ρ) a x
    else Evaluates E (read ρ) a I32.zero := by
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp h
  by_cases hz : x = I32.zero
  · subst hz; simpa using evalExp_sound hφ hx
  · simp only [bne_iff_ne, ne_eq, hz, not_false_eq_true, if_true]
    exact ⟨x, hz, evalExp_sound hφ hx⟩

omit hφ in
private theorem repeat_cases {f : Store → Option Flow} {w o : Flow} (h : repeatFrom w f = some o) :
    Leave w o ∨ ∃ σ, Again w σ ∧ f σ = some o := by
  cases w with
  | normal σ => exact .inr ⟨σ, .done _, h⟩
  | continued σ => exact .inr ⟨σ, .cont _, h⟩
  | broken => cases h; exact .inl (.stop _)
  | returned => cases h; exact .inl (.ret _)

omit hφ in
private theorem block_sound {n : Nat}
    (ih : ∀ {ρ s o}, run φ n ρ s = some o → Executes E ρ s o)
    {ss : List C.stmt} {ρ : Store} {o : Flow}
    (h : TypedLoops.blockWith (run φ n) ρ ss = some o) : ExecutesBlock E ρ ss o := by
  induction ss generalizing ρ with
  | nil => cases h; exact .nil _
  | cons s ss it =>
    obtain ⟨w, hw, h⟩ := Option.bind_eq_some_iff.mp h
    cases w with
    | normal => exact .cons (ih hw) (it h)
    | broken => cases h; exact .abrupt _ (ih hw) (.stop _)
    | continued => cases h; exact .abrupt _ (ih hw) (.cont _)
    | returned => cases h; exact .abrupt _ (ih hw) (.ret _)

theorem run_sound {n : Nat} {ρ : Store} {s : C.stmt} {o : Flow} (h : run φ n ρ s = some o) :
    Executes E ρ s o := by
  induction n generalizing ρ s o with
  | zero => contradiction
  | succ n ih =>
    rcases s with ⟨d, loc⟩
    cases d
    case Sreturn e =>
      cases e with
      | none => simp [run] at h
      | some e =>
        rw [run] at h
        obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp h
        exact .ret _ (evalExp_sound hφ hv)
    all_goals simp only [run] at h <;> try contradiction
    case Sskip => cases h; exact .skip _ _
    case Sbreak => cases h; exact .stop _ _
    case Scontinue => cases h; exact .cont _ _
    case Sdo =>
      obtain ⟨τ, ht, rfl⟩ := Option.map_eq_some_iff.mp h
      exact .effect _ (execExp_sound hφ ht)
    case Sdecl =>
      obtain ⟨τ, ht, rfl⟩ := Option.map_eq_some_iff.mp h
      exact .decl _ (declare_sound hφ ht)
    case Sswitch =>
      obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.mp hw
      obtain ⟨ops, ho, h⟩ := Option.bind_eq_some_iff.mp h
      exact .switch _ (evalExp_sound hφ hv) ho (runArm_sound hφ h)
    case Sblock =>
      obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp h
      exact .block _ (block_sound ih hw)
    case Sseq =>
      obtain ⟨w, hw, h⟩ := Option.bind_eq_some_iff.mp h
      cases w with
      | normal => exact .seq _ (ih hw) (ih h)
      | broken => cases h; exact .abrupt _ _ (ih hw) (.stop _)
      | continued => cases h; exact .abrupt _ _ (ih hw) (.cont _)
      | returned => cases h; exact .abrupt _ _ (ih hw) (.ret _)
    case Sif =>
      obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.mp h
      have ht := test_sound hφ hb
      cases b
      · exact .ifFalse _ _ ht (ih h)
      · obtain ⟨x, hz, hx⟩ := ht
        exact .ifTrue _ _ hx hz (ih h)
    case Swhile =>
      obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.mp h
      have ht := test_sound hφ hb
      cases b
      · cases h; exact .whileFalse _ _ ht
      obtain ⟨x, hz, hx⟩ := ht
      obtain ⟨w, hw, h⟩ := Option.bind_eq_some_iff.mp h
      rcases repeat_cases h with leave | ⟨σ, again, next⟩
      · exact .whileExit _ hx hz (ih hw) leave
      · exact .whileNext hx hz (ih hw) again (ih next)
    case Sdowhile =>
      obtain ⟨w, hw, h⟩ := Option.bind_eq_some_iff.mp h
      rcases repeat_cases h with leave | ⟨σ, again, next⟩
      · exact .doExit _ _ (ih hw) leave
      obtain ⟨b, hb, next⟩ := Option.bind_eq_some_iff.mp next
      have ht := test_sound hφ hb
      cases b
      · cases next; exact .doFalse _ (ih hw) again ht
      · obtain ⟨x, hz, hx⟩ := ht
        exact .doNext (ih hw) again hx hz (ih next)
    case Sfor =>
      obtain ⟨σ, hi, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.mp h
      have ht := test_sound hφ hb
      cases b
      · cases h; exact .forFalse _ _ _ (action_sound hφ hi) ht
      obtain ⟨x, hz, hx⟩ := ht
      obtain ⟨w, hw, h⟩ := Option.bind_eq_some_iff.mp h
      rcases repeat_cases h with leave | ⟨τ, again, next⟩
      · exact .forExit _ _ (action_sound hφ hi) hx hz (ih hw) leave
      obtain ⟨τ', hj, next⟩ := Option.bind_eq_some_iff.mp next
      exact .forNext (action_sound hφ hi) hx hz (ih hw) again (action_sound hφ hj) (ih next)

end

theorem call_sound (E : Funs) (n : Nat) : Sound E (call E n) := by
  induction n with
  | zero => intro _ _ _ h; contradiction
  | succ n ih =>
    intro i vs v h
    rw [call_succ] at h
    obtain ⟨f, hf, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ρ, hρ, ho⟩ := runFun_iff.mp h
    exact .intro hf hρ (run_sound ih ho)

/-! ## A derivation is found by a large enough budget -/

section
variable {E : Funs}

private theorem exp_up {n m : Nat} (hn : n ≤ m) {σ : Nat → Option Int32} {a : C.exp} {v : Int32}
    (h : evalExp (call E n) σ a = some v) : evalExp (call E m) σ a = some v :=
  evalExp_mono (call_mono E hn) h

private theorem args_up {n m : Nat} (hn : n ≤ m) {σ : Nat → Option Int32} {as : List C.exp}
    {vs : List Int32} (h : evalArgs (call E n) σ as = some vs) :
    evalArgs (call E m) σ as = some vs :=
  (evalExp_args_mono (call_mono E hn) (fun _ _ h => h)).2 _ _ h

private theorem run_up {n m : Nat} (hn : n ≤ m) {ρ : Store} {s : C.stmt} {o : Flow}
    (h : run (call E n) n ρ s = some o) : run (call E m) m ρ s = some o :=
  run_mono (call_mono E hn) hn h

private theorem run_step {n : Nat} {ρ : Store} {s : C.stmt} {o : Flow}
    (h : run (call E n) (n+1) ρ s = some o) : ∃ m, run (call E m) m ρ s = some o :=
  ⟨n+1, run_mono (call_mono E (Nat.le_succ n)) (Nat.le_refl _) h⟩

private theorem test_true {φ : Oracle} {ρ : Store} {a : C.exp} {x : Int32}
    (h : evalExp φ (read ρ) a = some x) (hz : x ≠ I32.zero) : test φ ρ a = some true := by
  simp [test, h, hz]

private theorem test_false {φ : Oracle} {ρ : Store} {a : C.exp}
    (h : evalExp φ (read ρ) a = some I32.zero) : test φ ρ a = some false := by
  simp [test, h]

private theorem assign_run {φ : Oracle} {ρ τ : Store} {e rhs : C.exp} {id : C.ident} {v : Int32}
    (he : lowerEffect e = ⟨.EBinop .Oassign ⟨.EVar id, intTy⟩ rhs intTy, intTy⟩)
    (hv : evalExp φ (read ρ) rhs = some v) (hw : write ρ id.stamp v = some τ) :
    execExp φ ρ e = some τ := by
  rw [execExp, he, execCore, hv]
  exact hw

private theorem discard_run {φ : Oracle} {ρ : Store} {e : C.exp} {v : Int32}
    (h : evalExp φ (read ρ) (lowerEffect e) = some v) : execExp φ ρ e = some ρ := by
  unfold execExp
  generalize lowerEffect e = a at h
  unfold execCore
  split
  · rw [evalExp] at h
    obtain ⟨x, _, h⟩ := Option.bind_eq_some_iff.mp h
    simp only [binary] at h
    exfalso
    revert h
    cases evalExp φ (read ρ) _ <;> simp
  · rw [h]
    rfl

mutual

theorem Evaluates.complete {σ : Nat → Option Int32} {a : C.exp} {v : Int32} :
    Evaluates E σ a v → ∃ n, evalExp (call E n) σ a = some v
  | .const _ _ _ => ⟨0, by rw [evalExp]⟩
  | .var h => ⟨0, by rw [evalExp]; exact h⟩
  | .unary h hv => by
    obtain ⟨n, hn⟩ := h.complete
    exact ⟨n, by rw [evalExp, hn]; exact hv⟩
  | .short h hv => by
    obtain ⟨n, hn⟩ := h.complete
    refine ⟨n, ?_⟩
    rw [evalExp, hn]
    simp only [bind, Option.bind_some]
    exact binary_mono (f := fun _ => none) (by simp) hv
  | .binary h h' hv => by
    obtain ⟨n, hn⟩ := h.complete
    obtain ⟨m, hm⟩ := h'.complete
    refine ⟨max n m, ?_⟩
    rw [evalExp, exp_up (Nat.le_max_left n m) hn, exp_up (Nat.le_max_right n m) hm]
    exact hv
  | .condTrue h hz h' => by
    obtain ⟨n, hn⟩ := h.complete
    obtain ⟨m, hm⟩ := h'.complete
    refine ⟨max n m, ?_⟩
    rw [evalExp, exp_up (Nat.le_max_left n m) hn]
    simp only [bind, Option.bind_some, beq_iff_eq, hz, if_false]
    exact exp_up (Nat.le_max_right n m) hm
  | .condFalse h h' => by
    obtain ⟨n, hn⟩ := h.complete
    obtain ⟨m, hm⟩ := h'.complete
    refine ⟨max n m, ?_⟩
    rw [evalExp, exp_up (Nat.le_max_left n m) hn]
    simp only [bind, Option.bind_some, beq_self_eq_true, if_true]
    exact exp_up (Nat.le_max_right n m) hm
  | .cast h => by
    obtain ⟨n, hn⟩ := h.complete
    exact ⟨n, by rw [evalExp]; exact hn⟩
  | .call h h' => by
    obtain ⟨n, hn⟩ := h.complete
    obtain ⟨m, hm⟩ := h'.complete
    refine ⟨max n m, ?_⟩
    rw [evalExp, args_up (Nat.le_max_left n m) hn]
    exact call_mono E (Nat.le_max_right n m) _ _ _ hm

theorem EvaluatesArgs.complete {σ : Nat → Option Int32} {as : List C.exp} {vs : List Int32} :
    EvaluatesArgs E σ as vs → ∃ n, evalArgs (call E n) σ as = some vs
  | .nil _ => ⟨0, by rw [evalArgs]⟩
  | .cons h h' => by
    obtain ⟨n, hn⟩ := h.complete
    obtain ⟨m, hm⟩ := h'.complete
    refine ⟨max n m, ?_⟩
    rw [evalArgs, exp_up (Nat.le_max_left n m) hn, args_up (Nat.le_max_right n m) hm]
    rfl

theorem Effects.complete {ρ τ : Store} {e : C.exp} :
    Effects E ρ e τ → ∃ n, execExp (call E n) ρ e = some τ
  | .assign he h hw => by
    obtain ⟨n, hn⟩ := h.complete
    exact ⟨n, assign_run he hn hw⟩
  | .discard h => by
    obtain ⟨n, hn⟩ := h.complete
    exact ⟨n, discard_run hn⟩

theorem Declares.complete {ρ τ : Store} {d : C.decl} :
    Declares E ρ d τ → ∃ n, declare (call E n) ρ d = some τ
  | .slot h => ⟨0, by simp only [declare, h]; rfl⟩
  | .init h he => by
    obtain ⟨n, hn⟩ := he.complete
    exact ⟨n, by simp only [declare, h, hn]; rfl⟩

theorem Clause.complete {ρ τ : Store} {s : C.stmt} :
    Clause E ρ s τ → ∃ n, action (call E n) ρ s = some τ
  | .skip _ _ => ⟨0, rfl⟩
  | .effect _ h => h.complete

theorem RunsArm.complete {ρ : Store} {ops : List SwitchOp} {o : Outcome} :
    RunsArm E ρ ops o → ∃ n, runArm (call E n) ρ ops = some o
  | .done _ => ⟨0, rfl⟩
  | .stop _ _ => ⟨0, rfl⟩
  | .caseOf _ h => h.complete
  | .fallback h => h.complete
  | .ret _ h => by
    obtain ⟨n, hn⟩ := h.complete
    exact ⟨n, by rw [runArm, hn]; rfl⟩
  | .effect h h' => by
    obtain ⟨n, hn⟩ := h.complete
    obtain ⟨m, hm⟩ := h'.complete
    refine ⟨max n m, ?_⟩
    rw [runArm, execExp_mono (call_mono E (Nat.le_max_left n m)) hn]
    exact runArm_mono (call_mono E (Nat.le_max_right n m)) hm

theorem Executes.complete {ρ : Store} {s : C.stmt} {o : Flow} :
    Executes E ρ s o → ∃ n, run (call E n) n ρ s = some o
  | .skip _ _ => ⟨1, rfl⟩
  | .stop _ _ => ⟨1, rfl⟩
  | .cont _ _ => ⟨1, rfl⟩
  | .effect _ h => by
    obtain ⟨n, hn⟩ := h.complete
    exact run_step (n := n) (by rw [run, hn]; rfl)
  | .decl _ h => by
    obtain ⟨n, hn⟩ := h.complete
    exact run_step (n := n) (by rw [run, hn]; rfl)
  | .ret _ h => by
    obtain ⟨n, hn⟩ := h.complete
    exact run_step (n := n) (by rw [run, hn]; rfl)
  | .switch _ h ho h' => by
    obtain ⟨n, hn⟩ := h.complete
    obtain ⟨m, hm⟩ := h'.complete
    refine run_step (n := max n m) ?_
    rw [run, evalSwitch, exp_up (Nat.le_max_left n m) hn, ho]
    simp only [bind, Option.bind_some,
      runArm_mono (call_mono E (Nat.le_max_right n m)) hm]
    rfl
  | .block _ h => by
    obtain ⟨n, hn⟩ := h.complete
    exact run_step (n := n) (by rw [run, hn]; rfl)
  | .seq _ h h' => by
    obtain ⟨n, hn⟩ := h.complete
    obtain ⟨m, hm⟩ := h'.complete
    refine run_step (n := max n m) ?_
    rw [run, run_up (Nat.le_max_left n m) hn]
    exact run_up (Nat.le_max_right n m) hm
  | .abrupt _ _ h ha => by
    obtain ⟨n, hn⟩ := h.complete
    refine run_step (n := n) ?_
    rw [run, hn]
    cases ha <;> rfl
  | .ifTrue _ _ h hz h' => by
    obtain ⟨n, hn⟩ := h.complete
    obtain ⟨m, hm⟩ := h'.complete
    refine run_step (n := max n m) ?_
    rw [run, test_true (exp_up (Nat.le_max_left n m) hn) hz]
    exact run_up (Nat.le_max_right n m) hm
  | .ifFalse _ _ h h' => by
    obtain ⟨n, hn⟩ := h.complete
    obtain ⟨m, hm⟩ := h'.complete
    refine run_step (n := max n m) ?_
    rw [run, test_false (exp_up (Nat.le_max_left n m) hn)]
    exact run_up (Nat.le_max_right n m) hm
  | .whileFalse _ _ h => by
    obtain ⟨n, hn⟩ := h.complete
    exact run_step (n := n) (by rw [run, test_false hn]; rfl)
  | .whileExit _ h hz h' hl => by
    obtain ⟨n, hn⟩ := h.complete
    obtain ⟨m, hm⟩ := h'.complete
    refine run_step (n := max n m) ?_
    rw [run, test_true (exp_up (Nat.le_max_left n m) hn) hz]
    simp only [bind, Option.bind_some, if_true, run_up (Nat.le_max_right n m) hm]
    cases hl <;> rfl
  | .whileNext h hz h' ha h'' => by
    obtain ⟨n, hn⟩ := h.complete
    obtain ⟨m, hm⟩ := h'.complete
    obtain ⟨k, hk⟩ := h''.complete
    refine run_step (n := max n (max m k)) ?_
    rw [run, test_true (exp_up (by omega) hn) hz]
    simp only [bind, Option.bind_some, if_true, run_up (m := max n (max m k)) (by omega) hm]
    cases ha <;> exact run_up (by omega) hk
  | .doExit _ _ h hl => by
    obtain ⟨n, hn⟩ := h.complete
    refine run_step (n := n) ?_
    rw [run, hn]
    cases hl <;> rfl
  | .doFalse _ h ha h' => by
    obtain ⟨n, hn⟩ := h.complete
    obtain ⟨m, hm⟩ := h'.complete
    refine run_step (n := max n m) ?_
    rw [run, run_up (Nat.le_max_left n m) hn]
    cases ha <;> simp only [bind, Option.bind_some, repeatFrom,
      test_false (exp_up (Nat.le_max_right n m) hm)] <;> rfl
  | .doNext h ha h' hz h'' => by
    obtain ⟨n, hn⟩ := h.complete
    obtain ⟨m, hm⟩ := h'.complete
    obtain ⟨k, hk⟩ := h''.complete
    refine run_step (n := max n (max m k)) ?_
    rw [run, run_up (by omega) hn]
    cases ha <;> simp only [bind, Option.bind_some, repeatFrom, if_true,
      test_true (exp_up (m := max n (max m k)) (by omega) hm) hz] <;>
      exact run_up (by omega) hk
  | .forFalse _ _ _ h h' => by
    obtain ⟨n, hn⟩ := h.complete
    obtain ⟨m, hm⟩ := h'.complete
    refine run_step (n := max n m) ?_
    rw [run, action_mono (call_mono E (Nat.le_max_left n m)) hn]
    simp only [bind, Option.bind_some, test_false (exp_up (Nat.le_max_right n m) hm)]
    rfl
  | .forExit _ _ h h' hz h'' hl => by
    obtain ⟨n, hn⟩ := h.complete
    obtain ⟨m, hm⟩ := h'.complete
    obtain ⟨k, hk⟩ := h''.complete
    refine run_step (n := max n (max m k)) ?_
    rw [run, action_mono (call_mono E (by omega)) hn]
    simp only [bind, Option.bind_some, if_true, run_up (m := max n (max m k)) (by omega) hk,
      test_true (exp_up (m := max n (max m k)) (by omega) hm) hz]
    cases hl <;> rfl
  | .forNext h h' hz h'' ha hj hr => by
    obtain ⟨n, hn⟩ := h.complete
    obtain ⟨m, hm⟩ := h'.complete
    obtain ⟨k, hk⟩ := h''.complete
    obtain ⟨j, hj⟩ := hj.complete
    obtain ⟨l, hl⟩ := hr.complete
    refine run_step (n := max n (max m (max k (max j l)))) ?_
    generalize hM : max n (max m (max k (max j l))) = M
    rw [run, action_mono (call_mono E (by omega)) hn]
    simp only [bind, Option.bind_some, if_true, run_up (m := M) (by omega) hk,
      test_true (exp_up (m := M) (by omega) hm) hz]
    cases ha <;> simp only [repeatFrom, Option.bind_some,
      action_mono (call_mono E (show j ≤ M by omega)) hj] <;> exact run_up (by omega) hl

theorem ExecutesBlock.complete {ρ : Store} {ss : List C.stmt} {o : Flow} :
    ExecutesBlock E ρ ss o → ∃ n, TypedLoops.blockWith (run (call E n) n) ρ ss = some o
  | .nil _ => ⟨0, rfl⟩
  | .cons h h' => by
    obtain ⟨n, hn⟩ := h.complete
    obtain ⟨m, hm⟩ := h'.complete
    refine ⟨max n m, ?_⟩
    rw [TypedLoops.blockWith, run_up (Nat.le_max_left n m) hn]
    exact block_mono (fun _ _ _ => run_up (Nat.le_max_right n m)) hm
  | .abrupt _ h ha => by
    obtain ⟨n, hn⟩ := h.complete
    refine ⟨n, ?_⟩
    rw [TypedLoops.blockWith, hn]
    cases ha <;> rfl

theorem Invokes.complete {i : Nat} {vs : List Int32} {v : Int32} :
    Invokes E i vs v → ∃ n, call E n i vs = some v
  | .intro hf hρ h => by
    obtain ⟨n, hn⟩ := h.complete
    refine ⟨n+1, ?_⟩
    rw [call_succ, hf]
    exact runFun_iff.mpr ⟨_, hρ, hn⟩

end

/-! ## Equivalence -/

theorem evaluates_iff {σ : Nat → Option Int32} {a : C.exp} {v : Int32} :
    Evaluates E σ a v ↔ ∃ n, evalExp (call E n) σ a = some v :=
  ⟨Evaluates.complete, fun ⟨n, h⟩ => evalExp_sound (call_sound E n) h⟩

theorem executes_iff {ρ : Store} {s : C.stmt} {o : Flow} :
    Executes E ρ s o ↔ ∃ n, run (call E n) n ρ s = some o :=
  ⟨Executes.complete, fun ⟨n, h⟩ => run_sound (call_sound E n) h⟩

theorem invokes_iff {i : Nat} {vs : List Int32} {v : Int32} :
    Invokes E i vs v ↔ ∃ n, call E n i vs = some v :=
  ⟨Invokes.complete, fun ⟨n, h⟩ => call_sound E n _ _ _ h⟩

theorem Evaluates.unique {σ : Nat → Option Int32} {a : C.exp} {v w : Int32}
    (h : Evaluates E σ a v) (h' : Evaluates E σ a w) : v = w := by
  obtain ⟨n, hn⟩ := h.complete
  obtain ⟨m, hm⟩ := h'.complete
  exact Option.some.inj ((exp_up (Nat.le_max_left n m) hn).symm.trans
    (exp_up (Nat.le_max_right n m) hm))

/-- The outcome fixes both the kind of exit and the complete store. -/
theorem Executes.unique {ρ : Store} {s : C.stmt} {o w : Flow}
    (h : Executes E ρ s o) (h' : Executes E ρ s w) : o = w := by
  obtain ⟨n, hn⟩ := h.complete
  obtain ⟨m, hm⟩ := h'.complete
  exact Option.some.inj ((run_up (Nat.le_max_left n m) hn).symm.trans
    (run_up (Nat.le_max_right n m) hm))

theorem Invokes.unique {i : Nat} {vs : List Int32} {v w : Int32}
    (h : Invokes E i vs v) (h' : Invokes E i vs w) : v = w := by
  obtain ⟨n, hn⟩ := h.complete
  obtain ⟨m, hm⟩ := h'.complete
  exact call_unique hn hm

end

/-- The finite derivations give exactly the results of the evaluator. -/
theorem derives_iff {p : C.program} {r : Int32} : Derives p r ↔ Returns p r := by
  constructor
  · rintro ⟨f, ρ, hf, hρ, h⟩
    obtain ⟨n, hn⟩ := h.complete
    exact ⟨n, runProgram_iff.mpr ⟨f, hf, runFun_iff.mpr ⟨ρ, hρ, hn⟩⟩⟩
  · rintro ⟨n, h⟩
    obtain ⟨f, hf, h⟩ := runProgram_iff.mp h
    obtain ⟨ρ, hρ, h⟩ := runFun_iff.mp h
    exact ⟨f, ρ, hf, hρ, run_sound (call_sound _ n) h⟩

theorem Derives.unique {p : C.program} {r s : Int32} (h : Derives p r) (h' : Derives p s) :
    r = s := (derives_iff.mp h).unique (derives_iff.mp h')

end LCC.Cparser.CSemantics.Calls
