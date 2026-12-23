/-
  Stability of finite evaluation in units with calls. More budget, a more
  defined call function or a more defined store never changes a result.
-/
import LCC.Cparser.CallBigstep

namespace LCC.Cparser.CSemantics.Calls
open Loops (Flow sequence repeatFrom liftOutcome)

/-- `ψ` agrees with every defined result of `φ`. -/
def Oracle.Le (φ ψ : Oracle) : Prop := ∀ i vs v, φ i vs = some v → ψ i vs = some v

theorem Oracle.Le.refl (φ : Oracle) : φ.Le φ := fun _ _ _ h => h

theorem Oracle.Le.trans {φ ψ χ : Oracle} (h : φ.Le ψ) (h' : ψ.Le χ) : φ.Le χ :=
  fun _ _ _ hv => h' _ _ _ (h _ _ _ hv)

theorem binary_mono {op : C.binary_operator} {x v : Int32} {f g : Unit → Option Int32}
    (h : ∀ y, f () = some y → g () = some y) (he : binary op x f = some v) :
    binary op x g = some v := by
  unfold binary at he ⊢
  split
  · rwa [if_pos (by assumption)] at he
  rw [if_neg (by assumption)] at he
  split
  · rwa [if_pos (by assumption)] at he
  rw [if_neg (by assumption)] at he
  cases hf : f () with
  | none => rw [hf] at he; contradiction
  | some y => rw [hf] at he; rw [h y hf]; exact he

/-- The second operand is either not needed or has a value. -/
theorem binary_cases {op : C.binary_operator} {x v : Int32} {f : Unit → Option Int32}
    (h : binary op x f = some v) :
    binary op x (fun _ => none) = some v ∨
      ∃ y, f () = some y ∧ binary op x (fun _ => some y) = some v := by
  cases hf : f () with
  | none => exact .inl (binary_mono (f := f) (by simp [hf]) h)
  | some y => exact .inr ⟨y, rfl, binary_mono (f := f) (by simp [hf]) h⟩

section
variable {φ ψ : Oracle} (hφ : φ.Le ψ)
include hφ

theorem evalExp_args_mono {ρ σ : Nat → Option Int32} (hρ : ∀ i v, ρ i = some v → σ i = some v) :
    (∀ a v, evalExp φ ρ a = some v → evalExp ψ σ a = some v) ∧
    (∀ as vs, evalArgs φ ρ as = some vs → evalArgs ψ σ as = some vs) := by
  apply evalExp.mutual_induct
  case case1 => intro n t v h; simpa [evalExp] using h
  case case2 => intro id v h; rw [evalExp] at h ⊢; exact hρ _ _ h
  case case3 =>
    intro op e ih v h
    rw [evalExp] at h ⊢
    obtain ⟨x, hx, hv⟩ := Option.bind_eq_some_iff.mp h
    exact Option.bind_eq_some_iff.mpr ⟨x, ih _ hx, hv⟩
  case case4 =>
    intro op a b iha ihb v h
    rw [evalExp] at h ⊢
    obtain ⟨x, hx, hv⟩ := Option.bind_eq_some_iff.mp h
    exact Option.bind_eq_some_iff.mpr ⟨x, iha _ hx, binary_mono ihb hv⟩
  case case5 =>
    intro c t f ihc ihf iht v h
    rw [evalExp] at h ⊢
    obtain ⟨x, hx, hv⟩ := Option.bind_eq_some_iff.mp h
    refine Option.bind_eq_some_iff.mpr ⟨x, ihc _ hx, ?_⟩
    split
    · rw [if_pos (by assumption)] at hv; exact ihf _ hv
    · rw [if_neg (by assumption)] at hv; exact iht _ hv
  case case6 => intro e ih v h; rw [evalExp] at h ⊢; exact ih _ h
  case case7 =>
    intro id ps args ih v h
    rw [evalExp] at h ⊢
    obtain ⟨vs, hvs, hv⟩ := Option.bind_eq_some_iff.mp h
    exact Option.bind_eq_some_iff.mpr ⟨vs, ih _ hvs, hφ _ _ _ hv⟩
  case case8 =>
    intro e h₁ h₂ h₃ h₄ h₅ h₆ h₇ v h
    rw [evalExp] at h
    all_goals first | contradiction | assumption
  case case9 => intro vs h; simpa [evalArgs] using h
  case case10 =>
    intro a as iha ihas vs h
    rw [evalArgs] at h ⊢
    obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ws, hw, h⟩ := Option.bind_eq_some_iff.mp h
    exact Option.bind_eq_some_iff.mpr ⟨v, iha _ hv,
      Option.bind_eq_some_iff.mpr ⟨ws, ihas _ hw, h⟩⟩

theorem evalExp_mono {ρ : Nat → Option Int32} {a : C.exp} {v : Int32}
    (h : evalExp φ ρ a = some v) : evalExp ψ ρ a = some v :=
  (evalExp_args_mono hφ (fun _ _ h => h)).1 _ _ h

theorem execCore_mono {ρ τ : Store} {e : C.exp} (h : execCore φ ρ e = some τ) :
    execCore ψ ρ e = some τ := by
  revert h
  unfold execCore
  split <;> intro h
  all_goals
    obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.mp h
    exact Option.bind_eq_some_iff.mpr ⟨v, evalExp_mono hφ hv, h⟩

theorem execExp_mono {ρ τ : Store} {e : C.exp} (h : execExp φ ρ e = some τ) :
    execExp ψ ρ e = some τ := execCore_mono hφ h

theorem declare_mono {ρ τ : Store} {d : C.decl} (h : declare φ ρ d = some τ) :
    declare ψ ρ d = some τ := by
  unfold declare at h ⊢
  split at h
  · rename_i id init
    obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.mp h
    refine Option.bind_eq_some_iff.mpr ⟨u, hu, ?_⟩
    rcases init with _ | (e | _ | _ | _)
    · exact h
    · obtain ⟨w, hw, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp hw
      exact Option.bind_eq_some_iff.mpr ⟨_, Option.map_eq_some_iff.mpr
        ⟨v, evalExp_mono hφ hv, rfl⟩, h⟩
    all_goals contradiction
  · contradiction

theorem runArm_mono {ops : List SwitchOp} {ρ : Store} {o : Outcome}
    (h : runArm φ ρ ops = some o) : runArm ψ ρ ops = some o := by
  induction ops generalizing ρ with
  | nil => exact h
  | cons op ops ih =>
    cases op with
    | stop => exact h
    | caseOf | fallback => exact ih h
    | ret e =>
      obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp h
      exact Option.map_eq_some_iff.mpr ⟨v, evalExp_mono hφ hv, rfl⟩
    | effect e =>
      obtain ⟨τ, ht, h⟩ := Option.bind_eq_some_iff.mp h
      exact Option.bind_eq_some_iff.mpr ⟨τ, execExp_mono hφ ht, ih h⟩

theorem evalSwitch_mono {ρ : Store} {e : C.exp} {body : C.stmt} {o : Outcome}
    (h : evalSwitch φ ρ e body = some o) : evalSwitch ψ ρ e body = some o := by
  obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨ops, ho, h⟩ := Option.bind_eq_some_iff.mp h
  exact Option.bind_eq_some_iff.mpr ⟨v, evalExp_mono hφ hv,
    Option.bind_eq_some_iff.mpr ⟨ops, ho, runArm_mono hφ h⟩⟩

theorem test_mono {ρ : Store} {a : C.exp} {b : Bool} (h : test φ ρ a = some b) :
    test ψ ρ a = some b := by
  obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp h
  exact Option.map_eq_some_iff.mpr ⟨v, evalExp_mono hφ hv, rfl⟩

theorem action_mono {ρ τ : Store} {s : C.stmt} (h : action φ ρ s = some τ) :
    action ψ ρ s = some τ := by
  unfold action at h ⊢
  split at h
  · exact h
  · exact execExp_mono hφ h
  · contradiction

end

theorem sequence_mono {f g : Store → Option Flow} {w o : Flow}
    (h : sequence w f = some o) (step : ∀ ρ, f ρ = some o → g ρ = some o) :
    sequence w g = some o := by
  cases w <;> first | exact h | exact step _ h

theorem repeat_mono {f g : Store → Option Flow} {w o : Flow}
    (h : repeatFrom w f = some o) (step : ∀ ρ, f ρ = some o → g ρ = some o) :
    repeatFrom w g = some o := by
  cases w <;> first | exact h | exact step _ h

theorem block_mono {f g : Store → C.stmt → Option Flow} {ss : List C.stmt} {ρ : Store} {o : Flow}
    (step : ∀ ρ s o, f ρ s = some o → g ρ s = some o)
    (h : TypedLoops.blockWith f ρ ss = some o) : TypedLoops.blockWith g ρ ss = some o := by
  induction ss generalizing ρ with
  | nil => exact h
  | cons s ss ih =>
    obtain ⟨w, hw, h⟩ := Option.bind_eq_some_iff.mp h
    exact Option.bind_eq_some_iff.mpr ⟨w, step _ _ _ hw, sequence_mono h (fun _ => ih)⟩

/-- The budget and the call function may grow independently. -/
theorem run_mono {φ ψ : Oracle} (hφ : φ.Le ψ) {n m : Nat} (hn : n ≤ m) {ρ : Store} {s : C.stmt}
    {o : Flow} (h : run φ n ρ s = some o) : run ψ m ρ s = some o := by
  induction n generalizing m ρ s o with
  | zero => contradiction
  | succ n ih =>
    cases m
    · omega
    rename_i m
    replace hn := Nat.le_of_succ_le_succ hn
    rcases s with ⟨d, loc⟩
    cases d
    case Sreturn e =>
      cases e with
      | none => simp [run] at h
      | some e =>
        rw [run] at h ⊢
        obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp h
        exact Option.map_eq_some_iff.mpr ⟨v, evalExp_mono hφ hv, rfl⟩
    all_goals simp only [run] at h ⊢ <;> try exact h
    case Sdo =>
      obtain ⟨τ, ht, rfl⟩ := Option.map_eq_some_iff.mp h
      exact Option.map_eq_some_iff.mpr ⟨τ, execExp_mono hφ ht, rfl⟩
    case Sdecl =>
      obtain ⟨τ, ht, rfl⟩ := Option.map_eq_some_iff.mp h
      exact Option.map_eq_some_iff.mpr ⟨τ, declare_mono hφ ht, rfl⟩
    case Sswitch =>
      obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp h
      exact Option.map_eq_some_iff.mpr ⟨w, evalSwitch_mono hφ hw, rfl⟩
    case Sblock =>
      obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp h
      exact Option.map_eq_some_iff.mpr ⟨w, block_mono (fun _ _ _ => ih hn) hw, rfl⟩
    case Sseq =>
      obtain ⟨w, hw, h⟩ := Option.bind_eq_some_iff.mp h
      exact Option.bind_eq_some_iff.mpr ⟨w, ih hn hw, sequence_mono h (fun _ => ih hn)⟩
    case Sif =>
      obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.mp h
      refine Option.bind_eq_some_iff.mpr ⟨b, test_mono hφ hb, ?_⟩
      cases b <;> exact ih hn h
    case Swhile =>
      obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.mp h
      refine Option.bind_eq_some_iff.mpr ⟨b, test_mono hφ hb, ?_⟩
      cases b
      · exact h
      obtain ⟨w, hw, h⟩ := Option.bind_eq_some_iff.mp h
      exact Option.bind_eq_some_iff.mpr ⟨w, ih hn hw, repeat_mono h (fun _ => ih hn)⟩
    case Sdowhile =>
      obtain ⟨w, hw, h⟩ := Option.bind_eq_some_iff.mp h
      refine Option.bind_eq_some_iff.mpr ⟨w, ih hn hw, repeat_mono h ?_⟩
      intro σ h
      obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.mp h
      refine Option.bind_eq_some_iff.mpr ⟨b, test_mono hφ hb, ?_⟩
      cases b
      · exact h
      · exact ih hn h
    case Sfor =>
      obtain ⟨σ, hi, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.mp h
      refine Option.bind_eq_some_iff.mpr ⟨σ, action_mono hφ hi,
        Option.bind_eq_some_iff.mpr ⟨b, test_mono hφ hb, ?_⟩⟩
      cases b
      · exact h
      obtain ⟨w, hw, h⟩ := Option.bind_eq_some_iff.mp h
      refine Option.bind_eq_some_iff.mpr ⟨w, ih hn hw, repeat_mono h ?_⟩
      intro τ h
      obtain ⟨τ', hj, h⟩ := Option.bind_eq_some_iff.mp h
      exact Option.bind_eq_some_iff.mpr ⟨τ', action_mono hφ hj, ih hn h⟩

/-- A call returns exactly when its frame can be built and its body
    reaches a return statement. -/
theorem runFun_iff {φ : Oracle} {n : Nat} {f : C.fundef} {vs : List Int32} {v : Int32} :
    runFun φ n f vs = some v ↔
      ∃ ρ, enter f vs = some ρ ∧ run φ n ρ f.fd_body = some (.returned v) := by
  unfold runFun
  constructor
  · intro h
    obtain ⟨ρ, hρ, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨o, ho, h⟩ := Option.bind_eq_some_iff.mp h
    cases o <;> try contradiction
    cases h
    exact ⟨ρ, hρ, ho⟩
  · rintro ⟨ρ, hρ, ho⟩
    exact Option.bind_eq_some_iff.mpr ⟨ρ, hρ, Option.bind_eq_some_iff.mpr ⟨_, ho, rfl⟩⟩

theorem runFun_mono {φ ψ : Oracle} (hφ : φ.Le ψ) {n m : Nat} (hn : n ≤ m) {f : C.fundef}
    {vs : List Int32} {v : Int32} (h : runFun φ n f vs = some v) : runFun ψ m f vs = some v := by
  obtain ⟨ρ, hρ, ho⟩ := runFun_iff.mp h
  exact runFun_iff.mpr ⟨ρ, hρ, run_mono hφ hn ho⟩

theorem call_succ (E : Funs) (n i : Nat) (vs : List Int32) :
    call E (n+1) i vs = (E.lookup i).bind fun f => runFun (call E n) n f vs := rfl

theorem call_mono (E : Funs) {n m : Nat} (hn : n ≤ m) : (call E n).Le (call E m) := by
  induction n generalizing m with
  | zero => intro _ _ _ h; contradiction
  | succ n ih =>
    cases m
    · omega
    rename_i m
    replace hn := Nat.le_of_succ_le_succ hn
    intro i vs v h
    rw [call_succ] at h ⊢
    obtain ⟨f, hf, h⟩ := Option.bind_eq_some_iff.mp h
    exact Option.bind_eq_some_iff.mpr ⟨f, hf, runFun_mono (ih hn) hn h⟩

/-- Two budgets never give different results of the same call. -/
theorem call_unique {E : Funs} {n m i : Nat} {vs : List Int32} {v w : Int32}
    (h : call E n i vs = some v) (h' : call E m i vs = some w) : v = w :=
  Option.some.inj ((call_mono E (Nat.le_max_left n m) _ _ _ h).symm.trans
    (call_mono E (Nat.le_max_right n m) _ _ _ h'))

theorem runProgram_iff {n : Nat} {p : C.program} {r : Int32} :
    runProgram n p = some r ↔
      ∃ f, findMain p = some [f] ∧ runFun (call (functions p) n) n f [] = some r := by
  unfold runProgram
  constructor
  · intro h
    obtain ⟨fs, hf, h⟩ := Option.bind_eq_some_iff.mp h
    match fs with
    | [f] => exact ⟨f, hf, h⟩
    | [] | _ :: _ :: _ => contradiction
  · rintro ⟨f, hf, h⟩
    exact Option.bind_eq_some_iff.mpr ⟨_, hf, h⟩

theorem runProgram_mono {n m : Nat} (hn : n ≤ m) {p : C.program} {r : Int32}
    (h : runProgram n p = some r) : runProgram m p = some r := by
  obtain ⟨f, hf, h⟩ := runProgram_iff.mp h
  exact runProgram_iff.mpr ⟨f, hf, runFun_mono (call_mono _ hn) hn h⟩

theorem Returns.unique {p : C.program} {r s : Int32} (h : Returns p r) (h' : Returns p s) :
    r = s := by
  obtain ⟨n, hn⟩ := h
  obtain ⟨m, hm⟩ := h'
  exact Option.some.inj ((runProgram_mono (Nat.le_max_left n m) hn).symm.trans
    (runProgram_mono (Nat.le_max_right n m) hm))

theorem returns_iff {p : C.program} {r : Int32} :
    Returns p r ↔ ∃ k, ∀ n ≥ k, runProgram n p = some r :=
  ⟨fun ⟨n, h⟩ => ⟨n, fun _ hm => runProgram_mono hm h⟩, fun ⟨n, h⟩ => ⟨n, h n (Nat.le_refl _)⟩⟩

end LCC.Cparser.CSemantics.Calls
