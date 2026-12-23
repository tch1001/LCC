/-
  Expressions, assignments, declarations and switch bodies with calls have
  equal results in Cabs and in the typed tree. The proof takes the two
  call functions as given and needs them to agree on callable functions.
-/
import LCC.Cparser.ElabFunCheck
import LCC.Cparser.ElabScopedFlow

namespace LCC.Cparser.ElabProof.Functions

open CSemantics.Calls (Sigs Oracle)

/-- Both languages give the same result to every call that type checks.
    This covers calls without a result as well. -/
def Calls (Δ : Sigs) (call : Call) (φ : Oracle) : Prop :=
  ∀ x g k, callee Δ x = some (g, k) → ∀ vs, call x vs = φ g.stamp vs

theorem _root_.LCC.Cparser.ElabProof.Bindings.hidden {σ Γ ρ} (h : Bindings σ Γ ρ) {x}
    (free : resolve Γ x = none) : ρ.lookup x = none := by
  induction h with
  | nil => rfl
  | @cons Γ ρ i v _ _ ih =>
      by_cases hx : i.name = x
      · simp [resolve, hx] at free
      · have ht : resolve Γ x = none := by simpa [resolve, hx] using free
        rw [List.lookup_cons, beq_eq_false_iff_ne.mpr (Ne.symm hx)]
        exact ih ht

theorem _root_.LCC.Cparser.ElabProof.Bindings.declared {σ Γ ρ} (h : Bindings σ Γ ρ) {x i}
    (bound : resolve Γ x = some i) : (ρ.lookup x).isSome := by
  induction h with
  | nil => simp [resolve] at bound
  | @cons Γ ρ j v _ _ ih =>
      by_cases hx : j.name = x
      · simp [hx]
      · have ht : resolve Γ x = some i := by simpa [resolve, hx] using bound
        rw [List.lookup_cons, beq_eq_false_iff_ne.mpr (Ne.symm hx)]
        exact ih ht

variable {Δ : Sigs} {call : Call} {φ : Oracle}

/-- What an expression can observe: names in scope, and no more. -/
structure Sees (Γ : Scope) (ρ : SourceStore) (σ : Nat → Option Int32) : Prop where
  values : Agree Γ (sourceEnv ρ) σ
  hidden : ∀ x, resolve Γ x = none → ρ.lookup x = none

theorem sees {Γ : Context} {ρ σ} (env : MatchStore Γ ρ σ) :
    Sees Γ.ids ρ (CSemantics.read σ) := ⟨env.agree, fun _ => env.bindings.hidden⟩

mutual
  theorem TypedExpr.eval_eq {Γ e t ρ σ} (h : TypedExpr Δ Γ e t) (calls : Calls Δ call φ)
      (env : Sees Γ ρ σ) : evalExpr call ρ e = CSemantics.Calls.evalExp φ σ t := by
    cases h with
    | const h => simp [evalExpr, CSemantics.Calls.evalExp, h]
    | var h => simpa [evalExpr, CSemantics.Calls.evalExp] using env.values _ _ h
    | unary op ha =>
        simp [evalExpr, CSemantics.Calls.evalExp, ha.eval_eq calls env, unary_preserved op]
    | binary op ha hb =>
        simp [evalExpr, CSemantics.Calls.evalExp, ha.eval_eq calls env, hb.eval_eq calls env,
          binary_preserved op]
    | cond hc ha hb =>
        simp [evalExpr, CSemantics.Calls.evalExp, hc.eval_eq calls env, ha.eval_eq calls env,
          hb.eval_eq calls env]
    | cast ha => simpa [evalExpr, CSemantics.Calls.evalExp] using ha.eval_eq calls env
    | call free known _ _ hs =>
        have eq := hs.eval_eq calls env
        simp only [evalExpr, env.hidden _ free, Option.isSome_none, Bool.false_eq_true,
          ↓reduceIte, CSemantics.Calls.evalExp, eq]
        exact bind_congr fun vs => calls _ _ _ known vs

  theorem TypedArgs.eval_eq {Γ es ts ρ σ} (h : TypedArgs Δ Γ es ts) (calls : Calls Δ call φ)
      (env : Sees Γ ρ σ) : evalArgs call ρ es = CSemantics.Calls.evalArgs φ σ ts := by
    cases h with
    | nil => rw [evalArgs, CSemantics.Calls.evalArgs]
    | cons h hs =>
        rw [evalArgs, CSemantics.Calls.evalArgs, h.eval_eq calls env, hs.eval_eq calls env]
end

/-- A compound assignment or a step, in the form used to evaluate it. -/
inductive TypedAssignment (Δ : Sigs) (Γ : Scope) : expression → C.exp → Prop where
  | mk {x i e e'} : resolve Γ x = some i → TypedExpr Δ Γ e e' →
      TypedAssignment Δ Γ (.BINARY .ASSIGN (.VARIABLE x) e)
        (.mk (.EBinop .Oassign (.mk (.EVar i) intTy) e' intTy) intTy)

theorem TypedUpdate.lower {Γ s t} (h : TypedUpdate Δ Γ s t) :
    TypedAssignment Δ Γ (lowerComputation s) (CSemantics.lowerEffect t) := by
  cases h with
  | @assignment op op' _ _ _ _ hop bound he =>
      cases op <;> simp [updateOp] at hop <;> subst op'
      all_goals first
        | exact .mk bound he
        | exact .mk bound (.binary rfl (.var bound) he)
  | @step op op' _ _ hop bound =>
      cases op <;> simp [stepOp] at hop <;> subst op'
      all_goals exact .mk bound (.binary rfl (.var bound) (.const (by decide)))

theorem TypedExpr.discard {Γ s t} (h : TypedExpr Δ Γ s t) (ρ : SourceStore)
    (σ : CSemantics.Store) :
    evalComputation call ρ s = (evalExpr call ρ s >>= fun _ => some ρ) ∧
    CSemantics.Calls.execExp φ σ t =
      (CSemantics.Calls.evalExp φ (CSemantics.read σ) t >>= fun _ => some σ) := by
  cases h with
  | @unary op op' _ _ hu _ =>
      cases op <;> simp [unaryOp] at hu <;> subst op' <;> constructor <;> rfl
  | @binary op op' _ _ _ _ hu _ _ =>
      cases op <;> simp [binaryOp] at hu <;> subst op' <;> constructor <;> rfl
  | _ => constructor <;> rfl

theorem TypedAssignment.preserve {Γ : Context} {ρ σ s t} (h : TypedAssignment Δ Γ.ids s t)
    (calls : Calls Δ call φ) (env : MatchStore Γ ρ σ) :
    MatchOutcome Γ (Outcome.normal <$> evalCore call ρ s)
      (CSemantics.Outcome.normal <$> CSemantics.Calls.execCore φ σ t) := by
  cases h with
  | @mk _ _ _ e' bound he =>
      rw [evalCore, CSemantics.Calls.execCore, he.eval_eq calls (sees env)]
      simp only [CSemantics.write, env.bindings.lookup bound, Option.isSome_some, ↓reduceIte,
        env.bindings.declared bound]
      cases CSemantics.Calls.evalExp φ (CSemantics.read σ) e' with
      | none => exact .fail
      | some v => exact .normal (env.write bound v)

theorem TypedAction.preserve {Γ : Context} {ρ σ a b} (h : TypedAction Δ Γ.ids a b)
    (calls : Calls Δ call φ) (env : MatchStore Γ ρ σ) :
    MatchOutcome Γ (Outcome.normal <$> action call ρ a)
      (CSemantics.Outcome.normal <$> CSemantics.Calls.action φ σ b) := by
  cases h with
  | skip => exact .normal env
  | @pure _ t _ typed =>
      rw [action, CSemantics.Calls.action, (typed.discard (call := call) (φ := φ) ρ σ).1,
        (typed.discard (call := call) (φ := φ) ρ σ).2, typed.eval_eq calls (sees env)]
      cases CSemantics.Calls.evalExp φ (CSemantics.read σ) t with
      | none => exact .fail
      | some v => exact .normal env
  | update effect => exact effect.lower.preserve calls env

theorem Declaration.preserve {Γ names s t i} (h : Declaration Δ Γ names s t i)
    (calls : Calls Δ call φ) {ρ σ} (env : MatchStore Γ ρ σ) (n : Nat) (j : Bool) :
    Loops.Aligned j (Γ.push i) (run call n ρ s) (CSemantics.Calls.run φ n σ t) := by
  cases n with
  | zero => exact .fail
  | succ n =>
    cases h with
    | @localInt x i init init' l k m _ same fresh typed =>
      subst x
      have free := env.unused _ fresh
      cases typed with
      | uninitialized =>
          simp only [run, evalSimple, evalDecl, List.foldlM_cons, List.foldlM_nil, evalName,
            CSemantics.Calls.run, CSemantics.Calls.declare, free, guard]
          exact .normal (env.declare i fresh none)
      | @single e e' he =>
          have seen : Sees (i :: Γ.ids) ((i.name, none) :: ρ) (CSemantics.read σ) := by
            rw [← env.read_fresh fresh]
            exact sees (env.declare i fresh none)
          have eq := he.eval_eq calls seen
          simp only [run, evalSimple, evalDecl, List.foldlM_cons, List.foldlM_nil, evalName,
            CSemantics.Calls.run, CSemantics.Calls.declare, free, guard, eq]
          cases CSemantics.Calls.evalExp φ (CSemantics.read σ) e' with
          | none => exact .fail
          | some v => exact .normal (env.declare i fresh (some v))

/-! ## Switch bodies -/

inductive ArmCode (Δ : Sigs) (Γ : Scope) : List ArmOp → List CSemantics.SwitchOp → Prop where
  | nil : ArmCode Δ Γ [] []
  | label {ss ts n} : ArmCode Δ Γ ss ts →
      ArmCode Δ Γ (.label (I32.repr n) :: ss) (.caseOf n :: ts)
  | fallback {ss ts} : ArmCode Δ Γ ss ts → ArmCode Δ Γ (.fallback :: ss) (.fallback :: ts)
  | stop {ss ts} : ArmCode Δ Γ ss ts → ArmCode Δ Γ (.stop :: ss) (.stop :: ts)
  | ret {ss ts e e'} : TypedExpr Δ Γ e e' → ArmCode Δ Γ ss ts →
      ArmCode Δ Γ (.ret e :: ss) (.ret e' :: ts)
  | effect {ss ts e e' k} : TypedAction Δ Γ (some e) (.mk (.Sdo e') k) → ArmCode Δ Γ ss ts →
      ArmCode Δ Γ (.effect e :: ss) (.effect e' :: ts)

theorem ArmCode.append {Γ s t ss ts} (h : ArmCode Δ Γ s t) (tail : ArmCode Δ Γ ss ts) :
    ArmCode Δ Γ (s ++ ss) (t ++ ts) := by
  induction h with
  | nil => exact tail
  | label _ ih => exact .label ih
  | fallback _ ih => exact .fallback ih
  | stop _ ih => exact .stop ih
  | ret he _ ih => exact .ret he ih
  | effect he _ ih => exact .effect he ih

theorem ArmCode.default_eq {Γ s t} (h : ArmCode Δ Γ s t) :
    ArmCode Δ Γ (defaultArm s) (CSemantics.defaultTarget t) := by
  induction h <;> simp_all only [defaultArm, CSemantics.defaultTarget]
  exact .nil

theorem ArmCode.select {Γ s t ss ts} (h : ArmCode Δ Γ s t) (v : Int32)
    (other : ArmCode Δ Γ ss ts) :
    ArmCode Δ Γ (selectArm v ss s) (CSemantics.selectTarget v ts t) := by
  induction h <;> simp_all only [selectArm, CSemantics.selectTarget]
  split <;> assumption

theorem ArmCode.run {Γ : Context} {s t ρ σ} (h : ArmCode Δ Γ.ids s t)
    (calls : Calls Δ call φ) (env : MatchStore Γ ρ σ) :
    MatchOutcome Γ (runArm call ρ s) (CSemantics.Calls.runArm φ σ t) := by
  induction h generalizing ρ σ with
  | nil | stop => exact .normal env
  | label _ ih | fallback _ ih => exact ih env
  | @ret _ _ _ e' he _ _ =>
      rw [runArm, CSemantics.Calls.runArm, he.eval_eq calls (sees env)]
      cases CSemantics.Calls.evalExp φ (CSemantics.read σ) e' with
      | none => exact .fail
      | some v => exact .ret v
  | effect he _ ih =>
      rw [runArm, CSemantics.Calls.runArm]
      exact (he.preserve calls env).bindNormal (fun m => ih m)

def Linearized (Δ : Sigs) (Γ : Scope) (a : Option (List ArmOp))
    (b : CSemantics.SwitchCode) : Prop :=
  ∃ s t, a = some s ∧ b = some t ∧ ArmCode Δ Γ s t

mutual
  theorem TypedArm.linearize {Γ s t} (h : TypedArm Δ Γ s t) :
      Linearized Δ Γ (armOps s) (CSemantics.switchOps t) := by
    cases h with
    | skip => rw [armOps, CSemantics.switchOps]; exact ⟨_, _, rfl, rfl, .nil⟩
    | stop => rw [armOps, CSemantics.switchOps]; exact ⟨_, _, rfl, rfl, .stop .nil⟩
    | ret he => rw [armOps, CSemantics.switchOps]; exact ⟨_, _, rfl, rfl, .ret he .nil⟩
    | computation he =>
        cases he with
        | pure he =>
            rw [armOps, CSemantics.switchOps]
            exact ⟨_, _, rfl, rfl, .effect (k := default) (.pure he) .nil⟩
        | update he =>
            rw [armOps, CSemantics.switchOps]
            exact ⟨_, _, rfl, rfl, .effect (k := default) (.update he) .nil⟩
    | block hb => rw [armOps, CSemantics.switchOps]; exact hb.linearize
    | label _ val _ hs =>
        obtain ⟨ss, ts, a, b, hc⟩ := hs.linearize
        rw [armOps, CSemantics.switchOps, val, a, b]
        exact ⟨_, _, rfl, rfl, .label hc⟩
    | fallback hs =>
        obtain ⟨ss, ts, a, b, hc⟩ := hs.linearize
        rw [armOps, CSemantics.switchOps, a, b]
        exact ⟨_, _, rfl, rfl, .fallback hc⟩

  theorem TypedArms.linearize {Γ ss ts} (h : TypedArms Δ Γ ss ts) :
      Linearized Δ Γ (armsOps ss) (CSemantics.blockOps ts) := by
    cases h with
    | nil => rw [armsOps, CSemantics.blockOps]; exact ⟨_, _, rfl, rfl, .nil⟩
    | cons hs ht =>
        obtain ⟨_, _, a, b, hc⟩ := hs.linearize
        obtain ⟨_, _, c, d, hc'⟩ := ht.linearize
        rw [armsOps, CSemantics.blockOps, a, b, c, d]
        exact ⟨_, _, rfl, rfl, hc.append hc'⟩
end

theorem TypedArm.preserve {Γ : Context} {s t e e' ρ σ} (h : TypedArm Δ Γ.ids s t)
    (he : TypedExpr Δ Γ.ids e e') (calls : Calls Δ call φ) (env : MatchStore Γ ρ σ) :
    MatchOutcome Γ (evalSwitch call ρ e s) (CSemantics.Calls.evalSwitch φ σ e' t) := by
  obtain ⟨_, _, a, b, hc⟩ := h.linearize
  rw [evalSwitch, CSemantics.Calls.evalSwitch, he.eval_eq calls (sees env), a, b]
  cases CSemantics.Calls.evalExp φ (CSemantics.read σ) e' with
  | none => exact .fail
  | some v => exact (hc.select v hc.default_eq).run calls env

end LCC.Cparser.ElabProof.Functions
