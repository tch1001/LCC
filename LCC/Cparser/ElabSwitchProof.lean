/-
  Correctness of Elab switch validation. Relate source and target
  instruction lists before selection, through matching/default search
  and while falling through labels up to break or return.
-/
import LCC.Cparser.ElabSwitch

namespace LCC.Cparser.ElabProof

inductive MatchOutcome (Γ : Context) : Option Outcome → Option CSemantics.Outcome → Prop where
  | fail : MatchOutcome Γ none none
  | ret (v : Int32) : MatchOutcome Γ (some (.returned v)) (some (.returned v))
  | normal {ρ σ} : MatchStore Γ ρ σ → MatchOutcome Γ (some (.normal ρ)) (some (.normal σ))

theorem IntExpr.discard {Γ s t} (h : IntExpr Γ s t) (ρ : SourceStore) (σ : CSemantics.Store) :
    evalComputation ρ s = (evalExpr (sourceEnv ρ) s >>= fun _ => some ρ) ∧
    CSemantics.execExp σ t = (CSemantics.evalExp (CSemantics.read σ) t >>= fun _ => some σ) := by
  cases h with
  | @unary op op' _ _ hu _ =>
      cases op <;> simp [unaryOp] at hu <;> subst op' <;> constructor <;> rfl
  | @binary op op' _ _ _ _ hu _ _ =>
      cases op <;> simp [binaryOp] at hu <;> subst op' <;> constructor <;> rfl
  | _ => constructor <;> rfl

theorem Assignment.preserve {Γ : Context} {ρ σ s t} (h : Assignment Γ.ids s t) (env : MatchStore Γ ρ σ) :
    MatchOutcome Γ (Outcome.normal <$> evalCore ρ s)
      (CSemantics.Outcome.normal <$> CSemantics.execCore σ t) := by
  cases h with
  | @mk _ _ _ e' bound he =>
      rw [evalCore, CSemantics.execCore, he.eval_eq env.agree]
      simp only [CSemantics.write, env.bindings.lookup bound, Option.isSome_some, ↓reduceIte]
      cases CSemantics.evalExp (CSemantics.read σ) e' with
      | none => exact .fail
      | some v => exact .normal (env.write bound v)

theorem MatchOutcome.bindNormal {Γ s t k k'}
    (h : MatchOutcome Γ (Outcome.normal <$> s) (CSemantics.Outcome.normal <$> t))
    (next : ∀ {ρ σ}, MatchStore Γ ρ σ → MatchOutcome Γ (k ρ) (k' σ)) :
    MatchOutcome Γ (s >>= k) (t >>= k') := by
  cases s <;> cases t <;> cases h
  · exact .fail
  · exact next (by assumption)

inductive ArmCode (Γ : Scope) : List ArmOp → List CSemantics.SwitchOp → Prop where
  | nil : ArmCode Γ [] []
  | label {ss ts n} : ArmCode Γ ss ts →
      ArmCode Γ (.label (I32.repr n) :: ss) (.caseOf n :: ts)
  | fallback {ss ts} : ArmCode Γ ss ts → ArmCode Γ (.fallback :: ss) (.fallback :: ts)
  | stop {ss ts} : ArmCode Γ ss ts → ArmCode Γ (.stop :: ss) (.stop :: ts)
  | ret {ss ts e e'} : IntExpr Γ e e' → ArmCode Γ ss ts →
      ArmCode Γ (.ret e :: ss) (.ret e' :: ts)
  | pure {ss ts e e'} : IntExpr Γ e e' → ArmCode Γ ss ts →
      ArmCode Γ (.effect e :: ss) (.effect e' :: ts)
  | update {ss ts e e'} : Update Γ e e' → ArmCode Γ ss ts →
      ArmCode Γ (.effect e :: ss) (.effect e' :: ts)

theorem ArmCode.append {Γ s t ss ts} (h : ArmCode Γ s t) (tail : ArmCode Γ ss ts) :
    ArmCode Γ (s ++ ss) (t ++ ts) := by
  induction h with
  | nil => exact tail
  | label _ ih => exact .label ih
  | fallback _ ih => exact .fallback ih
  | stop _ ih => exact .stop ih
  | ret he _ ih => exact .ret he ih
  | pure he _ ih => exact .pure he ih
  | update he _ ih => exact .update he ih

theorem ArmCode.default_eq {Γ s t} (h : ArmCode Γ s t) :
    ArmCode Γ (defaultArm s) (CSemantics.defaultTarget t) := by
  induction h <;> simp_all only [defaultArm, CSemantics.defaultTarget]
  exact .nil

theorem ArmCode.select {Γ s t ss ts} (h : ArmCode Γ s t) (v : Int32) (other : ArmCode Γ ss ts) :
    ArmCode Γ (selectArm v ss s) (CSemantics.selectTarget v ts t) := by
  induction h <;> simp_all only [selectArm, CSemantics.selectTarget]
  split <;> assumption

theorem ArmCode.run {Γ : Context} {s t ρ σ} (h : ArmCode Γ.ids s t) (env : MatchStore Γ ρ σ) :
    MatchOutcome Γ (runArm ρ s) (CSemantics.runArm σ t) := by
  induction h generalizing ρ σ with
  | nil | stop => exact .normal env
  | label _ ih | fallback _ ih => exact ih env
  | @ret _ _ _ e' he _ _ =>
      rw [runArm, CSemantics.runArm, he.eval_eq env.agree]
      cases CSemantics.evalExp (CSemantics.read σ) e' with
      | none => exact .fail
      | some v => exact .ret v
  | @pure _ _ _ e' he _ ih =>
      rw [runArm, CSemantics.runArm, (he.discard ρ σ).1, (he.discard ρ σ).2, he.eval_eq env.agree]
      cases CSemantics.evalExp (CSemantics.read σ) e' with
      | none => exact .fail
      | some _ => exact ih env
  | update hu _ ih =>
      rw [runArm, CSemantics.runArm]
      exact (hu.lower.preserve env).bindNormal (fun m => ih m)

def Linearized (Γ : Scope) (a : Option (List ArmOp)) (b : CSemantics.SwitchCode) : Prop :=
  ∃ s t, a = some s ∧ b = some t ∧ ArmCode Γ s t

mutual
  theorem TypedArm.linearize {Γ s t} (h : TypedArm Γ s t) :
      Linearized Γ (armOps s) (CSemantics.switchOps t) := by
    cases h with
    | skip =>
        rw [armOps, CSemantics.switchOps]
        exact ⟨_, _, rfl, rfl, .nil⟩
    | stop =>
        rw [armOps, CSemantics.switchOps]
        exact ⟨_, _, rfl, rfl, .stop .nil⟩
    | ret he =>
        rw [armOps, CSemantics.switchOps]
        exact ⟨_, _, rfl, rfl, .ret he .nil⟩
    | pure he =>
        rw [armOps, CSemantics.switchOps]
        exact ⟨_, _, rfl, rfl, .pure he .nil⟩
    | update hu =>
        rw [armOps, CSemantics.switchOps]
        exact ⟨_, _, rfl, rfl, .update hu .nil⟩
    | block hb =>
        rw [armOps, CSemantics.switchOps]
        exact hb.linearize
    | label _ val _ hs =>
        obtain ⟨ss, ts, a, b, hc⟩ := hs.linearize
        rw [armOps, CSemantics.switchOps, val, a, b]
        exact ⟨_, _, rfl, rfl, .label hc⟩
    | fallback hs =>
        obtain ⟨ss, ts, a, b, hc⟩ := hs.linearize
        rw [armOps, CSemantics.switchOps, a, b]
        exact ⟨_, _, rfl, rfl, .fallback hc⟩

  theorem TypedArms.linearize {Γ ss ts} (h : TypedArms Γ ss ts) :
      Linearized Γ (armsOps ss) (CSemantics.blockOps ts) := by
    cases h with
    | nil =>
        rw [armsOps, CSemantics.blockOps]
        exact ⟨_, _, rfl, rfl, .nil⟩
    | cons hs ht =>
        obtain ⟨_, _, a, b, hc⟩ := hs.linearize
        obtain ⟨_, _, c, d, hc'⟩ := ht.linearize
        rw [armsOps, CSemantics.blockOps, a, b, c, d]
        exact ⟨_, _, rfl, rfl, hc.append hc'⟩
end

theorem TypedArm.preserve {Γ : Context} {s t e e' ρ σ} (h : TypedArm Γ.ids s t) (he : IntExpr Γ.ids e e')
    (env : MatchStore Γ ρ σ) :
    MatchOutcome Γ (evalSwitch ρ e s) (CSemantics.evalSwitch σ e' t) := by
  obtain ⟨_, _, a, b, hc⟩ := h.linearize
  rw [evalSwitch, CSemantics.evalSwitch, he.eval_eq env.agree, a, b]
  cases CSemantics.evalExp (CSemantics.read σ) e' with
  | none => exact .fail
  | some v => exact (hc.select v hc.default_eq).run env

end LCC.Cparser.ElabProof
