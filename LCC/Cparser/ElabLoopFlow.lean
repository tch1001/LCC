/-
  Source stacks and target stores correspond at each kind of loop exit.
  The loop-body context is invariant because the checked grammar
  introduces its declarations before entering the iteration.
-/
import LCC.Cparser.ElabLoopCheck
import LCC.Cparser.TypedLoopSemantics

namespace LCC.Cparser.ElabProof.Loops

mutual
  theorem TypedStmt.stable {Γ s t Δ} (h : TypedStmt true Γ s t Δ) : Γ = Δ := by
    cases h with
    | ite _ yes _ no _ => exact yes.stable.trans no.stable
    | block body _ => rw [body.stable]; rfl
    | _ => rfl

  theorem TypedBlock.stable {Γ ss ts Δ} (h : TypedBlock true Γ ss ts Δ) : Γ = Δ := by
    cases h with
    | nil => rfl
    | cons first rest => exact first.stable.trans rest.stable
end

inductive Aligned (j : Bool) (Γ : Context) : Option Flow → Option CSemantics.Loops.Flow → Prop where
  | fail : Aligned j Γ none none
  | ret (v : Int32) : Aligned j Γ (some (.returned v)) (some (.returned v))
  | normal {ρ σ} : MatchStore Γ ρ σ → Aligned j Γ (some (.normal ρ)) (some (.normal σ))
  | broken {ρ σ} : j = true → MatchStore Γ ρ σ →
      Aligned j Γ (some (.broken ρ)) (some (.broken σ))
  | continued {ρ σ} : j = true → MatchStore Γ ρ σ →
      Aligned j Γ (some (.continued ρ)) (some (.continued σ))

theorem Aligned.lift {j Γ s t} (h : MatchOutcome Γ s t) :
    Aligned j Γ (s.map liftOutcome) (t.map CSemantics.Loops.liftOutcome) := by
  cases h with
  | fail => exact .fail
  | ret v => exact .ret v
  | normal env => exact .normal env

theorem Aligned.extend {j Γ Δ s t} (h : Aligned j Γ s t) (e : Extends Γ Δ) :
    Aligned j Δ s t := by
  cases h with
  | fail => exact .fail
  | ret v => exact .ret v
  | normal env => exact .normal (env.extend e)
  | broken eq env => exact .broken eq (env.extend e)
  | continued eq env => exact .continued eq (env.extend e)

theorem Aligned.closeScope {j Γ Δ s t ρ σ} (h : Aligned j Δ s t)
    (env : MatchStore Γ ρ σ) (bs : BlockScope Γ Δ) :
    Aligned j (Γ.close Δ) (close ρ s) t := by
  cases h with
  | fail => exact .fail
  | ret v => exact .ret v
  | normal m => rw [close, env.bindings.length]; exact .normal (m.close bs)
  | broken eq m => rw [close, env.bindings.length]; exact .broken eq (m.close bs)
  | continued eq m => rw [close, env.bindings.length]; exact .continued eq (m.close bs)

theorem Aligned.seq {j Γ Δ s t k k'} (h : Aligned j Γ s t)
    (invariant : j = true → Γ = Δ)
    (next : ∀ {ρ σ}, MatchStore Γ ρ σ → Aligned j Δ (k ρ) (k' σ)) :
    Aligned j Δ (s >>= fun x => sequence x k)
      (t >>= fun x => CSemantics.Loops.sequence x k') := by
  cases h with
  | fail => exact .fail
  | ret v => exact .ret v
  | normal env => exact next env
  | broken eq env => exact .broken eq (invariant eq ▸ env)
  | continued eq env => exact .continued eq (invariant eq ▸ env)

/-- Break exits normally. Continue and fallthrough share the back edge.
    Returning and failure do not evaluate its continuation. -/
theorem Aligned.repeat {j Γ s t k k'} (h : Aligned true Γ s t)
    (next : ∀ {ρ σ}, MatchStore Γ ρ σ → Aligned j Γ (k ρ) (k' σ)) :
    Aligned j Γ (s >>= fun x => repeatFrom x k)
      (t >>= fun x => CSemantics.Loops.repeatFrom x k') := by
  cases h with
  | fail => exact .fail
  | ret v => exact .ret v
  | normal env => exact next env
  | broken _ env => exact .normal env
  | continued _ env => exact next env

theorem test_eq {Γ : Context} {ρ σ a b} (h : IntExpr Γ.ids a b) (env : MatchStore Γ ρ σ) :
    test ρ a = CSemantics.Loops.test σ b := by
  rw [test, CSemantics.Loops.test, h.eval_eq env.agree]

theorem Test.eq {Γ : Context} {ρ σ a b} (h : Test Γ.ids a b) (env : MatchStore Γ ρ σ) :
    forTest ρ a = CSemantics.Loops.test σ b := by
  cases h with
  | always => rfl
  | expr typed => exact test_eq typed env

private theorem action_do (σ : CSemantics.Store) (t : C.exp) (k : C.location) :
    CSemantics.Loops.action σ (.mk (.Sdo t) k) = CSemantics.execExp σ t := by
  rw [CSemantics.Loops.action, CSemantics.evalStmt]
  cases CSemantics.execExp σ t <;> rfl

theorem Action.preserve {Γ : Context} {ρ σ a b} (h : Action Γ.ids a b) (env : MatchStore Γ ρ σ) :
    MatchOutcome Γ (Outcome.normal <$> action ρ a)
      (CSemantics.Outcome.normal <$> CSemantics.Loops.action σ b) := by
  cases h with
  | skip =>
      rw [action, CSemantics.Loops.action, CSemantics.evalStmt]
      exact .normal env
  | @pure _ t _ typed =>
      rw [action, action_do, (typed.discard ρ σ).1, (typed.discard ρ σ).2,
        typed.eval_eq env.agree]
      cases CSemantics.evalExp (CSemantics.read σ) t with
      | none => exact .fail
      | some v => exact .normal env
  | update effect =>
      rw [action, action_do]
      exact effect.lower.preserve env

theorem Action.bind {Γ : Context} {j ρ σ a b k k'} (h : Action Γ.ids a b)
    (env : MatchStore Γ ρ σ)
    (next : ∀ {ρ' σ'}, MatchStore Γ ρ' σ' → Aligned j Γ (k ρ') (k' σ')) :
    Aligned j Γ (action ρ a >>= k) (CSemantics.Loops.action σ b >>= k') := by
  have paired := h.preserve env
  cases hs : action ρ a <;> cases ht : CSemantics.Loops.action σ b <;>
    rw [hs, ht] at paired <;> cases paired
  · exact .fail
  · exact next (by assumption)

end LCC.Cparser.ElabProof.Loops
