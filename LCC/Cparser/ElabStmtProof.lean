/-
  The statement theorem relates both return and ordinary fall-through,
  preserving a name/stamp store invariant under assignment and declaration.
  Unsupported arithmetic (including division by zero) fails on both sides.
-/
import LCC.Cparser.ElabStmt

namespace LCC.Cparser.ElabProof

private theorem evalBlock_names (l : loc) (ns : List init_name) (ss : List statement)
    (ρ : SourceStore) : evalBlock ρ (ns.map (singletonDecl l) ++ ss) =
      (ns.foldlM evalName ρ >>= fun σ => evalBlock σ ss) := by
  induction ns generalizing ρ with
  | nil => rfl
  | cons n ns ih =>
      simp only [List.map_cons, List.cons_append, evalBlock, singletonDecl,
        evalStmt, evalDecl, List.foldlM_cons, List.foldlM_nil]
      cases evalName ρ n with
      | none => rfl
      | some σ => exact ih σ

theorem evalBlock_expand (ss : List statement) (ρ : SourceStore) :
    evalBlock ρ (expandDecls ss) = evalBlock ρ ss := by
  induction ss generalizing ρ with
  | nil => rfl
  | cons s ss ih =>
      rw [expandDecls.eq_def]
      split <;> rename_i he <;> cases he
      · rw [evalBlock_names, evalBlock, evalStmt, evalDecl]
        simp only [ih]
        cases List.foldlM evalName ρ _ <;> rfl
      · rw [evalBlock, evalBlock]
        simp only [ih]

inductive MatchOutcome (Γ : Scope) : Option Outcome → Option CSemantics.Outcome → Prop where
  | fail : MatchOutcome Γ none none
  | ret (v : Int32) : MatchOutcome Γ (some (.returned v)) (some (.returned v))
  | normal {ρ σ} : MatchStore Γ ρ σ → MatchOutcome Γ (some (.normal ρ)) (some (.normal σ))

theorem MatchOutcome.seq {Γ Δ s t k k'} (h : MatchOutcome Γ s t)
    (next : ∀ {ρ σ}, MatchStore Γ ρ σ → MatchOutcome Δ (k ρ) (k' σ)) :
    MatchOutcome Δ (ElabProof.seq s k) (CSemantics.seq t k') := by
  cases h with
  | fail => exact .fail
  | ret v => exact .ret v
  | normal m => exact next m

theorem IntExpr.discard {Γ s t} (h : IntExpr Γ s t) (ρ : SourceStore) (σ : CSemantics.Store) :
    evalComputation ρ s = (evalExpr ρ s >>= fun _ => some ρ) ∧
    CSemantics.execExp σ t = (CSemantics.evalExp (CSemantics.read σ) t >>= fun _ => some σ) := by
  cases h with
  | @unary op op' _ _ hu _ =>
      cases op <;> simp [unaryOp] at hu <;> subst op' <;> constructor <;> rfl
  | @binary op op' _ _ _ _ hu _ _ =>
      cases op <;> simp [binaryOp] at hu <;> subst op' <;> constructor <;> rfl
  | _ => constructor <;> rfl

theorem Assignment.preserve {Γ ρ σ s t} (h : Assignment Γ s t) (env : MatchStore Γ ρ σ) :
    MatchOutcome Γ (Outcome.normal <$> evalCore ρ s)
      (CSemantics.Outcome.normal <$> CSemantics.execCore σ t) := by
  cases h with
  | @mk _ _ _ e' bound he =>
      rw [evalCore, CSemantics.execCore, he.eval_eq env.agree]
      simp only [CSemantics.write, env.binding _ _ bound, Option.isSome_some, ↓reduceIte]
      cases CSemantics.evalExp (CSemantics.read σ) e' with
      | none => exact .fail
      | some v => exact .normal (env.write bound v)

theorem TypedInit.preserve {Γ ρ σ i init init' l m} (h : TypedInit Γ init init')
    (env : MatchStore Γ ρ σ) (fresh : Fresh Γ i.stamp) :
    MatchOutcome (i :: Γ)
      (Outcome.normal <$> evalDecl ρ
        (.DECDEF ([.SpecType .Tint], [.Init_name (.Name i.name .JUSTBASE [] m) init]) l))
      (CSemantics.Outcome.normal <$> CSemantics.declare σ (.mk .Storage_auto i intTy init')) := by
  have unused := env.unused _ fresh
  cases h with
  | uninitialized =>
      simp [evalDecl, evalName, CSemantics.declare, unused]
      exact .normal (env.declare i fresh none)
  | @single e e' he =>
      simp [evalDecl, evalName, CSemantics.declare, unused, he.eval_eq env.agree]
      cases CSemantics.evalExp (CSemantics.read σ) e' with
      | none => exact .fail
      | some v => exact .normal (env.declare i fresh (some v))

mutual
  theorem TypedStmt.preserve {Γ s t Δ} (h : TypedStmt Γ s t Δ)
      {ρ σ} (env : MatchStore Γ ρ σ) : MatchOutcome Δ (evalStmt ρ s) (CSemantics.evalStmt σ t) := by
    cases h with
    | skip =>
        rw [evalStmt, CSemantics.evalStmt]
        exact .normal env
    | @ret _ _ e' _ _ he =>
        rw [evalStmt, CSemantics.evalStmt, he.eval_eq env.agree]
        cases CSemantics.evalExp (CSemantics.read σ) e' with
        | none => exact .fail
        | some v => exact .ret v
    | @pure _ _ e' _ _ he =>
        rw [evalStmt, CSemantics.evalStmt, (he.discard ρ σ).1, (he.discard ρ σ).2, he.eval_eq env.agree]
        cases CSemantics.evalExp (CSemantics.read σ) e' with
        | none => exact .fail
        | some _ => exact .normal env
    | update hu =>
        rw [evalStmt, CSemantics.evalStmt]
        exact hu.lower.preserve env
    | decl same _ fresh hi =>
        rw [evalStmt, CSemantics.evalStmt, same]
        exact hi.preserve env fresh
    | @ite _ _ e' _ _ _ _ _ _ he ht hf =>
        rw [evalStmt, CSemantics.evalStmt, he.eval_eq env.agree]
        cases CSemantics.evalExp (CSemantics.read σ) e' with
        | none => exact .fail
        | some v =>
            by_cases hv : v = I32.zero
            · simpa [hv] using hf.preserve env
            · simpa [hv] using ht.preserve env
    | @ifOnly _ _ e' _ _ _ _ _ he ht =>
        rw [evalStmt, CSemantics.evalStmt, he.eval_eq env.agree]
        cases CSemantics.evalExp (CSemantics.read σ) e' with
        | none => exact .fail
        | some v =>
            by_cases hv : v = I32.zero
            · simp [hv, CSemantics.evalStmt]
              exact .normal env
            · simpa [hv] using ht.preserve env
    | block hb =>
        rw [evalStmt, CSemantics.evalStmt]
        exact hb.preserve env

  theorem TypedBlock.preserve {Γ ss ts Δ} (h : TypedBlock Γ ss ts Δ)
      {ρ σ} (env : MatchStore Γ ρ σ) :
      MatchOutcome Δ (evalBlock ρ ss) (CSemantics.evalBlock σ ts) := by
    cases h with
    | nil =>
        rw [evalBlock, CSemantics.evalBlock]
        exact .normal env
    | cons hs hss =>
        rw [evalBlock, CSemantics.evalBlock]
        exact (hs.preserve env).seq (fun m => hss.preserve m)
end

end LCC.Cparser.ElabProof
