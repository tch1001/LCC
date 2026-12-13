/-
  The statement theorem relates both return and ordinary fall-through,
  preserving a name/stamp store invariant under assignment and declaration.
  Unsupported arithmetic (including division by zero) fails on both sides.
-/
import LCC.Cparser.ElabStmt
import LCC.Cparser.ElabSwitchProof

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

theorem MatchOutcome.seq {Γ Δ s t k k'} (h : MatchOutcome Γ s t)
    (next : ∀ {ρ σ}, MatchStore Γ ρ σ → MatchOutcome Δ (k ρ) (k' σ)) :
    MatchOutcome Δ (ElabProof.seq s k) (CSemantics.seq t k') := by
  cases h with
  | fail => exact .fail
  | ret v => exact .ret v
  | normal m => exact next m

theorem MatchOutcome.extend {Γ Δ s t} (h : MatchOutcome Γ s t) (e : Extends Γ Δ) :
    MatchOutcome Δ s t := by
  cases h with
  | fail => exact .fail
  | ret v => exact .ret v
  | normal m => exact .normal (m.extend e)

theorem MatchOutcome.close {Γ Δ ρ σ s t} (h : MatchOutcome Δ s t)
    (env : MatchStore Γ ρ σ) (bs : BlockScope Γ Δ) :
    MatchOutcome (Γ.close Δ) (exitScope ρ s) t := by
  cases h with
  | fail => exact .fail
  | ret v => exact .ret v
  | normal m =>
      rw [exitScope, env.bindings.length]
      exact .normal (m.close bs)

theorem TypedInit.preserve {Γ : Context} {ρ σ i init init' l m}
    (h : TypedInit (i :: Γ.ids) init init')
    (env : MatchStore Γ ρ σ) (fresh : Γ.next ≤ i.stamp) :
    MatchOutcome (Γ.push i)
      (Outcome.normal <$> evalDecl ρ
        (.DECDEF ([.SpecType .Tint], [.Init_name (.Name i.name .JUSTBASE [] m) init]) l))
      (CSemantics.Outcome.normal <$> CSemantics.declare σ (.mk .Storage_auto i intTy init')) := by
  have unused := env.unused _ fresh
  cases h with
  | uninitialized =>
      simp [evalDecl, evalName, CSemantics.declare, unused]
      exact .normal (env.declare i fresh none)
  | @single e e' he =>
      have eq := he.eval_eq (env.declare i fresh none).agree
      rw [env.read_fresh fresh] at eq
      simp [evalDecl, evalName, CSemantics.declare, unused, eq]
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
    | decl same fresh hi =>
        rw [evalStmt, CSemantics.evalStmt, same]
        exact hi.preserve env fresh
    | @ite _ _ _ _ e' _ _ _ _ _ _ he ht ea hf eb =>
        rw [evalStmt, CSemantics.evalStmt, he.eval_eq env.agree]
        cases CSemantics.evalExp (CSemantics.read σ) e' with
        | none => exact .fail
        | some v =>
            by_cases hv : v = I32.zero
            · simpa [hv] using hf.preserve (env.extend ea)
            · simpa [hv] using (ht.preserve env).extend eb
    | @ifOnly _ _ _ e' _ _ _ _ _ he ht ea =>
        rw [evalStmt, CSemantics.evalStmt, he.eval_eq env.agree]
        cases CSemantics.evalExp (CSemantics.read σ) e' with
        | none => exact .fail
        | some v =>
            by_cases hv : v = I32.zero
            · simp [hv, CSemantics.evalStmt]
              exact .normal (env.extend ea)
            · simpa [hv] using ht.preserve env
    | switch he _ hb =>
        rw [evalStmt, CSemantics.evalStmt]
        exact hb.preserve he env
    | block hb bs =>
        rw [evalStmt, CSemantics.evalStmt]
        have out := hb.preserve env
        rw [evalBlock_expand] at out
        exact out.close env bs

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
