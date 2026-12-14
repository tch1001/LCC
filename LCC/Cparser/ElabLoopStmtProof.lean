/-
  Same-budget agreement for statements and blocks. The induction is on
  execution depth. Its step includes the re-entry of the entire loop.
-/
import LCC.Cparser.ElabLoopFlow

namespace LCC.Cparser.ElabProof.Loops

private theorem TypedBlock.preserveWith {j Γ ss ts Δ} (h : TypedBlock j Γ ss ts Δ) (n : Nat)
    (step : ∀ {j Γ s t Δ ρ σ}, TypedStmt j Γ s t Δ → MatchStore Γ ρ σ →
      Aligned j Δ (run n ρ s) (CSemantics.TypedLoops.run n σ t))
    {ρ σ} (env : MatchStore Γ ρ σ) :
    Aligned j Δ (runBlock n ρ ss) (CSemantics.TypedLoops.runBlock n σ ts) := by
  induction ss generalizing Γ ts ρ σ with
  | nil => cases h; exact .normal env
  | cons _ _ ih =>
    cases h with
    | cons a rest =>
      rw [runBlock_cons, CSemantics.TypedLoops.runBlock_cons]
      exact (step a env).seq (by intro eq; subst j; exact rest.stable)
        (fun m => ih rest m)

private theorem Aligned.branch {j Γ} {x y : Option Bool} {a b c d}
    (same : x = y) (yes : Aligned j Γ a c) (no : Aligned j Γ b d) :
    Aligned j Γ (do if ← x then a else b) (do if ← y then c else d) := by
  subst y
  rcases x with _ | (_ | _)
  · exact .fail
  · exact no
  · exact yes

theorem TypedStmt.preserve {j Γ s t Δ} (h : TypedStmt j Γ s t Δ) (n : Nat)
    {ρ σ} (env : MatchStore Γ ρ σ) :
    Aligned j Δ (run n ρ s) (CSemantics.TypedLoops.run n σ t) := by
  induction n generalizing j Γ s t Δ ρ σ with
  | zero => exact .fail
  | succ n ih =>
    cases h with
    | skip => exact .lift (ElabProof.TypedStmt.preserve .skip env)
    | ret e => exact .lift (ElabProof.TypedStmt.preserve (.ret e) env)
    | computation a =>
        cases a with
        | pure e => exact .lift (ElabProof.TypedStmt.preserve (.pure e) env)
        | update u => exact .lift (ElabProof.TypedStmt.preserve (.update u) env)
    | decl same fresh init =>
        exact .lift (ElabProof.TypedStmt.preserve (.decl same fresh init) env)
    | breakLoop => exact .broken rfl env
    | cont => exact .continued rfl env
    | ite he yes ea no eb =>
        rw [run, CSemantics.TypedLoops.run]
        exact .branch (test_eq he env) ((ih yes env).extend eb) (ih no (env.extend ea))
    | block hb bs => exact (hb.preserveWith n (fun h m => ih h m) env).closeScope env bs
    | forDecl hb bs => exact (hb.preserveWith n (fun h m => ih h m) env).closeScope env bs
    | whileLoop he body =>
        rw [run, CSemantics.TypedLoops.run]
        refine .branch (test_eq he env) ?_ (.normal env)
        apply (ih body env).repeat
        intro ρ' σ' m
        exact ih (.whileLoop he body) m
    | doLoop he body =>
        rw [run, CSemantics.TypedLoops.run]
        apply (ih body env).repeat
        intro ρ' σ' m
        exact .branch (test_eq he m) (ih (.doLoop he body) m) (.normal m)
    | forLoop hi hc hj hb =>
        rw [run_for, CSemantics.TypedLoops.run]
        apply hi.bind env
        intro ρ' σ' m
        refine .branch (hc.eq m) ?_ (.normal m)
        apply (ih hb m).repeat
        intro τ τ' agree
        apply hj.bind agree
        intro x y mem
        exact ih (.forLoop (i := none) .skip hc hj hb) mem

theorem TypedBlock.preserve {j Γ ss ts Δ} (h : TypedBlock j Γ ss ts Δ) (n : Nat)
    {ρ σ} (env : MatchStore Γ ρ σ) :
    Aligned j Δ (runBlock n ρ ss) (CSemantics.TypedLoops.runBlock n σ ts) :=
  h.preserveWith n (fun h env => h.preserve n env) env

end LCC.Cparser.ElabProof.Loops
