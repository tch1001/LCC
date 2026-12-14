/-
  Statement preservation with repeated block entry. The induction
  remembers the initial environment of the enclosing block, independent
  of how many declarations are reached before a jump.
-/
import LCC.Cparser.ElabScopedFlow

namespace LCC.Cparser.ElabProof.Loops.Scoped

private def typedBlock (n : Nat) :=
  CSemantics.TypedLoops.blockWith (CSemantics.ScopedLoops.run n)

private theorem typedBlock_cons (n : Nat) (σ : CSemantics.Store) (t : C.stmt) (ts : List C.stmt) :
    typedBlock n σ (t :: ts) = (CSemantics.ScopedLoops.run n σ t >>= fun o =>
      CSemantics.Loops.sequence o (fun τ => typedBlock n τ ts)) := rfl

private theorem TypedBlock.preserveWith {j Δ names ss ts} (h : TypedBlock j Δ names ss ts)
    (n : Nat)
    (step : ∀ {j Γ s t ρ σ}, TypedStmt j Γ s t → MatchStore Γ ρ σ →
      Aligned j Γ (run n ρ s) (CSemantics.ScopedLoops.run n σ t))
    {Γ ρ σ υ τ} (before : MatchStore Γ ρ σ) (outer : Outer Γ Δ) (env : MatchStore Δ υ τ) :
    Aligned j Γ (close ρ (runBlock n υ ss))
      ((typedBlock n τ ts).map (CSemantics.ScopedLoops.leave σ)) := by
  induction ss generalizing Δ names ts υ τ with
  | nil =>
      cases h
      exact leaveAligned before outer (.normal env)
  | cons _ _ ih =>
      cases h with
      | cons first rest =>
          rw [runBlock_cons, typedBlock_cons]
          exact leaveSeq before outer (step first env) (fun m => ih rest outer m)
      | decl first rest =>
          rw [runBlock_cons, typedBlock_cons]
          exact leaveSeq before (outer.push _) (first.preserve env n j)
            (fun m => ih rest (outer.push _) m)

private theorem branch {j Γ} {x y : Option Bool} {a b c d}
    (same : x = y) (yes : Aligned j Γ a c) (no : Aligned j Γ b d) :
    Aligned j Γ (do if ← x then a else b) (do if ← y then c else d) := by
  subst y
  rcases x with _ | (_ | _)
  · exact .fail
  · exact no
  · exact yes

theorem TypedStmt.preserve {j Γ s t} (h : TypedStmt j Γ s t) (n : Nat)
    {ρ σ} (env : MatchStore Γ ρ σ) :
    Aligned j Γ (run n ρ s) (CSemantics.ScopedLoops.run n σ t) := by
  induction n generalizing j Γ s t ρ σ with
  | zero => exact .fail
  | succ n ih =>
    cases h with
    | skip => exact .lift (ElabProof.TypedStmt.preserve .skip env)
    | ret e => exact .lift (ElabProof.TypedStmt.preserve (.ret e) env)
    | computation a =>
        cases a with
        | pure e => exact .lift (ElabProof.TypedStmt.preserve (.pure e) env)
        | update u => exact .lift (ElabProof.TypedStmt.preserve (.update u) env)
    | breakLoop => exact .broken rfl env
    | cont => exact .continued rfl env
    | ite he yes no =>
        rw [run, CSemantics.ScopedLoops.run]
        exact branch (test_eq he env) (ih yes env) (ih no env)
    | block hb | forDecl hb =>
        exact hb.preserveWith n (fun h m => ih h m) env (.refl _) env
    | whileLoop he body =>
        rw [run, CSemantics.ScopedLoops.run]
        refine branch (test_eq he env) ?_ (.normal env)
        apply (ih body env).repeat
        intro ρ' σ' m
        exact ih (.whileLoop he body) m
    | doLoop he body =>
        rw [run, CSemantics.ScopedLoops.run]
        apply (ih body env).repeat
        intro ρ' σ' m
        exact branch (test_eq he m) (ih (.doLoop he body) m) (.normal m)
    | forLoop hi hc hj hb =>
        rw [run_for, CSemantics.ScopedLoops.run]
        apply hi.bind env
        intro ρ' σ' m
        refine branch (hc.eq m) ?_ (.normal m)
        apply (ih hb m).repeat
        intro τ τ' agree
        apply hj.bind agree
        intro x y mem
        exact ih (.forLoop (i := none) .skip hc hj hb) mem

theorem TypedBlock.preserve {j Γ ss ts} (h : TypedBlock j Γ [] ss ts) (n : Nat)
    {ρ σ} (env : MatchStore Γ ρ σ) :
    Aligned j Γ (close ρ (runBlock n ρ ss))
      ((CSemantics.TypedLoops.blockWith (CSemantics.ScopedLoops.run n) σ ts).map
        (CSemantics.ScopedLoops.leave σ)) :=
  h.preserveWith n (fun h m => h.preserve n m) env (.refl _) env

end LCC.Cparser.ElabProof.Loops.Scoped
