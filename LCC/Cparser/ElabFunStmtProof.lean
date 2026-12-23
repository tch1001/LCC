/-
  Checked statements have equal results at every budget, given that calls
  do. Stores match on every exit from a block or a loop.
-/
import LCC.Cparser.ElabFunExprProof

namespace LCC.Cparser.ElabProof.Functions

open Loops (Aligned close)
open Loops.Scoped (Outer leaveAligned leaveSeq)
open CSemantics.Calls (Sigs Oracle)

variable {Δ : Sigs} {call : Call} {φ : Oracle}

private def typedBlock (φ : Oracle) (n : Nat) :=
  CSemantics.TypedLoops.blockWith (CSemantics.Calls.run φ n)

private theorem typedBlock_cons (n : Nat) (σ : CSemantics.Store) (t : C.stmt)
    (ts : List C.stmt) : typedBlock φ n σ (t :: ts) =
      (CSemantics.Calls.run φ n σ t >>= fun o =>
        CSemantics.Loops.sequence o (fun τ => typedBlock φ n τ ts)) := rfl

private theorem typed_run_for (n : Nat) (σ : CSemantics.Store) (i a j b : _) (l : C.location) :
    CSemantics.Calls.run φ (n+1) σ (.mk (.Sfor i a j b) l) =
      (do let σ ← CSemantics.Calls.action φ σ i
          if ← CSemantics.Calls.test φ σ a then
            CSemantics.Loops.repeatFrom (← CSemantics.Calls.run φ n σ b) fun τ => do
              let τ' ← CSemantics.Calls.action φ τ j
              CSemantics.Calls.run φ n τ' (.mk (.Sfor (.mk .Sskip l) a j b) l)
          else return .normal σ) := rfl

private theorem TypedBlock.preserveWith (calls : Calls Δ call φ) {j Δc names ss ts}
    (h : TypedBlock Δ j Δc names ss ts) (n : Nat)
    (step : ∀ {j Γ s t ρ σ}, TypedStmt Δ j Γ s t → MatchStore Γ ρ σ →
      Aligned j Γ (run call n ρ s) (CSemantics.Calls.run φ n σ t))
    {Γ ρ σ υ τ} (before : MatchStore Γ ρ σ) (outer : Outer Γ Δc) (env : MatchStore Δc υ τ) :
    Aligned j Γ (close ρ (runBlock call n υ ss))
      ((typedBlock φ n τ ts).map (CSemantics.ScopedLoops.leave σ)) := by
  induction ss generalizing Δc names ts υ τ with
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
          exact leaveSeq before (outer.push _) (first.preserve calls env n j)
            (fun m => ih rest (outer.push _) m)

private theorem branch {j Γ} {x y : Option Bool} {a b c d}
    (same : x = y) (yes : Aligned j Γ a c) (no : Aligned j Γ b d) :
    Aligned j Γ (do if ← x then a else b) (do if ← y then c else d) := by
  subst y
  rcases x with _ | (_ | _)
  · exact .fail
  · exact no
  · exact yes

theorem TypedExpr.test_eq {Γ : Context} {ρ σ a b} (h : TypedExpr Δ Γ.ids a b)
    (calls : Calls Δ call φ) (env : MatchStore Γ ρ σ) :
    test call ρ a = CSemantics.Calls.test φ σ b := by
  rw [test, CSemantics.Calls.test, h.eval_eq calls (sees env)]

theorem TypedTest.eq {Γ : Context} {ρ σ a b} (h : TypedTest Δ Γ.ids a b)
    (calls : Calls Δ call φ) (env : MatchStore Γ ρ σ) :
    forTest call ρ a = CSemantics.Calls.test φ σ b := by
  cases h with
  | always => rw [CSemantics.Calls.test, CSemantics.Calls.evalExp]; rfl
  | expr typed => exact typed.test_eq calls env

theorem TypedAction.bind {Γ : Context} {j ρ σ a b k k'} (h : TypedAction Δ Γ.ids a b)
    (calls : Calls Δ call φ) (env : MatchStore Γ ρ σ)
    (next : ∀ {ρ' σ'}, MatchStore Γ ρ' σ' → Aligned j Γ (k ρ') (k' σ')) :
    Aligned j Γ (action call ρ a >>= k) (CSemantics.Calls.action φ σ b >>= k') := by
  have paired := h.preserve calls env
  cases hs : action call ρ a <;> cases ht : CSemantics.Calls.action φ σ b <;>
    rw [hs, ht] at paired <;> cases paired
  · exact .fail
  · exact next (by assumption)

private theorem lift {j Γ s t} (h : MatchOutcome Γ s t) :
    Aligned j Γ (Loops.liftOutcome <$> s) (CSemantics.Loops.liftOutcome <$> t) :=
  Aligned.lift h

theorem TypedStmt.preserve {j Γ s t} (h : TypedStmt Δ j Γ s t) (calls : Calls Δ call φ)
    (n : Nat) {ρ σ} (env : MatchStore Γ ρ σ) :
    Aligned j Γ (run call n ρ s) (CSemantics.Calls.run φ n σ t) := by
  induction n generalizing j Γ s t ρ σ with
  | zero => exact .fail
  | succ n ih =>
    cases h with
    | skip => exact .normal env
    | ret he =>
        rw [run, evalSimple, CSemantics.Calls.run, he.eval_eq calls (sees env)]
        cases CSemantics.Calls.evalExp φ (CSemantics.read σ) _ with
        | none => exact .fail
        | some v => exact .ret v
    | computation a =>
        have paired := a.preserve calls env
        cases a with
        | pure _ | update _ =>
            rw [run, evalSimple, CSemantics.Calls.run]
            change MatchOutcome Γ (Outcome.normal <$> evalComputation call ρ _)
              (CSemantics.Outcome.normal <$> CSemantics.Calls.execExp φ σ _) at paired
            cases hs : evalComputation call ρ _ <;> cases ht : CSemantics.Calls.execExp φ σ _ <;>
              rw [hs, ht] at paired <;> cases paired
            · exact .fail
            · exact .normal (by assumption)
    | breakLoop => exact .broken rfl env
    | cont => exact .continued rfl env
    | ite he yes no =>
        rw [run, CSemantics.Calls.run]
        exact branch (he.test_eq calls env) (ih yes env) (ih no env)
    | switch he _ arm => exact lift (arm.preserve he calls env)
    | block hb | forDecl hb =>
        exact hb.preserveWith calls n (fun h m => ih h m) env (.refl _) env
    | whileLoop he body =>
        rw [run, CSemantics.Calls.run]
        refine branch (he.test_eq calls env) ?_ (.normal env)
        apply (ih body env).repeat
        intro ρ' σ' m
        exact ih (.whileLoop he body) m
    | doLoop he body =>
        rw [run, CSemantics.Calls.run]
        apply (ih body env).repeat
        intro ρ' σ' m
        exact branch (he.test_eq calls m) (ih (.doLoop he body) m) (.normal m)
    | forLoop hi hc hj hb =>
        rw [run_for, typed_run_for]
        apply hi.bind calls env
        intro ρ' σ' m
        refine branch (hc.eq calls m) ?_ (.normal m)
        apply (ih hb m).repeat
        intro τ τ' agree
        apply hj.bind calls agree
        intro x y mem
        exact ih (.forLoop (i := none) .skip hc hj hb) mem

/-- The outer block of a function, entered with its parameters. -/
theorem TypedBlock.preserve {j Γ names ss ts} (h : TypedBlock Δ j Γ names ss ts)
    (calls : Calls Δ call φ) (n : Nat) {ρ σ} (env : MatchStore Γ ρ σ) :
    Aligned j Γ (close ρ (runBlock call n ρ ss))
      ((CSemantics.TypedLoops.blockWith (CSemantics.Calls.run φ n) σ ts).map
        (CSemantics.ScopedLoops.leave σ)) :=
  h.preserveWith calls n (fun h m => h.preserve calls n m) env (.refl _) env

end LCC.Cparser.ElabProof.Functions
