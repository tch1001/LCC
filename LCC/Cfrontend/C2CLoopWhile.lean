/-
  Every successful finite evaluation of while or do-while is preserved
  for every evaluation order of the compiled body and test.
-/
import LCC.Cfrontend.C2CLoopStmt

namespace LCC.Cfrontend.C2CProof.Direct.Loops
open Cparser CSemantics.Loops Csem Ctypes Csyntax Cop

variable {Γ : Scope} {a : C.exp} {x : expr} {s : C.stmt} {u : statement}
  {l : C.location}

theorem Compiled.whileLoop (loc : C.location) (ha : LocalExpr Γ a x)
    (hs : Compiled Γ s u l) :
    Compiled Γ (.mk (.Swhile a s) loc) (.Swhile x u) l := by
  constructor
  · intro env st d hn
    rw [C2C.convertStmt]
    change (do
      let x ← C2C.convertExpr env a
      C2C.swrap (Ctyping.swhile x (← C2C.convertStmt env s)))
        { st with currentLocation := loc } d = _
    rw [bind_ok (ha.convert env _ d (hn.atLoc loc)),
      bind_ok (hs.convert env _ d (hn.atLoc loc))]
    unfold Ctyping.swhile
    rw [ha.rval, ha.ty]
    rfl
  · intro _ n ρ ge e m o hm he f hf k r next
    induction n generalizing ρ m with
    | zero => contradiction
    | succ n ih =>
      rw [run] at he
      simp only [bind, Option.bind_eq_some_iff] at he
      obtain ⟨b, hb, he⟩ := he
      obtain ⟨w, hw, hbool⟩ := test_target ha hm hb
      refine Exits.of_statement (.step_while ..) ?_ (evalPure_exits hw ?_)
      · intro t z hz
        cases hz <;> simp_all
      cases b
      · cases he
        refine Exits.value (.step_while_false _ _ _ _ _ _ _ _ hbool) ?_ (next _ hm)
        intro t z hz
        cases hz <;> simp_all
      simp only [↓reduceIte, Option.bind_eq_some_iff] at he
      obtain ⟨o', ho', htail⟩ := he
      refine Exits.value (.step_while_true _ _ _ _ _ _ _ _ hbool) ?_
        (hs.exits hm ho' f hf (.Kwhile2 x u k) r ?_)
      · intro t z hz
        cases hz <;> simp_all
      cases o' with
      | normal σ =>
        intro m' hm'
        refine Exits.of_statement (.step_skip_or_continue_while _ _ _ _ _ _ _ (.inl rfl)) ?_
          (ih hm' htail)
        intro t z hz
        cases hz <;> simp_all [is_call_cont]
      | continued σ =>
        intro m' hm'
        refine Exits.of_statement (.step_skip_or_continue_while _ _ _ _ _ _ _ (.inr rfl)) ?_
          (ih hm' htail)
        intro t z hz
        cases hz <;> simp_all
      | broken σ =>
        cases htail
        intro m' hm'
        refine Exits.of_statement (.step_break_while ..) ?_ (next _ hm')
        intro t z hz
        cases hz <;> simp_all
      | returned v => cases htail; exact next

theorem Compiled.doLoop (loc : C.location) (ha : LocalExpr Γ a x)
    (hs : Compiled Γ s u l) :
    Compiled Γ (.mk (.Sdowhile s a) loc) (.Sdowhile x u) l := by
  constructor
  · intro env st d hn
    rw [C2C.convertStmt]
    change (do
      let x ← C2C.convertExpr env a
      C2C.swrap (Ctyping.sdowhile x (← C2C.convertStmt env s)))
        { st with currentLocation := loc } d = _
    rw [bind_ok (ha.convert env _ d (hn.atLoc loc)),
      bind_ok (hs.convert env _ d (hn.atLoc loc))]
    unfold Ctyping.sdowhile
    rw [ha.rval, ha.ty]
    rfl
  · intro _ n ρ ge e m o hm he f hf k r next
    induction n generalizing ρ m with
    | zero => contradiction
    | succ n ih =>
      rw [run] at he
      simp only [bind, Option.bind_eq_some_iff] at he
      obtain ⟨o', ho', htail⟩ := he
      refine Exits.of_statement (.step_dowhile ..) ?_
        (hs.exits hm ho' f hf (.Kdowhile1 x u k) r ?_)
      · intro t z hz
        cases hz <;> simp_all
      have check : ∀ {σ m'}, Live Γ σ ge e m' →
          (∃ b, test σ a = some b ∧
            (if b then run n σ (.mk (.Sdowhile s a) loc) else some (.normal σ)) = some o) →
          Exits ge r (.ExprState f x (.Kdowhile2 x u k) e m') := by
        rintro σ m' hm' ⟨b, hb, he⟩
        obtain ⟨w, hw, hbool⟩ := test_target ha hm' hb
        refine evalPure_exits hw ?_
        cases b
        · cases he
          refine Exits.value (.step_dowhile_false _ _ _ _ _ _ _ _ hbool) ?_ (next _ hm')
          intro t z hz
          cases hz <;> simp_all
        · refine Exits.value (.step_dowhile_true _ _ _ _ _ _ _ _ hbool) ?_ (ih hm' he)
          intro t z hz
          cases hz <;> simp_all
      cases o' with
      | normal σ =>
        intro m' hm'
        refine Exits.of_statement (.step_skip_or_continue_dowhile _ _ _ _ _ _ _ (.inl rfl)) ?_
          (check hm' (Option.bind_eq_some_iff.mp htail))
        intro t z hz
        cases hz <;> simp_all [is_call_cont]
      | continued σ =>
        intro m' hm'
        refine Exits.of_statement (.step_skip_or_continue_dowhile _ _ _ _ _ _ _ (.inr rfl)) ?_
          (check hm' (Option.bind_eq_some_iff.mp htail))
        intro t z hz
        cases hz <;> simp_all
      | broken σ =>
        cases htail
        intro m' hm'
        refine Exits.of_statement (.step_break_dowhile ..) ?_ (next _ hm')
        intro t z hz
        cases hz <;> simp_all
      | returned v => cases htail; exact next

end LCC.Cfrontend.C2CProof.Direct.Loops
