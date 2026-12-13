/-
  The initializer runs once. Each normal iteration or continue runs the
  increment. Break and return bypass it. The two cases of the Csem
  initializer step depend on the *converted* initializer being Sskip.
-/
import LCC.Cfrontend.C2CLoopWhile

namespace LCC.Cfrontend.C2CProof.Direct.Loops
open Cparser CSemantics.Loops Csem Ctypes Csyntax Cop

variable {Γ : Scope} {a : C.exp} {x : expr} {s i j : C.stmt} {u v w : statement}
  {l li lj : C.location} {ρ σ : CSemantics.Store} {ge : genv} {e : env} {m : Mem}
  {n : Nat} {f : function} {o : Flow} {loc : C.location}

theorem action_eval (hi : LocalStmt Γ i v li) (hm : Live Γ ρ ge e m)
    (h : action ρ i = some σ) (hf : f.fn_return = type_int32s) :
    ∃ m', evalStmt ge f e m v = some (.normal m') ∧ Live Γ σ ge e m' := by
  unfold action at h
  cases he : CSemantics.evalStmt ρ i <;> rw [he] at h
  · contradiction
  rename_i z
  cases z
  · cases h
    obtain ⟨_, hv, hr⟩ := hi.eval hm he f hf
    cases hr with
    | normal hm' => exact ⟨_, hv, hm'⟩
  · contradiction

theorem for_iter [ExternalCalls] (ha : LocalExpr Γ a x) (hj : LocalStmt Γ j w lj)
    (hs : Compiled Γ s u l) (hm : Live Γ ρ ge e m)
    (he : run n ρ (.mk (.Sfor (.mk .Sskip loc) a j s) loc) = some o)
    (hf : f.fn_return = type_int32s) (k : cont) (r : Int32) (next : Next Γ ge f k e r o) :
    Exits ge r (.State f (.Sfor .Sskip x w u) k e m) := by
  induction n generalizing ρ m with
  | zero => contradiction
  | succ n ih =>
    have hinit : action ρ (.mk .Sskip loc) = some ρ := by
      unfold action
      rw [CSemantics.evalStmt]
      rfl
    rw [run, hinit] at he
    simp only [bind, Option.bind_some, Option.bind_eq_some_iff] at he
    obtain ⟨b, hb, he⟩ := he
    obtain ⟨z, hz, hbool⟩ := test_target ha hm hb
    refine Exits.of_statement (.step_for ..) ?_ (evalPure_exits hz ?_)
    · intro t q hq
      cases hq <;> simp_all
    cases b
    · cases he
      refine Exits.value (.step_for_false _ _ _ _ _ _ _ _ _ hbool) ?_ (next _ hm)
      intro t q hq
      cases hq <;> simp_all
    simp only [↓reduceIte, Option.bind_eq_some_iff] at he
    obtain ⟨o', ho', htail⟩ := he
    refine Exits.value (.step_for_true _ _ _ _ _ _ _ _ _ hbool) ?_
      (hs.exits hm ho' f hf (.Kfor3 x w u k) r ?_)
    · intro t q hq
      cases hq <;> simp_all
    have increment : ∀ {σ m'}, Live Γ σ ge e m' →
        (∃ τ, action σ j = some τ ∧
          run n τ (.mk (.Sfor (.mk .Sskip loc) a j s) loc) = some o) →
        Exits ge r (.State f w (.Kfor4 x w u k) e m') := by
      rintro σ m' hm' ⟨τ, hτ, hnext⟩
      obtain ⟨m'', heval, hm''⟩ := action_eval hj hm' hτ hf
      refine evalStmt_exits heval (Exits.of_statement (.step_skip_for4 ..) ?_ (ih hm'' hnext))
      intro t q hq
      cases hq <;> simp_all [is_call_cont]
    cases o' with
    | normal σ =>
      intro m' hm'
      refine Exits.of_statement (.step_skip_or_continue_for3 _ _ _ _ _ _ _ _ (.inl rfl)) ?_
        (increment hm' (Option.bind_eq_some_iff.mp htail))
      intro t q hq
      cases hq <;> simp_all [is_call_cont]
    | continued σ =>
      intro m' hm'
      refine Exits.of_statement (.step_skip_or_continue_for3 _ _ _ _ _ _ _ _ (.inr rfl)) ?_
        (increment hm' (Option.bind_eq_some_iff.mp htail))
      intro t q hq
      cases hq <;> simp_all
    | broken σ =>
      cases htail
      intro m' hm'
      refine Exits.of_statement (.step_break_for3 ..) ?_ (next _ hm')
      intro t q hq
      cases hq <;> simp_all
    | returned v => cases htail; exact next

theorem Compiled.forLoop (loc : C.location) (hi : LocalStmt Γ i v li)
    (ha : LocalExpr Γ a x) (hj : LocalStmt Γ j w lj) (hs : Compiled Γ s u l) :
    Compiled Γ (.mk (.Sfor i a j s) loc) (.Sfor v x w u) li := by
  constructor
  · intro env st d hn
    rw [C2C.convertStmt]
    change (do
      let x ← C2C.convertExpr env a
      let u ← C2C.convertStmt env s
      let w ← C2C.convertStmt env j
      let v ← C2C.convertStmt env i
      C2C.swrap (Ctyping.sfor v x w u)) { st with currentLocation := loc } d = _
    rw [bind_ok (ha.convert env _ d (hn.atLoc loc)),
      bind_ok (hs.convert env _ d (hn.atLoc loc)),
      bind_ok (hj.convert env _ d ((hn.atLoc loc).atLoc l)),
      bind_ok (hi.convert env _ d (((hn.atLoc loc).atLoc l).atLoc lj))]
    unfold Ctyping.sfor
    rw [ha.rval, ha.ty]
    rfl
  · intro _ n ρ ge e m o hm he f hf k r next
    cases n with
    | zero => contradiction
    | succ n =>
      rw [run] at he
      obtain ⟨σ, hσ, htail⟩ := Option.bind_eq_some_iff.mp he
      obtain ⟨m', heval, hm'⟩ := action_eval hi hm hσ hf
      have hiter : run (n+1) σ (.mk (.Sfor (.mk .Sskip loc) a j s) loc) = some o := by
        rw [run, action, CSemantics.evalStmt]
        exact htail
      have hexit := for_iter ha hj hs hm' hiter hf k r next
      by_cases hv : v = .Sskip
      · subst v
        rw [evalStmt] at heval
        cases heval
        exact hexit
      · refine Exits.of_statement (.step_for_start _ _ _ _ _ _ _ _ hv) ?_
          (evalStmt_exits heval (Exits.of_statement (.step_skip_seq ..) ?_ hexit))
        · intro t q hq
          cases hq <;> simp_all
        · intro t q hq
          cases hq <;> simp_all [is_call_cont]

end LCC.Cfrontend.C2CProof.Direct.Loops
