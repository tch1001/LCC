/-
  Loops whose tests, clauses and bodies contain calls. As for programs
  without calls, the proofs follow the finite typed evaluation.
-/
import LCC.Cfrontend.C2CCallSwitch

namespace LCC.Cfrontend.C2CProof.Calls
open Cparser Cparser.CSemantics Ctypes Csyntax Cop Csem Direct C2C.Proof
open Cparser.CSemantics.Loops (Flow liftOutcome)
open Cparser.CSemantics.Calls hiding intTy

variable {Γ Φ : Scope} {S : Sigs} {a : C.exp} {x : expr} {s i j : C.stmt} {u v w : statement}

theorem CallStmt.whileLoop (loc : C.location) (ha : CallExpr Γ Φ S a x)
    (hs : CallStmt Γ Φ S s u) : CallStmt Γ Φ S (.mk (.Swhile a s) loc) (.Swhile x u) := by
  refine ⟨fun env => .stmt loc (c := do
      let x ← C2C.convertExpr env a
      C2C.swrap (Ctyping.swhile x (← C2C.convertStmt env s)))
    (fun st d => by rw [C2C.convertStmt]; rfl)
    (.bind (ha.convert env) (.bind (hs.convert env) (.neutral fun st d _ => ?_))), ?_⟩
  · unfold Ctyping.swhile
    rw [ha.rval, ha.ty]
    rfl
  · intro _ φ n ρ ge e R m₀ m o hw h he f hf k r next
    induction n generalizing ρ m with
    | zero => contradiction
    | succ n ih =>
      rw [Calls.run] at he
      simp only [bind, Option.bind_eq_some_iff] at he
      obtain ⟨b, hb, he⟩ := he
      refine Exits.of_statement (.step_while ..) ?_
        (test_exits ha hw h hb fun w ty m₁ hbool h₁ => ?_)
      · intro t z hz
        cases hz <;> simp_all
      cases b
      · cases he
        refine Exits.value (.step_while_false _ _ _ _ _ _ _ _ hbool) ?_ (next _ h₁)
        intro t z hz
        cases hz <;> simp_all
      simp only [↓reduceIte, Option.bind_eq_some_iff] at he
      obtain ⟨o', ho', htail⟩ := he
      refine Exits.value (.step_while_true _ _ _ _ _ _ _ _ hbool) ?_
        (hs.exits hw h₁ ho' f hf (.Kwhile2 x u k) r ?_)
      · intro t z hz
        cases hz <;> simp_all
      cases o' with
      | normal σ =>
        intro m' h'
        refine Exits.of_statement (.step_skip_or_continue_while _ _ _ _ _ _ _ (.inl rfl)) ?_
          (ih h' htail)
        intro t z hz
        cases hz <;> simp_all [is_call_cont]
      | continued σ =>
        intro m' h'
        refine Exits.of_statement (.step_skip_or_continue_while _ _ _ _ _ _ _ (.inr rfl)) ?_
          (ih h' htail)
        intro t z hz
        cases hz <;> simp_all
      | broken σ =>
        cases htail
        intro m' h'
        refine Exits.of_statement (.step_break_while ..) ?_ (next _ h')
        intro t z hz
        cases hz <;> simp_all
      | returned v => cases htail; exact next

theorem CallStmt.doLoop (loc : C.location) (ha : CallExpr Γ Φ S a x)
    (hs : CallStmt Γ Φ S s u) : CallStmt Γ Φ S (.mk (.Sdowhile s a) loc) (.Sdowhile x u) := by
  refine ⟨fun env => .stmt loc (c := do
      let x ← C2C.convertExpr env a
      C2C.swrap (Ctyping.sdowhile x (← C2C.convertStmt env s)))
    (fun st d => by rw [C2C.convertStmt]; rfl)
    (.bind (ha.convert env) (.bind (hs.convert env) (.neutral fun st d _ => ?_))), ?_⟩
  · unfold Ctyping.sdowhile
    rw [ha.rval, ha.ty]
    rfl
  · intro _ φ n ρ ge e R m₀ m o hw h he f hf k r next
    induction n generalizing ρ m with
    | zero => contradiction
    | succ n ih =>
      rw [Calls.run] at he
      simp only [bind, Option.bind_eq_some_iff] at he
      obtain ⟨o', ho', htail⟩ := he
      refine Exits.of_statement (.step_dowhile ..) ?_
        (hs.exits hw h ho' f hf (.Kdowhile1 x u k) r ?_)
      · intro t z hz
        cases hz <;> simp_all
      have check : ∀ {σ m'}, Active Γ σ e m₀ m' →
          (∃ b, Calls.test φ σ a = some b ∧
            (if b then Calls.run φ n σ (.mk (.Sdowhile s a) loc) else some (.normal σ)) = some o) →
          Exits ge r (.ExprState f x (.Kdowhile2 x u k) e m') := by
        rintro σ m' h' ⟨b, hb, he⟩
        refine test_exits ha hw h' hb fun w ty m₁ hbool h₁ => ?_
        cases b
        · cases he
          refine Exits.value (.step_dowhile_false _ _ _ _ _ _ _ _ hbool) ?_ (next _ h₁)
          intro t z hz
          cases hz <;> simp_all
        · refine Exits.value (.step_dowhile_true _ _ _ _ _ _ _ _ hbool) ?_ (ih h₁ he)
          intro t z hz
          cases hz <;> simp_all
      cases o' with
      | normal σ =>
        intro m' h'
        refine Exits.of_statement (.step_skip_or_continue_dowhile _ _ _ _ _ _ _ (.inl rfl)) ?_
          (check h' (Option.bind_eq_some_iff.mp htail))
        intro t z hz
        cases hz <;> simp_all [is_call_cont]
      | continued σ =>
        intro m' h'
        refine Exits.of_statement (.step_skip_or_continue_dowhile _ _ _ _ _ _ _ (.inr rfl)) ?_
          (check h' (Option.bind_eq_some_iff.mp htail))
        intro t z hz
        cases hz <;> simp_all
      | broken σ =>
        cases htail
        intro m' h'
        refine Exits.of_statement (.step_break_dowhile ..) ?_ (next _ h')
        intro t z hz
        cases hz <;> simp_all
      | returned v => cases htail; exact next

/-! ## For loops -/

/-- A skip or an expression statement in a clause of a for loop. -/
structure CallClause (Γ Φ : Scope) (S : Sigs) (s : C.stmt) (u : statement) : Prop where
  convert : ∀ env, Conv Γ Φ (C2C.convertStmt env s) u
  exits : ∀ [ExternalCalls] {φ ρ σ ge e R m₀ m f k r}, World S Φ φ ge e R → Active Γ ρ e m₀ m →
    action φ ρ s = some σ →
    (∀ m', Active Γ σ e m₀ m' → Exits ge r (.State f .Sskip k e m')) →
    Exits ge r (.State f u k e m)
  /-- The start of the loop looks at whether the converted clause is a skip. -/
  still : u = .Sskip → ∀ φ ρ, action φ ρ s = some ρ

theorem CallClause.skip (loc : C.location) : CallClause Γ Φ S (.mk .Sskip loc) .Sskip := by
  refine ⟨(CallStmt.skip (S := S) loc).convert, ?_, fun _ _ _ => rfl⟩
  intro _ φ ρ σ ge e R m₀ m f k r hw h he next
  cases he
  exact next m h

theorem CallClause.effect (loc : C.location) (ha : CallEffect Γ Φ S a x) :
    CallClause Γ Φ S (.mk (.Sdo a) loc) (.Sdo x) :=
  ⟨effect_convert loc ha, fun hw h he next => effect_exits ha hw h he next, nofun⟩

section
variable [ExternalCalls] {φ : Oracle} {ρ σ : Store} {ge : genv} {e : env} {R : Results}
  {m₀ m : Mem} {f : function} {n : Nat} {o : Flow} {loc : C.location}

theorem for_iter (ha : CallExpr Γ Φ S a x) (hj : CallClause Γ Φ S j w) (hs : CallStmt Γ Φ S s u)
    (hw : World S Φ φ ge e R) (h : Active Γ ρ e m₀ m)
    (he : Calls.run φ n ρ (.mk (.Sfor (.mk .Sskip loc) a j s) loc) = some o)
    (hf : f.fn_return = type_int32s) (k : cont) (r : Int32) (next : Next Γ ge f k e m₀ r o) :
    Exits ge r (.State f (.Sfor .Sskip x w u) k e m) := by
  induction n generalizing ρ m with
  | zero => contradiction
  | succ n ih =>
    rw [Calls.run] at he
    simp only [action, bind, Option.bind_some, Option.bind_eq_some_iff] at he
    obtain ⟨b, hb, he⟩ := he
    refine Exits.of_statement (.step_for ..) ?_
      (test_exits ha hw h hb fun z ty m₁ hbool h₁ => ?_)
    · intro t q hq
      cases hq <;> simp_all
    cases b
    · cases he
      refine Exits.value (.step_for_false _ _ _ _ _ _ _ _ _ hbool) ?_ (next _ h₁)
      intro t q hq
      cases hq <;> simp_all
    simp only [↓reduceIte, Option.bind_eq_some_iff] at he
    obtain ⟨o', ho', htail⟩ := he
    refine Exits.value (.step_for_true _ _ _ _ _ _ _ _ _ hbool) ?_
      (hs.exits hw h₁ ho' f hf (.Kfor3 x w u k) r ?_)
    · intro t q hq
      cases hq <;> simp_all
    have increment : ∀ {σ m'}, Active Γ σ e m₀ m' →
        (∃ τ, action φ σ j = some τ ∧
          Calls.run φ n τ (.mk (.Sfor (.mk .Sskip loc) a j s) loc) = some o) →
        Exits ge r (.State f w (.Kfor4 x w u k) e m') := by
      rintro σ m' h' ⟨τ, hτ, hnext⟩
      refine hj.exits hw h' hτ fun m'' h'' =>
        Exits.of_statement (.step_skip_for4 ..) ?_ (ih h'' hnext)
      intro t q hq
      cases hq <;> simp_all [is_call_cont]
    cases o' with
    | normal σ =>
      intro m' h'
      refine Exits.of_statement (.step_skip_or_continue_for3 _ _ _ _ _ _ _ _ (.inl rfl)) ?_
        (increment h' (Option.bind_eq_some_iff.mp htail))
      intro t q hq
      cases hq <;> simp_all [is_call_cont]
    | continued σ =>
      intro m' h'
      refine Exits.of_statement (.step_skip_or_continue_for3 _ _ _ _ _ _ _ _ (.inr rfl)) ?_
        (increment h' (Option.bind_eq_some_iff.mp htail))
      intro t q hq
      cases hq <;> simp_all
    | broken σ =>
      cases htail
      intro m' h'
      refine Exits.of_statement (.step_break_for3 ..) ?_ (next _ h')
      intro t q hq
      cases hq <;> simp_all
    | returned v => cases htail; exact next

end

theorem CallStmt.forLoop (loc : C.location) (hi : CallClause Γ Φ S i v)
    (ha : CallExpr Γ Φ S a x) (hj : CallClause Γ Φ S j w) (hs : CallStmt Γ Φ S s u) :
    CallStmt Γ Φ S (.mk (.Sfor i a j s) loc) (.Sfor v x w u) := by
  refine ⟨fun env => .stmt loc (c := do
      let x ← C2C.convertExpr env a
      let u ← C2C.convertStmt env s
      let w ← C2C.convertStmt env j
      let v ← C2C.convertStmt env i
      C2C.swrap (Ctyping.sfor v x w u)) (fun st d => by rw [C2C.convertStmt]; rfl)
    (.bind (ha.convert env) (.bind (hs.convert env) (.bind (hj.convert env)
      (.bind (hi.convert env) (.neutral fun st d _ => ?_))))), ?_⟩
  · unfold Ctyping.sfor
    rw [ha.rval, ha.ty]
    rfl
  · intro _ φ n ρ ge e R m₀ m o hw h he f hf k r next
    cases n with
    | zero => contradiction
    | succ n =>
      rw [Calls.run] at he
      obtain ⟨σ, hσ, htail⟩ := Option.bind_eq_some_iff.mp he
      have iter : ∀ m', Active Γ σ e m₀ m' → Exits ge r (.State f (.Sfor .Sskip x w u) k e m') := by
        intro m' h'
        refine for_iter (n := n+1) (loc := loc) ha hj hs hw h' ?_ hf k r next
        rw [Calls.run]
        exact htail
      by_cases hv : v = .Sskip
      · subst v
        cases (hi.still rfl φ ρ).symm.trans hσ
        exact iter m h
      · refine Exits.of_statement (.step_for_start _ _ _ _ _ _ _ _ hv) ?_
          (hi.exits hw h hσ fun m' h' => Exits.of_statement (.step_skip_seq ..) ?_ (iter m' h'))
        · intro t q hq
          cases hq <;> simp_all
        · intro t q hq
          cases hq <;> simp_all [is_call_cont]

end LCC.Cfrontend.C2CProof.Calls
