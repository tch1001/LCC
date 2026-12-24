/-
  Assignments whose right side contains calls. The location and the value
  may be computed in either order and interleaved. The store happens once
  both are done, in a memory where the assigned block and every other
  local still have their contents from before the calls.
-/
import LCC.Cfrontend.C2CCallExpr
import LCC.Cfrontend.C2CPost

namespace LCC.Cfrontend.C2CProof.Calls
open Cparser Csem Ctypes Csyntax Cop Direct

variable {ge : genv} {e : env} {R : Results} {m : Mem} {f : function} {k : cont} {r : Int32}

/-- An operator with one location and one value operand, both of which are
    evaluation positions, whose own redex needs both operands. -/
structure TwoOperands [ExternalCalls] (ge : genv) (S : expr → expr → expr) : Prop where
  left : ∀ {K C} a, context K .LV C → context K .RV (fun x => S (C x) a)
  right : ∀ {K C} l, context K .RV C → context K .RV (fun x => S l (C x))
  split : ∀ {K C x l a}, context K .RV C → C x = S l a →
    (K = .RV ∧ x = S l a ∧ ∀ z, C z = z) ∨
    (∃ D, context K .LV D ∧ l = D x ∧ ∀ z, C z = S (D z) a) ∨
    (∃ D, context K .RV D ∧ a = D x ∧ ∀ z, C z = S l (D z))
  redex : ∀ {l a m t z m'}, rred ge (S l a) m t z m' →
    (∃ b ofs bf ty, l = .Eloc b ofs bf ty) ∧ ∃ v ty, a = .Eval v ty
  nocall : ∀ {l a m fd vs ty}, ¬ callred ge (S l a) m fd vs ty
  noval : ∀ {l a}, Cexec.is_val (S l a) = none

theorem assignOperands [ExternalCalls] (ty : Ctypes.type) :
    TwoOperands ge (fun l a => .Eassign l a ty) := by
  refine ⟨fun _ h => .ctx_assign_left _ _ _ _ h, fun _ h => .ctx_assign_right _ _ _ _ h,
    ?_, ?_, ?_, rfl⟩
  · intro K C x l a hc he
    cases hc <;> cases he
    · exact .inl ⟨rfl, rfl, fun _ => rfl⟩
    · exact .inr (.inl ⟨_, by assumption, rfl, fun _ => rfl⟩)
    · exact .inr (.inr ⟨_, by assumption, rfl, fun _ => rfl⟩)
  · intro l a m t z m' h
    cases h
    exact ⟨⟨_, _, _, _, rfl⟩, _, _, rfl⟩
  · intro l a m fd vs ty h
    cases h

theorem updateOperands [ExternalCalls] (op : binary_operation) (res ty : Ctypes.type) :
    TwoOperands ge (fun l a => .Eassignop op l a res ty) := by
  refine ⟨fun _ h => .ctx_assignop_left _ _ _ _ _ _ h,
    fun _ h => .ctx_assignop_right _ _ _ _ _ _ h, ?_, ?_, ?_, rfl⟩
  · intro K C x l a hc he
    cases hc <;> cases he
    · exact .inl ⟨rfl, rfl, fun _ => rfl⟩
    · exact .inr (.inl ⟨_, by assumption, rfl, fun _ => rfl⟩)
    · exact .inr (.inr ⟨_, by assumption, rfl, fun _ => rfl⟩)
  · intro l a m t z m' h
    cases h
    exact ⟨⟨_, _, _, _, rfl⟩, _, _, rfl⟩
  · intro l a m fd vs ty h
    cases h

theorem Redex.step [ExternalCalls] {K : kind} {C : expr → expr} {x : expr}
    (h : Redex ge e m K x) (hc : context K .RV C) (f : function) (k : cont) :
    ∃ t s, Csem.estep ge (.ExprState f (C x) k e m) t s := by
  cases h with
  | left hr => exact ⟨_, _, .step_lred _ _ _ _ _ _ _ _ hr hc⟩
  | right hr => exact ⟨_, _, .step_rred _ _ _ _ _ _ _ _ _ hr hc⟩
  | call hr => exact ⟨_, _, .step_call _ _ _ _ _ _ _ _ _ hr hc⟩

/-- Evaluate both operands in any interleaving, then continue with the
    operator applied to the location and the value. -/
theorem TwoOperands.exits [ExternalCalls] {S : expr → expr → expr} (hS : TwoOperands ge S)
    (hR : Returns ge R) {m : Mem} {l a : expr} {b : Block} {v : Val}
    (hl : Den ge e R m .LV l (.Vptr b POfs.zero)) (ha : Den ge e R m .RV a v)
    (next : ∀ m', Grows m m' → Exits ge r
      (.ExprState f (S (.Eloc b POfs.zero .Full (typeof l)) (.Eval v (typeof a))) k e m')) :
    Exits ge r (.ExprState f (S l a) k e m) := by
  by_cases hdone : l = .Eloc b POfs.zero .Full (typeof l) ∧ a = .Eval v (typeof a)
  · rw [hdone.1, hdone.2]
    exact next m (.refl m)
  have ready : ∃ K C x, context K .RV C ∧ S l a = C x ∧ Redex ge e m K x := by
    cases hl with
    | slot hi => exact ⟨_, _, _, hS.left a (.ctx_top _), rfl, .left (.red_var_local _ _ _ _ hi)⟩
    | symbol hi hs =>
      exact ⟨_, _, _, hS.left a (.ctx_top _), rfl, .left (.red_var_global _ _ _ _ hi hs)⟩
    | loc =>
      rcases ha.reducible with ⟨w, ty, rfl⟩ | ⟨K, C, x, hC, rfl, hr⟩
      · cases ha; exact (hdone ⟨rfl, rfl⟩).elim
      · exact ⟨_, _, _, hS.right _ hC, rfl, hr⟩
  have notop : ∀ {t z m'}, ¬ Csem.rred ge (S l a) m t z m' := by
    intro t z m' hr
    obtain ⟨⟨_, _, _, _, rfl⟩, _, _, rfl⟩ := hS.redex hr
    cases hl; cases ha
    exact hdone ⟨rfl, rfl⟩
  have safe : imm_safe ge e .RV (S l a) m := by
    obtain ⟨K, C, x, hC, he, hr⟩ := ready
    rw [he]; exact hr.safe hC
  obtain ⟨K₀, C₀, x₀, hC₀, he₀, hr₀⟩ := ready
  obtain ⟨t₀, s₀, hs₀⟩ := hr₀.step hC₀ f k
  rw [← he₀] at hs₀
  have inv : ∀ t s, Csem.step ge (.ExprState f (S l a) k e m) t s →
      Csem.estep ge (.ExprState f (S l a) k e m) t s := by
    rintro t s (hs | hs)
    · exact hs
    · have hn := hS.noval (l := l) (a := a)
      generalize S l a = y at hs hn
      cases hs <;> contradiction
  -- One step from here is silent and leads to a state with the property.
  have all : ∀ t s, Csem.estep ge (.ExprState f (S l a) k e m) t s → t = E0 ∧ Exits ge r s := by
    intro t s hs
    -- Continue after the left or the right operand was reduced to z.
    have onLeft : ∀ {m' l'}, Grows m m' → Den ge e R m' .LV l' (.Vptr b POfs.zero) →
        typeof l' = typeof l → rank l' < rank l →
        Exits ge r (.ExprState f (S l' a) k e m') := by
      intro m' l' hg hl' ht hlt
      refine TwoOperands.exits hS hR hl' (ha.grow hg) fun m'' hg' => ?_
      rw [ht]; exact next m'' (hg.trans hg')
    have onRight : ∀ {m' a'}, Grows m m' → Den ge e R m' .RV a' v →
        typeof a' = typeof a → rank a' < rank a →
        Exits ge r (.ExprState f (S l a') k e m') := by
      intro m' a' hg ha' ht hlt
      refine TwoOperands.exits hS hR (hl.grow hg) ha' fun m'' hg' => ?_
      rw [ht]; exact next m'' (hg.trans hg')
    generalize hy : S l a = y at hs
    cases hs with
    | step_lred C _ x _ _ _ z m' hr hc =>
      rcases hS.split hc hy.symm with ⟨hK, _⟩ | ⟨D, hD, rfl, hz⟩ | ⟨D, hD, rfl, hz⟩
      · contradiction
      · obtain ⟨y, hy, rep⟩ := Den.context hD x _ hl
        obtain ⟨rfl, hn, ht, hw⟩ := hy.lred hr
        obtain ⟨h₁, h₂, h₃⟩ := rep _ z (.refl _) hn ht hw
        rw [hz]; exact ⟨rfl, onLeft (.refl _) h₁ h₂ h₃⟩
      · obtain ⟨y, hy, rep⟩ := Den.context hD x _ ha
        obtain ⟨rfl, hn, ht, hw⟩ := hy.lred hr
        obtain ⟨h₁, h₂, h₃⟩ := rep _ z (.refl _) hn ht hw
        rw [hz]; exact ⟨rfl, onRight (.refl _) h₁ h₂ h₃⟩
    | step_rred C _ x _ _ _ _ z m' hr hc =>
      rcases hS.split hc hy.symm with ⟨_, hx, _⟩ | ⟨D, hD, rfl, hz⟩ | ⟨D, hD, rfl, hz⟩
      · subst hx; exact (notop hr).elim
      · obtain ⟨y, hy, rep⟩ := Den.context hD x _ hl
        obtain ⟨rfl, rfl, hn, ht, hw⟩ := hy.rred hr
        obtain ⟨h₁, h₂, h₃⟩ := rep _ z (.refl _) hn ht hw
        rw [hz]; exact ⟨rfl, onLeft (.refl _) h₁ h₂ h₃⟩
      · obtain ⟨y, hy, rep⟩ := Den.context hD x _ ha
        obtain ⟨rfl, rfl, hn, ht, hw⟩ := hy.rred hr
        obtain ⟨h₁, h₂, h₃⟩ := rep _ z (.refl _) hn ht hw
        rw [hz]; exact ⟨rfl, onRight (.refl _) h₁ h₂ h₃⟩
    | step_call C _ x _ _ _ fd vs ty hr hc =>
      rcases hS.split hc hy.symm with ⟨_, hx, _⟩ | ⟨D, hD, rfl, hz⟩ | ⟨D, hD, rfl, hz⟩
      · subst hx; exact (hS.nocall hr).elim
      · obtain ⟨w, hw, rep⟩ := Den.context hD x _ hl
        obtain ⟨hv, ht, hpos⟩ := hw.callred hr
        refine ⟨rfl, hR _ _ _ hv r _ m rfl fun m' hg => Exits.returned ?_⟩
        obtain ⟨h₁, h₂, h₃⟩ := rep m' _ hg (.value w ty) ht.symm (by simpa [rank] using hpos)
        rw [hz]; exact onLeft hg h₁ h₂ h₃
      · obtain ⟨w, hw, rep⟩ := Den.context hD x _ ha
        obtain ⟨hv, ht, hpos⟩ := hw.callred hr
        refine ⟨rfl, hR _ _ _ hv r _ m rfl fun m' hg => Exits.returned ?_⟩
        obtain ⟨h₁, h₂, h₃⟩ := rep m' _ hg (.value w ty) ht.symm (by simpa [rank] using hpos)
        rw [hz]; exact onRight hg h₁ h₂ h₃
    | step_stuck C _ x _ _ _ K hc hn =>
      rcases hS.split hc hy.symm with ⟨rfl, rfl, _⟩ | ⟨D, hD, rfl, _⟩ | ⟨D, hD, rfl, _⟩
      · exact (hn safe).elim
      · obtain ⟨w, hw, _⟩ := Den.context hD x _ hl; exact (hn hw.safe).elim
      · obtain ⟨w, hw, _⟩ := Den.context hD x _ ha; exact (hn hw.safe).elim
  obtain ⟨rfl, _⟩ := all _ _ hs₀
  exact .next (by intro x hx; cases hx) ⟨_, .inl hs₀⟩ (fun t s hs => (all t s (inv t s hs)).1)
    fun t s hs => (all t s (inv t s hs)).2
termination_by rank l + rank a

/-! ## The frame of an activation -/

/-- A running activation. Its environment binds exactly the names of the
    scope, its blocks are its own and agree with the typed store. -/
structure Active (Γ : Scope) (ρ : CSemantics.Store) (e : env) (m₀ m : Mem) : Prop where
  reads : Reads Γ (CSemantics.read ρ) e m
  slots : ∀ id i, (id, i) ∈ Γ → ∃ b, PTree.get i e = some (b, type_int32s)
  distinct : Distinct Γ
  only : ∀ i, i ∉ Γ.map Prod.snd → PTree.get i e = none
  owned : Owned e m₀ m

variable {Γ : Scope} {ρ σ : CSemantics.Store} {m₀ m' : Mem} {id : C.ident}
  {i : Ident} {v old : Int32}

theorem Active.live (h : Active Γ ρ e m₀ m) (ge : genv) : Live Γ ρ ge e m := by
  refine ⟨h.reads, ?_, ?_, h.owned.frame.release ge⟩
  · intro id i hi
    obtain ⟨b, hb⟩ := h.slots id i hi
    exact ⟨b, hb, Mem.valid_access_freeable_any _ _ _ _ _ (h.owned.frame.access _ _ _ hb).2⟩
  · intro id i b id' j c hi hj hb hc
    rw [h.distinct id i id' j hi hj]
    constructor
    · rintro rfl
      cases hb.symm.trans hc
      rfl
    · rintro rfl
      exact h.owned.frame.unique _ _ _ hb hc

theorem Active.grow (h : Active Γ ρ e m₀ m) (hg : Grows m m') : Active Γ ρ e m₀ m' := by
  refine ⟨?_, h.slots, h.distinct, h.only, h.owned.grow hg⟩
  intro id i hi v hv
  obtain ⟨b, hb, hl⟩ := h.reads id i hi v hv
  exact ⟨b, hb, hg.loadv hl⟩

/-- The typed store and the memory are updated together. -/
theorem Active.write (h : Active Γ ρ e m₀ m) (ge : genv) (hi : (id, i) ∈ Γ)
    (hw : CSemantics.write ρ id.stamp v = some σ) :
    ∃ b m', PTree.get i e = some (b, type_int32s) ∧
      Mem.storev .Mint32 m (.Vptr b POfs.zero) (.Vint v) = some m' ∧ Active Γ σ e m₀ m' := by
  obtain ⟨b, m', hb, hs, hl⟩ := (h.live ge).store hi hw
  exact ⟨b, m', hb, by rw [storev_int]; exact hs,
    hl.reads, h.slots, h.distinct, h.only, h.owned.store hb hs⟩

variable [ExternalCalls]

omit [ExternalCalls] in
private theorem canonical {b : Block} {ty : Ctypes.type} :
    localBlock e (.Eloc b POfs.zero .Full ty) = some b := by simp [localBlock]

/-- Store the value of any int expression with calls in a local. -/
theorem Active.assign (h : Active Γ ρ e m₀ m) (hR : Returns ge R) (hi : (id, i) ∈ Γ)
    {a : expr} (ha : Den ge e R m .RV a (.Vint v)) (hty : typeof a = type_int32s)
    (hw : CSemantics.write ρ id.stamp v = some σ)
    (next : ∀ m' w, Active Γ σ e m₀ m' → Exits ge r (.ExprState f (.Eval w type_int32s) k e m')) :
    Exits ge r (.ExprState f (.Eassign (.Evar i type_int32s) a type_int32s) k e m) := by
  obtain ⟨b, hb⟩ := h.slots id i hi
  refine (assignOperands type_int32s).exits hR (.slot hb) ha fun m' hg => ?_
  obtain ⟨b', m'', hb', hs, h'⟩ := (h.grow hg).write ge hi hw
  cases hb.symm.trans hb'
  rw [hty]
  exact Writes.exits (w := .Vint v) (m' := m'')
    ⟨rfl, b, .Mint32, .Vint v, canonical, rfl, rfl, rfl, hs⟩ (next _ _ h')

/-- Compound assignment. The old value is read after the operand has been
    evaluated, but the calls in it cannot have changed the local. -/
theorem Active.update (h : Active Γ ρ e m₀ m) (hR : Returns ge R) (hi : (id, i) ∈ Γ)
    {a : expr} {w : Int32} {op : binary_operation}
    (ha : Den ge e R m .RV a (.Vint w)) (hty : typeof a = type_int32s)
    (hold : CSemantics.read ρ id.stamp = some old)
    (hop : ∀ m, sem_binary_operation ge op (.Vint old) type_int32s (.Vint w) type_int32s m =
      some (.Vint v))
    (hw : CSemantics.write ρ id.stamp v = some σ)
    (next : ∀ m' w, Active Γ σ e m₀ m' → Exits ge r (.ExprState f (.Eval w type_int32s) k e m')) :
    Exits ge r
      (.ExprState f (.Eassignop op (.Evar i type_int32s) a type_int32s type_int32s) k e m) := by
  obtain ⟨b, hb⟩ := h.slots id i hi
  refine (updateOperands op type_int32s type_int32s).exits hR (.slot hb) ha fun m' hg => ?_
  have hm := h.grow hg
  obtain ⟨b', m'', hb', hs, h'⟩ := hm.write ge hi hw
  cases hb.symm.trans hb'
  obtain ⟨b', hb', hl⟩ := hm.reads id i hi old hold
  cases hb.symm.trans hb'
  rw [hty]
  refine update_exits (m' := m'') (update_iff.mpr ⟨rfl, b, .Mint32, .Vint w, .Vint old,
    canonical, rfl, rfl, hl, ?_⟩) fun w => next _ w h'
  have hc : plainChunk type_int32s = some .Mint32 := rfl
  have hcast : sem_cast (.Vint v) type_int32s type_int32s m' = some (.Vint v) := rfl
  simp only [evalAssign, evalPure, typeof, ne_eq, not_true_eq_false, ↓reduceIte, canonical, hc,
    bind, Option.bind_some, hop m', hcast]
  exact hs

/-- Postfix increment and decrement as a statement. -/
theorem Active.post (h : Active Γ ρ e m₀ m) (hi : (id, i) ∈ Γ) {d : incr_or_decr}
    (hold : CSemantics.read ρ id.stamp = some old)
    (hop : ∀ m, sem_binary_operation ge (match d with | .Incr => .Oadd | .Decr => .Osub)
      (.Vint old) type_int32s (.Vint I32.one) type_int32s m = some (.Vint v))
    (hw : CSemantics.write ρ id.stamp v = some σ)
    (next : ∀ m' w, Active Γ σ e m₀ m' → Exits ge r (.ExprState f (.Eval w type_int32s) k e m')) :
    Exits ge r (.ExprState f (.Epostincr d (.Evar i type_int32s) type_int32s) k e m) := by
  obtain ⟨b, m', hb, hs, h'⟩ := h.write ge hi hw
  obtain ⟨b', hb', hl⟩ := h.reads id i hi old hold
  cases hb.symm.trans hb'
  refine post_exits (m' := m') ?_ fun w => next _ w h'
  unfold evalPost
  refine update_iff.mpr ⟨rfl, b, .Mint32, .Vint I32.one, .Vint old,
    by simp [localBlock, hb], rfl, rfl, hl, ?_⟩
  have hc : plainChunk type_int32s = some .Mint32 := rfl
  have hcast : sem_cast (.Vint v) type_int32s type_int32s m = some (.Vint v) := rfl
  have hinc : incrdecr_type type_int32s = type_int32s := rfl
  simp only [evalAssign, evalPure, typeof, ne_eq, not_true_eq_false, ↓reduceIte, canonical, hc,
    bind, Option.bind_some, hinc]
  cases d
  all_goals
    dsimp only at hop ⊢
    simp only [hop m, Option.bind_some, hcast]
    exact hs

end LCC.Cfrontend.C2CProof.Calls
