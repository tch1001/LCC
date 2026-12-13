/-
  Direct statement conversion with local integer effects.
  Normal completion preserves the local relation. Returning deallocates
  the local blocks and exposes the same integer.
-/
import LCC.Cfrontend.C2CLocalUpdate

namespace LCC.Cfrontend.C2CProof.Direct
open Cparser Ctypes Csyntax

inductive ScopedStmt (Γ : Scope) : C.stmt → Prop where
  | skip (loc) : ScopedStmt Γ (.mk .Sskip loc)
  | discard (loc) {a} : ScopedInt Γ a → ScopedStmt Γ (.mk (.Sdo a) loc)
  | assign (loc) {id i a} : (id, i) ∈ Γ → ScopedInt Γ a →
      ScopedStmt Γ (.mk (.Sdo (assignmentNode id a)) loc)
  | compound (loc) {id i op op' a} : (id, i) ∈ Γ → C2C.convertBinaryAssignOp op = some op' →
      ScopedInt Γ a → ScopedStmt Γ (.mk (.Sdo (updateNode id op a)) loc)
  | step (loc) {id i op} : (id, i) ∈ Γ → (CSemantics.stepOp op).isSome →
      ScopedStmt Γ (.mk (.Sdo (stepNode id op)) loc)
  | ret (loc) {a} : ScopedInt Γ a → ScopedStmt Γ (.mk (.Sreturn (some a)) loc)
  | seq (loc) {s t} : ScopedStmt Γ s → ScopedStmt Γ t → ScopedStmt Γ (.mk (.Sseq s t) loc)
  | branch (loc) {a s t} : ScopedInt Γ a → ScopedStmt Γ s → ScopedStmt Γ t →
      ScopedStmt Γ (.mk (.Sif a s t) loc)

inductive Results (Γ : Scope) (ge : Csem.genv) (e : Csem.env) : CSemantics.Outcome → Outcome → Prop
  | normal {σ m} : Live Γ σ ge e m → Results Γ ge e (.normal σ) (.normal m)
  | returned (v m) : Results Γ ge e (.returned v) (.returned (.Vint v) m)

structure LocalStmt (Γ : Scope) (s : C.stmt) (u : statement) (last : C.location) : Prop where
  convert : ∀ env st d, Named Γ st →
    C2C.convertStmt env s st d = .ok ((u, { st with currentLocation := last }), d)
  eval : ∀ {ρ ge e m out}, Live Γ ρ ge e m → CSemantics.evalStmt ρ s = some out →
    ∀ f, f.fn_return = type_int32s →
      ∃ out', evalStmt ge f e m u = some out' ∧ Results Γ ge e out out'

variable {Γ : Scope} {a : C.exp} {x : expr} {s t : C.stmt} {u v : statement}
  {l l' : C.location} {st : C2C.State}

theorem Named.atLoc (h : Named Γ st) (loc : C.location) :
    Named Γ { st with currentLocation := loc } := h

theorem ScopedInt.discard (ha : ScopedInt Γ a) (ρ : CSemantics.Store) :
    CSemantics.execExp ρ a = (CSemantics.evalExp (CSemantics.read ρ) a).map (fun _ => ρ) := by
  have lower : CSemantics.lowerEffect a = a := by
    cases ha with
    | closed h => exact h.lowerEffect
    | unary hu _ => cases hu <;> rfl
    | @binary op _ _ _ hop _ _ => cases op <;> first | rfl | contradiction
    | _ => rfl
  have ne : ∀ id rhs, a ≠ assignmentNode id rhs := by
    intro id rhs he
    rw [he] at ha
    cases ha with
    | closed hc => cases hc; contradiction
    | binary => contradiction
  rw [CSemantics.execExp, lower]
  unfold CSemantics.execCore
  split
  · exact (ne _ _ rfl).elim
  · cases CSemantics.evalExp (CSemantics.read ρ) a <;> rfl

theorem Effect.discard (ha : ScopedInt Γ a) (hx : LocalExpr Γ a x) : Effect Γ a x := by
  refine ⟨hx.convert, hx.rval, ?_⟩
  intro ρ σ ge e m hm h
  rw [ha.discard] at h
  obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp h
  refine ⟨m, ?_, hm⟩
  have he := hx.eval hm.reads hv ge
  have hn := hx.noAssign
  unfold evalDiscard
  split <;> try contradiction
  rw [he]
  rfl

theorem Effect.assign {id i} (hi : (id, i) ∈ Γ) (ha : ScopedInt Γ a)
    (hx : LocalExpr Γ a x) :
    Effect Γ (assignmentNode id a) (.Eassign (.Evar i type_int32s) x type_int32s) := by
  refine ⟨hx.convertAssign hi ha.ty, rfl, ?_⟩
  intro ρ σ ge e m hm hw
  change (CSemantics.evalExp (CSemantics.read ρ) a >>= CSemantics.write ρ id.stamp) =
    some σ at hw
  simp only [bind, Option.bind_eq_some_iff] at hw
  obtain ⟨v, hv, hw⟩ := hw
  exact hx.assign hi hm hv hw

theorem LocalStmt.skip (loc : C.location) :
    LocalStmt Γ (.mk .Sskip loc) .Sskip loc := by
  constructor
  · intro env st d hn
    rw [C2C.convertStmt]
    rfl
  · intro ρ ge e m out hm he f hf
    rw [CSemantics.evalStmt] at he
    cases he
    exact ⟨_, evalStmt.eq_1 .., .normal hm⟩

theorem LocalStmt.effect (loc : C.location) (ha : Effect Γ a x) :
    LocalStmt Γ (.mk (.Sdo a) loc) (.Sdo x) loc := by
  constructor
  · intro env st d hn
    rw [C2C.convertStmt]
    change (C2C.convertExpr env a >>= fun y => C2C.swrap (Ctyping.sdo y))
      { st with currentLocation := loc } d = _
    rw [bind_ok (ha.convert env _ d (hn.atLoc loc))]
    unfold Ctyping.sdo
    rw [ha.rval]
    rfl
  · intro ρ ge e m out hm he f hf
    rw [CSemantics.evalStmt] at he
    obtain ⟨σ, hs, rfl⟩ := Option.map_eq_some_iff.mp he
    obtain ⟨m', hd, hm'⟩ := ha.eval hm hs
    refine ⟨_, ?_, .normal hm'⟩
    rw [evalStmt, hd]
    rfl

theorem LocalStmt.ret (loc : C.location) (ha : LocalExpr Γ a x) :
    LocalStmt Γ (.mk (.Sreturn (some a)) loc) (.Sreturn (some x)) loc := by
  constructor
  · intro env st d hn
    rw [C2C.convertStmt]
    change (C2C.convertExpr env a >>= fun y => pure (statement.Sreturn (some y)))
      { st with currentLocation := loc } d = _
    rw [bind_ok (ha.convert env _ d (hn.atLoc loc))]
    rfl
  · intro ρ ge e m out hm he f hf
    rw [CSemantics.evalStmt] at he
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp he
    obtain ⟨m', hfree⟩ := hm.release
    refine ⟨_, ?_, .returned v m'⟩
    rw [evalStmt, ha.eval hm.reads hv ge, ha.ty, hf, hfree]
    rfl

theorem LocalStmt.seq (loc : C.location) (hs : LocalStmt Γ s u l) (ht : LocalStmt Γ t v l') :
    LocalStmt Γ (.mk (.Sseq s t) loc) (.Ssequence u v) l' := by
  constructor
  · intro env st d hn
    rw [C2C.convertStmt]
    change (do
      let u ← C2C.convertStmt env s
      let v ← C2C.convertStmt env t
      pure (statement.Ssequence u v)) { st with currentLocation := loc } d = _
    rw [bind_ok (hs.convert env _ d (hn.atLoc loc)),
      bind_ok (ht.convert env _ d ((hn.atLoc loc).atLoc l))]
    rfl
  · intro ρ ge e m out hm he f hf
    rw [CSemantics.evalStmt] at he
    cases hr : CSemantics.evalStmt ρ s <;> rw [hr] at he
    · contradiction
    obtain ⟨z, hz, hres⟩ := hs.eval hm hr f hf
    rw [evalStmt, hz]
    cases hres with
    | normal hm' => exact ht.eval hm' he f hf
    | returned v m' =>
      cases he
      exact ⟨_, rfl, .returned v m'⟩

theorem LocalStmt.branch (loc : C.location) (ha : LocalExpr Γ a x)
    (hs : LocalStmt Γ s u l) (ht : LocalStmt Γ t v l') :
    LocalStmt Γ (.mk (.Sif a s t) loc) (.Sifthenelse x u v) l := by
  constructor
  · intro env st d hn
    rw [C2C.convertStmt]
    change (do
      let x ← C2C.convertExpr env a
      let v ← C2C.convertStmt env t
      let u ← C2C.convertStmt env s
      C2C.swrap (Ctyping.sifthenelse x u v)) { st with currentLocation := loc } d = _
    rw [bind_ok (ha.convert env _ d (hn.atLoc loc)),
      bind_ok (ht.convert env _ d (hn.atLoc loc)),
      bind_ok (hs.convert env _ d ((hn.atLoc loc).atLoc l'))]
    unfold Ctyping.sifthenelse
    rw [ha.rval, ha.ty]
    rfl
  · intro ρ ge e m out hm he f hf
    rw [CSemantics.evalStmt] at he
    simp only [bind, Option.bind_eq_some_iff] at he
    obtain ⟨v, hv, he⟩ := he
    rw [evalStmt, ha.eval hm.reads hv ge, ha.ty]
    by_cases hv' : v = I32.zero
    · simp [bool_int, hv'] at he ⊢
      exact ht.eval hm he f hf
    · simp [bool_int, hv'] at he ⊢
      exact hs.eval hm he f hf

theorem ScopedStmt.correct (h : ScopedStmt Γ s) : ∃ u last, LocalStmt Γ s u last := by
  induction h with
  | skip loc => exact ⟨_, _, LocalStmt.skip loc⟩
  | discard loc ha =>
    obtain ⟨_, hx⟩ := ha.correct
    exact ⟨_, _, LocalStmt.effect loc (.discard ha hx)⟩
  | assign loc hi ha =>
    obtain ⟨_, hx⟩ := ha.correct
    exact ⟨_, _, LocalStmt.effect loc (.assign hi ha hx)⟩
  | compound loc hi hop ha =>
    obtain ⟨_, hx⟩ := ha.correct
    exact ⟨_, _, LocalStmt.effect loc (.compound hi hx hop)⟩
  | step loc hi hop => exact ⟨_, _, LocalStmt.effect loc (.step hi hop)⟩
  | ret loc ha =>
    obtain ⟨_, hx⟩ := ha.correct
    exact ⟨_, _, LocalStmt.ret loc hx⟩
  | seq loc _ _ ihs iht =>
    obtain ⟨_, _, hs⟩ := ihs
    obtain ⟨_, _, ht⟩ := iht
    exact ⟨_, _, LocalStmt.seq loc hs ht⟩
  | branch loc ha _ _ ihs iht =>
    obtain ⟨_, hx⟩ := ha.correct
    obtain ⟨_, _, hs⟩ := ihs
    obtain ⟨_, _, ht⟩ := iht
    exact ⟨_, _, LocalStmt.branch loc hx hs ht⟩

/-- A source return determines every Csem behavior of the converted
    body, assuming its caller provided the related live local frame. -/
theorem ScopedStmt.convert_exits [ExternalCalls]
    {ρ : CSemantics.Store} {ge : Csem.genv} {e : Csem.env} {m : Mem} {r : Int32}
    (h : ScopedStmt Γ s) (hm : Live Γ ρ ge e m)
    (he : CSemantics.evalStmt ρ s = some (.returned r))
    (env : Env.t) (d : Diagnostics.DiagState) (hn : Named Γ st) :
    ∃ u last, C2C.convertStmt env s st d = .ok ((u, { st with currentLocation := last }), d) ∧
      ∀ f : function, f.fn_return = type_int32s →
        Exits ge r (.State f u .Kstop e m) := by
  obtain ⟨u, last, hu⟩ := h.correct
  refine ⟨_, _, hu.convert env st d hn, ?_⟩
  intro f hf
  obtain ⟨out, hv, hr⟩ := hu.eval hm he f hf
  cases hr
  exact evalStmt_exits hv (.done _)

end LCC.Cfrontend.C2CProof.Direct
