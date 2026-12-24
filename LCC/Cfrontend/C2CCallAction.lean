/-
  Expression statements with calls: conversion of assignments, compound
  assignments, steps and discarded values, and the effect of each on the
  frame of the activation for every evaluation order.
-/
import LCC.Cfrontend.C2CCallConvert
import LCC.Cfrontend.C2CCallEffect
import LCC.Cfrontend.C2CLocalUpdate

namespace LCC.Cfrontend.C2CProof.Calls
open Cparser Cparser.CSemantics Ctypes Csyntax Cop Csem Direct C2C.Proof
open Cparser.CSemantics.Calls hiding intTy

/-- The calls of a body come back in every continuation, and they give
    the results which the typed semantics assumes. -/
structure World [ExternalCalls] (S : Sigs) (Φ : Scope) (φ : Oracle) (ge : genv) (e : env)
    (R : Results) : Prop where
  calls : Returns ge R
  linked : Linked S Φ φ ge e R

structure CallEffect (Γ Φ : Scope) (S : Sigs) (a : C.exp) (x : expr) : Prop where
  convert : ∀ env, Conv Γ Φ (C2C.convertExpr env a) x
  rval : Ctyping.check_rval x = .ok ()
  run : ∀ [ExternalCalls] {φ ρ σ ge e R m₀ m}, World S Φ φ ge e R → Active Γ ρ e m₀ m →
    Calls.execExp φ ρ a = some σ → ∀ f k r,
      (∀ m' w, Active Γ σ e m₀ m' → Exits ge r (.ExprState f (.Eval w type_int32s) k e m')) →
      Exits ge r (.ExprState f x k e m)

variable {Γ Φ : Scope} {S : Sigs} {id : C.ident} {i : Ident} {a b : C.exp} {x : expr}

/-- The value of an expression in a frame, in every evaluation order. -/
theorem CallExpr.exits [ExternalCalls] (ha : CallExpr Γ Φ S a x) {φ ρ ge e R m₀ m f k r v}
    (hw : World S Φ φ ge e R) (h : Active Γ ρ e m₀ m)
    (hv : Calls.evalExp φ (read ρ) a = some v)
    (next : ∀ m', Active Γ ρ e m₀ m' → Exits ge r (.ExprState f (.Eval (.Vint v) type_int32s) k e m')) :
    Exits ge r (.ExprState f x k e m) := by
  refine (ha.den h.reads hw.linked hv).exits hw.calls fun m' hg => ?_
  rw [ha.ty]
  exact next m' (h.grow hg)

theorem CallEffect.discard (ha : CallExpr Γ Φ S a x) (hl : lowerEffect a = a)
    (hc : ∀ φ ρ, Calls.execCore φ ρ a = (Calls.evalExp φ (read ρ) a).map fun _ => ρ) :
    CallEffect Γ Φ S a x := by
  refine ⟨ha.convert, ha.rval, ?_⟩
  intro _ φ ρ σ ge e R m₀ m hw h he f k r next
  rw [Calls.execExp, hl, hc] at he
  obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp he
  exact ha.exits hw h hv fun m' h' => next m' _ h'

theorem CallEffect.assign (hi : (id, i) ∈ Γ) (ha : CallExpr Γ Φ S a x) :
    CallEffect Γ Φ S (assignmentNode id a) (.Eassign (.Evar i type_int32s) x type_int32s) := by
  refine ⟨?_, rfl, ?_⟩
  · intro env
    rw [convertExpr_eq]
    generalize he : 8 * exprNodes (assignmentNode id a) + 8 = n
    have hs : exprNodes (assignmentNode id a) = 2 + exprNodes a + 1 + 1 := rfl
    obtain _ | _ | n := n <;> try omega
    change Conv Γ Φ (do
      let j ← C2C.intern_string id.name
      let y ← exprWorker (n+1) env a
      if Cutil.is_composite_type env a.etyp &&
          (Cutil.attributes_of_type env a.etyp).contains .AVolatile then
        C2C.warning .Unnamed
          "assignment of a value of volatile composite type, the 'volatile' qualifier is ignored"
      C2C.ewrap (Ctyping.eassign (.Evar j type_int32s) y)) _
    refine .bind (.neutral fun st d hr => hr.locals.intern hi d)
      (.bind (ha.worker env (n+1) (by omega)) (.neutral fun st d _ => ?_))
    rw [ha.source]
    unfold Ctyping.eassign
    rw [ha.rval, ha.ty]
    rfl
  · intro _ φ ρ σ ge e R m₀ m hw h he f k r next
    change (Calls.evalExp φ (read ρ) a >>= write ρ id.stamp) = some σ at he
    simp only [bind, Option.bind_eq_some_iff] at he
    obtain ⟨v, hv, hs⟩ := he
    exact h.assign hw.calls hi (ha.den h.reads hw.linked hv) ha.ty hs next

/-- Read off the parts of a compound assignment from its lowered form. -/
theorem update_parts {φ : Oracle} {ρ σ : Store} {op : C.binary_operator} {op'}
    (hop : C2C.convertBinaryOp op = some op')
    (he : Calls.execCore φ ρ (assignmentNode id (updateNode id op a)) = some σ) :
    ∃ old w v, read ρ id.stamp = some old ∧ Calls.evalExp φ (read ρ) a = some w ∧
      (∀ (ge : genv) m, sem_binary_operation ge op' (.Vint old) type_int32s (.Vint w) type_int32s m =
        some (.Vint v)) ∧ write ρ id.stamp v = some σ := by
  change (Calls.evalExp φ (read ρ) (updateNode id op a) >>= write ρ id.stamp) = some σ at he
  rw [Calls.evalExp, Calls.evalExp] at he
  simp only [bind, Option.bind_eq_some_iff] at he
  obtain ⟨v, ⟨old, hread, hopv⟩, hwrite⟩ := he
  cases hr : Calls.evalExp φ (read ρ) a <;> rw [hr] at hopv
  · rw [binary_missing hop] at hopv
    contradiction
  case some w =>
    refine ⟨old, w, v, hread, rfl, fun ge m => ?_, hwrite⟩
    rw [binary_int hop, hopv]
    rfl

private theorem update_eq {op op'} (hop : C2C.convertBinaryAssignOp op = some op')
    (id : C.ident) (a : C.exp) (env : Env.t) (n : Nat) :
    exprWorker (n+2) env (updateNode id op a) =
      (do
        let j ← C2C.intern_string id.name
        let y ← exprWorker (n+1) env a
        C2C.ewrap (Ctyping.eassignop op' (.Evar j type_int32s) y)) := by
  cases op <;> simp only [C2C.convertBinaryAssignOp, Option.some.injEq] at hop <;>
    try contradiction
  all_goals subst op'; rfl

theorem compound_ops {op bin : C.binary_operator} (h : compound op = some bin) :
    ∃ op', C2C.convertBinaryAssignOp op = some op' ∧ C2C.convertBinaryOp bin = some op' := by
  cases op <;> simp only [compound, Option.some.injEq] at h <;> try contradiction
  all_goals subst bin; exact ⟨_, rfl, rfl⟩

theorem lower_update {op bin : C.binary_operator} (h : compound op = some bin) :
    lowerEffect (updateNode id op a) = assignmentNode id (updateNode id bin a) := by
  cases op <;> simp only [compound, Option.some.injEq] at h <;> try contradiction
  all_goals subst bin; rfl

theorem CallEffect.compound {op bin : C.binary_operator} (hi : (id, i) ∈ Γ)
    (ha : CallExpr Γ Φ S a x) (hop : CSemantics.compound op = some bin) :
    ∃ y, CallEffect Γ Φ S (updateNode id op a) y := by
  obtain ⟨op', hass, hbin⟩ := compound_ops hop
  refine ⟨.Eassignop op' (.Evar i type_int32s) x type_int32s type_int32s, ?_, rfl, ?_⟩
  · intro env
    rw [convertExpr_eq]
    generalize he : 8 * exprNodes (updateNode id op a) + 8 = n
    have hs : exprNodes (updateNode id op a) = 2 + exprNodes a + 1 + 1 := rfl
    obtain _ | _ | n := n <;> try omega
    rw [update_eq hass]
    refine .bind (.neutral fun st d hr => hr.locals.intern hi d)
      (.bind (ha.worker env (n+1) (by omega)) (.neutral fun st d _ => ?_))
    unfold Ctyping.eassignop
    rw [ha.rval, ha.ty]
    cases op' <;> rfl
  · intro _ φ ρ σ ge e R m₀ m hw h he f k r next
    rw [Calls.execExp, lower_update hop] at he
    obtain ⟨old, w, v, hold, hv, hsem, hs⟩ := update_parts hbin he
    exact h.update hw.calls hi (ha.den h.reads hw.linked hv) ha.ty hold (hsem ge) hs next

theorem CallEffect.step {op : C.unary_operator} (hi : (id, i) ∈ Γ)
    (hop : (stepOp op).isSome) : CallEffect Γ Φ S (stepNode id op) (stepTarget i op) := by
  refine ⟨fun env => .neutral fun st d hr => (Effect.step hi hop).convert env st d hr.locals,
    (Effect.step hi hop).rval, ?_⟩
  intro _ φ ρ σ ge e R m₀ m hw h he f k r next
  have one : ∀ m, Den ge e R m .RV (.Eval (.Vint I32.one) type_int32s) (.Vint I32.one) :=
    fun _ => .value _ _
  have lit : Calls.evalExp φ (read ρ) (node (.EConst (.CInt 1 .IInt "1"))) = some I32.one := by
    rw [Calls.evalExp]; rfl
  cases op <;> try contradiction
  case Opreincr =>
    obtain ⟨old, w, v, hold, hv, hsem, hs⟩ :=
      update_parts (a := node (.EConst (.CInt 1 .IInt "1"))) (op := .Oadd) (op' := .Oadd) rfl he
    cases lit.symm.trans hv
    exact h.update hw.calls hi (one m) rfl hold (hsem ge) hs next
  case Opredecr =>
    obtain ⟨old, w, v, hold, hv, hsem, hs⟩ :=
      update_parts (a := node (.EConst (.CInt 1 .IInt "1"))) (op := .Osub) (op' := .Osub) rfl he
    cases lit.symm.trans hv
    exact h.update hw.calls hi (one m) rfl hold (hsem ge) hs next
  case Opostincr =>
    obtain ⟨old, w, v, hold, hv, hsem, hs⟩ :=
      update_parts (a := node (.EConst (.CInt 1 .IInt "1"))) (op := .Oadd) (op' := .Oadd) rfl he
    cases lit.symm.trans hv
    exact h.post hi (d := .Incr) hold (hsem ge) hs next
  case Opostdecr =>
    obtain ⟨old, w, v, hold, hv, hsem, hs⟩ :=
      update_parts (a := node (.EConst (.CInt 1 .IInt "1"))) (op := .Osub) (op' := .Osub) rfl he
    cases lit.symm.trans hv
    exact h.post hi (d := .Decr) hold (hsem ge) hs next

/-! ## From the static check -/

/-- The check of `effectOk` after lowering. -/
def coreOk (S : Sigs) (ids : List C.ident) : C.exp → Bool
  | .mk (.EBinop .Oassign (.mk (.EVar id) (.TInt .IInt [])) rhs (.TInt .IInt []))
      (.TInt .IInt []) => ids.contains id && expOk S ids rhs
  | a => expOk S ids a

theorem core_assign {ids : List C.ident} {l r : C.exp}
    (h : coreOk S ids (node (.EBinop .Oassign l r intTy))) :
    ∃ id, l = node (.EVar id) ∧ id ∈ ids ∧ expOk S ids r := by
  unfold coreOk at h
  split at h
  · rename_i he
    cases he
    simp only [Bool.and_eq_true, List.contains_iff_mem] at h
    exact ⟨_, rfl, h⟩
  · rw [expOk] at h
    simp [arithmetic] at h

/-- An expression statement in the fragment is one of four forms. -/
theorem effect_cases {ids : List C.ident} (h : effectOk S ids a) :
    (expOk S ids a ∧ lowerEffect a = a) ∨
    (∃ id b, a = assignmentNode id b ∧ id ∈ ids ∧ expOk S ids b) ∨
    (∃ id op bin b, a = updateNode id op b ∧ compound op = some bin ∧ id ∈ ids ∧ expOk S ids b) ∨
    ∃ id op, a = stepNode id op ∧ (stepOp op).isSome ∧ id ∈ ids := by
  have h' : coreOk S ids (lowerEffect a) := h
  clear h
  by_cases hl : lowerEffect a = a
  · rw [hl] at h'
    unfold coreOk at h'
    split at h'
    · simp only [Bool.and_eq_true, List.contains_iff_mem] at h'
      exact .inr (.inl ⟨_, _, rfl, h'⟩)
    · exact .inl ⟨h', hl⟩
  unfold lowerEffect at h' hl
  split at h'
  · rename_i op l
    cases hs : stepOp op with
    | none => simp [hs] at hl
    | some bin =>
      rw [hs] at h'
      obtain ⟨id, rfl, hid, _⟩ := core_assign h'
      exact .inr (.inr (.inr ⟨id, op, rfl, by simp [hs], hid⟩))
  · rename_i op l b
    cases hs : compound op with
    | none => simp [hs] at hl
    | some bin =>
      rw [hs] at h'
      obtain ⟨id, rfl, hid, hb⟩ := core_assign h'
      refine .inr (.inr (.inl ⟨id, op, bin, b, rfl, hs, hid, ?_⟩))
      rw [expOk] at hb
      simp only [Bool.and_eq_true] at hb
      exact hb.2
  · simp at hl

theorem CallEffect.ofCheck {ids : List C.ident} (hid : ∀ id ∈ ids, ∃ i, (id, i) ∈ Γ)
    (hS : Covers S Φ) (h : effectOk S ids a) : ∃ x, CallEffect Γ Φ S a x := by
  have hx := (CallExpr.ofCheck hid hS).1
  rcases effect_cases h with ⟨ha, hl⟩ | ⟨id, b, rfl, hm, hb⟩ | ⟨id, op, bin, b, rfl, hop, hm, hb⟩ |
    ⟨id, op, rfl, hop, hm⟩
  · obtain ⟨x, hx⟩ := hx a ha
    refine ⟨x, .discard hx hl ?_⟩
    intro φ ρ
    unfold Calls.execCore
    split
    · rw [expOk] at ha
      simp [arithmetic] at ha
    · cases Calls.evalExp φ (read ρ) a <;> rfl
  · obtain ⟨i, hi⟩ := hid id hm
    obtain ⟨x, hx⟩ := hx b hb
    exact ⟨_, .assign hi hx⟩
  · obtain ⟨i, hi⟩ := hid id hm
    obtain ⟨x, hx⟩ := hx b hb
    exact CallEffect.compound hi hx hop
  · obtain ⟨i, hi⟩ := hid id hm
    exact ⟨_, .step hi hop⟩

end LCC.Cfrontend.C2CProof.Calls
