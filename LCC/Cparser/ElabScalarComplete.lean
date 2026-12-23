/-
  The checker for units over all integer types accepts every pair of trees
  that has a typing derivation. A rejection therefore means that there is
  none, not that the checker gave up.
-/
import LCC.Cparser.ElabScalarProof

namespace LCC.Cparser.ElabProof.Scalars

variable {Δ : Globals}

private theorem verified {P : Prop} [Decidable P] (h : P) : verify (P := P) = some ⟨h⟩ :=
  dif_pos h

mutual
  theorem TypedExpr.checked {Θ e t k} (h : TypedExpr Δ Θ e t k) :
      checkExpr Δ Θ e t = some ⟨k, h⟩ := by
    cases h with
    | const lit num =>
        unfold checkExpr ty
        rw [dif_pos ⟨rfl, rfl⟩]
        split
        · rename_i eq
          cases lit.symm.trans eq
          rw [dif_pos ⟨rfl, num⟩]
        · rename_i eq
          cases lit.symm.trans eq
    | char hc num =>
        unfold ty
        rw [checkExpr]
        split
        · rename_i eq
          cases hc.symm.trans eq
          rw [dif_pos num]
        · rename_i eq
          cases hc.symm.trans eq
    | var hx =>
        unfold ty
        rw [checkExpr]
        split
        · rename_i eq
          cases hx.symm.trans eq
          rw [dif_pos ⟨rfl, rfl⟩]
        · rename_i eq
          cases hx.symm.trans eq
    | unary op hr ha => simp [checkExpr, ty, verified op, ha.checked, verified hr]
    | binary hr ha hb => simp [checkExpr, ty, ha.checked, hb.checked, verified hr]
    | cond hc ha hb => simp [checkExpr, ty, hc.checked, ha.checked, hb.checked]
    | cast hs ha => simp [checkExpr, ty, verified hs, ha.checked]
    | call free known callable params hs =>
        unfold checkExpr ty
        split
        · rename_i eq
          cases known.symm.trans eq
          rw [dif_pos ⟨callable, rfl, rfl⟩, verified params, hs.checked]
          rfl
        · rename_i no
          exact absurd known (no _ free)

  theorem TypedArgs.checked {Θ es ts n} (h : TypedArgs Δ Θ es ts n) :
      checkArgs Δ Θ es ts n = some ⟨h⟩ := by
    cases h with
    | nil => rw [checkArgs]
    | cons h hs => simp [checkArgs, h.checked, hs.checked]
end

theorem TypedName.checked {Θ k s t i} (h : TypedName Δ Θ k s t i) :
    checkName Δ Θ k s t = some ⟨i, h⟩ := by
  cases h with
  | plain => simp [checkName, ty]
  | init he => simp [checkName, ty, he.checked]

theorem TypedNames.checked {k Θ ns ds Ξ} (h : TypedNames Δ k Θ ns ds Ξ) (rest : List C.stmt) :
    checkNames Δ k Θ ns (ds ++ rest) = some ⟨ds, rest, Ξ, rfl, h⟩ := by
  induction h with
  | nil => rfl
  | cons h _ ih => simp [checkNames, h.checked, ih]

theorem TypedAction.checked {Θ a t} (h : TypedAction Δ Θ a t) :
    checkAction Δ Θ a t = some ⟨h⟩ := by
  cases h with
  | skip => rfl
  | expr he => simp [checkAction, he.checked]

theorem TypedTest.checked {Θ a t} (h : TypedTest Δ Θ a t) : checkTest Δ Θ a t = some ⟨h⟩ := by
  cases h with
  | always => rfl
  | expr he => simp [checkTest, he.checked]

mutual
  theorem TypedStmt.checked {sw Θ s t} (h : TypedStmt Δ sw Θ s t) :
      checkStmt Δ sw Θ s t = some ⟨h⟩ := by
    cases h with
    | skip | stop | next => rw [checkStmt]
    | goto => simp [checkStmt]
    | computation he | ret he => simp [checkStmt, he.checked]
    | label hs => simp [checkStmt, hs.checked]
    | case hv hs => simp [checkStmt, verified hv, hs.checked]
    | default hs => simp [checkStmt, hs.checked]
    | ifThen hc ha => simp [checkStmt, hc.checked, ha.checked]
    | ifElse hc ha hb => simp [checkStmt, hc.checked, ha.checked, hb.checked]
    | «while» hc hb | doWhile hc hb => simp [checkStmt, hc.checked, hb.checked]
    | @«for» _ _ i _ _ _ _ _ _ _ _ _ hi hc hj hb =>
        cases i <;> simp [checkStmt, hi.checked, hc.checked, hj.checked, hb.checked]
    | forDecl hk hn hc hj hb =>
        unfold checkStmt
        split
        · rename_i eq
          cases hk.symm.trans eq
        · rename_i eq
          cases hk.symm.trans eq
          rw [hn.checked]
          simp [hc.checked, hj.checked, hb.checked]
    | switch he hb => simp [checkStmt, he.checked, hb.checked]
    | block hs => simp [checkStmt, hs.checked]

  theorem TypedList.checked {sw Θ ss ts} (h : TypedList Δ sw Θ ss ts) :
      checkList Δ sw Θ ss ts = some ⟨h⟩ := by
    cases h with
    | nil => rw [checkList]
    | decl hk hn hs =>
        unfold checkList
        split
        · rename_i eq
          cases hk.symm.trans eq
        · rename_i eq
          cases hk.symm.trans eq
          rw [hn.checked]
          simp [hs.checked]
    | cons h hs =>
        have head := h.checked
        cases h <;> simp [checkList, head, hs.checked]
end

theorem TypedParams.checked {Θ ps qs Ξ} (h : TypedParams Θ ps qs Ξ) :
    checkParams Θ ps qs = some ⟨Ξ, h⟩ := by
  induction h with
  | nil => rfl
  | cons _ ih => simp [checkParams, ty, ih]

theorem TypedBody.checked {x k t b} (h : TypedBody x k t b) : checkBody x k b = some ⟨t, h⟩ := by
  cases h with
  | other ne => simp [checkBody, ne]
  | main => simp [checkBody, ty]

theorem TypedFunction.checked {d f} (h : TypedFunction Δ d f) :
    checkFunction Δ d f = some ⟨h⟩ := by
  obtain ⟨header, name, ret, locals, params, body, typed, distinct⟩ := id h
  have kind : isKind d.ret f.fd_ret = some ⟨ret⟩ := by
    obtain ⟨_, _, _, _, r, _, _, _, _⟩ := f
    dsimp only at ret
    subst ret
    simp [isKind, ty]
  simp [checkFunction, verified header, verified name, kind, locals, params.checked, body.checked,
    verified distinct, typed.checked]

theorem TypedProto.checked {x s d i} (h : TypedProto x s d i) :
    checkProto x s d = some ⟨i, h⟩ := by
  obtain ⟨name, sto, ps⟩ := id h
  unfold checkProto ty
  dsimp only
  rw [dif_pos ⟨rfl, name, sto, ps⟩]

theorem TypedUnit.checked {is p Ξ} (h : TypedUnit Δ is p Ξ) :
    checkUnit Δ is p = some ⟨Ξ, h⟩ := by
  induction h with
  | nil => rfl
  | declare head hp he _ ih =>
      unfold checkUnit
      rw [dif_pos head]
      dsimp only
      rw [hp.checked]
      simp only [bind, Option.bind_some]
      split
      · rename_i eq
        cases he.symm.trans eq
      · rename_i eq
        cases he.symm.trans eq
        rw [ih]
        rfl
  | drop head he _ ih =>
      unfold checkUnit
      rw [dif_neg (by simp [head])]
      split
      · rename_i eq
        cases he.symm.trans eq
      · rename_i eq
        cases he.symm.trans eq
        rw [ih]
        rfl
  | define he hf _ ih =>
      unfold checkUnit
      split
      · rename_i eq
        cases he.symm.trans eq
      · rename_i eq
        cases he.symm.trans eq
        rw [hf.checked, ih]
        rfl

theorem validate_complete {src p} (h : TypedProgram src p) : validate src p = true := by
  obtain ⟨items, unit, typed, distinct⟩ := h
  unfold validate checkProgram
  split
  · rename_i eq _
    cases items.symm.trans eq
    simp [typed.checked, verified distinct]
  · rename_i no
    exact absurd unit (no _ _ items)

theorem validate_iff {src p} : validate src p = true ↔ TypedProgram src p :=
  ⟨validate_typed, validate_complete⟩

end LCC.Cparser.ElabProof.Scalars
