/-
  The checker for units with objects in memory accepts every pair of trees
  that has a typing derivation. A rejection therefore means that there is
  none, not that the checker gave up.
-/
import LCC.Cparser.ElabObjectProof
import LCC.Cparser.ElabObjectMonotone

namespace LCC.Cparser.ElabProof.Objects

variable {W : World} {ρ : Scope}

private theorem verified {P : Prop} [Decidable P] (h : P) : verify (P := P) = some ⟨h⟩ :=
  dif_pos h

theorem checkNull_null : checkNull CSemantics.Objects.null = some ⟨rfl⟩ := rfl

theorem TypedConstant.checked {s e} (h : TypedConstant s e) : checkConstant s e = some ⟨h⟩ := by
  cases h with
  | number h => exact dif_pos ⟨rfl, h⟩
  | real => rfl
  | null => simp [checkConstant, checkNull_null]

theorem Aims.checked {N : CSemantics.Objects.Names} {k s p} (h : Aims N k s p) :
    checkAims N k s p = some ⟨h⟩ := by
  unfold checkAims
  simp only [verified h.place, bind, Option.bind_some]
  rw [verified h.type]
  rfl

mutual
theorem TypedExpr.checked {e t} (h : TypedExpr W ρ e t) : checkExpr W ρ e t = some ⟨h⟩ := by
  cases h with
  | const hl hn hy =>
      unfold checkExpr
      split
      · rename_i eq; cases hl.symm.trans eq
      · rename_i eq; cases hl.symm.trans eq
        simp [verified hn, verified hy]
  | char hl hn hy =>
      unfold checkExpr
      split
      · rename_i eq; cases hl.symm.trans eq
      · rename_i eq; cases hl.symm.trans eq
        simp [verified hn, verified hy]
  | real hl hr hy =>
      unfold checkExpr
      split
      · rename_i eq; cases hl.symm.trans eq
      · rename_i eq; cases hl.symm.trans eq
        simp [verified hr, verified hy]
  | string hs hy => simp [checkExpr, verified hs, verified hy]
  | var hx hr hy =>
      unfold checkExpr
      split
      · rename_i eq; cases hx.symm.trans eq
        simp [verified hr, verified hy]
      · rename_i no; exact absurd hx (no _ _)
  | enumerator hx hn hy =>
      unfold checkExpr
      split
      · rename_i eq; cases hx.symm.trans eq
        simp [verified hn, verified hy]
      · rename_i no; exact absurd hx (no _)
  | sizeofExpr hu hy | sizeofType hu hy | alignof hu hy =>
      simp [checkExpr, verified hu, verified hy]
  | function ht hf ha =>
      unfold checkExpr
      split
      · rename_i eq; cases ht.symm.trans eq
      · rename_i eq; cases ht.symm.trans eq
        simp [hf, ha.checked]
  | unary ht hf ha hy =>
      unfold checkExpr
      split
      · rename_i eq; cases ht.symm.trans eq
      · rename_i eq; cases ht.symm.trans eq
        simp [hf, ha.checked, verified hy]
  | binary hs ht ha hb hu hy =>
      unfold checkExpr
      rw [dif_pos rfl]
      split
      · rename_i eq eq'; cases hs.symm.trans eq; cases ht.symm.trans eq'
        simp [ha.checked, hb.checked, verified hu, verified hy]
      · rename_i no; exact absurd ht (no _ _ hs)
  | index ha hb hy => simp [checkExpr, ha.checked, hb.checked, verified hy]
  | offsetof hl hn hy =>
      unfold checkExpr
      split
      · rename_i eq; cases hl.symm.trans eq
      · rename_i eq; cases hl.symm.trans eq
        simp [verified hn, verified hy]
  | member ht ho h | arrow ht ho h =>
      have ih := h.checked
      rw [checkExpr]
      split
      · rename_i eq; cases ht.symm.trans eq
      · rename_i eq; cases ht.symm.trans eq
        split
        · rename_i eq; cases ho.symm.trans eq
        · rename_i eq; cases ho.symm.trans eq
          simp [ih]
  | cond hs ht hr hy hc ha hb =>
      unfold checkExpr
      split
      · rename_i eq eq'; cases hs.symm.trans eq; cases ht.symm.trans eq'
        split
        · rename_i eq; cases hr.symm.trans eq
        · rename_i eq; cases hr.symm.trans eq
          simp [verified hy, hc.checked, ha.checked, hb.checked]
      · rename_i no; exact absurd ht (no _ _ hs)
  | cast hu ha hy => simp [checkExpr, verified hu, ha.checked, verified hy]
  | literal ht hu hy hs hp h =>
      unfold checkExpr
      split
      · rename_i eq; cases ht.symm.trans eq
      · rename_i eq; cases ht.symm.trans eq
        simp only [verified hu, verified hy, bind, Option.bind_some]
        split
        · rename_i eq eq'; cases hs.symm.trans eq; cases hp.symm.trans eq'
          rw [h.checked]; rfl
        · rename_i no; exact absurd hp (no _ _ hs)
  | call hf hs hy => simp [checkExpr, hf.checked, hs.checked, verified hy]
  | generic hs h =>
      have := selection_size hs
      unfold checkExpr
      split
      · rename_i eq; cases hs.symm.trans eq
      · rename_i eq; cases hs.symm.trans eq
        simp [h.checked]
termination_by (sizeOf e, 0)
decreasing_by all_goals (simp_wf <;> omega)

theorem TypedAccess.checked {a t ops e} (h : TypedAccess W ρ a t ops e) :
    checkAccess W ρ a t ops e = some ⟨h⟩ := by
  match ops, h with
  | [], .nil h => simp [checkAccess, h.checked]
  | _ :: _, .cons h hy => simp [checkAccess, h.checked, verified hy]
termination_by (sizeOf a, ops.length + 1)
decreasing_by all_goals (simp_wf <;> omega)

theorem TypedOperand.checked {n e t} (h : TypedOperand W ρ n e t) :
    checkOperand W ρ n e t = some ⟨h⟩ := by
  rcases h.split with ⟨rfl, rfl⟩ | ⟨rfl, he⟩
  · simp [checkOperand, checkNull_null]
  · simp [checkOperand, he.checked]
termination_by (sizeOf e, 1)
decreasing_by all_goals (simp_wf <;> omega)

theorem TypedArgs.checked {es ts} (h : TypedArgs W ρ es ts) :
    checkArgs W ρ es ts = some ⟨h⟩ := by
  cases h with
  | nil => rw [checkArgs]
  | cons h hs => simp [checkArgs, h.checked, hs.checked]
termination_by (sizeOf es, 0)
decreasing_by all_goals (simp_wf <;> omega)

theorem TypedParts.checked {i : init_expression} {ss ps} (h : TypedParts W ρ ss ps)
    (within : ∀ s ∈ ss, s.Within (sizeOf i)) : checkParts W ρ i ss within ps = some ⟨h⟩ := by
  match ss, ps, h, within with
  | _, _, .nil, _ => rw [checkParts]
  | _ :: ss, _ :: ps, .expr ha he hs, within =>
      have := within _ List.mem_cons_self _ rfl
      have ih := hs.checked (i := i) fun s h => within s (List.mem_cons_of_mem _ h)
      simp [checkParts, ha.checked, he.checked, ih]
  | ⟨o, t, .number _⟩ :: ss, .give p e :: ps, .constant ha hc hs, within
  | ⟨o, t, .real⟩ :: ss, .give p e :: ps, .constant ha hc hs, within
  | ⟨o, t, .null⟩ :: ss, .give p e :: ps, .constant ha hc hs, within =>
      have ih := hs.checked (i := i) fun s h => within s (List.mem_cons_of_mem _ h)
      simp [checkParts, ha.checked, hc.checked, ih]
  | s :: ss, .zero (.mk (.EBinop .Oassign p e u) ty) :: ps, .zero ha hy hc hs, within =>
      have ih := hs.checked (i := i) fun s h => within s (List.mem_cons_of_mem _ h)
      simp [checkParts, ha.checked, verified hy, hc.checked, ih]
termination_by (sizeOf i, ss.length)
decreasing_by all_goals (simp_wf <;> omega)
end

theorem TypedSource.checked {s e} (h : TypedSource W ρ s e) : checkSource W ρ s e = some ⟨h⟩ := by
  cases h with
  | expr h => simp [checkSource, h.checked]
  | constant h =>
      cases s with
      | expr => cases h
      | number | real | null => simp [checkSource, h.checked]

theorem TypedStep.checked {k s e} (h : TypedStep W ρ k s e) : checkStep W ρ k s e = some ⟨h⟩ := by
  obtain ⟨ha, hy, he⟩ := id h
  simp [checkStep, ha.checked, verified hy, he.checked]

theorem TypedSteps.checked {k ss es} (h : TypedSteps W ρ k ss es) :
    checkSteps W ρ k ss es = some ⟨h⟩ := by
  induction h with
  | nil => rfl
  | cons h _ ih => simp [checkSteps, h.checked, ih]

theorem TypedInit.checked {fill t i id ty i'} (h : TypedInit W ρ fill t i id ty i') :
    checkInit W ρ fill t i id ty i' = some ⟨h⟩ := by
  obtain ⟨hs, he, steps⟩ := _root_.id h
  unfold checkInit
  split
  · rename_i eq eq'; cases hs.symm.trans eq; cases he.symm.trans eq'
    simp [steps.checked]
  · rename_i no; exact absurd he (no _ _ hs)

theorem TypedLocal.checked {l d} (h : TypedLocal W l d) : checkLocal W l d = some ⟨h⟩ := by
  cases h with
  | plain sto hr hi =>
      unfold checkLocal
      simp only [verified sto, verified hr, bind, Option.bind_some]
      split
      · rfl
      · rename_i no; exact absurd hi (by simpa using no)
  | init sto hr hi => simp [checkLocal, verified sto, verified hr, hi.checked]

theorem TypedLocals.checked {ls ds} (h : TypedLocals W ls ds) (rest : List C.stmt) :
    checkLocals W ls (ds ++ rest) = some ⟨ds, rest, rfl, h⟩ := by
  induction h with
  | nil => rfl
  | static hs _ ih => simp [checkLocals, hs, ih]
  | auto hs h _ ih => simp [checkLocals, hs, h.checked, ih]

theorem TypedAction.checked {a t} (h : TypedAction W ρ a t) :
    checkAction W ρ a t = some ⟨h⟩ := by
  cases h with
  | skip => rfl
  | expr he => simp [checkAction, he.checked]

theorem TypedTest.checked {a t} (h : TypedTest W ρ a t) : checkTest W ρ a t = some ⟨h⟩ := by
  cases h with
  | always => rfl
  | expr he => simp [checkTest, he.checked]

mutual
theorem TypedStmt.checked {sw ρ s t} (h : TypedStmt W sw ρ s t) :
    checkStmt W sw ρ s t = some ⟨h⟩ := by
  cases h with
  | skip | stop | next | leave => rw [checkStmt]
  | goto => simp [checkStmt]
  | computation he => simp [checkStmt, he.checked]
  | ret ho he => simp [checkStmt, verified ho, he.checked]
  | give ho hi hr hr' hv he =>
      unfold checkStmt
      split
      · rename_i eq; cases ho.symm.trans eq
      · rename_i eq; cases ho.symm.trans eq
        simp [verified hi, verified hr, verified hr', verified hv, he.checked]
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
      · rename_i eq; cases hk.symm.trans eq
      · rename_i eq; cases hk.symm.trans eq
        rw [hn.checked]
        simp [hc.checked, hj.checked, hb.checked]
  | switch he ht hb =>
      unfold checkStmt
      split
      · rename_i eq; cases ht.symm.trans eq
      · rename_i eq; cases ht.symm.trans eq
        simp [he.checked, hb.checked]
  | block hs => simp [checkStmt, hs.checked]
termination_by sizeOf s
decreasing_by all_goals (simp_wf <;> omega)

theorem TypedList.checked {sw ρ ss ts} (h : TypedList W sw ρ ss ts) :
    checkList W sw ρ ss ts = some ⟨h⟩ := by
  cases h with
  | nil => rw [checkList]
  | decl hk hn hs =>
      unfold checkList
      split
      · rename_i eq; cases hk.symm.trans eq
      · rename_i eq; cases hk.symm.trans eq
        rw [hn.checked]
        simp [hs.checked]
  | cons h hs =>
      have head := h.checked
      cases h <;> simp [checkList, head, hs.checked]
termination_by sizeOf ss
decreasing_by all_goals (simp_wf <;> omega)
end

theorem TypedBody.checked {d t b} (h : TypedBody d t b) : checkBody d b = some ⟨t, h⟩ := by
  cases h with
  | other ne => simp [checkBody, ne]
  | main name ret => simp [checkBody, name, CSemantics.Objects.number, verified ret]

theorem TypedFunction.checked {d f} (h : TypedFunction W d f) :
    checkFunction W d f = some ⟨h⟩ := by
  obtain ⟨temps, header, name, ret, type, params, hl, hp, hi, len, sizes, distinct, body, typed⟩ := id h
  unfold checkFunction
  simp only [verified temps, verified header, verified name, verified ret, verified type, verified params, bind,
    Option.bind_some]
  split
  · rename_i eq eq' eq''
    cases hl.symm.trans eq
    cases hp.symm.trans eq'
    cases hi.symm.trans eq''
    simp only [verified len, verified sizes, verified distinct, body.checked, typed.checked,
      Option.bind_some]
  · rename_i no; exact absurd hi (no _ _ _ hl hp)

theorem TypedObject.checked {a b} (h : TypedObject W a b) : checkObject W a b = some ⟨h⟩ := by
  cases h with
  | function h => simp [checkObject, h.checked]
  | zero => rfl
  | «variable» hr h => simp [checkObject, verified hr, h.checked]
  | external hx ht => simp [checkObject, verified hx, verified ht]

theorem TypedObjects.checked {as bs} (h : TypedObjects W as bs) :
    checkObjects W as bs = some ⟨h⟩ := by
  induction h with
  | nil => rfl
  | cons h _ ih => simp [checkObjects, h.checked, ih]

theorem TypedProgram.checked {src p N τ} (h : TypedProgram src p N τ) :
    checkProgram src p N τ = some ⟨h⟩ := by
  obtain ⟨ht, hn, env, ho, symbols, stamps, literals, extents, typed, typed'⟩ := id h
  unfold checkProgram
  split
  · rename_i eq eq' eq''
    cases ht.symm.trans eq
    cases hn.symm.trans eq'
    cases ho.symm.trans eq''
    simp only [verified env, verified symbols, verified stamps, verified literals,
      verified extents, typed.checked, typed'.checked, bind, Option.bind_some]
  · rename_i no; exact absurd ho (no _ _ _ ht hn)

/-! ## Units -/

/-- The validator decides the typing relation. -/
theorem validate_iff {src : List definition} {p : C.program} :
    validate src p = true ↔ TypedProgram src p (numbered src p) :=
  ⟨validate_typed, fun h => by rw [validate, h.checked]; rfl⟩

theorem validateTemps_iff {src : List definition} {p : C.program} :
    validateTemps src p = true ↔ ∃ N, CSemantics.Objects.names p (numbered src p) = some N ∧
      TypedProgram src (CSemantics.Objects.Temp.hide N p) (numbered src p) true :=
  ⟨validateTemps_typed, fun ⟨N, hn, h⟩ => by rw [validateTemps, hn]; simp only [h.checked]; rfl⟩

/-- For a checked pair, the source has the value exactly if the typed unit
    has it. -/
theorem validate_returns_iff {src : List definition} {p : C.program} (h : validate src p = true)
    {r : Int32} : Returns src r ↔ CSemantics.Objects.Returns p r := by
  simp only [Returns, CSemantics.Objects.Returns, (validate_sound h).2]

/-- The same for units that call external functions, for every behaviour of
    these functions. -/
theorem validate_behaves_iff {src : List definition} {p : C.program} (h : validate src p = true)
    {X : CSemantics.Objects.Model} {t : Trace} {r : Int32} :
    Behaves X src t r ↔ CSemantics.Objects.Behaves X p t r := by
  simp only [Behaves, CSemantics.Objects.Behaves, validate_behave h]

/-- The same for units with functions that return structures. -/
theorem validateTemps_behaves_iff {src : List definition} {p : C.program}
    (h : validateTemps src p = true) {X : CSemantics.Objects.Model} {t : Trace} {r : Int32} :
    Behaves X src t r true ↔ CSemantics.Objects.Temp.Behaves X p t r := by
  simp only [Behaves, CSemantics.Objects.Temp.Behaves, validateTemps_behave h]

end LCC.Cparser.ElabProof.Objects
