/-
  A discarded local update uses the same old destination value, binary
  operation and store as the assignment specified by CSemantics.lowerEffect.
-/
import LCC.Cfrontend.C2CLocalStore

namespace LCC.Cfrontend.C2CProof.Direct
open Cparser Ctypes Csyntax Cop C2C.Proof

structure Effect (Γ : Scope) (a : C.exp) (x : expr) : Prop where
  convert : ∀ env st d, Named Γ st → C2C.convertExpr env a st d = .ok ((x, st), d)
  rval : Ctyping.check_rval x = .ok ()
  eval : ∀ {ρ σ ge e m}, Live Γ ρ ge e m → CSemantics.execExp ρ a = some σ →
    ∃ m', evalDiscard ge e m x = some m' ∧ Live Γ σ ge e m'

abbrev updateNode (id : C.ident) (op : C.binary_operator) (a : C.exp) :=
  node (.EBinop op (node (.EVar id)) a intTy)

abbrev stepNode (id : C.ident) (op : C.unary_operator) :=
  node (.EUnop op (node (.EVar id)))

variable {Γ : Scope} {id : C.ident} {i : Ident} {a : C.exp} {x : expr}

/-- A successful source evaluation of the lowered assignment determines
    the old value, source operand, operation result and matching store. -/
theorem LocalExpr.update {op op'} {ρ σ : CSemantics.Store} {ge : Csem.genv}
    {e : Csem.env} {m : Mem} (ha : LocalExpr Γ a x) (hi : (id, i) ∈ Γ)
    (hop : C2C.convertBinaryOp op = some op')
    (hm : Live Γ ρ ge e m)
    (he : CSemantics.execCore ρ (assignmentNode id (updateNode id op a)) = some σ) :
    ∃ m', evalUpdate ge e m op' (.Evar i type_int32s) x type_int32s type_int32s = some m' ∧
      Live Γ σ ge e m' := by
  change (CSemantics.evalExp (CSemantics.read ρ) (updateNode id op a) >>=
    CSemantics.write ρ id.stamp) = some σ at he
  rw [CSemantics.evalExp, CSemantics.evalExp] at he
  simp only [bind, Option.bind_eq_some_iff] at he
  obtain ⟨v, ⟨old, hread, hopv⟩, hwrite⟩ := he
  obtain ⟨b, hb, hl⟩ := hm.reads id i hi old hread
  cases hr : CSemantics.evalExp (CSemantics.read ρ) a <;> rw [hr] at hopv
  · rw [binary_missing hop] at hopv
    contradiction
  case some w =>
    have hsem := binary_int hop old w ge m
    rw [hopv] at hsem
    obtain ⟨b', m', hb', hs, hm'⟩ := hm.store hi hwrite
    cases hb.symm.trans hb'
    have hloc : localBlock e (.Evar i type_int32s) = some b := by
      simp [localBlock, hb]
    refine ⟨m', update_iff.mpr ⟨rfl, b, .Mint32, .Vint w, .Vint old,
      hloc, rfl, ha.eval hm.reads hr ge, hl, ?_⟩, hm'⟩
    rw [ha.ty]
    have hloc' : localBlock e (.Eloc b POfs.zero .Full type_int32s) = some b := by
      simp [localBlock]
    have hc : plainChunk type_int32s = some .Mint32 := rfl
    have hcast : sem_cast (.Vint v) type_int32s type_int32s m = some (.Vint v) := rfl
    simp only [evalAssign, evalPure, typeof, ne_eq, not_true_eq_false, ↓reduceIte,
      hloc', hc, bind, Option.bind_some, hsem, Option.map_some, hcast, storev_int]
    exact hs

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

theorem Effect.compound {op op'} (hi : (id, i) ∈ Γ) (hx : LocalExpr Γ a x)
    (hop : C2C.convertBinaryAssignOp op = some op') :
    Effect Γ (updateNode id op a)
      (.Eassignop op' (.Evar i type_int32s) x type_int32s type_int32s) := by
  refine ⟨?_, rfl, ?_⟩
  · intro env st d hn
    rw [convertExpr_eq]
    generalize he : 8 * exprNodes (updateNode id op a) + 8 = n
    have hs : exprNodes (updateNode id op a) = 2 + exprNodes a + 1 + 1 := rfl
    obtain _ | _ | n := n <;> try omega
    rw [update_eq hop, bind_ok (hn.intern hi d),
      bind_ok (hx.worker env (n+1) (by omega) st d hn)]
    unfold Ctyping.eassignop
    rw [hx.rval, hx.ty]
    cases op' <;> rfl
  · intro ρ σ ge e m hm he
    have hc : ∃ bin, CSemantics.lowerEffect (updateNode id op a) =
        assignmentNode id (updateNode id bin a) ∧ C2C.convertBinaryOp bin = some op' := by
      cases op <;> simp only [C2C.convertBinaryAssignOp, Option.some.injEq] at hop <;>
        try contradiction
      all_goals subst op'
      case Oadd_assign => exact ⟨.Oadd, rfl, rfl⟩
      case Osub_assign => exact ⟨.Osub, rfl, rfl⟩
      case Omul_assign => exact ⟨.Omul, rfl, rfl⟩
      case Odiv_assign => exact ⟨.Odiv, rfl, rfl⟩
      case Omod_assign => exact ⟨.Omod, rfl, rfl⟩
      case Oand_assign => exact ⟨.Oand, rfl, rfl⟩
      case Oor_assign => exact ⟨.Oor, rfl, rfl⟩
      case Oxor_assign => exact ⟨.Oxor, rfl, rfl⟩
      case Oshl_assign => exact ⟨.Oshl, rfl, rfl⟩
      case Oshr_assign => exact ⟨.Oshr, rfl, rfl⟩
    obtain ⟨bin, hbin, hb⟩ := hc
    rw [CSemantics.execExp, hbin] at he
    exact hx.update hi hb hm he

def stepTarget (i : Ident) : C.unary_operator → expr
  | .Opreincr => Epreincr .Incr (.Evar i type_int32s) type_int32s
  | .Opredecr => Epreincr .Decr (.Evar i type_int32s) type_int32s
  | .Opostincr => .Epostincr .Incr (.Evar i type_int32s) type_int32s
  | .Opostdecr => .Epostincr .Decr (.Evar i type_int32s) type_int32s
  | _ => .Eval (.Vint I32.zero) type_int32s

theorem Effect.step {op : C.unary_operator} (hi : (id, i) ∈ Γ)
    (hop : (CSemantics.stepOp op).isSome) :
    Effect Γ (stepNode id op) (stepTarget i op) := by
  refine ⟨?_, ?_, ?_⟩
  · intro env st d hn
    have he : C2C.convertExpr env (stepNode id op) =
        (C2C.intern_string id.name >>= fun j => pure (stepTarget j op)) := by
      cases op <;> first | contradiction | rfl
    rw [he, bind_ok (hn.intern hi d)]
    rfl
  · cases op <;> first | contradiction | rfl
  · intro ρ σ ge e m hm he
    have one : LocalExpr Γ (node (.EConst (.CInt 1 .IInt "1")))
        (.Eval (.Vint I32.one) type_int32s) := (literal_correct 1 "1").localExpr
    cases op <;> try contradiction
    case Opreincr => exact one.update hi (op := .Oadd) (op' := .Oadd) rfl hm he
    case Opostincr => exact one.update hi (op := .Oadd) (op' := .Oadd) rfl hm he
    case Opredecr => exact one.update hi (op := .Osub) (op' := .Osub) rfl hm he
    case Opostdecr => exact one.update hi (op := .Osub) (op' := .Osub) rfl hm he

end LCC.Cfrontend.C2CProof.Direct
