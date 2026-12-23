/-
  C2C converts every expression of the scalar fragment to the tree which
  `trE` gives. The static check of ScalarShape is the only premise.
-/
import LCC.Cfrontend.C2CScalarTree
import LCC.Cparser.ScalarValues

namespace LCC.Cfrontend.C2CProof.Scalars
open Cparser Cparser.CSemantics Ctypes Csyntax Cop Direct C2C.Proof
open Cparser.CSemantics.Scalars
open Calls (Step special specialNames)
open private convertCallFuel convertCallDefaultFuel convertExprListFuel expListNodes
  convertLvalueFuel from LCC.Cfrontend.C2C

/-! ## Retyping checks on integer types -/

theorem check_cast_int {t u : Ctypes.type} (ht : IntType t) (hu : IntType u) :
    Ctyping.check_cast t u = .ok () := by
  cases ht with
  | int sz => cases hu with
    | int sz' => cases sz' <;> rfl
    | long => rfl
  | long => cases hu with
    | int sz' => cases sz' <;> rfl
    | long => rfl

theorem check_bool_int {t : Ctypes.type} (ht : IntType t) : Ctyping.check_bool t = .ok () := by
  cases ht with
  | int sz => cases sz <;> rfl
  | long => rfl

theorem incrdecr_int (k : C.ikind) : IntType (incrdecr_type (kindType k)) := by
  cases k <;> first | exact .int _ _ _ | exact .long _ _

theorem step_type (d : incr_or_decr) (k : C.ikind) :
    Ctyping.type_binop (stepOp d) (kindType k) type_int32s =
      .ok (incrdecr_type (kindType k)) := by
  cases d <;> cases k <;> rfl

/-! ## Conversion of one node -/

/-- What the conversion of an expression gives. -/
structure Expr (a : C.exp) : Prop where
  conv : ∀ env n, exprNodes a ≤ n → Conv (exprWorker n env a) (trE · a)
  kind : ∃ k, a.etyp = .TInt k []
  rval : ∀ F, Ctyping.check_rval (trE F a) = .ok ()
  ty : ∀ F, typeof (trE F a) = cty a.etyp

/-- The left side of an assignment. -/
structure Lval (a : C.exp) : Prop where
  conv : ∀ env n, 1 ≤ n → Conv (convertLvalueFuel n env a) (trL · a)
  kind : ∃ k, a.etyp = .TInt k []
  lval : ∀ F, Ctyping.check_lval (trL F a) = .ok ()
  ty : ∀ F, typeof (trL F a) = cty a.etyp

structure Args (as : List C.exp) (ks : List C.ikind) : Prop where
  conv : ∀ env n, expListNodes as ≤ n → Conv (convertExprListFuel n env as) (trA · as)
  kind : ∀ a ∈ as, ∃ k, a.etyp = .TInt k []
  rvals : ∀ F, Ctyping.check_rvals (trA F as) = .ok ()
  types : ∀ F, Ctyping.check_arguments (trA F as) (ks.map kindType) = .ok ()

variable {a b c : C.exp} {ty : C.typ}

theorem Expr.int (h : Expr a) : IntType (cty a.etyp) := by
  obtain ⟨k, hk⟩ := h.kind
  rw [hk]
  exact kindType_int k

theorem Expr.convert (h : Expr a) (env : Env.t) :
    Conv (C2C.convertExpr env a) (trE · a) := by
  rw [convertExpr_eq]
  exact h.conv env _ (by omega)

theorem Expr.constant (n : Int) (k : C.ikind) (s : String) (hk : constantKind k)
    (ht : hasType ty (.ok (kindType k))) : Expr (.mk (.EConst (.CInt n k s)) ty) := by
  obtain ⟨k', rfl, he⟩ := hasType_inv ht
  have he : kindType k = kindType k' := Res.ok.inj he
  refine ⟨fun env f hf => ?_, ⟨k', rfl⟩, fun _ => rfl, fun _ => ?_⟩
  · obtain _ | f := f
    · change 2 ≤ 0 at hf; omega
    · refine .neutral fun st d => ?_
      cases k <;> first | contradiction | rfl
  · exact he

theorem Lval.var (id : C.ident) (k : C.ikind) : Lval (.mk (.EVar id) (.TInt k [])) := by
  refine ⟨fun env f hf => ?_, ⟨k, rfl⟩, fun _ => rfl, fun _ => rfl⟩
  obtain _ | f := f
  · omega
  · change Conv (do
      let i ← C2C.intern_string id.name
      let t ← C2C.convertTyp env (.TInt k [])
      pure (expr.Evar i t)) _
    rw [convertTyp_int]
    exact (Conv.intern id.name).bind (h := fun i _ => expr.Evar i (kindType k)) fun _ => .pure _

theorem Expr.var (id : C.ident) (k : C.ikind) : Expr (.mk (.EVar id) (.TInt k [])) := by
  refine ⟨fun env f hf => ?_, ⟨k, rfl⟩, fun _ => rfl, fun _ => rfl⟩
  have hf : 2 ≤ f := hf
  obtain _ | _ | f := f <;> try omega
  change Conv (do
    let l ← convertLvalueFuel (f+1) env (.mk (.EVar id) (.TInt k []))
    C2C.ewrap (Ctyping.evalof l)) _
  exact ((Lval.var id k).conv env (f+1) (by omega)).wrap₁ (h := fun l => .Evalof l (typeof l)) fun _ => rfl

theorem Lval.ofPlace (h : Expr a) (hp : isPlace a) : Lval a := by
  obtain ⟨k, hk⟩ := h.kind
  unfold isPlace place at hp
  split at hp
  · cases hk
    exact .var _ _
  · contradiction

theorem Lval.int (h : Lval a) : IntType (cty a.etyp) := by
  obtain ⟨k, hk⟩ := h.kind
  rw [hk]
  exact kindType_int k

theorem operand_kind {k : C.ikind} (h : a.etyp = .TInt k []) : operand a.etyp = .ok (cty a.etyp) := by
  rw [h]; rfl

theorem Expr.operand (h : Expr a) : operand a.etyp = .ok (cty a.etyp) := operand_kind h.kind.choose_spec

theorem Expr.plus {op : C.unary_operator} (hop : Scalars.unary op = .same) (h : Expr a)
    (ht : hasType ty (Scalars.operand a.etyp)) : Expr (.mk (.EUnop op a) ty) := by
  cases op <;> try contradiction
  obtain ⟨k, rfl, he⟩ := hasType_inv ht
  rw [h.operand] at he
  refine ⟨fun env n hn => ?_, ⟨k, rfl⟩, h.rval, fun F => ?_⟩
  · change exprNodes a + 1 + 1 ≤ n at hn
    obtain _ | n := n
    · omega
    · exact h.conv env n (by omega)
  · exact (h.ty F).trans (Res.ok.inj he)

theorem Expr.unop {op : C.unary_operator} {u : unary_operation}
    (hop : Scalars.unary op = .value u) (h : Expr a)
    (ht : hasType ty (do Ctyping.type_unop u (← Scalars.operand a.etyp))) :
    Expr (.mk (.EUnop op a) ty) := by
  obtain ⟨k, rfl, he⟩ := hasType_inv ht
  rw [h.operand] at he
  have tree : ∀ F, trE F (.mk (.EUnop op a) (.TInt k [])) = .Eunop u (trE F a) (kindType k) := by
    intro F; rw [trE, hop]; rfl
  refine ⟨fun env n hn => ?_, ⟨k, rfl⟩, fun F => by rw [tree]; rfl, fun F => by rw [tree]; rfl⟩
  simp only [tree]
  have hn : exprNodes a + 1 + 1 ≤ n := hn
  obtain _ | n := n
  · omega
  have start : exprWorker (n+1) env (.mk (.EUnop op a) (.TInt k [])) =
      (do C2C.ewrap (Ctyping.eunop u (← exprWorker n env a))) := by
    cases op <;> cases hop <;> rfl
  rw [start]
  refine (h.conv env n (by omega)).wrap₁ (h := fun x => .Eunop u x (kindType k)) fun G => ?_
  unfold Ctyping.eunop
  rw [h.rval, h.ty]
  change (do let t ← Ctyping.type_unop u (cty a.etyp); .ok _) = _
  rw [show Ctyping.type_unop u (cty a.etyp) = _ from he]
  rfl

theorem Expr.step {op : C.unary_operator} {d : incr_or_decr} {first : Bool}
    (hop : Scalars.unary op = .step d first) (h : Expr a) (hp : isPlace a)
    (ht : hasType ty (Scalars.operand a.etyp)) : Expr (.mk (.EUnop op a) ty) := by
  obtain ⟨k, rfl, he⟩ := hasType_inv ht
  have hl := Lval.ofPlace h hp
  rw [h.operand] at he
  have he : cty a.etyp = kindType k := Res.ok.inj he
  have tree : ∀ F, trE F (.mk (.EUnop op a) (.TInt k [])) =
      if first then .Eassignop (stepOp d) (trL F a) one (incrdecr_type (kindType k)) (kindType k)
      else .Epostincr d (trL F a) (kindType k) := by
    intro F; rw [trE, hop, he]; cases first <;> rfl
  refine ⟨fun env n hn => ?_, ⟨k, rfl⟩, fun F => by rw [tree]; cases first <;> rfl,
    fun F => by rw [tree]; cases first <;> rfl⟩
  simp only [tree]
  have hn : exprNodes a + 1 + 1 ≤ n := hn
  obtain _ | n := n
  · omega
  cases first
  · have start : exprWorker (n+1) env (.mk (.EUnop op a) (.TInt k [])) =
        (do C2C.ewrap (Ctyping.epostincrdecr d (← convertLvalueFuel n env a))) := by
      cases op <;> cases hop <;> rfl
    rw [start]
    refine (hl.conv env n (by omega)).wrap₁ (h := fun x => .Epostincr d x (kindType k)) fun G => ?_
    unfold Ctyping.epostincrdecr
    rw [hl.lval, hl.ty, he]
    have h₁ := step_type d k
    have h₂ := check_cast_int (incrdecr_int k) (kindType_int k)
    cases d <;> (change Ctyping.type_binop _ _ _ = _ at h₁; simp only [stepOp] at h₁; simp only [h₁]; simp [h₂, bind, Res.bind])
  · have start : exprWorker (n+1) env (.mk (.EUnop op a) (.TInt k [])) =
        (do C2C.ewrap (Ctyping.eassignop (stepOp d) (← convertLvalueFuel n env a) one)) := by
      cases op <;> cases hop <;> rfl
    rw [start]
    refine (hl.conv env n (by omega)).wrap₁
      (h := fun x => .Eassignop (stepOp d) x one (incrdecr_type (kindType k)) (kindType k)) fun G => ?_
    unfold Ctyping.eassignop
    rw [hl.lval, hl.ty, he, show typeof one = type_int32s from rfl, step_type,
      show Ctyping.check_rval one = .ok () from rfl]
    simp [check_cast_int (incrdecr_int k) (kindType_int k), bind, Res.bind]

theorem Expr.binop {op : C.binary_operator} {o : binary_operation} {tyop : C.typ}
    (hop : Scalars.binary op = .value o) (ha : Expr a) (hb : Expr b)
    (ht : hasType ty (do Ctyping.type_binop o (← Scalars.operand a.etyp) (← Scalars.operand b.etyp))) :
    Expr (.mk (.EBinop op a b tyop) ty) := by
  obtain ⟨k, rfl, he⟩ := hasType_inv ht
  rw [ha.operand, hb.operand] at he
  have tree : ∀ F, trE F (.mk (.EBinop op a b tyop) (.TInt k [])) =
      .Ebinop o (trE F a) (trE F b) (kindType k) := by
    intro F; rw [trE, hop]; rfl
  refine ⟨fun env n hn => ?_, ⟨k, rfl⟩, fun F => by rw [tree]; rfl, fun F => by rw [tree]; rfl⟩
  simp only [tree]
  have hn : exprNodes a + exprNodes b + 1 + 1 ≤ n := hn
  obtain _ | n := n
  · omega
  have start : exprWorker (n+1) env (.mk (.EBinop op a b tyop) (.TInt k [])) =
      (do
        let y ← exprWorker n env b
        let x ← exprWorker n env a
        C2C.ewrap (Ctyping.ebinop o x y)) := by
    cases op <;> cases hop <;> rfl
  rw [start]
  refine (hb.conv env n (by omega)).wrap₂ (ha.conv env n (by omega))
    (h := fun y x => .Ebinop o x y (kindType k)) fun G H => ?_
  unfold Ctyping.ebinop
  rw [ha.rval, hb.rval, ha.ty, hb.ty]
  change (do let t ← Ctyping.type_binop o (cty a.etyp) (cty b.etyp); .ok _) = _
  rw [show Ctyping.type_binop o (cty a.etyp) (cty b.etyp) = _ from he]
  rfl

theorem Expr.comma {op : C.binary_operator} {tyop : C.typ} (hop : Scalars.binary op = .comma)
    (ha : Expr a) (hb : Expr b) (ht : hasType ty (Scalars.operand b.etyp)) :
    Expr (.mk (.EBinop op a b tyop) ty) := by
  cases op <;> try contradiction
  obtain ⟨k, rfl, he⟩ := hasType_inv ht
  rw [hb.operand] at he
  have he : cty b.etyp = kindType k := Res.ok.inj he
  refine ⟨fun env n hn => ?_, ⟨k, rfl⟩, fun _ => rfl, fun _ => rfl⟩
  have hn : exprNodes a + exprNodes b + 1 + 1 ≤ n := hn
  obtain _ | n := n
  · omega
  change Conv (do
    let y ← exprWorker n env b
    let x ← exprWorker n env a
    C2C.ewrap (Ctyping.ecomma x y)) fun F => .Ecomma (trE F a) (trE F b) (kindType k)
  refine (hb.conv env n (by omega)).wrap₂ (ha.conv env n (by omega))
    (h := fun y x => .Ecomma x y (kindType k)) fun G H => ?_
  unfold Ctyping.ecomma
  rw [ha.rval, hb.rval, hb.ty, he]
  rfl

theorem Expr.both {op : C.binary_operator} {tyop : C.typ} (hop : Scalars.binary op = .both)
    (ha : Expr a) (hb : Expr b) (ht : hasType ty intType) :
    Expr (.mk (.EBinop op a b tyop) ty) := by
  cases op <;> try contradiction
  obtain ⟨k, rfl, he⟩ := hasType_inv ht
  refine ⟨fun env n hn => ?_, ⟨k, rfl⟩, fun _ => rfl, fun _ => Res.ok.inj he⟩
  have hn : exprNodes a + exprNodes b + 1 + 1 ≤ n := hn
  obtain _ | n := n
  · omega
  change Conv (do
    let y ← exprWorker n env b
    let x ← exprWorker n env a
    C2C.ewrap (Ctyping.eseqand x y)) fun F => .Eseqand (trE F a) (trE F b) type_int32s
  refine (hb.conv env n (by omega)).wrap₂ (ha.conv env n (by omega))
    (h := fun y x => .Eseqand x y type_int32s) fun G H => ?_
  unfold Ctyping.eseqand
  rw [ha.rval, hb.rval, ha.ty, hb.ty, check_bool_int ha.int, check_bool_int hb.int]
  rfl

theorem Expr.either {op : C.binary_operator} {tyop : C.typ} (hop : Scalars.binary op = .either)
    (ha : Expr a) (hb : Expr b) (ht : hasType ty intType) :
    Expr (.mk (.EBinop op a b tyop) ty) := by
  cases op <;> try contradiction
  obtain ⟨k, rfl, he⟩ := hasType_inv ht
  refine ⟨fun env n hn => ?_, ⟨k, rfl⟩, fun _ => rfl, fun _ => Res.ok.inj he⟩
  have hn : exprNodes a + exprNodes b + 1 + 1 ≤ n := hn
  obtain _ | n := n
  · omega
  change Conv (do
    let y ← exprWorker n env b
    let x ← exprWorker n env a
    C2C.ewrap (Ctyping.eseqor x y)) fun F => .Eseqor (trE F a) (trE F b) type_int32s
  refine (hb.conv env n (by omega)).wrap₂ (ha.conv env n (by omega))
    (h := fun y x => .Eseqor x y type_int32s) fun G H => ?_
  unfold Ctyping.eseqor
  rw [ha.rval, hb.rval, ha.ty, hb.ty, check_bool_int ha.int, check_bool_int hb.int]
  rfl

theorem quiet_bitfield (env : Env.t) (id : C.ident) (t : C.typ) :
    C2C.check_volatile_bitfield env (.mk (.EVar id) t) = pure () := rfl

theorem quiet_volatile (env : Env.t) {t : C.typ} (h : ∃ k, t = .TInt k []) :
    Cutil.is_composite_type env t = false := by
  obtain ⟨k, rfl⟩ := h
  rfl

theorem isPlace_inv (h : isPlace a) : ∃ id t, a = .mk (.EVar id) t := by
  unfold isPlace place at h
  split at h
  · exact ⟨_, _, rfl⟩
  · contradiction

theorem Expr.assign {op : C.binary_operator} {tyop : C.typ} (hop : Scalars.binary op = .assign)
    (ha : Expr a) (hb : Expr b) (hp : isPlace a) (ht : hasType ty (Scalars.operand a.etyp)) :
    Expr (.mk (.EBinop op a b tyop) ty) := by
  cases op <;> try contradiction
  obtain ⟨k, rfl, he⟩ := hasType_inv ht
  have hl := Lval.ofPlace ha hp
  rw [ha.operand] at he
  have he : cty a.etyp = kindType k := Res.ok.inj he
  refine ⟨fun env n hn => ?_, ⟨k, rfl⟩, fun _ => rfl, fun _ => he⟩
  have hn : exprNodes a + exprNodes b + 1 + 1 ≤ n := hn
  obtain _ | n := n
  · omega
  have start : exprWorker (n+1) env (.mk (.EBinop .Oassign a b tyop) (.TInt k [])) =
      (do
        let x ← convertLvalueFuel n env a
        let y ← exprWorker n env b
        C2C.ewrap (Ctyping.eassign x y)) := by
    obtain ⟨id, t, rfl⟩ := isPlace_inv hp
    obtain ⟨_, ha⟩ := ha.kind
    obtain ⟨_, hb⟩ := hb.kind
    cases ha
    obtain ⟨d, t⟩ := b
    cases hb
    rfl
  rw [start]
  change Conv _ fun F => expr.Eassign (trL F a) (trE F b) (cty a.etyp)
  rw [he]
  refine (hl.conv env n (by omega)).wrap₂ (hb.conv env n (by omega))
    (h := fun x y => .Eassign x y (kindType k)) fun G H => ?_
  unfold Ctyping.eassign
  rw [hl.lval, hb.rval, hl.ty, hb.ty, check_cast_int hb.int hl.int, he]
  rfl

theorem Expr.update {op : C.binary_operator} {o : binary_operation} {tyop : C.typ}
    (hop : Scalars.binary op = .update o)
    (ha : Expr a) (hb : Expr b) (hp : isPlace a) (ht : hasType ty (Scalars.operand a.etyp))
    (ho : hasType tyop
      (do Ctyping.type_binop o (← Scalars.operand a.etyp) (← Scalars.operand b.etyp))) :
    Expr (.mk (.EBinop op a b tyop) ty) := by
  obtain ⟨k, rfl, he⟩ := hasType_inv ht
  obtain ⟨j, rfl, hj⟩ := hasType_inv ho
  have hl := Lval.ofPlace ha hp
  rw [ha.operand, hb.operand] at hj
  rw [ha.operand] at he
  have he : cty a.etyp = kindType k := Res.ok.inj he
  have tree : ∀ F, trE F (.mk (.EBinop op a b (.TInt j [])) (.TInt k [])) =
      .Eassignop o (trL F a) (trE F b) (kindType j) (kindType k) := by
    intro F; rw [trE, hop, he]; rfl
  refine ⟨fun env n hn => ?_, ⟨k, rfl⟩, fun F => by rw [tree]; rfl, fun F => by rw [tree]; rfl⟩
  simp only [tree]
  have hn : exprNodes a + exprNodes b + 1 + 1 ≤ n := hn
  obtain _ | n := n
  · omega
  have start : exprWorker (n+1) env (.mk (.EBinop op a b (.TInt j [])) (.TInt k [])) =
      (do
        let x ← convertLvalueFuel n env a
        let y ← exprWorker n env b
        C2C.ewrap (Ctyping.eassignop o x y)) := by
    obtain ⟨id, t, rfl⟩ := isPlace_inv hp
    cases op <;> cases hop <;> rfl
  rw [start]
  refine (hl.conv env n (by omega)).wrap₂ (hb.conv env n (by omega))
    (h := fun x y => .Eassignop o x y (kindType j) (kindType k)) fun G H => ?_
  unfold Ctyping.eassignop
  rw [hl.lval, hb.rval, hl.ty, hb.ty]
  change (do
    let t ← Ctyping.type_binop o (cty a.etyp) (cty b.etyp)
    let _ ← Ctyping.check_cast t (cty a.etyp)
    .ok _) = _
  rw [show Ctyping.type_binop o (cty a.etyp) (cty b.etyp) = _ from hj, he]
  change (do
    let _ ← Ctyping.check_cast (kindType j) (kindType k)
    .ok _) = _
  rw [check_cast_int (kindType_int j) (kindType_int k)]
  rfl

theorem Expr.cond (ha : Expr a) (hb : Expr b) (hc : Expr c)
    (ht : hasType ty
      (do Ctyping.type_conditional (← Scalars.operand b.etyp) (← Scalars.operand c.etyp))) :
    Expr (.mk (.EConditional a b c) ty) := by
  obtain ⟨k, rfl, he⟩ := hasType_inv ht
  rw [hb.operand, hc.operand] at he
  refine ⟨fun env n hn => ?_, ⟨k, rfl⟩, fun _ => rfl, fun _ => rfl⟩
  have hn : exprNodes a + exprNodes b + exprNodes c + 1 + 1 ≤ n := hn
  obtain _ | n := n
  · omega
  change Conv (do
    let z ← exprWorker n env c
    let y ← exprWorker n env b
    let x ← exprWorker n env a
    C2C.ewrap (Ctyping.econdition x y z))
      fun F => .Econdition (trE F a) (trE F b) (trE F c) (kindType k)
  refine (hc.conv env n (by omega)).wrap₃ (hb.conv env n (by omega)) (ha.conv env n (by omega))
    (h := fun z y x => .Econdition x y z (kindType k)) fun G H K => ?_
  unfold Ctyping.econdition
  rw [ha.rval, hb.rval, hc.rval, ha.ty, hb.ty, hc.ty, check_bool_int ha.int]
  change (do let t ← Ctyping.type_conditional (cty b.etyp) (cty c.etyp); .ok _) = _
  rw [show Ctyping.type_conditional (cty b.etyp) (cty c.etyp) = _ from he]
  rfl

theorem Expr.cast {u : C.typ} (ha : Expr a) (ht : hasType ty (Scalars.operand u)) :
    Expr (.mk (.ECast u a) ty) := by
  obtain ⟨k, rfl, he⟩ := hasType_inv ht
  obtain ⟨j, rfl, hj⟩ := operand_inv he
  refine ⟨fun env n hn => ?_, ⟨k, rfl⟩, fun _ => rfl, fun _ => hj.symm⟩
  have hn : exprNodes a + 1 + 1 ≤ n := hn
  obtain _ | n := n
  · omega
  change Conv (do
    let x ← exprWorker n env a
    let t ← C2C.convertTyp env (.TInt j [])
    C2C.ewrap (Ctyping.ecast t x)) fun F => .Ecast (trE F a) (kindType j)
  rw [convertTyp_int]
  refine (ha.conv env n (by omega)).wrap₁ (h := fun x => .Ecast x (kindType j)) fun G => ?_
  unfold Ctyping.ecast
  rw [ha.rval, ha.ty, check_cast_int ha.int (kindType_int j)]
  rfl

/-! ## Calls -/

theorem Args.nil : Args [] [] := by
  refine ⟨fun env n hn => ?_, by simp, fun _ => rfl, fun _ => rfl⟩
  obtain _ | n := n
  · contradiction
  · exact .pure _

theorem Args.cons {as : List C.exp} {k : C.ikind} {ks : List C.ikind} (h : Expr a)
    (hs : Args as ks) : Args (a :: as) (k :: ks) := by
  refine ⟨fun env n hn => ?_, ?_, fun F => ?_, fun F => ?_⟩
  · have hn : exprNodes a + expListNodes as + 1 ≤ n := hn
    obtain _ | n := n
    · omega
    change Conv (do
      let rest ← convertExprListFuel n env as
      let x ← exprWorker n env a
      pure (exprlist.Econs x rest)) fun F => .Econs (trE F a) (trA F as)
    exact (hs.conv env n (by omega)).bind (h := fun rest F => exprlist.Econs (trE F a) rest) fun G =>
      (h.conv env n (by omega)).map fun x => exprlist.Econs x (trA G as)
  · intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact h.kind
    · exact hs.kind b hb
  · rw [trA, Ctyping.check_rvals, h.rval, hs.rvals]
    rfl
  · rw [trA, List.map_cons, Ctyping.check_arguments, h.ty, hs.types,
      check_cast_int h.int (kindType_int k)]
    rfl

private theorem call_plain (n : Nat) (env : Env.t) (e : C.exp) (id : C.ident) (ty : C.typ)
    (args : List C.exp) (h : special id.name = false) :
    convertCallFuel (n+1) env e (.mk (.EVar id) ty) args =
      convertCallDefaultFuel n env e (.mk (.EVar id) ty) args := by
  obtain ⟨name, stamp⟩ := id
  rw [convertCallFuel]
  all_goals
    intros
    first
    | (rename_i he; cases he; simp [special, specialNames] at h; done)
    | (rename_i he _; cases he; simp [special, specialNames] at h; done)
    | (intro he; cases he; simp [special, specialNames] at h; done)

theorem simple_int (env : Env.t) (k : C.ikind) :
    Cutil.is_composite_type env (.TInt k []) = false := rfl

private theorem check_args (env : Env.t) (as : List C.exp)
    (h : ∀ a ∈ as, ∃ k, a.etyp = .TInt k []) :
    as.forM (fun arg => C2C.checkArgumentType env arg.etyp) = pure () := by
  have ha : ∀ k, C2C.checkArgumentType env (.TInt k []) = pure () := by
    intro k
    simp [C2C.checkArgumentType, simple_noncomposite env (t := .TInt k []) rfl]
    rfl
  induction as with
  | nil => rfl
  | cons a as ih =>
    change (C2C.checkArgumentType env a.etyp >>= fun _ =>
      as.forM (fun b => C2C.checkArgumentType env b.etyp)) = _
    obtain ⟨k, hk⟩ := h a (.head _)
    rw [hk, ha, ih (fun b hb => h b (.tail _ hb))]
    rfl

theorem kinds_inv {ps : List (C.ident × C.typ)} {ks : List C.ikind}
    (h : ps.mapM (fun p => Scalars.kind p.2) = some ks) :
    (∀ p ∈ ps, ∃ k, p.2 = .TInt k []) ∧ (ps.map fun p => cty p.2) = ks.map kindType := by
  induction ps generalizing ks with
  | nil => cases h; exact ⟨by simp, rfl⟩
  | cons p ps ih =>
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨k, hk, ks', hs, rfl⟩ := h
    have hk := kind_inv hk
    obtain ⟨h₁, h₂⟩ := ih hs
    refine ⟨?_, by rw [List.map_cons, h₂, hk]; rfl⟩
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact ⟨k, hk⟩
    · exact h₁ q hq

theorem Expr.call {id : C.ident} {r : C.typ} {ps : List (C.ident × C.typ)} {as : List C.exp}
    {k : C.ikind} {ks : List C.ikind} (hk : Scalars.kind r = some k)
    (hks : ps.mapM (fun p => Scalars.kind p.2) = some ks) (hname : special id.name = false)
    (h : Args as ks) (ht : hasType ty (Scalars.operand r)) :
    Expr (.mk (.ECall (.mk (.EVar id) (.TFun r (some ps) false [])) as) ty) := by
  obtain rfl := kind_inv hk
  obtain ⟨j, rfl, he⟩ := hasType_inv ht
  have he : kindType k = kindType j := Res.ok.inj he
  obtain ⟨hps, hty⟩ := kinds_inv hks
  refine ⟨fun env n hn => ?_, ⟨j, rfl⟩, fun _ => rfl, fun _ => he⟩
  have hn : exprNodes (.mk (.EVar id) (.TFun (.TInt k []) (some ps) false [])) +
    expListNodes as + 1 + 1 ≤ n := hn
  have h2 : exprNodes (.mk (.EVar id) (.TFun (.TInt k []) (some ps) false [])) = 2 := rfl
  have h1 : 1 ≤ expListNodes as := by cases as <;> simp [expListNodes]
  obtain _ | _ | _ | _ | _ | n := n <;> try omega
  change Conv (convertCallFuel (n+3+1) env
    (.mk (.ECall (.mk (.EVar id) (.TFun (.TInt k []) (some ps) false [])) as) (.TInt j []))
    (.mk (.EVar id) (.TFun (.TInt k []) (some ps) false [])) as) _
  rw [call_plain _ _ _ _ _ _ hname]
  have start : ∀ st d, convertCallDefaultFuel (n+3) env
      (.mk (.ECall (.mk (.EVar id) (.TFun (.TInt k []) (some ps) false [])) as) (.TInt j []))
      (.mk (.EVar id) (.TFun (.TInt k []) (some ps) false [])) as st d =
      (do
        C2C.checkResultType env (.TInt j [])
        as.forM fun arg => C2C.checkArgumentType env arg.etyp
        let xs ← convertExprListFuel (n+2) env as
        let fn ← exprWorker (n+2) env (.mk (.EVar id) (.TFun (.TInt k []) (some ps) false []))
        C2C.ewrap (Ctyping.ecall fn xs)) st d := fun _ _ => rfl
  have hret : C2C.checkResultType env (.TInt j []) = pure () := by
    simp [C2C.checkResultType, simple_noncomposite env (t := .TInt j []) rfl]
    rfl
  intro st d hr
  rw [start, hret, check_args env as h.kind]
  suffices hc : Conv (do
      let xs ← convertExprListFuel (n+2) env as
      let fn ← exprWorker (n+2) env (.mk (.EVar id) (.TFun (.TInt k []) (some ps) false []))
      C2C.ewrap (Ctyping.ecall fn xs)) fun F =>
      .Ecall (.Evalof (.Evar (F id.name) (funTy (.TInt k []) ps)) (funTy (.TInt k []) ps))
        (trA F as) (kindType k) from hc st d hr
  have hf : Conv (exprWorker (n+2) env (.mk (.EVar id) (.TFun (.TInt k []) (some ps) false [])))
      fun F => .Evalof (.Evar (F id.name) (funTy (.TInt k []) ps)) (funTy (.TInt k []) ps) := by
    change Conv ((do
      let j ← C2C.intern_string id.name
      let t ← C2C.convertTyp env (.TFun (.TInt k []) (some ps) false [])
      pure (Csyntax.expr.Evar j t)) >>= fun l => C2C.ewrap (Ctyping.evalof l)) _
    rw [funTy_convert env k ps hps]
    exact Conv.wrap₁ (ga := fun F => .Evar (F id.name) (funTy (.TInt k []) ps))
      (f := Ctyping.evalof) (h := fun l => .Evalof l (typeof l))
      ((Conv.intern id.name).map fun i => expr.Evar i (funTy (.TInt k []) ps)) fun _ => rfl
  refine (h.conv env (n+2) (by omega)).wrap₂ hf
    (h := fun xs fn => .Ecall fn xs (kindType k)) fun G H => ?_
  unfold Ctyping.ecall
  rw [h.rvals]
  change (do
    let _ ← Ctyping.check_arguments (trA G as) (ps.map fun p : C.ident × C.typ => cty p.2)
    .ok _) = _
  rw [hty, h.types]
  rfl

theorem mem_of_lookup {α β : Type} [BEq α] [LawfulBEq α] {k : α} {v : β} {l : List (α × β)}
    (h : l.lookup k = some v) : (k, v) ∈ l := by
  induction l with
  | nil => contradiction
  | cons p l ih =>
    obtain ⟨k', v'⟩ := p
    rw [List.lookup_cons] at h
    split at h
    · rename_i he
      cases h
      rw [eq_of_beq he]
      exact .head _
    · exact .tail _ (ih h)

/-- C2C expands no call to a function of the unit. -/
def Ordinary (Γ : Sigs) : Prop := ∀ p ∈ Γ, special p.1.name = false

/-- The static check of the source implies conversion. -/
theorem Expr.ofCheck {Γ : Sigs} {ids : Vars} (hΓ : Ordinary Γ) :
    (∀ a, expOk Γ ids a → Expr a) ∧
      ∀ as, argsOk Γ ids as → ∀ ks : List C.ikind, as.length = ks.length → Args as ks := by
  apply expOk.mutual_induct (fun a => expOk Γ ids a → Expr a)
    (fun as => argsOk Γ ids as → ∀ ks : List C.ikind, as.length = ks.length → Args as ks)
  case case1 =>
    intro n k text ty h
    simp only [expOk, Bool.and_eq_true] at h
    exact .constant n k text h.1 h.2
  case case2 =>
    intro id ty h
    simp only [expOk, Option.any_eq_true] at h
    obtain ⟨k, hk, _⟩ := h
    obtain rfl := kind_inv hk
    exact .var id k
  case case3 =>
    intro op a ty ih h
    simp only [expOk, Bool.and_eq_true] at h
    have ha := ih h.1
    have h := h.2
    split at h
    · exact ha.unop ‹_› h
    · exact ha.plus ‹_› h
    · simp only [Bool.and_eq_true] at h
      exact ha.step ‹_› h.1 h.2
    · contradiction
  case case4 =>
    intro op a b tyop ty iha ihb h
    simp only [expOk, Bool.and_eq_true] at h
    have ha := iha h.1.1
    have hb := ihb h.1.2
    have h := h.2
    split at h
    · exact ha.binop ‹_› hb h
    · exact ha.comma ‹_› hb h
    · exact ha.both ‹_› hb h
    · exact ha.either ‹_› hb h
    · simp only [Bool.and_eq_true] at h
      exact ha.assign ‹_› hb h.1 h.2
    · simp only [Bool.and_eq_true] at h
      exact ha.update ‹_› hb h.1.1 h.1.2 h.2
    · contradiction
  case case5 =>
    intro a b c ty iha ihb ihc h
    simp only [expOk, Bool.and_eq_true] at h
    exact (iha h.1.1.1).cond (ihb h.1.1.2) (ihc h.1.2) h.2
  case case6 =>
    intro u a ty ih h
    simp only [expOk, Bool.and_eq_true] at h
    exact (ih h.1).cast h.2
  case case7 =>
    intro id r ps as ty ih h
    simp only [expOk, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨hargs, hlen⟩, ht⟩, h⟩ := h
    split at h
    · rename_i k ks hk hks
      have hm := mem_of_lookup (eq_of_beq h)
      refine .call hk hks (hΓ _ hm) (ih hargs ks (hlen.trans ?_)) ht
      simpa using congrArg List.length (kinds_inv hks).2
    · contradiction
  case case8 =>
    intro a h1 h2 h3 h4 h5 h6 h7 h
    rw [expOk] at h
    · contradiction
    all_goals assumption
  case case9 =>
    intro _ ks h
    cases ks with
    | nil => exact .nil
    | cons => contradiction
  case case10 =>
    intro a as ih ihs h ks hl
    simp only [argsOk, Bool.and_eq_true] at h
    cases ks with
    | nil => contradiction
    | cons k ks => exact .cons (ih h.1) (ihs h.2 ks (by simpa using hl))

end LCC.Cfrontend.C2CProof.Scalars
