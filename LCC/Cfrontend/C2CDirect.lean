/-
  Direct correctness of C2C.convertExpr for closed signed-int expression
  trees. No validator-success or target-value premise is used. Undefined
  operations agree as partial observations (no Csem behavior is inferred
  from an undefined source result).
-/
import LCC.Cfrontend.C2CProof

namespace LCC.Cfrontend.C2CProof.Direct
open Ctypes Csyntax Cop Cparser C2C.Proof

abbrev intTy : C.typ := .TInt .IInt []
abbrev node (d : C.exp_desc) := C.exp.mk d intTy

inductive Unary : C.unary_operator → unary_operation → Prop where
  | neg : Unary .Ominus .Oneg
  | bitnot : Unary .Onot .Onotint
  | lognot : Unary .Olognot .Onotbool

/-- Source grammar. The binary rule ranges over all sixteen arithmetic,
    bitwise, shift and comparison operators with a Cop counterpart. -/
inductive ClosedInt : C.exp → Prop where
  | literal (i : Int) (text : String) : ClosedInt (node (.EConst (.CInt i .IInt text)))
  | plus {a} : ClosedInt a → ClosedInt (node (.EUnop .Oplus a))
  | unary {op op' a} : Unary op op' → ClosedInt a → ClosedInt (node (.EUnop op a))
  | binary {op op' a b} : C2C.convertBinaryOp op = some op' →
      ClosedInt a → ClosedInt b → ClosedInt (node (.EBinop op a b intTy))
  | cast {a} : ClosedInt a → ClosedInt (node (.ECast intTy a))
  | comma {a b} : ClosedInt a → ClosedInt b → ClosedInt (node (.EBinop .Ocomma a b intTy))
  | logand {a b} : ClosedInt a → ClosedInt b → ClosedInt (node (.EBinop .Ologand a b intTy))
  | logor {a b} : ClosedInt a → ClosedInt b → ClosedInt (node (.EBinop .Ologor a b intTy))
  | cond {a b c} : ClosedInt a → ClosedInt b → ClosedInt c →
      ClosedInt (node (.EConditional a b c))

/-- Excludes the statement evaluator's separate assignment path. -/
def assignment : expr → Bool
  | .Eassign .. | .Eassignop .. | .Epostincr .. => true
  | _ => false

/-- The real translator is state/diagnostic neutral on these expressions.
    State neutrality is expressed by equality of the complete C2CM actions. -/
structure Correct (a : C.exp) (x : expr) : Prop where
  worker : ∀ (env : Env.t) (n : Nat), exprNodes a ≤ n →
    exprWorker n env a = pure x
  rval : Ctyping.check_rval x = .ok ()
  noAssign : assignment x = false
  ty : typeof x = type_int32s
  eval : ∀ (ρ : Nat → Option Int32) (ge : Csem.genv) (e : Csem.env) (m : Mem),
    evalPure ge e m x = (CSemantics.evalExp ρ a).map Val.Vint

variable {a b : C.exp} {x y : expr}

theorem Correct.convert (h : Correct a x) (env : Env.t) :
    C2C.convertExpr env a = pure x := by
  rw [convertExpr_eq]
  exact h.worker env _ (by omega)

private theorem unary_eq {op op'} (hop : Unary op op') (env : Env.t) (n : Nat) :
    exprWorker (n+1) env (node (.EUnop op a)) =
      (do C2C.ewrap (Ctyping.eunop op' (← exprWorker n env a))) := by
  cases hop <;> rfl

private theorem binary_eq {op op'} (hop : C2C.convertBinaryOp op = some op')
    (env : Env.t) (n : Nat) :
    exprWorker (n+1) env (node (.EBinop op a b intTy)) =
      (do
        let y ← exprWorker n env b
        let x ← exprWorker n env a
        C2C.ewrap (Ctyping.ebinop op' x y)) := by
  cases op <;> simp only [C2C.convertBinaryOp, Option.some.injEq] at hop <;>
    try contradiction
  all_goals subst op'; rfl

private theorem check_unary {op op'} (hop : Unary op op') (h : Correct a x) :
    Ctyping.eunop op' x = .ok (.Eunop op' x type_int32s) := by
  unfold Ctyping.eunop
  rw [h.rval, h.ty]
  cases hop <;> rfl

private theorem check_binary (op : binary_operation) (ha : Correct a x) (hb : Correct b y) :
    Ctyping.ebinop op x y = .ok (.Ebinop op x y type_int32s) := by
  unfold Ctyping.ebinop
  rw [ha.rval, hb.rval, ha.ty, hb.ty]
  cases op <;> rfl

theorem unary_int {op op'} (hop : Unary op op') (v : Int32) (m : Mem) :
    sem_unary_operation op' (.Vint v) type_int32s m =
      (CSemantics.unary op v).map Val.Vint := by
  cases hop <;> try rfl
  change some (Val.of_bool (!(!I32.eq v I32.zero))) = some (.Vint (I32.notbool v))
  unfold I32.notbool
  cases I32.eq v I32.zero <;> rfl

private theorem cmp_int (c : Comparison) (x y : Int32) (m : Mem) :
    sem_cmp c (.Vint x) type_int32s (.Vint y) type_int32s m =
      some (.Vint (CSemantics.boolInt (I32.cmp c x y))) := by
  change some (Val.of_bool (I32.cmp c x y)) = _
  cases I32.cmp c x y <;> rfl

theorem binary_int {op op'} (hop : C2C.convertBinaryOp op = some op')
    (v w : Int32) (ge : Csem.genv) (m : Mem) :
    sem_binary_operation ge op' (.Vint v) type_int32s (.Vint w) type_int32s m =
      (CSemantics.binary op v (fun _ => some w)).map Val.Vint := by
  cases op <;> simp only [C2C.convertBinaryOp, Option.some.injEq] at hop <;>
    try contradiction
  all_goals subst op'; try rfl
  case Oeq => exact cmp_int .Ceq v w m
  case One => exact cmp_int .Cne v w m
  case Olt => exact cmp_int .Clt v w m
  case Ogt => exact cmp_int .Cgt v w m
  case Ole => exact cmp_int .Cle v w m
  case Oge => exact cmp_int .Cge v w m
  case Odiv =>
    change (if I32.eq w I32.zero || (I32.eq v (I32.repr I32.min_signed) && I32.eq w I32.mone)
      then none else some (.Vint (I32.divs v w))) =
      Option.map Val.Vint (if I32.eq w I32.zero ||
        (I32.eq v (I32.repr I32.min_signed) && I32.eq w I32.mone)
        then none else some (I32.divs v w))
    split <;> rfl
  case Omod =>
    change (if I32.eq w I32.zero || (I32.eq v (I32.repr I32.min_signed) && I32.eq w I32.mone)
      then none else some (.Vint (I32.mods v w))) =
      Option.map Val.Vint (if I32.eq w I32.zero ||
        (I32.eq v (I32.repr I32.min_signed) && I32.eq w I32.mone)
        then none else some (I32.mods v w))
    split <;> rfl
  case Oshl =>
    change (if I32.ltu w I32.iwordsize then some (.Vint (I32.shl v w)) else none) =
      Option.map Val.Vint (if I32.ltu w I32.iwordsize then some (I32.shl v w) else none)
    split <;> rfl
  case Oshr =>
    change (if I32.ltu w I32.iwordsize then some (.Vint (I32.shr v w)) else none) =
      Option.map Val.Vint (if I32.ltu w I32.iwordsize then some (I32.shr v w) else none)
    split <;> rfl

private theorem binary_missing {op op'} (hop : C2C.convertBinaryOp op = some op')
    (x : Int32) : CSemantics.binary op x (fun _ => none) = none := by
  cases op <;> first | rfl | contradiction

private theorem literal_correct (i : Int) (text : String) :
    Correct (node (.EConst (.CInt i .IInt text))) (.Eval (.Vint (I32.repr i)) type_int32s) := by
  refine ⟨?_, rfl, rfl, rfl, ?_⟩
  · intro env n hn
    change 2 ≤ n at hn
    cases n with
    | zero => omega
    | succ => rfl
  · intro ρ ge e m
    rw [CSemantics.evalExp]
    rfl

theorem Correct.plus (h : Correct a x) : Correct (node (.EUnop .Oplus a)) x := by
  refine ⟨?_, h.rval, h.noAssign, h.ty, ?_⟩
  · intro env n hn
    change exprNodes a + 1 + 1 ≤ n at hn
    cases n with
    | zero => omega
    | succ k => exact h.worker env k (by omega)
  · intro ρ ge e m
    rw [CSemantics.evalExp, h.eval ρ]
    cases CSemantics.evalExp ρ a <;> rfl

theorem Correct.cast (h : Correct a x) :
    Correct (node (.ECast intTy a)) (.Ecast x type_int32s) := by
  refine ⟨?_, rfl, rfl, rfl, ?_⟩
  · intro env n hn
    change exprNodes a + 1 + 1 ≤ n at hn
    cases n with
    | zero => omega
    | succ k =>
      change (do
        let x ← exprWorker k env a
        let ty ← C2C.convertTyp env intTy
        C2C.ewrap (Ctyping.ecast ty x)) = _
      rw [h.worker env k (by omega)]
      change C2C.ewrap (Ctyping.ecast type_int32s x) = _
      unfold Ctyping.ecast
      rw [h.rval, h.ty]
      rfl
  · intro ρ ge e m
    rw [CSemantics.evalExp, evalPure, h.eval ρ, h.ty]
    cases CSemantics.evalExp ρ a <;> rfl

theorem Correct.unary {op op'} (hop : Unary op op') (h : Correct a x) :
    Correct (node (.EUnop op a)) (.Eunop op' x type_int32s) := by
  refine ⟨?_, rfl, rfl, rfl, ?_⟩
  · intro env n hn
    change exprNodes a + 1 + 1 ≤ n at hn
    cases n with
    | zero => omega
    | succ k =>
      rw [unary_eq hop, h.worker env k (by omega)]
      change C2C.ewrap (Ctyping.eunop op' x) = _
      rw [check_unary hop h]
      rfl
  · intro ρ ge e m
    rw [CSemantics.evalExp, evalPure, h.eval ρ, h.ty]
    cases CSemantics.evalExp ρ a with
    | none => rfl
    | some v => exact unary_int hop v m

theorem Correct.binary {op op'} (hop : C2C.convertBinaryOp op = some op')
    (ha : Correct a x) (hb : Correct b y) :
    Correct (node (.EBinop op a b intTy)) (.Ebinop op' x y type_int32s) := by
  refine ⟨?_, rfl, rfl, rfl, ?_⟩
  · intro env n hn
    change exprNodes a + exprNodes b + 1 + 1 ≤ n at hn
    cases n with
    | zero => omega
    | succ k =>
      rw [binary_eq hop, hb.worker env k (by omega), ha.worker env k (by omega)]
      change C2C.ewrap (Ctyping.ebinop op' x y) = _
      rw [check_binary op' ha hb]
      rfl
  · intro ρ ge e m
    rw [CSemantics.evalExp, evalPure, ha.eval ρ, hb.eval ρ, ha.ty, hb.ty]
    cases CSemantics.evalExp ρ a with
    | none => rfl
    | some v =>
      cases CSemantics.evalExp ρ b with
      | none =>
        change none = Option.map Val.Vint (CSemantics.binary op v (fun _ => none))
        rw [binary_missing hop]
        rfl
      | some w => exact binary_int hop v w ge m

private theorem bool_int (v : Int32) (m : Mem) :
    bool_val (.Vint v) type_int32s m = some (!(v == I32.zero)) := rfl

private theorem cast_bool (v : Int32) (m : Mem) :
    sem_cast (.Vint v) type_int32s type_bool m =
      some (.Vint (CSemantics.boolInt (v != I32.zero))) := by
  change some (Val.Vint (if v == I32.zero then I32.zero else I32.one)) = _
  unfold CSemantics.boolInt
  change _ = some (Val.Vint (if !(v == I32.zero) then I32.one else I32.zero))
  cases v == I32.zero <;> rfl

theorem Correct.comma (ha : Correct a x) (hb : Correct b y) :
    Correct (node (.EBinop .Ocomma a b intTy)) (.Ecomma x y type_int32s) := by
  refine ⟨?_, rfl, rfl, rfl, ?_⟩
  · intro env n hn
    change exprNodes a + exprNodes b + 1 + 1 ≤ n at hn
    cases n with
    | zero => omega
    | succ k =>
      change (do
        let y ← exprWorker k env b
        let x ← exprWorker k env a
        C2C.ewrap (Ctyping.ecomma x y)) = _
      rw [hb.worker env k (by omega), ha.worker env k (by omega)]
      change C2C.ewrap (Ctyping.ecomma x y) = _
      unfold Ctyping.ecomma
      rw [ha.rval, hb.rval, hb.ty]
      rfl
  · intro ρ ge e m
    rw [CSemantics.evalExp, evalPure, ha.eval ρ, hb.eval ρ, hb.ty]
    simp only [↓reduceIte]
    cases CSemantics.evalExp ρ a <;> cases CSemantics.evalExp ρ b <;> rfl

theorem Correct.logand (ha : Correct a x) (hb : Correct b y) :
    Correct (node (.EBinop .Ologand a b intTy)) (.Eseqand x y type_int32s) := by
  refine ⟨?_, rfl, rfl, rfl, ?_⟩
  · intro env n hn
    change exprNodes a + exprNodes b + 1 + 1 ≤ n at hn
    cases n with
    | zero => omega
    | succ k =>
      change (do
        let y ← exprWorker k env b
        let x ← exprWorker k env a
        C2C.ewrap (Ctyping.eseqand x y)) = _
      rw [hb.worker env k (by omega), ha.worker env k (by omega)]
      change C2C.ewrap (Ctyping.eseqand x y) = _
      unfold Ctyping.eseqand
      rw [ha.rval, hb.rval, ha.ty, hb.ty]
      rfl
  · intro ρ ge e m
    rw [CSemantics.evalExp, evalPure, ha.eval ρ, hb.eval ρ, ha.ty, hb.ty]
    cases CSemantics.evalExp ρ a with
    | none => rfl
    | some v =>
      cases hv : v == I32.zero <;> cases CSemantics.evalExp ρ b <;>
        simp [CSemantics.binary, bool_int, cast_bool, hv, bne] <;> simp at hv <;> simp [hv]

theorem Correct.logor (ha : Correct a x) (hb : Correct b y) :
    Correct (node (.EBinop .Ologor a b intTy)) (.Eseqor x y type_int32s) := by
  refine ⟨?_, rfl, rfl, rfl, ?_⟩
  · intro env n hn
    change exprNodes a + exprNodes b + 1 + 1 ≤ n at hn
    cases n with
    | zero => omega
    | succ k =>
      change (do
        let y ← exprWorker k env b
        let x ← exprWorker k env a
        C2C.ewrap (Ctyping.eseqor x y)) = _
      rw [hb.worker env k (by omega), ha.worker env k (by omega)]
      change C2C.ewrap (Ctyping.eseqor x y) = _
      unfold Ctyping.eseqor
      rw [ha.rval, hb.rval, ha.ty, hb.ty]
      rfl
  · intro ρ ge e m
    rw [CSemantics.evalExp, evalPure, ha.eval ρ, hb.eval ρ, ha.ty, hb.ty]
    cases CSemantics.evalExp ρ a with
    | none => rfl
    | some v =>
      cases hv : v == I32.zero <;> cases CSemantics.evalExp ρ b <;>
        simp [CSemantics.binary, bool_int, cast_bool, hv, bne] <;> simp at hv <;> simp [hv]

theorem Correct.cond {c : C.exp} {z : expr}
    (ha : Correct a x) (hb : Correct b y) (hc : Correct c z) :
    Correct (node (.EConditional a b c)) (.Econdition x y z type_int32s) := by
  refine ⟨?_, rfl, rfl, rfl, ?_⟩
  · intro env n hn
    change exprNodes a + exprNodes b + exprNodes c + 1 + 1 ≤ n at hn
    cases n with
    | zero => omega
    | succ k =>
      change (do
        let z ← exprWorker k env c
        let y ← exprWorker k env b
        let x ← exprWorker k env a
        C2C.ewrap (Ctyping.econdition x y z)) = _
      rw [hc.worker env k (by omega), hb.worker env k (by omega), ha.worker env k (by omega)]
      change C2C.ewrap (Ctyping.econdition x y z) = _
      unfold Ctyping.econdition
      rw [ha.rval, hb.rval, hc.rval, ha.ty, hb.ty, hc.ty]
      rfl
  · intro ρ ge e m
    rw [CSemantics.evalExp, evalPure, ha.eval ρ, hb.eval ρ, hc.eval ρ, ha.ty, hb.ty, hc.ty]
    cases CSemantics.evalExp ρ a with
    | none => rfl
    | some v =>
      cases hv : v == I32.zero <;> simp [bool_int, hv] <;> simp at hv <;> simp [hv]
      · cases CSemantics.evalExp ρ b <;> rfl
      · cases CSemantics.evalExp ρ c <;> rfl

theorem ClosedInt.correct (h : ClosedInt a) : ∃ x, Correct a x := by
  induction h with
  | literal i s => exact ⟨_, literal_correct i s⟩
  | plus _ ih =>
    obtain ⟨x, hx⟩ := ih
    exact ⟨x, hx.plus⟩
  | cast _ ih =>
    obtain ⟨_, hx⟩ := ih
    exact ⟨_, hx.cast⟩
  | unary hop _ ih =>
    obtain ⟨_, hx⟩ := ih
    exact ⟨_, hx.unary hop⟩
  | binary hop _ _ iha ihb =>
    obtain ⟨_, hx⟩ := iha
    obtain ⟨_, hy⟩ := ihb
    exact ⟨_, hx.binary hop hy⟩

  | comma _ _ iha ihb =>
    obtain ⟨_, hx⟩ := iha
    obtain ⟨_, hy⟩ := ihb
    exact ⟨_, hx.comma hy⟩
  | logand _ _ iha ihb =>
    obtain ⟨_, hx⟩ := iha
    obtain ⟨_, hy⟩ := ihb
    exact ⟨_, hx.logand hy⟩
  | logor _ _ iha ihb =>
    obtain ⟨_, hx⟩ := iha
    obtain ⟨_, hy⟩ := ihb
    exact ⟨_, hx.logor hy⟩
  | cond _ _ _ iha ihb ihc =>
    obtain ⟨_, hx⟩ := iha
    obtain ⟨_, hy⟩ := ihb
    obtain ⟨_, hz⟩ := ihc
    exact ⟨_, hx.cond hy hz⟩

/-- For all environments and memories, the actual conversion produces a
    signed int rvalue, preserving the source observation including failure. -/
theorem convertExpr_correct (h : ClosedInt a) (env : Env.t) :
    ∃ x, C2C.convertExpr env a = pure x ∧ typeof x = type_int32s ∧
      ∀ ρ ge e m, evalPure ge e m x = (CSemantics.evalExp ρ a).map Val.Vint := by
  obtain ⟨x, hx⟩ := h.correct
  exact ⟨x, hx.convert env, hx.ty, hx.eval⟩

/-- Direct bridge to the small-step semantics. An arbitrary continuation
    expecting the signed source result can consume the entire translated
    expression, regardless of operand evaluation order. -/
theorem convertExpr_exits [ExternalCalls] {ρ : Nat → Option Int32} {v : Int32}
    (h : ClosedInt a) (hv : CSemantics.evalExp ρ a = some v) (env : Env.t) :
    ∃ x, C2C.convertExpr env a = pure x ∧
      ∀ ge f k e m r,
        Exits ge r (.ExprState f (.Eval (.Vint v) type_int32s) k e m) →
        Exits ge r (.ExprState f x k e m) := by
  obtain ⟨x, hx, ht, he⟩ := convertExpr_correct h env
  refine ⟨x, hx, ?_⟩
  intro ge f k e m r next
  have heval := he ρ ge e m
  rw [hv] at heval
  exact evalPure_exits heval (by rw [ht]; exact next)

end LCC.Cfrontend.C2CProof.Direct
