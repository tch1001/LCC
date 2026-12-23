/-
  Conversion of int expressions with direct calls, and the value of the
  result. The static check of `CallSemantics` implies that C2C converts
  the expression. When the typed evaluation is defined for some results
  of the calls, `Den` holds for the same results. With `Den.exits` this
  covers every evaluation order of Csem.
-/
import LCC.Cparser.CallSemantics
import LCC.Cfrontend.C2CCallNames
import LCC.Cfrontend.C2CCallExpr

namespace LCC.Cfrontend.C2CProof.Calls
open Cparser Cparser.CSemantics Ctypes Csyntax Cop Direct C2C.Proof
open Cparser.CSemantics.Calls hiding intTy
open private convertCallFuel convertCallDefaultFuel convertExprListFuel expListNodes
  from LCC.Cfrontend.C2C

/-- The names which C2C may expand in place of a call. -/
def specialNames : List String :=
  ["__builtin_debug", "__builtin_annot", "__builtin_annot_intval", "__builtin_ais_annot",
    "__builtin_memcpy_aligned", "__builtin_fabs", "__builtin_va_start", "__builtin_va_arg",
    "__builtin_va_end", "__builtin_va_copy", "__builtin_sel", "__builtin_expect", "printf"]

def special (name : String) : Bool := specialNames.contains name

/-- The functions which a body may call: those in scope which are not
    expanded by C2C and are not hidden by a local. -/
def callable (S : Sigs) (ids : List C.ident) : Sigs :=
  S.filter fun p => !special p.1.name && ids.all fun q => q.name != p.1.name

/-- Every callable function has an atom. -/
def Covers (S : Sigs) (Φ : Scope) : Prop :=
  ∀ id n, (id, n) ∈ S → special id.name = false ∧ ∃ i, (id, i) ∈ Φ

/-- The run-time side of a call: the atom leads to an internal function of
    the right type for which the oracle's results are results in R. -/
def Linked (S : Sigs) (Φ : Scope) (φ : Oracle) (ge : Csem.genv) (e : Csem.env)
    (R : Results) : Prop :=
  ∀ id n i, (id, n) ∈ S → (id, i) ∈ Φ → PTree.get i e = none ∧
    ∃ b fd, Genv.find_symbol ge.genv_genv i = some b ∧
      Genv.find_funct_ptr ge.genv_genv b = some fd ∧ type_of_fundef fd = funType n ∧
      ∀ vs v, vs.length = n → φ id.stamp vs = some v → R fd (vs.map .Vint) (.Vint v)

structure CallExpr (Γ Φ : Scope) (S : Sigs) (a : C.exp) (x : expr) : Prop where
  worker : ∀ env n, exprNodes a ≤ n → Conv Γ Φ (exprWorker n env a) x
  source : a.etyp = intTy
  rval : Ctyping.check_rval x = .ok ()
  ty : typeof x = type_int32s
  den : ∀ {φ : Oracle} {ρ : Nat → Option Int32} {ge : Csem.genv} {e : Csem.env} {R : Results}
    {m : Mem} {v : Int32}, Reads Γ ρ e m → Linked S Φ φ ge e R →
    Calls.evalExp φ ρ a = some v → Den ge e R m .RV x (.Vint v)

structure CallArgs (Γ Φ : Scope) (S : Sigs) (as : List C.exp) (xs : exprlist) : Prop where
  worker : ∀ env n, expListNodes as ≤ n → Conv Γ Φ (convertExprListFuel n env as) xs
  source : ∀ a ∈ as, a.etyp = intTy
  rvals : Ctyping.check_rvals xs = .ok ()
  types : Ctyping.check_arguments xs (List.replicate as.length type_int32s) = .ok ()
  den : ∀ {φ : Oracle} {ρ : Nat → Option Int32} {ge : Csem.genv} {e : Csem.env} {R : Results}
    {m : Mem} {vs : List Int32}, Reads Γ ρ e m → Linked S Φ φ ge e R →
    evalArgs φ ρ as = some vs →
    DenArgs ge e R m xs (List.replicate as.length type_int32s) (vs.map .Vint)

variable {Γ Φ : Scope} {S : Sigs} {a b c : C.exp} {x y z : expr}

theorem CallExpr.convert (h : CallExpr Γ Φ S a x) (env : Env.t) :
    Conv Γ Φ (C2C.convertExpr env a) x := by
  rw [convertExpr_eq]
  exact h.worker env _ (by omega)

theorem cast_int (v : Int32) (m : Mem) :
    sem_cast (.Vint v) type_int32s type_int32s m = some (.Vint v) := rfl

theorem CallExpr.literal (i : Int) (text : String) :
    CallExpr Γ Φ S (node (.EConst (.CInt i .IInt text)))
      (.Eval (.Vint (I32.repr i)) type_int32s) := by
  have h := literal_correct i text
  refine ⟨fun env n hn => ?_, rfl, h.rval, h.ty, ?_⟩
  · rw [h.worker env n hn]
    exact .pure _
  · intro φ ρ ge e R m v _ _ hv
    rw [Calls.evalExp] at hv
    cases hv
    exact .value _ _

theorem CallExpr.var {id : C.ident} {i : Ident} (hi : (id, i) ∈ Γ) :
    CallExpr Γ Φ S (node (.EVar id)) (.Evalof (.Evar i type_int32s) type_int32s) := by
  refine ⟨fun env n hn => .neutral fun st d hr => (LocalExpr.var hi).worker env n hn st d hr.locals,
    rfl, rfl, rfl, ?_⟩
  intro φ ρ ge e R m v h _ hv
  rw [Calls.evalExp] at hv
  obtain ⟨b, hb, hl⟩ := h id i hi v hv
  exact .load (.slot hb) rfl rfl hl

theorem CallExpr.plus (h : CallExpr Γ Φ S a x) : CallExpr Γ Φ S (node (.EUnop .Oplus a)) x := by
  refine ⟨?_, rfl, h.rval, h.ty, ?_⟩
  · intro env n hn
    change exprNodes a + 1 + 1 ≤ n at hn
    cases n with
    | zero => omega
    | succ k => exact h.worker env k (by omega)
  · intro φ ρ ge e R m v hr hl hv
    rw [Calls.evalExp] at hv
    cases he : Calls.evalExp φ ρ a <;> rw [he] at hv
    · contradiction
    · cases hv
      exact h.den hr hl he

theorem CallExpr.cast (h : CallExpr Γ Φ S a x) :
    CallExpr Γ Φ S (node (.ECast intTy a)) (.Ecast x type_int32s) := by
  refine ⟨?_, rfl, rfl, rfl, ?_⟩
  · intro env n hn
    change exprNodes a + 1 + 1 ≤ n at hn
    cases n with
    | zero => omega
    | succ k =>
      change Conv Γ Φ (exprWorker k env a >>= fun y => C2C.ewrap (Ctyping.ecast type_int32s y)) _
      refine .bind (h.worker env k (by omega)) (.neutral fun st d _ => ?_)
      unfold Ctyping.ecast
      rw [h.rval, h.ty]
      rfl
  · intro φ ρ ge e R m v hr hl hv
    rw [Calls.evalExp] at hv
    refine .cast (h.den hr hl hv) fun m => ?_
    rw [h.ty]
    rfl

theorem CallExpr.unary {op op'} (hop : Unary op op') (h : CallExpr Γ Φ S a x) :
    CallExpr Γ Φ S (node (.EUnop op a)) (.Eunop op' x type_int32s) := by
  refine ⟨?_, rfl, rfl, rfl, ?_⟩
  · intro env n hn
    change exprNodes a + 1 + 1 ≤ n at hn
    cases n with
    | zero => omega
    | succ k =>
      rw [unary_eq hop]
      refine .bind (h.worker env k (by omega)) (.neutral fun st d _ => ?_)
      unfold Ctyping.eunop
      rw [h.rval, h.ty]
      cases hop <;> rfl
  · intro φ ρ ge e R m v hr hl hv
    rw [Calls.evalExp] at hv
    simp only [bind, Option.bind_eq_some_iff] at hv
    obtain ⟨w, hw, hv⟩ := hv
    refine .unop (h.den hr hl hw) fun m => ?_
    rw [h.ty, unary_int hop w m, hv]
    rfl

theorem CallExpr.binary {op op'} (hop : C2C.convertBinaryOp op = some op')
    (ha : CallExpr Γ Φ S a x) (hb : CallExpr Γ Φ S b y) :
    CallExpr Γ Φ S (node (.EBinop op a b intTy)) (.Ebinop op' x y type_int32s) := by
  refine ⟨?_, rfl, rfl, rfl, ?_⟩
  · intro env n hn
    change exprNodes a + exprNodes b + 1 + 1 ≤ n at hn
    cases n with
    | zero => omega
    | succ k =>
      rw [binary_eq hop]
      refine .bind (hb.worker env k (by omega)) (.bind (ha.worker env k (by omega))
        (.neutral fun st d _ => ?_))
      unfold Ctyping.ebinop
      rw [ha.rval, hb.rval, ha.ty, hb.ty]
      cases op' <;> rfl
  · intro φ ρ ge e R m v hr hl hv
    rw [Calls.evalExp] at hv
    simp only [bind, Option.bind_eq_some_iff] at hv
    obtain ⟨w, hw, hv⟩ := hv
    cases he : Calls.evalExp φ ρ b <;> rw [he] at hv
    · rw [binary_missing hop] at hv
      contradiction
    case some u =>
      refine .binop (ha.den hr hl hw) (hb.den hr hl he) fun m => ?_
      rw [ha.ty, hb.ty, binary_int hop w u ge m, hv]
      rfl

theorem CallExpr.comma (ha : CallExpr Γ Φ S a x) (hb : CallExpr Γ Φ S b y) :
    CallExpr Γ Φ S (node (.EBinop .Ocomma a b intTy)) (.Ecomma x y type_int32s) := by
  refine ⟨?_, rfl, rfl, rfl, ?_⟩
  · intro env n hn
    change exprNodes a + exprNodes b + 1 + 1 ≤ n at hn
    cases n with
    | zero => omega
    | succ k =>
      change Conv Γ Φ (do
        let y ← exprWorker k env b
        let x ← exprWorker k env a
        C2C.ewrap (Ctyping.ecomma x y)) _
      refine .bind (hb.worker env k (by omega)) (.bind (ha.worker env k (by omega))
        (.neutral fun st d _ => ?_))
      unfold Ctyping.ecomma
      rw [ha.rval, hb.rval, hb.ty]
      rfl
  · intro φ ρ ge e R m v hr hl hv
    rw [Calls.evalExp] at hv
    simp only [bind, Option.bind_eq_some_iff] at hv
    obtain ⟨w, hw, hv⟩ := hv
    cases he : Calls.evalExp φ ρ b <;> rw [he] at hv
    · contradiction
    · cases hv
      exact .comma (ha.den hr hl hw) hb.ty (hb.den hr hl he)

theorem CallExpr.logand (ha : CallExpr Γ Φ S a x) (hb : CallExpr Γ Φ S b y) :
    CallExpr Γ Φ S (node (.EBinop .Ologand a b intTy)) (.Eseqand x y type_int32s) := by
  refine ⟨?_, rfl, rfl, rfl, ?_⟩
  · intro env n hn
    change exprNodes a + exprNodes b + 1 + 1 ≤ n at hn
    cases n with
    | zero => omega
    | succ k =>
      change Conv Γ Φ (do
        let y ← exprWorker k env b
        let x ← exprWorker k env a
        C2C.ewrap (Ctyping.eseqand x y)) _
      refine .bind (hb.worker env k (by omega)) (.bind (ha.worker env k (by omega))
        (.neutral fun st d _ => ?_))
      unfold Ctyping.eseqand
      rw [ha.rval, hb.rval, ha.ty, hb.ty]
      rfl
  · intro φ ρ ge e R m v hr hl hv
    rw [Calls.evalExp] at hv
    simp only [bind, Option.bind_eq_some_iff] at hv
    obtain ⟨w, hw, hv⟩ := hv
    by_cases hz : w = I32.zero
    · simp [CSemantics.binary, hz] at hv
      subst v
      refine .andFalse (ha.den hr hl hw) fun m => ?_
      rw [ha.ty, bool_int]
      simp [hz]
    · cases he : Calls.evalExp φ ρ b <;> simp [CSemantics.binary, he, hz] at hv
      refine .andTrue (ha.den hr hl hw) (fun m => ?_) (hb.den hr hl he) fun m => ?_
      · rw [ha.ty, bool_int]
        simp [hz]
      · rw [hb.ty, cast_bool]
        simp [hv]

theorem CallExpr.logor (ha : CallExpr Γ Φ S a x) (hb : CallExpr Γ Φ S b y) :
    CallExpr Γ Φ S (node (.EBinop .Ologor a b intTy)) (.Eseqor x y type_int32s) := by
  refine ⟨?_, rfl, rfl, rfl, ?_⟩
  · intro env n hn
    change exprNodes a + exprNodes b + 1 + 1 ≤ n at hn
    cases n with
    | zero => omega
    | succ k =>
      change Conv Γ Φ (do
        let y ← exprWorker k env b
        let x ← exprWorker k env a
        C2C.ewrap (Ctyping.eseqor x y)) _
      refine .bind (hb.worker env k (by omega)) (.bind (ha.worker env k (by omega))
        (.neutral fun st d _ => ?_))
      unfold Ctyping.eseqor
      rw [ha.rval, hb.rval, ha.ty, hb.ty]
      rfl
  · intro φ ρ ge e R m v hr hl hv
    rw [Calls.evalExp] at hv
    simp only [bind, Option.bind_eq_some_iff] at hv
    obtain ⟨w, hw, hv⟩ := hv
    by_cases hz : w = I32.zero
    · cases he : Calls.evalExp φ ρ b <;> simp [CSemantics.binary, he, hz] at hv
      refine .orFalse (ha.den hr hl hw) (fun m => ?_) (hb.den hr hl he) fun m => ?_
      · rw [ha.ty, bool_int]
        simp [hz]
      · rw [hb.ty, cast_bool]
        simp [hv]
    · simp [CSemantics.binary, hz] at hv
      subst v
      refine .orTrue (ha.den hr hl hw) fun m => ?_
      rw [ha.ty, bool_int]
      simp [hz]

theorem CallExpr.cond (ha : CallExpr Γ Φ S a x) (hb : CallExpr Γ Φ S b y)
    (hc : CallExpr Γ Φ S c z) :
    CallExpr Γ Φ S (node (.EConditional a b c)) (.Econdition x y z type_int32s) := by
  refine ⟨?_, rfl, rfl, rfl, ?_⟩
  · intro env n hn
    change exprNodes a + exprNodes b + exprNodes c + 1 + 1 ≤ n at hn
    cases n with
    | zero => omega
    | succ k =>
      change Conv Γ Φ (do
        let z ← exprWorker k env c
        let y ← exprWorker k env b
        let x ← exprWorker k env a
        C2C.ewrap (Ctyping.econdition x y z)) _
      refine .bind (hc.worker env k (by omega)) (.bind (hb.worker env k (by omega))
        (.bind (ha.worker env k (by omega)) (.neutral fun st d _ => ?_)))
      unfold Ctyping.econdition
      rw [ha.rval, hb.rval, hc.rval, ha.ty, hb.ty, hc.ty]
      rfl
  · intro φ ρ ge e R m v hr hl hv
    rw [Calls.evalExp] at hv
    simp only [bind, Option.bind_eq_some_iff] at hv
    obtain ⟨w, hw, hv⟩ := hv
    refine .cond (flag := !(w == I32.zero)) (w := .Vint v) (ha.den hr hl hw)
      (fun m => ?_) ?_ fun m => ?_
    · rw [ha.ty, bool_int]
    · by_cases hz : w = I32.zero
      · simp [hz] at hv ⊢
        exact hc.den hr hl hv
      · simp [hz] at hv ⊢
        exact hb.den hr hl hv
    · have ht : typeof (if (!(w == I32.zero)) = true then y else z) = type_int32s := by
        split
        · exact hb.ty
        · exact hc.ty
      rw [ht]
      rfl

theorem CallArgs.nil : CallArgs Γ Φ S [] .Enil := by
  refine ⟨?_, by simp, rfl, rfl, ?_⟩
  · intro env n hn
    cases n with
    | zero => contradiction
    | succ n => exact .pure _
  · intro φ ρ ge e R m vs _ _ hv
    rw [evalArgs] at hv
    cases hv
    exact .nil

theorem CallArgs.cons {as : List C.exp} {xs : exprlist} (h : CallExpr Γ Φ S a x)
    (hs : CallArgs Γ Φ S as xs) : CallArgs Γ Φ S (a :: as) (.Econs x xs) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  case refine_2 =>
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact h.source
    · exact hs.source b hb
  · intro env n hn
    have he : expListNodes (a :: as) = exprNodes a + expListNodes as + 1 := rfl
    cases n with
    | zero => omega
    | succ n =>
      change Conv Γ Φ (do
        let rest ← convertExprListFuel n env as
        return exprlist.Econs (← exprWorker n env a) rest) _
      exact .bind (hs.worker env n (by omega)) (.bind (h.worker env n (by omega)) (.pure _))
  · rw [Ctyping.check_rvals, h.rval, hs.rvals]
    rfl
  · rw [List.length_cons, List.replicate_succ, Ctyping.check_arguments, h.ty, hs.types]
    rfl
  · intro φ ρ ge e R m vs hr hl hv
    rw [evalArgs] at hv
    simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hv
    obtain ⟨v, hv, ws, hw, rfl⟩ := hv
    rw [List.length_cons, List.replicate_succ, List.map_cons]
    exact .cons (h.den hr hl hv) (fun m => by rw [h.ty]; rfl) (hs.den hr hl hw)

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

private theorem check_args (env : Env.t) (as : List C.exp) (h : ∀ a ∈ as, a.etyp = intTy) :
    as.forM (fun arg => C2C.checkArgumentType env arg.etyp) = pure () := by
  have ha : C2C.checkArgumentType env intTy = pure () := by
    simp [C2C.checkArgumentType, simple_noncomposite env (t := intTy) rfl]
    rfl
  induction as with
  | nil => rfl
  | cons a as ih =>
    change (C2C.checkArgumentType env a.etyp >>= fun _ =>
      as.forM (fun b => C2C.checkArgumentType env b.etyp)) = _
    rw [h a (.head _), ha, ih (fun b hb => h b (.tail _ hb))]
    rfl

theorem evalArgs_length {φ : Oracle} {ρ : Nat → Option Int32} {as : List C.exp}
    {vs : List Int32} (h : evalArgs φ ρ as = some vs) : vs.length = as.length := by
  induction as generalizing vs with
  | nil => rw [evalArgs] at h; cases h; rfl
  | cons a as ih =>
    rw [evalArgs] at h
    simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨v, _, ws, hw, rfl⟩ := h
    simp [ih hw]

theorem CallExpr.call {id : C.ident} {i : Ident} {ps : List (C.ident × C.typ)}
    {as : List C.exp} {xs : exprlist} (hs : (id, as.length) ∈ S) (hi : (id, i) ∈ Φ)
    (hname : special id.name = false) (hp : ∀ p ∈ ps, p.2 = intTy)
    (hlen : ps.length = as.length) (h : CallArgs Γ Φ S as xs) :
    CallExpr Γ Φ S (node (.ECall (.mk (.EVar id) (funTy ps)) as))
      (.Ecall (.Evalof (.Evar i (funType as.length)) (funType as.length)) xs type_int32s) := by
  refine ⟨?_, rfl, rfl, rfl, ?_⟩
  · intro env n hn
    change exprNodes (.mk (.EVar id) (funTy ps)) + expListNodes as + 1 + 1 ≤ n at hn
    have h2 : exprNodes (.mk (.EVar id) (funTy ps)) = 2 := rfl
    have h1 : 1 ≤ expListNodes as := by cases as <;> simp [expListNodes]
    obtain _ | _ | _ | _ | _ | n := n <;> try omega
    change Conv Γ Φ (convertCallFuel (n+3+1) env (node (.ECall (.mk (.EVar id) (funTy ps)) as))
      (.mk (.EVar id) (funTy ps)) as) _
    rw [call_plain _ _ _ _ _ _ hname]
    have start : ∀ st d, convertCallDefaultFuel (n+3) env
        (node (.ECall (.mk (.EVar id) (funTy ps)) as)) (.mk (.EVar id) (funTy ps)) as st d =
        (do
          C2C.checkResultType env intTy
          as.forM fun arg => C2C.checkArgumentType env arg.etyp
          let xs ← convertExprListFuel (n+2) env as
          let fn ← exprWorker (n+2) env (.mk (.EVar id) (funTy ps))
          C2C.ewrap (Ctyping.ecall fn xs)) st d := fun _ _ => rfl
    have hret : C2C.checkResultType env intTy = pure () := by
      simp [C2C.checkResultType, simple_noncomposite env (t := intTy) rfl]
      rfl
    have hargs : as.forM (fun arg => C2C.checkArgumentType env arg.etyp) = pure () :=
      check_args env as h.source
    intro st d hr
    rw [start, hret, hargs]
    suffices hc : Conv Γ Φ (do
        let xs ← convertExprListFuel (n+2) env as
        let fn ← exprWorker (n+2) env (.mk (.EVar id) (funTy ps))
        C2C.ewrap (Ctyping.ecall fn xs))
        (.Ecall (.Evalof (.Evar i (funType as.length)) (funType as.length)) xs type_int32s) from
      hc st d hr
    refine Conv.bind (h.worker env (n+2) (by omega))
      (Conv.bind (x := expr.Evalof (.Evar i (funType as.length)) (funType as.length)) ?_
        (Conv.neutral fun st d _ => ?_))
    · change Conv Γ Φ ((do
        let j ← C2C.intern_string id.name
        let t ← C2C.convertTyp env (funTy ps)
        pure (Csyntax.expr.Evar j t)) >>= fun l => C2C.ewrap (Ctyping.evalof l)) _
      refine .bind (x := .Evar i (funType as.length)) (.bind (.function hi) ?_) (.pure _)
      rw [funType_convert env ps hp, hlen]
      exact .pure _
    · unfold Ctyping.ecall
      rw [h.rvals]
      change C2C.ewrap (do
        let _ ← Ctyping.check_arguments xs (List.replicate as.length type_int32s)
        .ok _) st d = _
      rw [h.types]
      rfl
  · intro φ ρ ge e R m v hr hl hv
    rw [Calls.evalExp] at hv
    simp only [bind, Option.bind_eq_some_iff] at hv
    obtain ⟨vs, hvs, hv⟩ := hv
    obtain ⟨hnone, b, fd, hb, hfd, hty, hR⟩ := hl id _ i hs hi
    refine .call (vf := .Vptr b POfs.zero) (.ref (.symbol hnone hb) rfl rfl) rfl ?_ hty
      (h.den hr hl hvs) (hR vs v (evalArgs_length hvs) hv)
    rw [Genv.find_funct_find_funct_ptr]
    exact hfd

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

/-- The static check of the source implies conversion and a value. -/
theorem CallExpr.ofCheck {ids : List C.ident} (hid : ∀ id ∈ ids, ∃ i, (id, i) ∈ Γ)
    (hS : Covers S Φ) :
    (∀ a, expOk S ids a = true → ∃ x, CallExpr Γ Φ S a x) ∧
      ∀ as, argsOk S ids as = true → ∃ xs, CallArgs Γ Φ S as xs := by
  apply expOk.mutual_induct (fun a => expOk S ids a = true → ∃ x, CallExpr Γ Φ S a x)
    (fun as => argsOk S ids as = true → ∃ xs, CallArgs Γ Φ S as xs)
  case case1 => exact fun n text _ => ⟨_, .literal n text⟩
  case case2 =>
    intro id h
    rw [expOk, List.contains_iff_mem] at h
    obtain ⟨i, hi⟩ := hid id h
    exact ⟨_, .var hi⟩
  case case3 =>
    intro op a ih h
    simp only [expOk, Bool.and_eq_true] at h
    obtain ⟨x, hx⟩ := ih h.2
    cases op <;> first
      | exact ⟨_, hx.plus⟩
      | exact ⟨_, hx.unary .neg⟩
      | exact ⟨_, hx.unary .bitnot⟩
      | exact ⟨_, hx.unary .lognot⟩
      | exact Bool.noConfusion (show false = true from h.1)
  case case4 =>
    intro op a b iha ihb h
    simp only [expOk, Bool.and_eq_true] at h
    obtain ⟨x, hx⟩ := iha h.1.2
    obtain ⟨y, hy⟩ := ihb h.2
    cases op <;> first
      | exact ⟨_, hx.binary rfl hy⟩
      | exact ⟨_, hx.comma hy⟩
      | exact ⟨_, hx.logand hy⟩
      | exact ⟨_, hx.logor hy⟩
      | exact absurd h.1.1 (by decide)
  case case5 =>
    intro a b c iha ihb ihc h
    simp only [expOk, Bool.and_eq_true] at h
    obtain ⟨x, hx⟩ := iha h.1.1
    obtain ⟨y, hy⟩ := ihb h.1.2
    obtain ⟨z, hz⟩ := ihc h.2
    exact ⟨_, hx.cond hy hz⟩
  case case6 =>
    intro a ih h
    rw [expOk] at h
    obtain ⟨x, hx⟩ := ih h
    exact ⟨_, hx.cast⟩
  case case7 =>
    intro id ps as ih h
    simp only [expOk, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨hps, hlen⟩, hl⟩, hargs⟩ := h
    obtain ⟨xs, hxs⟩ := ih hargs
    have hm : (id, as.length) ∈ S := mem_of_lookup hl
    obtain ⟨hs, i, hi⟩ := hS id _ hm
    refine ⟨_, .call hm hi hs ?_ hlen hxs⟩
    rintro ⟨jd, t⟩ hp
    have := hps _ hp
    unfold intParam at this
    split at this
    · rename_i he; cases he; rfl
    · contradiction
  case case8 =>
    intro a h1 h2 h3 h4 h5 h6 h7 h
    rw [expOk] at h
    · contradiction
    all_goals assumption
  case case9 => exact fun _ => ⟨_, .nil⟩
  case case10 =>
    intro a as ih ihs h
    simp only [argsOk, Bool.and_eq_true] at h
    obtain ⟨x, hx⟩ := ih h.1
    obtain ⟨xs, hxs⟩ := ihs h.2
    exact ⟨_, .cons hx hxs⟩

end LCC.Cfrontend.C2CProof.Calls
