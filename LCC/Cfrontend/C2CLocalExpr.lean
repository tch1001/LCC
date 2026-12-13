/-
  Open signed-int expressions. Source occurrences read their stamp.
  C2C interns textual names, then Csem loads the corresponding local
  block from memory. The two relations below separate these obligations.
-/
import LCC.Cfrontend.C2CDirectProgram

namespace LCC.Cfrontend.C2CProof.Direct
open Cparser Ctypes Csyntax Cop C2C.Proof

abbrev Scope := List (C.ident × Ident)

/-- All local names in scope have already been interned by convertFundef. -/
def Named (Γ : Scope) (st : C2C.State) : Prop :=
  ∀ id i, (id, i) ∈ Γ → Atoms.lookup st.atoms id.name = some i

/-- A defined read in the source must find the same integer in Csem's
    environment and memory. Nothing is assumed about uninitialized slots. -/
def Reads (Γ : Scope) (ρ : Nat → Option Int32) (e : Csem.env) (m : Mem) : Prop :=
  ∀ id i, (id, i) ∈ Γ → ∀ v, ρ id.stamp = some v →
    ∃ b, PTree.get i e = some (b, type_int32s) ∧
      Mem.loadv .Mint32 m (.Vptr b POfs.zero) = some (.Vint v)

structure LocalExpr (Γ : Scope) (a : C.exp) (x : expr) : Prop where
  worker : ∀ (env : Env.t) (n : Nat), exprNodes a ≤ n → ∀ st d, Named Γ st →
    exprWorker n env a st d = .ok ((x, st), d)
  rval : Ctyping.check_rval x = .ok ()
  noAssign : assignment x = false
  ty : typeof x = type_int32s
  eval : ∀ {ρ : Nat → Option Int32} {e : Csem.env} {m : Mem} {v : Int32},
    Reads Γ ρ e m → CSemantics.evalExp ρ a = some v → ∀ ge, evalPure ge e m x = some (.Vint v)

section
variable {Γ : Scope} {a b : C.exp} {x y : expr}

theorem LocalExpr.convert (h : LocalExpr Γ a x) (env : Env.t) (st : C2C.State)
    (d : Diagnostics.DiagState) (hn : Named Γ st) :
    C2C.convertExpr env a st d = .ok ((x, st), d) := by
  rw [convertExpr_eq]
  exact h.worker env _ (by omega) st d hn

theorem Correct.localExpr (h : Correct a x) : LocalExpr Γ a x := by
  refine ⟨?_, h.rval, h.noAssign, h.ty, ?_⟩
  · intro env n hn st d _
    rw [h.worker env n hn]
    rfl
  · intro ρ e m v _ hv ge
    rw [h.eval ρ, hv]
    rfl

theorem Named.intern {id : C.ident} {i : Ident} {st : C2C.State} (hn : Named Γ st)
    (hi : (id, i) ∈ Γ) (d : Diagnostics.DiagState) :
    C2C.intern_string id.name st d = .ok ((i, st), d) := by
  have hl := hn id i hi
  have he : Atoms.intern_string st.atoms id.name = (i, st.atoms) := by
    unfold Atoms.lookup at hl
    simp [Atoms.intern_string, hl]
  change Except.ok (((Atoms.intern_string st.atoms id.name).1,
    { st with atoms := (Atoms.intern_string st.atoms id.name).2 }), d) = _
  rw [he]

theorem LocalExpr.var {id : C.ident} {i : Ident} (hi : (id, i) ∈ Γ) :
    LocalExpr Γ (node (.EVar id)) (.Evalof (.Evar i type_int32s) type_int32s) := by
  refine ⟨?_, rfl, rfl, rfl, ?_⟩
  · intro env n hn st d h
    change 2 ≤ n at hn
    obtain _ | _ | n := n <;> try omega
    change (C2C.intern_string id.name >>= fun j =>
      pure (expr.Evalof (.Evar j type_int32s) type_int32s)) st d = _
    rw [bind_ok (h.intern hi d)]
    rfl
  · intro ρ e m v h hv ge
    rw [CSemantics.evalExp] at hv
    obtain ⟨b, hb, hl⟩ := h id i hi v hv
    rw [evalPure, localBlock, hb]
    have hc : plainChunk type_int32s = some .Mint32 := rfl
    simp only [hc, typeof, ne_eq, not_true_eq_false, ↓reduceIte, bind, Option.bind_some]
    exact hl

theorem LocalExpr.plus (h : LocalExpr Γ a x) : LocalExpr Γ (node (.EUnop .Oplus a)) x := by
  refine ⟨?_, h.rval, h.noAssign, h.ty, ?_⟩
  · intro env n hn st d ht
    change exprNodes a + 1 + 1 ≤ n at hn
    cases n with
    | zero => omega
    | succ k => exact h.worker env k (by omega) st d ht
  · intro ρ e m v hr hv ge
    rw [CSemantics.evalExp] at hv
    cases he : CSemantics.evalExp ρ a <;> rw [he] at hv
    · contradiction
    · cases hv
      exact h.eval hr he ge

theorem LocalExpr.cast (h : LocalExpr Γ a x) :
    LocalExpr Γ (node (.ECast intTy a)) (.Ecast x type_int32s) := by
  refine ⟨?_, rfl, rfl, rfl, ?_⟩
  · intro env n hn st d ht
    change exprNodes a + 1 + 1 ≤ n at hn
    cases n with
    | zero => omega
    | succ k =>
      change (exprWorker k env a >>= fun y => C2C.ewrap (Ctyping.ecast type_int32s y)) st d = _
      rw [bind_ok (h.worker env k (by omega) st d ht)]
      unfold Ctyping.ecast
      rw [h.rval, h.ty]
      rfl
  · intro ρ e m v hr hv ge
    rw [CSemantics.evalExp] at hv
    rw [evalPure, h.eval hr hv ge, h.ty]
    rfl

theorem LocalExpr.unary {op op'} (hop : Unary op op') (h : LocalExpr Γ a x) :
    LocalExpr Γ (node (.EUnop op a)) (.Eunop op' x type_int32s) := by
  refine ⟨?_, rfl, rfl, rfl, ?_⟩
  · intro env n hn st d ht
    change exprNodes a + 1 + 1 ≤ n at hn
    cases n with
    | zero => omega
    | succ k =>
      rw [unary_eq hop, bind_ok (h.worker env k (by omega) st d ht)]
      unfold Ctyping.eunop
      rw [h.rval, h.ty]
      cases hop <;> rfl
  · intro ρ e m v hr hv ge
    rw [CSemantics.evalExp] at hv
    simp only [bind, Option.bind_eq_some_iff] at hv
    obtain ⟨w, hw, hv⟩ := hv
    rw [evalPure, h.eval hr hw ge, h.ty]
    exact (unary_int hop w m).trans (by rw [hv]; rfl)

theorem LocalExpr.binary {op op'} (hop : C2C.convertBinaryOp op = some op')
    (ha : LocalExpr Γ a x) (hb : LocalExpr Γ b y) :
    LocalExpr Γ (node (.EBinop op a b intTy)) (.Ebinop op' x y type_int32s) := by
  refine ⟨?_, rfl, rfl, rfl, ?_⟩
  · intro env n hn st d ht
    change exprNodes a + exprNodes b + 1 + 1 ≤ n at hn
    cases n with
    | zero => omega
    | succ k =>
      rw [binary_eq hop, bind_ok (hb.worker env k (by omega) st d ht),
        bind_ok (ha.worker env k (by omega) st d ht)]
      unfold Ctyping.ebinop
      rw [ha.rval, hb.rval, ha.ty, hb.ty]
      cases op' <;> rfl
  · intro ρ e m v hr hv ge
    rw [CSemantics.evalExp] at hv
    simp only [bind, Option.bind_eq_some_iff] at hv
    obtain ⟨w, hw, hv⟩ := hv
    cases he : CSemantics.evalExp ρ b <;> rw [he] at hv
    · rw [binary_missing hop] at hv
      contradiction
    case some z =>
      rw [evalPure, ha.eval hr hw ge, hb.eval hr he ge, ha.ty, hb.ty]
      exact (binary_int hop w z ge m).trans (by rw [hv]; rfl)

theorem LocalExpr.comma (ha : LocalExpr Γ a x) (hb : LocalExpr Γ b y) :
    LocalExpr Γ (node (.EBinop .Ocomma a b intTy)) (.Ecomma x y type_int32s) := by
  refine ⟨?_, rfl, rfl, rfl, ?_⟩
  · intro env n hn st d ht
    change exprNodes a + exprNodes b + 1 + 1 ≤ n at hn
    cases n with
    | zero => omega
    | succ k =>
      change (do
        let y ← exprWorker k env b
        let x ← exprWorker k env a
        C2C.ewrap (Ctyping.ecomma x y)) st d = _
      rw [bind_ok (hb.worker env k (by omega) st d ht),
        bind_ok (ha.worker env k (by omega) st d ht)]
      unfold Ctyping.ecomma
      rw [ha.rval, hb.rval, hb.ty]
      rfl
  · intro ρ e m v hr hv ge
    rw [CSemantics.evalExp] at hv
    simp only [bind, Option.bind_eq_some_iff] at hv
    obtain ⟨w, hw, hv⟩ := hv
    have hb' : CSemantics.evalExp ρ b = some v := by
      cases he : CSemantics.evalExp ρ b <;> rw [he] at hv
      · contradiction
      · exact hv
    rw [evalPure, ha.eval hr hw ge, hb.eval hr hb' ge, hb.ty]
    simp

theorem LocalExpr.logand (ha : LocalExpr Γ a x) (hb : LocalExpr Γ b y) :
    LocalExpr Γ (node (.EBinop .Ologand a b intTy)) (.Eseqand x y type_int32s) := by
  refine ⟨?_, rfl, rfl, rfl, ?_⟩
  · intro env n hn st d ht
    change exprNodes a + exprNodes b + 1 + 1 ≤ n at hn
    cases n with
    | zero => omega
    | succ k =>
      change (do
        let y ← exprWorker k env b
        let x ← exprWorker k env a
        C2C.ewrap (Ctyping.eseqand x y)) st d = _
      rw [bind_ok (hb.worker env k (by omega) st d ht),
        bind_ok (ha.worker env k (by omega) st d ht)]
      unfold Ctyping.eseqand
      rw [ha.rval, hb.rval, ha.ty, hb.ty]
      rfl
  · intro ρ e m v hr hv ge
    rw [CSemantics.evalExp] at hv
    simp only [bind, Option.bind_eq_some_iff] at hv
    obtain ⟨w, hw, hv⟩ := hv
    rw [evalPure, ha.eval hr hw ge, ha.ty, hb.ty]
    by_cases hz : w = I32.zero
    · simp [CSemantics.binary, hz] at hv
      simp [bool_int, hz, hv]
    · cases he : CSemantics.evalExp ρ b <;> simp [CSemantics.binary, he, hz] at hv
      simp [bool_int, hz, hb.eval hr he ge, cast_bool, hv]

theorem LocalExpr.logor (ha : LocalExpr Γ a x) (hb : LocalExpr Γ b y) :
    LocalExpr Γ (node (.EBinop .Ologor a b intTy)) (.Eseqor x y type_int32s) := by
  refine ⟨?_, rfl, rfl, rfl, ?_⟩
  · intro env n hn st d ht
    change exprNodes a + exprNodes b + 1 + 1 ≤ n at hn
    cases n with
    | zero => omega
    | succ k =>
      change (do
        let y ← exprWorker k env b
        let x ← exprWorker k env a
        C2C.ewrap (Ctyping.eseqor x y)) st d = _
      rw [bind_ok (hb.worker env k (by omega) st d ht),
        bind_ok (ha.worker env k (by omega) st d ht)]
      unfold Ctyping.eseqor
      rw [ha.rval, hb.rval, ha.ty, hb.ty]
      rfl
  · intro ρ e m v hr hv ge
    rw [CSemantics.evalExp] at hv
    simp only [bind, Option.bind_eq_some_iff] at hv
    obtain ⟨w, hw, hv⟩ := hv
    rw [evalPure, ha.eval hr hw ge, ha.ty, hb.ty]
    by_cases hz : w = I32.zero
    · cases he : CSemantics.evalExp ρ b <;> simp [CSemantics.binary, he, hz] at hv
      simp [bool_int, hz, hb.eval hr he ge, cast_bool, hv]
    · simp [CSemantics.binary, hz] at hv
      simp [bool_int, hz, hv]

theorem LocalExpr.cond {c : C.exp} {z : expr}
    (ha : LocalExpr Γ a x) (hb : LocalExpr Γ b y) (hc : LocalExpr Γ c z) :
    LocalExpr Γ (node (.EConditional a b c)) (.Econdition x y z type_int32s) := by
  refine ⟨?_, rfl, rfl, rfl, ?_⟩
  · intro env n hn st d ht
    change exprNodes a + exprNodes b + exprNodes c + 1 + 1 ≤ n at hn
    cases n with
    | zero => omega
    | succ k =>
      change (do
        let z ← exprWorker k env c
        let y ← exprWorker k env b
        let x ← exprWorker k env a
        C2C.ewrap (Ctyping.econdition x y z)) st d = _
      rw [bind_ok (hc.worker env k (by omega) st d ht),
        bind_ok (hb.worker env k (by omega) st d ht), bind_ok (ha.worker env k (by omega) st d ht)]
      unfold Ctyping.econdition
      rw [ha.rval, hb.rval, hc.rval, ha.ty, hb.ty, hc.ty]
      rfl
  · intro ρ e m v hr hv ge
    rw [CSemantics.evalExp] at hv
    simp only [bind, Option.bind_eq_some_iff] at hv
    obtain ⟨w, hw, hv⟩ := hv
    rw [evalPure, ha.eval hr hw ge, ha.ty, hb.ty, hc.ty]
    by_cases hz : w = I32.zero
    · simp [hz] at hv
      simp [bool_int, hz, hc.eval hr hv ge]
      rfl
    · simp [hz] at hv
      simp [bool_int, hz, hb.eval hr hv ge]
      rfl

end

/-- Source expressions with occurrences in a declared scope. -/
inductive ScopedInt (Γ : Scope) : C.exp → Prop where
  | closed {a} : ClosedInt a → ScopedInt Γ a
  | var {id i} : (id, i) ∈ Γ → ScopedInt Γ (node (.EVar id))
  | plus {a} : ScopedInt Γ a → ScopedInt Γ (node (.EUnop .Oplus a))
  | unary {op op' a} : Unary op op' → ScopedInt Γ a → ScopedInt Γ (node (.EUnop op a))
  | binary {op op' a b} : C2C.convertBinaryOp op = some op' →
      ScopedInt Γ a → ScopedInt Γ b → ScopedInt Γ (node (.EBinop op a b intTy))
  | cast {a} : ScopedInt Γ a → ScopedInt Γ (node (.ECast intTy a))
  | comma {a b} : ScopedInt Γ a → ScopedInt Γ b → ScopedInt Γ (node (.EBinop .Ocomma a b intTy))
  | logand {a b} : ScopedInt Γ a → ScopedInt Γ b → ScopedInt Γ (node (.EBinop .Ologand a b intTy))
  | logor {a b} : ScopedInt Γ a → ScopedInt Γ b → ScopedInt Γ (node (.EBinop .Ologor a b intTy))
  | cond {a b c} : ScopedInt Γ a → ScopedInt Γ b → ScopedInt Γ c →
      ScopedInt Γ (node (.EConditional a b c))

variable {Γ : Scope} {a : C.exp}

theorem ScopedInt.correct (h : ScopedInt Γ a) : ∃ x, LocalExpr Γ a x := by
  induction h with
  | closed h =>
    obtain ⟨x, hx⟩ := h.correct
    exact ⟨_, hx.localExpr⟩
  | var h => exact ⟨_, .var h⟩
  | plus _ ih =>
    obtain ⟨x, hx⟩ := ih
    exact ⟨_, hx.plus⟩
  | unary hop _ ih =>
    obtain ⟨x, hx⟩ := ih
    exact ⟨_, hx.unary hop⟩
  | binary hop _ _ ih₁ ih₂ =>
    obtain ⟨x, hx⟩ := ih₁
    obtain ⟨y, hy⟩ := ih₂
    exact ⟨_, hx.binary hop hy⟩
  | cast _ ih =>
    obtain ⟨x, hx⟩ := ih
    exact ⟨_, hx.cast⟩
  | comma _ _ ih₁ ih₂ =>
    obtain ⟨x, hx⟩ := ih₁
    obtain ⟨y, hy⟩ := ih₂
    exact ⟨_, hx.comma hy⟩
  | logand _ _ ih₁ ih₂ =>
    obtain ⟨x, hx⟩ := ih₁
    obtain ⟨y, hy⟩ := ih₂
    exact ⟨_, hx.logand hy⟩
  | logor _ _ ih₁ ih₂ =>
    obtain ⟨x, hx⟩ := ih₁
    obtain ⟨y, hy⟩ := ih₂
    exact ⟨_, hx.logor hy⟩
  | cond _ _ _ ih₁ ih₂ ih₃ =>
    obtain ⟨x, hx⟩ := ih₁
    obtain ⟨y, hy⟩ := ih₂
    obtain ⟨z, hz⟩ := ih₃
    exact ⟨_, hx.cond hy hz⟩

theorem convertLocalExpr_exits [ExternalCalls] {ρ : Nat → Option Int32} {v : Int32}
    {e : Csem.env} {m : Mem} {st : C2C.State} (h : ScopedInt Γ a)
    (hv : CSemantics.evalExp ρ a = some v) (hn : Named Γ st) (hr : Reads Γ ρ e m)
    (env : Env.t) (d : Diagnostics.DiagState) :
    ∃ x, C2C.convertExpr env a st d = .ok ((x, st), d) ∧
      ∀ ge f k r, Exits ge r (.ExprState f (.Eval (.Vint v) type_int32s) k e m) →
        Exits ge r (.ExprState f x k e m) := by
  obtain ⟨x, hx⟩ := h.correct
  refine ⟨_, hx.convert env st d hn, ?_⟩
  intro ge f k r next
  exact evalPure_exits (hx.eval hr hv ge) (by rw [hx.ty]; exact next)

end LCC.Cfrontend.C2CProof.Direct
