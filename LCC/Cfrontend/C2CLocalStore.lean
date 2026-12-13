/-
  A relation between typed-C stores and Csem environments strong enough
  for writes, subsequent loads and eventual deallocation at return.
-/
import LCC.Cfrontend.C2CLocalExpr

namespace LCC.Cfrontend.C2CProof.Direct
open Cparser Ctypes Csyntax C2C.Proof

structure Live (Γ : Scope) (ρ : CSemantics.Store) (ge : Csem.genv) (e : Csem.env) (m : Mem) :
    Prop where
  reads : Reads Γ (CSemantics.read ρ) e m
  slots : ∀ id i, (id, i) ∈ Γ →
    ∃ b, PTree.get i e = some (b, type_int32s) ∧ Mem.valid_access m .Mint32 b 0 .Writable
  distinct : ∀ id i b id' j c, (id, i) ∈ Γ → (id', j) ∈ Γ →
    PTree.get i e = some (b, type_int32s) → PTree.get j e = some (c, type_int32s) →
      (id.stamp = id'.stamp ↔ b = c)
  release : ∃ m', Mem.free_list m (Csem.blocks_of_env ge e) = some m'

variable {Γ : Scope} {ρ σ : CSemantics.Store} {ge : Csem.genv} {e : Csem.env}
  {m m' : Mem} {v : Int32} {id : C.ident} {i : Ident} {a : C.exp} {x : expr}

/-- A store cannot change the permissions needed for any free list. -/
theorem free_list_congr {blocks : List (Block × Int × Int)} {m₀ : Mem}
    (h : m'.mem_access = m.mem_access) (hf : Mem.free_list m blocks = some m₀) :
    ∃ m₁, Mem.free_list m' blocks = some m₁ := by
  induction blocks generalizing m m' with
  | nil => exact ⟨_, rfl⟩
  | cons x xs ih =>
    obtain ⟨b, lo, hi⟩ := x
    rw [Mem.free_list] at hf ⊢
    cases hh : Mem.free m b lo hi <;> rw [hh] at hf
    · contradiction
    case some z =>
      have hp := Mem.free_range_perm m b lo hi z hh
      have hp' : Mem.range_perm m' b lo hi .Cur .Freeable := by
        unfold Mem.range_perm Mem.perm
        rw [h]
        exact hp
      obtain ⟨z', hz'⟩ := Mem.range_perm_free m' b lo hi hp'
      rw [hz']
      have he : z'.mem_access = z.mem_access := by
        rw [Mem.free_access _ _ _ _ _ hz', Mem.free_access _ _ _ _ _ hh, h]
      exact ih he hf

theorem loadv_int (m : Mem) (b : Block) :
    Mem.loadv .Mint32 m (.Vptr b POfs.zero) = Mem.load .Mint32 m b 0 := by
  rw [Mem.loadv, show POfs.unsigned POfs.zero = 0 from rfl, if_pos (by decide)]

theorem storev_int (m : Mem) (b : Block) (v : Val) :
    Mem.storev .Mint32 m (.Vptr b POfs.zero) v = Mem.store .Mint32 m b 0 v := by
  rw [Mem.storev, show POfs.unsigned POfs.zero = 0 from rfl, if_pos (by decide)]

theorem Live.store (hm : Live Γ ρ ge e m) (hi : (id, i) ∈ Γ)
    (hw : CSemantics.write ρ id.stamp v = some σ) :
    ∃ b m', PTree.get i e = some (b, type_int32s) ∧
      Mem.store .Mint32 m b 0 (.Vint v) = some m' ∧ Live Γ σ ge e m' := by
  obtain ⟨b, hb, hp⟩ := hm.slots id i hi
  obtain ⟨m', hs⟩ := Mem.valid_access_store _ _ _ _ (.Vint v) hp
  refine ⟨b, m', hb, hs, ?_, ?_, hm.distinct, ?_⟩
  · unfold CSemantics.write at hw
    split at hw <;> try contradiction
    cases hw
    intro id' j hj w hw
    obtain ⟨c, hc, _⟩ := hm.slots id' j hj
    have hd := hm.distinct id' j c id i b hj hi hc hb
    refine ⟨c, hc, ?_⟩
    rw [loadv_int]
    by_cases he : id'.stamp = id.stamp
    · simp [CSemantics.read, he] at hw
      subst w
      rw [hd.mp he]
      exact Mem.load_store_same _ _ _ _ _ _ hs
    · have hw' : CSemantics.read ρ id'.stamp = some w := by
        have hneq : (id'.stamp == id.stamp) = false := by simpa using he
        simpa only [CSemantics.read, List.lookup, hneq] using hw
      obtain ⟨c', hc', hl⟩ := hm.reads id' j hj w hw'
      cases hc.symm.trans hc'
      rw [loadv_int] at hl
      rw [Mem.load_store_other _ _ _ _ _ _ hs _ _ _ (.inl (mt hd.mpr he))]
      exact hl
  · intro id' j hj
    obtain ⟨c, hc, hp⟩ := hm.slots id' j hj
    exact ⟨c, hc, Mem.store_valid_access_1 _ _ _ _ _ _ hs _ _ _ _ hp⟩
  · obtain ⟨m₀, hfree⟩ := hm.release
    exact free_list_congr (Mem.store_access _ _ _ _ _ _ hs) hfree

/-- A source-visible assignment entails a real writable target slot, a
    concrete store and continued agreement of every other local. -/
theorem LocalExpr.assign (ha : LocalExpr Γ a x) (hi : (id, i) ∈ Γ)
    (hm : Live Γ ρ ge e m) (hv : CSemantics.evalExp (CSemantics.read ρ) a = some v)
    (hw : CSemantics.write ρ id.stamp v = some σ) :
    ∃ m', evalAssign ge e m (.Evar i type_int32s) x type_int32s = some m' ∧
      Live Γ σ ge e m' := by
  obtain ⟨b, m', hb, hs, hm'⟩ := hm.store hi hw
  refine ⟨m', ?_, hm'⟩
  have hc : plainChunk type_int32s = some .Mint32 := rfl
  have hcast : Cop.sem_cast (.Vint v) type_int32s type_int32s m = some (.Vint v) := rfl
  unfold evalAssign
  rw [ha.ty]
  simp only [typeof, ne_eq, not_true_eq_false, ↓reduceIte, localBlock,
    hb, hc, bind, Option.bind_some, ha.eval hm.reads hv ge, hcast, storev_int]
  exact hs

abbrev assignmentNode (id : C.ident) (a : C.exp) :=
  node (.EBinop .Oassign (node (.EVar id)) a intTy)

/-- The lvalue and RHS are translated in the production converter's
    order. Both are state-neutral once the identifiers are interned. -/
theorem LocalExpr.convertAssign (ha : LocalExpr Γ a x) (hi : (id, i) ∈ Γ)
    (ht : a.etyp = intTy) (env : Env.t) (st : C2C.State) (d : Diagnostics.DiagState)
    (hn : Named Γ st) :
    C2C.convertExpr env (assignmentNode id a) st d =
      .ok ((.Eassign (.Evar i type_int32s) x type_int32s, st), d) := by
  rw [convertExpr_eq]
  generalize he : 8 * exprNodes (assignmentNode id a) + 8 = n
  have hs : exprNodes (assignmentNode id a) = 2 + exprNodes a + 1 + 1 := rfl
  obtain _ | _ | n := n <;> try omega
  change (do
    let j ← C2C.intern_string id.name
    let y ← exprWorker (n+1) env a
    if Cutil.is_composite_type env a.etyp &&
        (Cutil.attributes_of_type env a.etyp).contains .AVolatile then
      C2C.warning .Unnamed
        "assignment of a value of volatile composite type, the 'volatile' qualifier is ignored"
    C2C.ewrap (Ctyping.eassign (.Evar j type_int32s) y)) st d = _
  rw [bind_ok (hn.intern hi d), bind_ok (ha.worker env (n+1) (by omega) st d hn), ht]
  unfold Ctyping.eassign
  rw [ha.rval, ha.ty]
  rfl

theorem ScopedInt.ty (h : ScopedInt Γ a) : a.etyp = intTy := by
  cases h <;> try rfl
  case closed h => cases h <;> rfl

theorem convertAssign_exits [ExternalCalls]
    (ha : ScopedInt Γ a) (hi : (id, i) ∈ Γ)
    (hm : Live Γ ρ ge e m) (hw : CSemantics.execExp ρ (assignmentNode id a) = some σ)
    (env : Env.t) (st : C2C.State) (d : Diagnostics.DiagState) (hn : Named Γ st) :
    ∃ x m', C2C.convertExpr env (assignmentNode id a) st d = .ok ((x, st), d) ∧
      Live Γ σ ge e m' ∧ ∀ f k r,
        Exits ge r (.State f .Sskip k e m') → Exits ge r (.ExprState f x (.Kdo k) e m) := by
  obtain ⟨x, hx⟩ := ha.correct
  change (CSemantics.evalExp (CSemantics.read ρ) a >>= CSemantics.write ρ id.stamp) =
    some σ at hw
  simp only [bind, Option.bind_eq_some_iff] at hw
  obtain ⟨v, hv, hw⟩ := hw
  obtain ⟨m', hs, hm'⟩ := hx.assign hi hm hv hw
  refine ⟨_, m', hx.convertAssign hi ha.ty env st d hn, hm', ?_⟩
  intro f k r next
  exact evalDiscard_exits hs next

end LCC.Cfrontend.C2CProof.Direct
