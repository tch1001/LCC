/-
  Production name interning for locals. Establish that a table initially
  associating unique names to smaller positive atoms keeps this property.
-/
import LCC.Cfrontend.C2CLocalAlloc
import Std.Data.HashMap.Lemmas

namespace LCC.Cfrontend.C2CProof.Direct
open Cparser Ctypes Csyntax

structure Regular (t : Atoms.Table) : Prop where
  pos : 0 < t.next_atom
  bound : ∀ s i, Atoms.lookup t s = some i → i.toNat < t.next_atom
  unique : ∀ s s' i, Atoms.lookup t s = some i → Atoms.lookup t s' = some i → s = s'

theorem Regular.empty : Regular {} := by
  constructor
  · exact Nat.zero_lt_succ _
  · intro s i h; simp [Atoms.lookup] at h
  · intro s s' i h; simp [Atoms.lookup] at h

theorem Regular.intern {t : Atoms.Table} (h : Regular t) (name : String) :
    Regular (Atoms.intern_string t name).2 := by
  have hn : (Pos.ofNat t.next_atom).toNat = t.next_atom := by
    rw [Pos.ofNat_eq_ofNat2]
    exact Pos.toNat_ofNat2 _ h.pos
  unfold Atoms.intern_string
  split
  · exact h
  · constructor
    · exact Nat.zero_lt_succ _
    · intro s i hs
      simp only [Atoms.lookup, Std.HashMap.getElem?_insert] at hs
      change i.toNat < t.next_atom + 1
      split at hs
      · cases hs; omega
      · exact Nat.lt_succ_of_lt (h.bound s i hs)
    · intro s s' i hs hs'
      simp only [Atoms.lookup, Std.HashMap.getElem?_insert] at hs hs'
      split at hs <;> split at hs'
      · rename_i hx hy
        exact (eq_of_beq hx).symm.trans (eq_of_beq hy)
      · cases hs
        have := h.bound s' _ hs'
        omega
      · cases hs'
        have := h.bound s _ hs
        omega
      · exact h.unique _ _ _ hs hs'

private theorem map_injective {α β : Type} {xs : List α} {f : α → β} (h : (xs.map f).Nodup)
    {x y : α} (hx : x ∈ xs) (hy : y ∈ xs) (he : f x = f y) : x = y := by
  induction xs with
  | nil => contradiction
  | cons z xs ih =>
    simp only [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.mp hx with rfl | hxt
    · rcases List.mem_cons.mp hy with rfl | hy
      · rfl
      · exact (h.1 (List.mem_map.mpr ⟨y, hy, he.symm⟩)).elim
    · rcases List.mem_cons.mp hy with rfl | hy
      · exact (h.1 (List.mem_map.mpr ⟨x, hxt, he⟩)).elim
      · exact ih h.2 hxt hy

theorem Named.distinct {Γ : Scope} {st : C2C.State}
    (hn : Named Γ st) (hr : Regular st.atoms)
    (hs : ((Γ.map Prod.fst).map C.ident.stamp).Nodup)
    (ha : ((Γ.map Prod.fst).map C.ident.name).Nodup) :
    Distinct Γ ∧ (Γ.map Prod.snd).Nodup := by
  have hkeys : (Γ.map Prod.snd).Nodup := by
    unfold List.Nodup at ha ⊢
    rw [List.map_map, List.pairwise_map] at ha
    rw [List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ ha
    rintro ⟨id,i⟩ ⟨id',j⟩ hi hj hne (he : i = j)
    subst j
    exact hne (hr.unique _ _ _ (hn _ _ hi) (hn _ _ hj))
  refine ⟨?_, hkeys⟩
  intro id i id' j hi hj
  rw [List.map_map] at hs
  constructor
  · intro he
    exact congrArg Prod.snd (map_injective hs hi hj he)
  · intro he
    exact congrArg (C.ident.stamp ∘ Prod.fst) (map_injective hkeys hi hj he)

private def convertOne (env : Env.t) (d : C.decl) : C2C.C2CM (Ident × Ctypes.type) := do
  if d.sto == .Storage_extern || d.sto == .Storage_static then
    C2C.unsupported "'static' or 'extern' local variable"
  if d.init.isSome then
    C2C.unsupported "initialized local variable"
  let id' ← C2C.intern_string d.id.name
  C2C.DebugCallbacks.atom_local_variable d.id id'
  return (id', ← C2C.convertTyp env d.ty)

/-- A definitional view of the local mapping inside convertFundef. -/
def convertLocals (env : Env.t) (ids : List C.ident) :=
  (ids.map localDecl).mapM (convertOne env)

private theorem convert_one (env : Env.t) (id : C.ident) (st : C2C.State)
    (d : Diagnostics.DiagState) :
    ∃ st', convertOne env (localDecl id) st d =
        .ok ((((Atoms.intern_string st.atoms id.name).1, type_int32s), st'), d) ∧
      st'.atoms = (Atoms.intern_string st.atoms id.name).2 ∧ st'.flags = st.flags ∧
      st'.stringTable = st.stringTable ∧ st'.wstringTable = st.wstringTable := by
  have ht : C2C.convertTyp env intTy = pure type_int32s := rfl
  change ∃ st', ((do
    let i ← C2C.intern_string id.name
    C2C.DebugCallbacks.atom_local_variable id i
    return (i, ← C2C.convertTyp env intTy)) : C2C.C2CM _) st d = _ ∧ _
  rw [ht]
  cases hg : st.flags.option_g <;>
    simp only [C2C.intern_string, C2C.DebugCallbacks.atom_local_variable, C2C.runDebugCallback,
      bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure,
      StateT.set, set, StateT.get, get, getThe, MonadStateOf.get, hg] <;>
    exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩

theorem convertLocals_correct (env : Env.t) (ids : List C.ident) (st : C2C.State)
    (d : Diagnostics.DiagState) (hr : Regular st.atoms) :
    ∃ Γ st', convertLocals env ids st d = .ok ((variables Γ, st'), d) ∧
      Γ.map Prod.fst = ids ∧ Named Γ st' ∧ Regular st'.atoms ∧
      st'.flags = st.flags ∧ st'.stringTable = st.stringTable ∧ st'.wstringTable = st.wstringTable ∧
      ∀ name i, Atoms.lookup st.atoms name = some i → Atoms.lookup st'.atoms name = some i := by
  induction ids generalizing st with
  | nil =>
    refine ⟨[], st, rfl, rfl, ?_, hr, rfl, rfl, rfl, fun _ _ h => h⟩
    intro _ _ h; contradiction
  | cons id ids ih =>
    obtain ⟨st₀, hc, hat, hf, hs, hw⟩ := convert_one env id st d
    obtain ⟨Γ, st', tail, he, hn, hr', hf', hs', hw', hp⟩ :=
      ih st₀ (by rw [hat]; exact hr.intern id.name)
    let i := (Atoms.intern_string st.atoms id.name).1
    refine ⟨(id, i) :: Γ, st', ?_, by simp [he], ?_, hr', hf'.trans hf, hs'.trans hs,
      hw'.trans hw, ?_⟩
    · unfold convertLocals at tail ⊢
      rw [List.map_cons, List.mapM_cons, bind_ok hc, bind_ok tail]
      rfl
    · intro id' j hj
      rcases List.mem_cons.mp hj with hh | hh
      · cases hh
        exact hp _ _ (by rw [hat]; exact intern_lookup _ _)
      · exact hn _ _ hh
    · intro name j hj
      exact hp _ _ (by rw [hat]; exact intern_preserve hj _)

end LCC.Cfrontend.C2CProof.Direct
