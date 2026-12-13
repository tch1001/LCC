/-
  Direct proofs for Elab's persistent map and actual name introduction.
  Distinguish lexical lookup by spelling from lookup by stamped identity.
-/
import Std.Data.TreeMap.Lemmas
import LCC.Cparser.Elab
import LCC.Cparser.ElabBindings

namespace LCC.Cparser.ElabProof

theorem lookup_add (env : Env.t) (i : C.ident) (sto : C.storage) (ty : C.typ) (x : String) :
    Env.lookup_ident (Env.add_ident env i sto ty) x =
      if i.name = x then .ok (i, .II_ident sto ty) else Env.lookup_ident env x := by
  by_cases same : i.name = x <;>
    simp [Env.lookup_ident, Env.add_ident, Env.IdentMap.lookup, Env.IdentMap.add,
      Std.TreeMap.getElem?_insert, same]

theorem find_add (env : Env.t) (i : C.ident) (sto : C.storage) (ty : C.typ) (j : C.ident) :
    Env.find_ident (Env.add_ident env i sto ty) j =
      if i = j then .ok (.II_ident sto ty) else Env.find_ident env j := by
  by_cases h : i = j
  · subst j
    simp [Env.find_ident, Env.add_ident, Env.IdentMap.find, Env.IdentMap.add]
  by_cases same : i.name = j.name
  · have ne : i.stamp ≠ j.stamp := by
      cases i; cases j; simp_all
    simp [Env.find_ident, Env.add_ident, Env.IdentMap.find, Env.IdentMap.add,
      same, h, ne]
    cases env.env_ident[j.name]? <;> rfl
  · simp [Env.find_ident, Env.add_ident, Env.IdentMap.find, Env.IdentMap.add,
      Std.TreeMap.getElem?_insert, h, same]

/-- Relation to the validator's scope of automatic signed-int locals.
    Other bindings in the actual environment need not be absent. -/
structure LocalScope (Γ : Context) (env : Env.t) : Prop where
  visible : ∀ x i, resolve Γ.ids x = some i →
    Env.lookup_ident env x = .ok (i, .II_ident .Storage_auto intTy)
  stamped : ∀ i ∈ Γ.ids, Env.find_ident env i = .ok (.II_ident .Storage_auto intTy)
  below : ∀ i ∈ Γ.ids, i.stamp < Γ.next

theorem LocalScope.empty (env : Env.t) : LocalScope .empty env := by
  constructor <;> simp [Context.empty, resolve]

theorem LocalScope.new_scope {Γ env} (h : LocalScope Γ env) (g : Env.Gensym) :
    LocalScope Γ (Env.new_scope' g env) :=
  ⟨h.visible, h.stamped, h.below⟩

theorem LocalScope.push {Γ env} (h : LocalScope Γ env) (i : C.ident)
    (fresh : Γ.next ≤ i.stamp) :
    LocalScope (Γ.push i) (Env.add_ident env i .Storage_auto intTy) := by
  constructor
  · intro x j bound
    rw [lookup_add]
    split
    · rename_i eq
      simp [Context.push, resolve, eq] at bound
      subst j
      rfl
    · rename_i ne
      apply h.visible
      simpa [Context.push, resolve, ne] using bound
  · intro j hj
    rw [find_add]
    rcases List.mem_cons.mp hj with rfl | old
    · simp
    · have hi := h.below j old
      have ne : i ≠ j := by rintro rfl; omega
      rw [if_neg ne]
      exact h.stamped j old
  · intro j hj
    change j.stamp < i.stamp + 1
    rcases List.mem_cons.mp hj with rfl | old
    · omega
    · have := h.below j old
      omega

/-- Local ordinary identifiers without same-scope conflicts are always
    introduced without linkage by the real Elab function. -/
theorem enter_auto_base {env : Env.t} {i : C.ident} (l : loc) (ty : C.typ)
    (ht : Elab.redef Env.lookup_typedef env i.name = false)
    (hi : Elab.redef Env.lookup_ident env i.name = false) :
    Elab.enter_or_refine_ident_base true l env i .Storage_auto ty =
      pure (i, .Storage_auto, Env.add_ident env i .Storage_auto ty, ty, false) := by
  unfold Elab.redef at hi
  unfold Elab.enter_or_refine_ident_base
  simp only [ht, Bool.false_eq_true, ↓reduceIte]
  cases h : Elab.previous_def Env.lookup_ident env i.name with
  | none => rfl
  | some p =>
      obtain ⟨j, data⟩ := p
      rw [h] at hi
      change Env.in_current_scope env j = false at hi
      cases data <;> simp [hi]

/-- Every visible identifier and typedef predates the next allocation. -/
structure Bounded (env : Env.t) (g : Env.Gensym) : Prop where
  names : ∀ x i data, Env.lookup_ident env x = .ok (i, data) → i.stamp ≤ g.next
  types : ∀ x i ty, Env.lookup_typedef env x = .ok (i, ty) → i.stamp ≤ g.next

theorem Bounded.empty (g : Env.Gensym) : Bounded Env.empty g := by
  constructor <;> intro x i d h <;>
    simp [Env.lookup_ident, Env.lookup_typedef, Env.empty, Env.IdentMap.lookup,
      Env.IdentMap.empty] at h

theorem Bounded.fresh_scope {env g} (b : Bounded env g) (x : String) :
    Elab.redef Env.lookup_typedef (Env.new_scope' g env) x = false ∧
    Elab.redef Env.lookup_ident (Env.new_scope' g env) x = false := by
  constructor
  · unfold Elab.redef Elab.previous_def
    cases h : Env.lookup_typedef (Env.new_scope' g env) x with
    | error => rfl
    | ok p =>
        obtain ⟨i, ty⟩ := p
        have bound := b.types x i ty h
        change decide (i.stamp ≥ g.next + 1) = false
        simp; omega
  · unfold Elab.redef Elab.previous_def
    cases h : Env.lookup_ident (Env.new_scope' g env) x with
    | error => rfl
    | ok p =>
        obtain ⟨i, data⟩ := p
        have bound := b.names x i data h
        change decide (i.stamp ≥ g.next + 1) = false
        simp; omega

theorem Bounded.push {env g} (b : Bounded env g) (x : String) (ty : C.typ) :
    Bounded (Env.add_ident (Env.new_scope' g env) ⟨x, g.next + 1⟩ .Storage_auto ty)
      ⟨g.next + 1⟩ := by
  constructor
  · intro y i data h
    rw [lookup_add] at h
    split at h
    · cases h; exact Nat.le_refl _
    · exact Nat.le_succ_of_le (b.names y i data h)
  · intro y i t h
    exact Nat.le_succ_of_le (b.types y i t h)

/-- The actual Elab monad increments its own gensym, preserving the rest
    of the state and diagnostics. This also holds when shadowing a variable
    of the same name from an enclosing scope. -/
theorem enter_auto_run {env : Env.t} {x : String} (l : loc) (ty : C.typ)
    (st : Elab.ElabState) (ds : Diagnostics.DiagState)
    (ht : Elab.redef Env.lookup_typedef env x = false)
    (hi : Elab.redef Env.lookup_ident env x = false) :
    let i : C.ident := ⟨x, st.gensym.next + 1⟩
    Diagnostics.Diag.run
      (StateT.run (Elab.enter_or_refine_ident true l env x .Storage_auto ty) st) ds =
      .ok (((i, .Storage_auto, Env.add_ident env i .Storage_auto ty, ty, false),
        { st with gensym := ⟨i.stamp⟩ }), ds) := by
  let i : C.ident := ⟨x, st.gensym.next + 1⟩
  change Diagnostics.Diag.run (StateT.run
    (Elab.enter_or_refine_ident_base true l env i .Storage_auto ty)
    { st with gensym := ⟨i.stamp⟩ }) ds = _
  rw [enter_auto_base l ty ht hi]
  rfl

/-- In a fresh block all prior bindings predate its scope threshold.
    Elab's fresh int introduction extends the validator's lexical scope.
    All outer bindings remain findable by their stamped identifiers. -/
theorem LocalScope.enter {Γ env} (h : LocalScope Γ env) (x : String) (l : loc)
    (st : Elab.ElabState) (ds : Diagnostics.DiagState) (b : Bounded env st.gensym)
    (fresh : Γ.next ≤ st.gensym.next + 1) :
    let nested := Env.new_scope' st.gensym env
    ∃ (i : C.ident) (env' : Env.t) (st' : Elab.ElabState),
      Diagnostics.Diag.run (StateT.run
        (Elab.enter_or_refine_ident true l nested x .Storage_auto intTy) st) ds =
          .ok (((i, .Storage_auto, env', intTy, false), st'), ds) ∧
      i.name = x ∧ i.stamp = st.gensym.next + 1 ∧ st'.gensym.next = i.stamp ∧
      LocalScope (Γ.push i) env' ∧ Bounded env' st'.gensym ∧
      Env.lookup_ident env' x = .ok (i, .II_ident .Storage_auto intTy) ∧
      Elab.redef Env.lookup_ident env' x = true := by
  let i : C.ident := ⟨x, st.gensym.next + 1⟩
  let nested := Env.new_scope' st.gensym env
  let env' := Env.add_ident nested i .Storage_auto intTy
  have lookup : Env.lookup_ident env' x = .ok (i, .II_ident .Storage_auto intTy) := by
    rw [lookup_add, if_pos rfl]
  have ⟨ht, hi⟩ := b.fresh_scope x
  refine ⟨i, env', { st with gensym := ⟨i.stamp⟩ }, enter_auto_run l _ st ds ht hi,
    rfl, rfl, rfl, (h.new_scope _).push i fresh, b.push _ _, lookup, ?_⟩
  rw [Elab.redef, Elab.previous_def, lookup]
  change decide (st.gensym.next + 1 ≥ st.gensym.next + 1) = true
  simp

end LCC.Cparser.ElabProof
