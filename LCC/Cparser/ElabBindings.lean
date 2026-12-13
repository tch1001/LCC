/-
  Store invariant for signed int elaboration. Cabs updates a stack of
  bindings indexed by spelling. Typed C uses stamps and can have several
  historical entries for one stamp. Stamps are never reused on scope exit.
-/
import LCC.Cparser.ElabExprProof

namespace LCC.Cparser.ElabProof

abbrev SourceStore := List (String × Option Int32)

def sourceEnv (ρ : SourceStore) (x : String) : Option Int32 := (ρ.lookup x).join

def setName (ρ : SourceStore) (x : String) (v : Option Int32) : SourceStore :=
  match ρ with
  | [] => []
  | (y, old) :: rest =>
      if x = y then (y, v) :: rest else (y, old) :: setName rest x v

/-- Active declarations, innermost first, and a lower bound on future
    stamps. Unselected branches may consume stamps as well. -/
structure Context where
  ids : Scope
  next : Nat
  deriving DecidableEq

def Context.empty : Context := ⟨[], 0⟩
def Context.push (Γ : Context) (i : C.ident) : Context := ⟨i :: Γ.ids, i.stamp + 1⟩
def Context.close (Γ Δ : Context) : Context := ⟨Γ.ids, Δ.next⟩

def Extends (Γ Δ : Context) : Prop := Γ.ids = Δ.ids ∧ Γ.next ≤ Δ.next

/-- The suffix of outer declarations is preserved. Shadowing across scopes
    is legal, but declarations in a single scope must have distinct names. -/
def BlockScope (Γ Δ : Context) : Prop :=
  let k := Δ.ids.length - Γ.ids.length
  Δ.ids.drop k = Γ.ids ∧ Γ.next ≤ Δ.next ∧ ((Δ.ids.take k).map C.ident.name).Nodup

instance {Γ Δ} : Decidable (Extends Γ Δ) := by unfold Extends; infer_instance
instance {Γ Δ} : Decidable (BlockScope Γ Δ) := by unfold BlockScope; infer_instance

/-- Each binding, even when shadowed, retains its own stamped value. -/
inductive Bindings (σ : CSemantics.Store) : Scope → SourceStore → Prop where
  | nil : Bindings σ [] []
  | cons {Γ ρ} {i : C.ident} {v} : σ.lookup i.stamp = some v → Bindings σ Γ ρ →
      Bindings σ (i :: Γ) ((i.name, v) :: ρ)

theorem Bindings.length {σ Γ ρ} (h : Bindings σ Γ ρ) : ρ.length = Γ.length := by
  induction h <;> simp_all

theorem Bindings.drop {σ Γ ρ} (h : Bindings σ Γ ρ) (n : Nat) :
    Bindings σ (Γ.drop n) (ρ.drop n) := by
  induction h generalizing n with
  | nil => simp; exact .nil
  | cons head tail ih =>
      cases n with
      | zero => exact .cons head tail
      | succ k => exact ih k

theorem Bindings.lookup {σ Γ ρ} (h : Bindings σ Γ ρ) {x i} (bound : resolve Γ x = some i) :
    σ.lookup i.stamp = some (sourceEnv ρ x) := by
  induction h with
  | nil => simp [resolve] at bound
  | @cons Γ ρ j v head tail ih =>
      by_cases hx : j.name = x
      · subst x
        simp [resolve] at bound
        subst i
        simpa [sourceEnv] using head
      · have ht : resolve Γ x = some i := by simpa [resolve, hx] using bound
        simpa [sourceEnv, List.lookup_cons, beq_eq_false_iff_ne.mpr (Ne.symm hx)] using ih ht

theorem Bindings.allocated {σ Γ ρ} (h : Bindings σ Γ ρ) {n} (hm : n ∈ Γ.map C.ident.stamp) :
    (σ.lookup n).isSome := by
  induction h with
  | nil => simp at hm
  | cons head _ ih =>
      simp only [List.map_cons, List.mem_cons] at hm
      rcases hm with rfl | hm
      · simp [head]
      · exact ih hm

theorem Bindings.keep {σ Γ ρ} (h : Bindings σ Γ ρ) {n}
    (fresh : n ∉ Γ.map C.ident.stamp) (v : Option Int32) :
    Bindings ((n, v) :: σ) Γ ρ := by
  induction h with
  | nil => exact .nil
  | cons head tail ih =>
      simp only [List.map_cons, List.mem_cons, not_or] at fresh
      exact .cons (by rw [List.lookup_cons, beq_eq_false_iff_ne.mpr (Ne.symm fresh.1)]; exact head)
        (ih fresh.2)

theorem Bindings.write {σ Γ ρ} (h : Bindings σ Γ ρ) {x i}
    (bound : resolve Γ x = some i) (unique : (Γ.map C.ident.stamp).Nodup) (v : Int32) :
    Bindings ((i.stamp, some v) :: σ) Γ (setName ρ x (some v)) := by
  induction h with
  | nil => simp [resolve] at bound
  | @cons Γ ρ j old head tail ih =>
      simp only [List.map_cons, List.nodup_cons] at unique
      by_cases hx : j.name = x
      · subst x
        simp [resolve] at bound
        subst i
        rw [setName, if_pos rfl]
        exact .cons (by simp) (tail.keep unique.1 _)
      · have ht : resolve Γ x = some i := by simpa [resolve, hx] using bound
        have hji : j.stamp ≠ i.stamp := by
          intro eq
          exact unique.1 (eq.symm ▸ List.mem_map_of_mem (List.mem_of_find?_eq_some ht))
        rw [setName, if_neg (Ne.symm hx)]
        exact .cons (by rw [List.lookup_cons, beq_eq_false_iff_ne.mpr hji]; exact head)
          (ih ht unique.2)

structure MatchStore (Γ : Context) (ρ : SourceStore) (σ : CSemantics.Store) : Prop where
  bindings : Bindings σ Γ.ids ρ
  unused : ∀ stamp, Γ.next ≤ stamp → σ.lookup stamp = none
  unique : (Γ.ids.map C.ident.stamp).Nodup

theorem MatchStore.empty : MatchStore .empty [] [] :=
  ⟨.nil, by simp, by simp [Context.empty]⟩

theorem MatchStore.agree {Γ ρ σ} (m : MatchStore Γ ρ σ) :
    Agree Γ.ids (sourceEnv ρ) (CSemantics.read σ) := by
  intro x id h
  simp [CSemantics.read, m.bindings.lookup h]

theorem MatchStore.extend {Γ Δ ρ σ} (m : MatchStore Γ ρ σ) (h : Extends Γ Δ) :
    MatchStore Δ ρ σ := by
  refine ⟨?_, fun n hn => m.unused n (Nat.le_trans h.2 hn), ?_⟩
  · rw [← h.1]; exact m.bindings
  · rw [← h.1]; exact m.unique

theorem MatchStore.close {Γ Δ ρ σ} (m : MatchStore Δ ρ σ) (h : BlockScope Γ Δ) :
    MatchStore (Γ.close Δ) (ρ.drop (ρ.length - Γ.ids.length)) σ := by
  have bound := m.bindings.drop (Δ.ids.length - Γ.ids.length)
  rw [h.1] at bound
  rw [m.bindings.length]
  refine ⟨bound, m.unused, ?_⟩
  change (Γ.ids.map _).Nodup
  have sub := List.drop_sublist (Δ.ids.length - Γ.ids.length) Δ.ids
  rw [h.1] at sub
  exact m.unique.sublist (sub.map _)

theorem MatchStore.write {Γ ρ σ x i} (m : MatchStore Γ ρ σ)
    (bound : resolve Γ.ids x = some i) (v : Int32) :
    MatchStore Γ (setName ρ x (some v)) ((i.stamp, some v) :: σ) := by
  refine ⟨m.bindings.write bound m.unique v, ?_, m.unique⟩
  intro n hn
  have hni : n ≠ i.stamp := by
    rintro rfl
    have unused := m.unused _ hn
    rw [m.bindings.lookup bound] at unused
    contradiction
  rw [List.lookup_cons, beq_eq_false_iff_ne.mpr hni]
  exact m.unused n hn

theorem MatchStore.declare {Γ ρ σ} (m : MatchStore Γ ρ σ)
    (i : C.ident) (fresh : Γ.next ≤ i.stamp) (v : Option Int32) :
    MatchStore (Γ.push i) ((i.name, v) :: ρ) ((i.stamp, v) :: σ) := by
  have notMem : i.stamp ∉ Γ.ids.map C.ident.stamp := by
    intro mem
    have h := m.bindings.allocated mem
    rw [m.unused _ fresh] at h
    contradiction
  refine ⟨.cons (by simp) (m.bindings.keep notMem _), ?_, ?_⟩
  · intro n hn
    change i.stamp + 1 ≤ n at hn
    rw [List.lookup_cons, beq_eq_false_iff_ne.mpr (show n ≠ i.stamp by omega)]
    exact m.unused n (by omega)
  · simp [Context.push, notMem, m.unique]

theorem MatchStore.read_fresh {Γ ρ σ} (m : MatchStore Γ ρ σ) {n} (fresh : Γ.next ≤ n) :
    CSemantics.read ((n, none) :: σ) = CSemantics.read σ := by
  funext k
  by_cases hk : k = n
  · subst k
    simp [CSemantics.read, m.unused _ fresh]
  · simp [CSemantics.read, List.lookup_cons, beq_eq_false_iff_ne.mpr hk]

end LCC.Cparser.ElabProof
