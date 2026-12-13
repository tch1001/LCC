/-
  Store invariant for signed int elaboration. Cabs updates a map indexed
  by spelling. Typed C uses stamps and can have several historical entries
  for one stamp. Freshness concerns all live declarations, initialized or not.
-/
import LCC.Cparser.ElabExprProof

namespace LCC.Cparser.ElabProof

abbrev SourceStore := String → Option Int32

def setName (ρ : SourceStore) (x : String) (v : Option Int32) : SourceStore :=
  fun y => if y = x then v else ρ y

def Fresh (Γ : Scope) (stamp : Nat) : Prop :=
  ∀ i ∈ Γ, i.stamp ≠ stamp

instance {Γ : Scope} {stamp : Nat} : Decidable (Fresh Γ stamp) := by
  unfold Fresh
  infer_instance

structure MatchStore (Γ : Scope) (ρ : SourceStore) (σ : CSemantics.Store) : Prop where
  binding : ∀ x id, resolve Γ x = some id → σ.lookup id.stamp = some (ρ x)
  unused : ∀ stamp, Fresh Γ stamp → σ.lookup stamp = none
  unique : ∀ i ∈ Γ, ∀ j ∈ Γ, i.stamp = j.stamp → i = j

theorem resolve_name {Γ x i} (h : resolve Γ x = some i) : i.name = x :=
  beq_iff_eq.mp (List.find?_some (p := fun j : C.ident => j.name == x) h)

theorem resolve_mem {Γ x i} (h : resolve Γ x = some i) : i ∈ Γ :=
  List.mem_of_find?_eq_some h

theorem MatchStore.empty : MatchStore [] (fun _ => none) [] := by
  constructor
  · simp [resolve]
  · simp
  · simp

theorem MatchStore.agree {Γ ρ σ} (m : MatchStore Γ ρ σ) :
    Agree Γ ρ (CSemantics.read σ) := by
  intro x id h
  simp [CSemantics.read, m.binding _ _ h]

theorem MatchStore.write {Γ ρ σ x i} (m : MatchStore Γ ρ σ)
    (bound : resolve Γ x = some i) (v : Int32) :
    MatchStore Γ (setName ρ x (some v)) ((i.stamp, some v) :: σ) := by
  constructor
  · intro y j hj
    by_cases hy : y = x
    · subst y
      have hij := Option.some.inj (bound.symm.trans hj)
      subst j
      simp [setName]
    · have hji : j.stamp ≠ i.stamp := by
        intro he
        have h := m.unique _ (resolve_mem hj) _ (resolve_mem bound) he
        exact hy ((resolve_name hj).symm.trans ((congrArg C.ident.name h).trans (resolve_name bound)))
      simp [List.lookup_cons, setName, hy, beq_eq_false_iff_ne.mpr hji, m.binding _ _ hj]
  · intro n hn
    have hni := Ne.symm (hn i (resolve_mem bound))
    rw [List.lookup_cons, beq_eq_false_iff_ne.mpr hni]
    exact m.unused n hn
  · exact m.unique

theorem MatchStore.declare {Γ ρ σ} (m : MatchStore Γ ρ σ)
    (i : C.ident) (fresh : Fresh Γ i.stamp) (v : Option Int32) :
    MatchStore (i :: Γ) (setName ρ i.name v) ((i.stamp, v) :: σ) := by
  constructor
  · intro x j hj
    by_cases hx : i.name = x
    · subst x
      simp [resolve] at hj
      subst j
      simp [setName]
    · have hj' : resolve Γ x = some j := by simpa [resolve, hx] using hj
      have ne := fresh j (resolve_mem hj')
      simp [List.lookup_cons, setName, Ne.symm hx, beq_eq_false_iff_ne.mpr ne, m.binding _ _ hj']
  · intro n hn
    have hni := Ne.symm (hn i (by simp))
    have hn' : Fresh Γ n := fun j hj => hn j (by simp [hj])
    rw [List.lookup_cons, beq_eq_false_iff_ne.mpr hni]
    exact m.unused n hn'
  · intro j hj k hk e
    rcases List.mem_cons.mp hj with rfl | hj' <;>
      rcases List.mem_cons.mp hk with rfl | hk
    · rfl
    · exact False.elim (fresh k hk e.symm)
    · exact False.elim (fresh j hj' e)
    · exact m.unique _ hj' _ hk e

end LCC.Cparser.ElabProof
