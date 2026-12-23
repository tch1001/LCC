/-
  The driver's conversion of a unit over objects. The names of the unit
  get the atoms of the converter's own table. The typed semantics gives
  the same result for them as for its default names.
-/
import LCC.Cfrontend.C2CObjectUnit
import LCC.Cfrontend.C2C

namespace LCC.Cfrontend.C2CProof.Objects
open Cparser
open Cparser.CSemantics.Objects hiding Local World Room join

/-! ## Atoms of the converter's table -/

/-- The atom of a name, checked in both directions. -/
def atomOf (t : Atoms.Table) (s : String) : Option Ident := do
  let i ← Atoms.lookup t s
  guard (PTree.get i t.string_of_atom = some s ∧ i.toNat < t.next_atom)
  return i

theorem atomOf_inv {t : Atoms.Table} {s : String} {i : Ident} (h : atomOf t s = some i) :
    PTree.get i t.string_of_atom = some s ∧ i.toNat < t.next_atom := by
  obtain ⟨j, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, hg, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  simpa [guard, Option.guard] using hg

theorem atomOf_injective {t : Atoms.Table} {a b : String} {i : Ident} (ha : atomOf t a = some i)
    (hb : atomOf t b = some i) : a = b :=
  Option.some.inj ((atomOf_inv ha).1.symm.trans (atomOf_inv hb).1)

/-- Known atoms below `n`, and other atoms from there on. -/
def total {α : Type} (n : Nat) (known : α → Option Ident) (rest : α → Nat) (x : α) : Ident :=
  match known x with
  | some i => i
  | none => Pos.ofNat2 (n + 1 + rest x)

theorem total_injective {α : Type} {n : Nat} {known : α → Option Ident} {rest : α → Nat}
    (hk : ∀ {x y i}, known x = some i → known y = some i → x = y)
    (hn : ∀ {x i}, known x = some i → i.toNat < n) (hr : ∀ {x y}, rest x = rest y → x = y) {x y : α}
    (h : total n known rest x = total n known rest y) : x = y := by
  unfold total at h
  cases hx : known x with
  | some i =>
    cases hy : known y with
    | some j =>
      rw [hx, hy] at h
      cases h
      exact hk hx hy
    | none =>
      rw [hx, hy] at h
      dsimp only at h
      have := hn hx
      rw [h, Pos.toNat_ofNat2 _ (by omega)] at this
      omega
  | none =>
    cases hy : known y with
    | some j =>
      rw [hx, hy] at h
      dsimp only at h
      have := hn hy
      rw [← h, Pos.toNat_ofNat2 _ (by omega)] at this
      omega
    | none =>
      rw [hx, hy] at h
      have h := congrArg Pos.toNat h
      dsimp only at h
      rw [Pos.toNat_ofNat2 _ (by omega), Pos.toNat_ofNat2 _ (by omega)] at h
      exact hr (by omega)

/-- The tags of the structures and unions that a unit defines. -/
def tags (p : C.program) : List (Nat × String) := p.filterMap fun g => match g.gdesc with
  | .Gcompositedef _ id _ _ => some (id.stamp, id.name)
  | _ => none

def tagOf (t : Atoms.Table) (p : C.program) (i : Nat) : Option Ident :=
  if ((tags p).map (·.2)).Nodup then ((tags p).lookup i).bind (atomOf t) else none

/-- The names of C2C before the first declaration. -/
def interned (t : Atoms.Table) (p : C.program) : Names where
  tag := total t.next_atom (tagOf t p) id
  atom := total t.next_atom (atomOf t) fun s => (({} : Names).atom s).toNat

theorem interned_distinct (t : Atoms.Table) (p : C.program) : Distinct (interned t p) where
  tag := by
    refine total_injective ?_ ?_ fun h => h
    · intro x y i hx hy
      unfold tagOf at hx hy
      split at hx
      · rename_i hd
        rw [if_pos hd] at hy
        obtain ⟨a, ha, hx⟩ := Option.bind_eq_some_iff.mp hx
        obtain ⟨b, hb, hy⟩ := Option.bind_eq_some_iff.mp hy
        cases atomOf_injective hx hy
        exact snd_nodup hd (mem_of_lookup ha) (mem_of_lookup hb)
      · contradiction
    · intro x i hx
      unfold tagOf at hx
      split at hx
      · obtain ⟨a, _, hx⟩ := Option.bind_eq_some_iff.mp hx
        exact (atomOf_inv hx).2
      · contradiction
  atom := by
    intro f g h
    refine total_injective (known := atomOf t)
      (rest := fun s => (({} : Names).atom s).toNat) atomOf_injective
      (fun h => (atomOf_inv h).2) (fun h => ?_) h
    refine Distinct.default.atom ?_
    have := congrArg Pos.ofNat2 h
    rwa [Pos.ofNat2_toNat, Pos.ofNat2_toNat] at this
  env := rfl
  types := rfl
  zeros := rfl

/-! ## The table of a unit -/

def objectNames (p : C.program) : List (Nat × String) := p.filterMap fun g => match g.gdesc with
  | .Gfundef f => some (f.fd_name.stamp, f.fd_name.name)
  | .Gdecl (.mk _ id _ _) => some (id.stamp, id.name)
  | _ => none

/-- The names of a converted unit from the converter's final state. -/
def tableOf (st : C2C.State) (p : C.program) (N : Names) : Table where
  names := N
  atom := atomOf st.atoms
  global i := ((objectNames p).lookup i).bind (atomOf st.atoms)
  literal c := match c with
    | .CStr s => st.stringTable[s]?
    | _ => none

/-- The check of a converted unit. It runs the initializers of the unit,
    but no function. -/
def objectUnit (st : C2C.State) (p : C.program) (tp : Csyntax.program) : Bool :=
  match image p (interned st.atoms p) with
  | some I => fits (tableOf st p I.names) p I tp
  | none => false

/-- **Exact Csem behaviours of a checked unit over objects.** All
    evaluation orders give the result of the typed semantics. The typed
    side has a result only if operands without an order between them do not
    touch the same bytes in conflict. -/
theorem objectUnit_behaviors [ExternalCalls] {st : C2C.State} {p : C.program}
    {tp : Csyntax.program} (h : objectUnit st p tp) {r : Int32} (run : Returns p r) :
    ∀ beh, ProgramBehaves (Csem.semantics tp) beh ↔ beh = .Terminates E0 r := by
  unfold objectUnit at h
  split at h
  · rename_i I hI
    exact fits_behaviors h hI rfl atomOf_injective
      ((Returns.atoms .default (interned_distinct _ _)).mp run)
  · contradiction

end LCC.Cfrontend.C2CProof.Objects
