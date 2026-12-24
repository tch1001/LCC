/-
  The driver's conversion of a unit over objects. The names of the unit
  get the atoms of the converter's own table. The typed semantics gives
  the same result for them as for its default names.
-/
import LCC.Cfrontend.C2CObjectUnit
import LCC.Cfrontend.C2C
import LCC.Cparser.ObjectLinkAtoms

namespace LCC.Cfrontend.C2CProof.Objects
open Cparser
open Cparser.CSemantics.Objects hiding Local World Room join events_append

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

/-- The tags of the structures and unions that a unit defines, and of those
    that it only declares, where the name says which one it is. -/
def tags (p : C.program) : List (Nat × String) :=
  let defined := p.filterMap fun g => match g.gdesc with
    | .Gcompositedef _ id _ _ => some (id.stamp, id.name)
    | _ => none
  let declared := (p.filterMap fun g => match g.gdesc with
    | .Gcompositedecl _ id _ => some (id.stamp, id.name)
    | _ => none).eraseDups
  defined ++ declared.filter fun x =>
    !(defined.map (·.2)).contains x.2 && (declared.filter (·.2 == x.2)).length == 1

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
  volatiles := rfl

/-! ## The table of a unit -/

/-- The declared names and those of builtin functions in use. -/
def objectNames (p : C.program) : List (Nat × String) :=
  (p.filterMap fun g => match g.gdesc with
    | .Gfundef f => some (f.fd_name.stamp, f.fd_name.name)
    | .Gdecl (.mk _ id _ _) => some (id.stamp, id.name)
    | _ => none) ++
  p.flatMap fun g => match g.gdesc with
    | .Gfundef f => (stmtMentions f.fd_body).filterMap fun (id, _) =>
        if builtinNames.contains id.name then some (id.stamp, id.name) else none
    | _ => []

/-- The names of a converted unit from the converter's final state. -/
def tableOf (st : C2C.State) (p : C.program) (N : Names) : Table :=
  let ids := objectNames p
{ names := N
  atom := atomOf st.atoms
  global i := (ids.lookup i).bind (atomOf st.atoms)
  literal c := match c with
    | .CStr s => st.stringTable[s]?
    | _ => none
  absolutes := (ids.filter (·.2 == "__builtin_fabs")).map (·.1) }

/-- A unit with the objects `os` at its start. -/
def startOf (p : C.program) (os : List Object) (N : Names) : Option Start := do
  let N ← names p N
  let (gs, Λ, m) ← place N os
  return ⟨N, Λ, calleeAt (gs.zip os), m⟩

/-- The check of a converted unit with the objects `os`. It runs the
    initializers of the unit, but no function. -/
def checkUnit (st : C2C.State) (p : C.program) (os : List Object) (tp : Csyntax.program) : Bool :=
  match mains p, startOf p os (interned st.atoms p) with
  | [f], some I => fits (tableOf st p I.names) os f I tp
  | _, _ => false

theorem checkUnit_behaviors [ExternalCalls] {st : C2C.State} {p : C.program} {os : List Object}
    {tp : Csyntax.program} (h : checkUnit st p os tp) {X : Model} {calm : Calm} (hX : AgreesAs X calm) {f : C.fundef}
    (hf : mains p = [f]) {I : Start} (hI : startOf p os (interned st.atoms p) = some I) {n : Nat}
    {r : Int32 × Trace} (run : runLinkedMain X n I f = some r) :
    ∀ beh, ProgramBehaves (Csem.semantics tp) beh ↔ beh = .Terminates r.2 r.1 := by
  simp only [checkUnit, hf, hI] at h
  obtain ⟨N, _, hI⟩ := Option.bind_eq_some_iff.mp hI
  obtain ⟨⟨gs, Λ, m⟩, hp, hI⟩ := Option.bind_eq_some_iff.mp hI
  cases hI
  exact fits_behaviors hX (.inl rfl) h hp rfl rfl atomOf_injective run

/-- The check of a converted unit without its external functions. A call
    of such a function has no result in `Returns`. -/
def objectUnit (st : C2C.State) (p : C.program) (tp : Csyntax.program) : Bool :=
  match objects p with
  | some os => checkUnit st p os tp
  | none => false

/-- The check of a converted unit with the external functions that it uses. -/
def linkedUnit (st : C2C.State) (p : C.program) (tp : Csyntax.program) : Bool :=
  match objects p with
  | some os => checkUnit st p (os ++ externals p os) tp
  | none => false

/-- **Exact Csem behaviours of a checked unit over objects.** All
    evaluation orders give the result of the typed semantics. The typed
    side has a result only if operands without an order between them do not
    touch the same bytes in conflict. -/
theorem objectUnit_behaviors [ExternalCalls] {st : C2C.State} {p : C.program}
    {tp : Csyntax.program} (h : objectUnit st p tp) {r : Int32} (run : Returns p r) :
    ∀ beh, ProgramBehaves (Csem.semantics tp) beh ↔ beh = .Terminates E0 r := by
  obtain ⟨n, run⟩ := (Returns.atoms .default (interned_distinct st.atoms p)).mp run
  obtain ⟨I, f, hI, hf, run⟩ := runProgram_iff.mp run
  obtain ⟨N, hN, hI⟩ := Option.bind_eq_some_iff.mp hI
  obtain ⟨os, hos, hI⟩ := Option.bind_eq_some_iff.mp hI
  obtain ⟨⟨gs, Λ, m⟩, hp, hI⟩ := Option.bind_eq_some_iff.mp hI
  cases hI
  obtain ⟨m', Z, run⟩ := runMain_iff.mp run
  dsimp only at run
  simp only [objectUnit, hos] at h
  rw [← callWith_defined .none, ← calleeAt_defined (objects_defined hos)] at run
  have hZ : events Z = [] := runFun_quiet (callWith_quiet _ n) n f [] m _ _ _ run
  refine checkUnit_behaviors (r := (r, E0)) h .none hf (I := ⟨N, Λ, calleeAt (gs.zip os), m⟩) ?_ (n := n) ?_
  · simp only [startOf, hN, hp, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  · simp only [runLinkedMain, run, Option.bind_eq_bind, Option.bind_some, Option.pure_def, hZ]; rfl

/-- **Exact Csem behaviours of a checked unit with external functions.** If
    the typed semantics makes the events `t` and returns `r`, then so does
    every execution in Csem, in any evaluation order. Two unordered calls
    with events have no typed result, since C does not fix their order. -/
theorem linkedUnit_behaviors [ExternalCalls] {st : C2C.State} {p : C.program} {tp : Csyntax.program}
    (h : linkedUnit st p tp) {X : Model} {calm : Calm} (hX : AgreesAs X calm) {t : Trace} {r : Int32}
    (run : Behaves X p t r) :
    ∀ beh, ProgramBehaves (Csem.semantics tp) beh ↔ beh = .Terminates t r := by
  obtain ⟨n, run⟩ := (Behaves.atoms .default (interned_distinct st.atoms p)).mp run
  obtain ⟨I, hI, run⟩ := Option.bind_eq_some_iff.mp run
  split at run <;> try contradiction
  rename_i f hf
  obtain ⟨N, hN, hI⟩ := Option.bind_eq_some_iff.mp hI
  obtain ⟨os, hos, hI⟩ := Option.bind_eq_some_iff.mp hI
  obtain ⟨⟨gs, Λ, m⟩, hp, hI⟩ := Option.bind_eq_some_iff.mp hI
  cases hI
  simp only [linkedUnit, hos] at h
  refine checkUnit_behaviors h hX hf (I := ⟨N, Λ, _, m⟩) ?_ run
  simp only [startOf, hN, hp, Option.bind_eq_bind, Option.bind_some, Option.pure_def]

end LCC.Cfrontend.C2CProof.Objects
