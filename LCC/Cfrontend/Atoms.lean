/-
  LCC — Lean C Compiler
  Port of the atom table of `lib/Camlcoq.ml` (OCaml, unverified in CompCert
  too): `intern_string`, `extern_atom`, `atom_of_string`, `next_atom`.

  UNVERIFIED GLUE.  In CompCert the mapping between C identifiers (strings)
  and CompCert `ident`s (positive atoms) lives in two global hash tables of
  `Camlcoq`, filled by the C front end (`C2C`) and read back by the printers
  and the backend oracles.  The Lean tree has no global state, so the table
  is an explicit value (`Atoms.Table`) that `C2C` threads through its monad
  and returns alongside the converted program.

  Design decision (see `docs/progress/C2C.md`): the backend already has a
  *read-only* oracle for `intern_string`
  (`LCC.Asmexpandaux.InternStringOracle`, a typeclass `String → Ident`),
  which is the right interface for passes that only look names up.  It
  cannot *allocate* atoms, so the front end needs the table itself.  A
  finished `Table` can be turned into such an oracle with
  `Table.toOracle`, which is defined next to the class in
  `LCC/Backend/Asmexpandaux.lean` (this module must stay free of backend
  imports).  Unknown names map to `first_unused_ident`, a fresh-looking but
  unregistered ident, mirroring the fact that the OCaml oracle would
  allocate on demand.
-/
import Std.Data.HashMap
import LCC.Common.AST
import LCC.Lib.Maps

namespace LCC
namespace Atoms

/-- The two hash tables `Camlcoq.atom_of_string` / `string_of_atom` and the
    counter `next_atom`, as one value.  Atoms are handed out from `1`
    upwards in interning order, exactly as `Camlcoq.intern_string` does. -/
structure Table : Type where
  /-- `Camlcoq.atom_of_string`. -/
  atom_of_string : Std.HashMap String Ident := {}
  /-- `Camlcoq.string_of_atom` (keyed by the positive atom). -/
  string_of_atom : PTree.t String := PTree.empty String
  /-- `Camlcoq.next_atom`: the next atom to be allocated (`1` initially). -/
  next_atom : Nat := 1

instance : Inhabited Table := ⟨{}⟩

/-- The empty table (`next_atom = 1`, nothing interned). -/
def empty : Table := {}

/-- `Camlcoq.intern_string s`: the atom of `s`, allocating a fresh one if
    `s` was never seen.  Returns the (possibly updated) table. -/
def intern_string (t : Table) (s : String) : Ident × Table :=
  match t.atom_of_string[s]? with
  | some a => (a, t)
  | none =>
      let a : Ident := Pos.ofNat t.next_atom
      (a, { atom_of_string := t.atom_of_string.insert s a
            string_of_atom := PTree.set a s t.string_of_atom
            next_atom := t.next_atom + 1 })

/-- `Camlcoq.extern_atom a`: the name of atom `a`; for an unregistered atom
    OCaml prints `"$" ^ string_of_int a`. -/
def extern_atom (t : Table) (a : Ident) : String :=
  match PTree.get a t.string_of_atom with
  | some s => s
  | none => "$" ++ toString a.toNat

/-- `Hashtbl.mem Camlcoq.atom_of_string s`: has `s` already been interned? -/
def mem (t : Table) (s : String) : Bool :=
  t.atom_of_string.contains s

/-- `Hashtbl.find_opt Camlcoq.atom_of_string s`, without allocating. -/
def lookup (t : Table) (s : String) : Option Ident :=
  t.atom_of_string[s]?

/-- `Camlcoq.first_unused_ident ()`: the first atom that was never handed
    out (used by the backend to generate fresh identifiers). -/
def first_unused_ident (t : Table) : Ident := Pos.ofNat t.next_atom

/-- All interned names with their atoms, in atom order. -/
def elements (t : Table) : List (Ident × String) :=
  PTree.elements t.string_of_atom

/-! ## Monadic interface -/

section
variable {m : Type → Type} [Monad m] [MonadStateOf Table m]

/-- `intern_string` inside any monad whose state carries a `Table`. -/
def internM (s : String) : m Ident := do
  let t ← getThe Table
  let (a, t') := intern_string t s
  set t'
  pure a

/-- `extern_atom` inside any monad whose state carries a `Table`. -/
def externM (a : Ident) : m String := do
  pure (extern_atom (← getThe Table) a)

end

end Atoms
end LCC
