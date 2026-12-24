/-
  Functions with objects as a pure translation. The atoms of a unit come
  from the converter's table. A name of a function has the atom of its
  declaration, and a global name must not be hidden by one.
-/
import LCC.Cfrontend.C2CObjectTree
import LCC.Cparser.ObjectLocalRun

namespace LCC.Cfrontend.C2CProof.Objects
open Cparser Csem Ctypes Csyntax Cop
open Cparser.CSemantics.Objects

/-- An import for the calls of the declared function `base` in which the
    arguments have the types `args`. -/
structure Variant where
  base : Nat
  args : List Ctypes.type
  /-- The name has a new stamp, but it is the same string. -/
  id : C.ident
  type : C.typ
  atom : Ident
  fn : Ctypes.type
  /-- The convention of the declared function. -/
  cc : CallingConvention

/-- The atoms of a unit. Its objects and functions are known by stamp. -/
structure Table where
  names : Names
  atom : String → Option Ident
  global : Nat → Option Ident
  literal : C.constant → Option Ident
  variants : List Variant := []
  /-- The stamps of `__builtin_fabs`. -/
  absolutes : List Nat := []

def Table.variant (T : Table) (i : Nat) (us : List Ctypes.type) : Option Variant :=
  T.variants.find? fun x => x.base == i && x.args = us

/-- Declared names with their stamps, atoms and types. -/
abbrev Vars := List (Nat × Ident × Ctypes.type)

def Table.vars (T : Table) (ps : List (C.ident × C.typ)) : Option Vars :=
  ps.mapM fun p => do return (p.1.stamp, ← T.atom p.1.name, ← Names.ctype T.names p.2)

/-- A name that no variable hides. -/
def visible (vs : Vars) (a : Ident) : Option Ident :=
  if a ∈ vs.map (·.2.1) then none else some a

def Table.scope (T : Table) (vs : Vars) : Scope where
  names := T.names
  name id t := match vs.lookup id.stamp with
    | some (a, u) => if u = t then some a else none
    | none => do visible vs (← T.global id.stamp)
  literal c := do visible vs (← T.literal c)
  label := T.atom
  variant id us := match vs.lookup id.stamp with
    | some _ => none
    | none => do
        let x ← T.variant id.stamp us
        return (← visible vs x.atom, x.fn)
  absolute f := match f with
    | .mk (.EVar id) ty => T.absolutes.contains id.stamp && (vs.lookup id.stamp).isNone &&
        match T.names.type ty with
        | some (.Tfunction ..) => true
        | _ => false
    | _ => false

theorem Table.scope_absolute {T : Table} {vs : Vars} {f : C.exp} (h : (T.scope vs).absolute f = true) :
    ∃ id ty, f = .mk (.EVar id) ty ∧ id.stamp ∈ T.absolutes ∧ vs.lookup id.stamp = none ∧
      ∃ ts r cc, T.names.type ty = some (.Tfunction ts r cc) := by
  unfold Table.scope at h
  dsimp only at h
  split at h <;> try contradiction
  rename_i id ty
  simp only [Bool.and_eq_true, List.contains_iff_mem, Option.isNone_iff_eq_none] at h
  obtain ⟨⟨h₁, h₂⟩, h₃⟩ := h
  split at h₃ <;> try contradiction
  exact ⟨id, ty, rfl, h₁, h₂, _, _, _, by assumption⟩

/-- The mark of functions that get the address for their result. -/
def convention (f : C.fundef) : CallingConvention :=
  if f.fd_attrib.any structured then { cc_default with cc_structret := true } else cc_default

/-- The conversion of a function without inner declarations. The parameters
    are not volatile, because the types of functions are compared. -/
def trFun (T : Table) (f : C.fundef) : Option function := do
  guard (nested f.fd_body).isEmpty
  let xs ← T.vars f.fd_params
  guard (xs.all fun x => calm x.2.2 = x.2.2)
  let ys ← T.vars (f.fd_locals.map fun d => (d.id, d.ty))
  guard ((xs ++ ys).map (·.2.1)).Nodup
  let r ← T.names.type f.fd_ret
  let s ← trS (T.scope (xs ++ ys)) f.fd_body
  return ⟨r, convention f, xs.map (·.2), ys.map (·.2), s⟩

end LCC.Cfrontend.C2CProof.Objects
