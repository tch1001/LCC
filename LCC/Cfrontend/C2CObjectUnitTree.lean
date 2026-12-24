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

/-- The atoms of a unit. Its objects and functions are known by stamp. -/
structure Table where
  names : Names
  atom : String → Option Ident
  global : Nat → Option Ident
  literal : C.constant → Option Ident

/-- Declared names with their stamps, atoms and types. -/
abbrev Vars := List (Nat × Ident × Ctypes.type)

def Table.vars (T : Table) (ps : List (C.ident × C.typ)) : Option Vars :=
  ps.mapM fun p => do return (p.1.stamp, ← T.atom p.1.name, ← T.names.type p.2)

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

/-- The conversion of a function without inner declarations and without
    structure parameters. -/
def trFun (T : Table) (f : C.fundef) : Option function := do
  guard ((nested f.fd_body).isEmpty && flatParams T.names f)
  let xs ← T.vars f.fd_params
  let ys ← T.vars (f.fd_locals.map fun d => (d.id, d.ty))
  guard ((xs ++ ys).map (·.2.1)).Nodup
  let r ← T.names.type f.fd_ret
  let s ← trS (T.scope (xs ++ ys)) f.fd_body
  return ⟨r, cc_default, xs.map (·.2), ys.map (·.2), s⟩

end LCC.Cfrontend.C2CProof.Objects
