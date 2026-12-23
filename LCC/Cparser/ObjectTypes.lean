/-
  Types, names and layout for the semantics of objects in memory. The
  typed tree refers to typedefs, tags and objects by stamp, and to fields
  by name. Everything here is computed from the unit alone.
-/
import LCC.Cparser.ScalarSemantics
import LCC.Cfrontend.Ctypes

namespace LCC.Cparser.CSemantics.Objects

/-- `const` and `restrict` do not change the meaning of an access that is
    allowed. Volatile and aligned types are not supported. -/
def plainAttr (a : C.attributes) : Bool := a.all fun
  | .AConst | .ARestrict => true
  | _ => false

/-- What a typedef stands for: a type that is not a typedef, the converted
    type, and whether an object of the type is constant. -/
structure Alias where
  head : C.typ
  type : Ctypes.type
  const : Bool

/-- The typedefs and tags of a unit. -/
structure Names where
  types : List (Nat × Alias) := []
  defs : List Ctypes.composite_definition := []
  env : Ctypes.composite_env := PTree.empty _

/-- Atoms of the semantics. C2C uses other ones, which only matters for
    comparing the two. -/
def tag (id : C.ident) : Ident := Pos.ofNat2 (id.stamp + 1)
def atom (s : String) : Ident := Pos.ofNat2 (s.toList.foldl (fun n c => n * 0x110000 + c.toNat) 1)

mutual
/-- C2C's conversion of types, on the supported ones. -/
def Names.type (N : Names) : C.typ → Option Ctypes.type
  | .TVoid _ => some .Tvoid
  | .TInt k a => if plainAttr a then some (Scalars.kindType k) else none
  | .TFloat .FFloat a => if plainAttr a then some (.Tfloat .F32 Ctypes.noattr) else none
  | .TFloat .FDouble a => if plainAttr a then some (.Tfloat .F64 Ctypes.noattr) else none
  | .TPtr t a => do
      guard (plainAttr a)
      return .Tpointer (← N.type t) Ctypes.noattr
  | .TArray t (some n) a => do
      guard (plainAttr a)
      return .Tarray (← N.type t) n Ctypes.noattr
  | .TFun r (some ps) false [] => do return .Tfunction (← N.params ps) (← N.type r) cc_default
  | .TNamed id a => do
      guard (plainAttr a)
      return (← N.types.lookup id.stamp).type
  | .TStruct id a => if plainAttr a then some (.Tstruct (tag id) Ctypes.noattr) else none
  | .TUnion id a => if plainAttr a then some (.Tunion (tag id) Ctypes.noattr) else none
  | .TEnum _ a => if plainAttr a then some (Scalars.kindType .IInt) else none
  | _ => none

def Names.params (N : Names) : List (C.ident × C.typ) → Option (List Ctypes.type)
  | [] => some []
  | (_, t) :: ps => do return (← N.type t) :: (← N.params ps)
end

/-- The type that a chain of typedefs ends in. -/
def Names.unroll (N : Names) : C.typ → C.typ
  | .TNamed id a => match N.types.lookup id.stamp with
      | some a => a.head
      | none => .TNamed id a
  | t => t

/-- An array of constant elements is constant. -/
def Names.const (N : Names) : C.typ → Bool
  | .TInt _ a | .TFloat _ a | .TPtr _ a | .TStruct _ a | .TUnion _ a | .TEnum _ a =>
      a.contains .AConst
  | .TArray t _ a => a.contains .AConst || N.const t
  | .TNamed id a => a.contains .AConst || (N.types.lookup id.stamp).any (·.const)
  | _ => false

def Names.size (N : Names) (t : Ctypes.type) : Int := Ctypes.sizeof N.env t

/-- Fields without bit-fields. -/
def members (N : Names) : List C.field → Option Ctypes.members
  | [] => some []
  | f :: fs => do
      guard (f.fld_bitfield.isNone && f.fld_name != "")
      return .Member_plain (atom f.fld_name) (← N.type f.fld_typ) :: (← members N fs)

/-- The names that a global declaration adds. -/
def Names.add (N : Names) (g : C.globdecl) : Option Names :=
  match g.gdesc with
  | .Gtypedef id t => do
      return { N with types := (id.stamp, ⟨N.unroll t, ← N.type t, N.const t⟩) :: N.types }
  | .Gcompositedef su id [] fs => do
      let su := match su with | .Struct => .Struct | .Union => .Union
      let d := Ctypes.composite_definition.Composite (tag id) su (← members N fs) Ctypes.noattr
      let .ok env := Ctypes.add_composite_definitions N.env [d] | none
      return { N with defs := N.defs ++ [d], env }
  | .Gcompositedef .. => none
  | _ => some N

def names (p : C.program) : Option Names := p.foldlM Names.add {}

end LCC.Cparser.CSemantics.Objects
