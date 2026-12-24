/-
  Types, names and layout for the semantics of objects in memory. The
  typed tree refers to typedefs, tags and objects by stamp, and to fields
  by name. Everything here is computed from the unit alone.
-/
import LCC.Cparser.ScalarSemantics
import LCC.Cfrontend.Ctypes
import LCC.Cparser.Cutil

namespace LCC.Cparser.CSemantics.Objects

/-- A demand for an alignment, `_Alignas` or an attribute. -/
def aligning : C.attribute' → Bool
  | .AAlignas _ => true
  | .Attr s [.AInt _] => s == "aligned" || s == "__aligned__"
  | _ => false

/-- Permission for accesses with other types. CompCert C allows them all. -/
def aliasing : C.attribute' → Bool
  | .Attr s [] => s == "may_alias" || s == "__may_alias__"
  | _ => false

/-- `const` and `restrict` do not change the meaning of an access that is
    allowed. The same holds for `volatile`, unless the object is a volatile
    global (see `Names.add`). An alignment is part of the type (see `aligned`). -/
def plainAttr (a : C.attributes) : Bool := a.all fun
  | .AConst | .ARestrict | .AVolatile => true
  | a => aligning a || aliasing a

/-- The alignment in a list of attributes, as a power of two. -/
def alignment (a : C.attributes) : Option Nat :=
  let n := Cutil.alignas_attribute a
  if n > 0 then some (Nat.log2 n.toNat) else none

/-- C2C's type `t` with the alignment of a list of attributes. -/
def aligned (a : C.attributes) (t : Ctypes.type) : Ctypes.type :=
  match alignment a with
  | some n => Ctypes.change_attributes ({ · with attr_alignas := some n }) t
  | none => t

/-- Structures and unions as CompCert C has them, and the atoms of the
    names of their fields. -/
structure Composites where
  env : Ctypes.composite_env := PTree.empty _
  atom : String → Ident := fun s =>
    Pos.ofNat2 (s.toList.foldl (fun n c => n * 0x110000 + c.toNat) 1)

def Composites.size (K : Composites) (t : Ctypes.type) : Int := Ctypes.sizeof K.env t

/-- Assignments that set an object to zero. -/
abbrev Zeros := C.exp → Option (List C.exp)

/-- What a typedef stands for: a type that is not a typedef, the converted
    type, whether an object of the type is constant, and its zero. -/
structure Alias where
  head : C.typ
  type : Ctypes.type
  const : Bool
  zeros : Zeros

/-- The typedefs and tags of a unit. `env` comes from `defs`. The atoms of tags and fields are a
    choice. C2C makes another one than the default here. -/
structure Names extends Composites where
  tag : Nat → Ident := fun n => Pos.ofNat2 (n + 1)
  defs : List Ctypes.composite_definition := []
  types : List (Nat × Alias) := []
  zeros : List (Nat × Zeros) := []
  /-- The typedefs of volatile objects. -/
  volatiles : List Nat := []
  /-- The values of the enumerations, which decide the signs of bit-fields. -/
  enums : List (Nat × List Int) := []

/-- StructPassing marks functions that get the address for their result as
    first argument. -/
def structured : C.attribute' → Bool
  | .Attr s _ => s == "__structreturn"
  | _ => false

/-- An attribute name without the underscores around it. -/
def plainName (s : String) : String :=
  match s.toList with
  | '_' :: '_' :: cs => if cs.drop (cs.length - 2) == ['_', '_'] then String.ofList (cs.take (cs.length - 2)) else s
  | _ => s

/-- Hints for the compiler, which have no meaning, and the mark above. Some are
    promises about the function. They take no behavior from a program. -/
def hint : C.attribute' → Bool
  | .Attr s _ => s == "__structreturn" || ["noinline", "noclone", "noipa", "always_inline", "unused", "used",
      "hot", "cold", "leaf", "nothrow", "pure", "const", "noreturn", "nonnull", "returns_nonnull",
      "malloc", "warn_unused_result", "deprecated", "optimize"].contains (plainName s)
  | _ => false

mutual
/-- C2C's conversion of types, on the supported ones. -/
def Names.type (N : Names) : C.typ → Option Ctypes.type
  | .TVoid _ => some .Tvoid
  | .TInt k a => if plainAttr a then some (aligned a (Scalars.kindType k)) else none
  | .TFloat .FFloat a => if plainAttr a then some (aligned a (.Tfloat .F32 Ctypes.noattr)) else none
  | .TFloat .FDouble a => if plainAttr a then some (aligned a (.Tfloat .F64 Ctypes.noattr)) else none
  | .TPtr t a => do
      guard (plainAttr a)
      return aligned a (.Tpointer (← N.type t) Ctypes.noattr)
  | .TArray t (some n) a => do
      guard (plainAttr a)
      return aligned a (.Tarray (← N.type t) n Ctypes.noattr)
  -- C2C gives an incomplete array no elements. Its address is all that C allows to use.
  | .TArray t none a => do
      guard (plainAttr a)
      return aligned a (.Tarray (← N.type t) 0 Ctypes.noattr)
  | .TFun r (some ps) variadic a => do
      guard (a.all hint)
      let cc := if variadic then { cc_default with cc_vararg := some ps.length } else cc_default
      let cc := if a.any structured then { cc with cc_structret := true } else cc
      return .Tfunction (← N.params ps) (← N.type r) cc
  -- Without a prototype. No function has this type, so only its address is of use.
  | .TFun r none _ a => do
      guard (a.all hint)
      let cc := { cc_default with cc_unproto := true }
      return .Tfunction [] (← N.type r) (if a.any structured then { cc with cc_structret := true } else cc)
  | .TNamed id a => do
      guard (plainAttr a && (alignment a).isNone)
      return (← N.types.lookup id.stamp).type
  | .TStruct id a => if plainAttr a then some (aligned a (.Tstruct (N.tag id.stamp) Ctypes.noattr)) else none
  | .TUnion id a => if plainAttr a then some (aligned a (.Tunion (N.tag id.stamp) Ctypes.noattr)) else none
  | .TEnum _ a => if plainAttr a then some (aligned a (Scalars.kindType .IInt)) else none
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

/-- An array of volatile elements is volatile. -/
def Names.volatile (N : Names) : C.typ → Bool
  | .TInt _ a | .TFloat _ a | .TPtr _ a | .TStruct _ a | .TUnion _ a | .TEnum _ a =>
      a.contains .AVolatile
  | .TArray t _ a => a.contains .AVolatile || N.volatile t
  | .TNamed id a => a.contains .AVolatile || N.volatiles.contains id.stamp
  | _ => false

/-! ## Zero -/

def number (n : Int) : C.exp := .mk (.EConst (.CInt n .IInt "")) (.TInt .IInt [])

def null : C.exp := .mk (.ECast (.TPtr (.TVoid []) []) (number 0)) (.TPtr (.TVoid []) [])

/-- The constant 0.0. -/
def zeroReal : C.exp := .mk (.EConst (.CFloat ⟨false, "0", "0", "0"⟩ .FDouble)) (.TFloat .FDouble [])

def gets (path e : C.exp) : C.exp := .mk (.EBinop .Oassign path e path.etyp) path.etyp

def index (path : C.exp) (i : Nat) (t : C.typ) : C.exp :=
  .mk (.EBinop .Oindex path (number i) (.TPtr t [])) t

def dot (path : C.exp) (f : C.field) : C.exp := .mk (.EUnop (.Odot f.fld_name) path) f.fld_typ

/-- The parts of an object of type `t` in order, with their zeros. -/
def Names.zero (N : Names) : C.typ → Zeros
  | .TInt _ _, path | .TEnum _ _, path => some [gets path (number 0)]
  | .TFloat _ _, path => some [gets path zeroReal]
  | .TPtr _ _, path => some [gets path null]
  | .TArray t (some n) _, path => do
      return (← (List.range n.toNat).mapM fun i => N.zero t (index path i t)).flatten
  | .TArray _ none _, _ => some []
  | .TNamed id _, path => do (← N.types.lookup id.stamp).zeros path
  | .TStruct id _, path | .TUnion id _, path => do (← N.zeros.lookup id.stamp) path
  | _, _ => none

/-- A structure has all its fields, a union the first one. The bits without a
    name are no field. -/
def Names.zeroFields (N : Names) (su : C.struct_or_union) (fs : List C.field) : Zeros := fun path =>
  let fs := fs.filter (·.fld_name != "")
  match su with
  | .Struct => do return (← fs.mapM fun f => N.zero f.fld_typ (dot path f)).flatten
  | .Union => do N.zero (← fs.head?).fld_typ (dot path (← fs.head?))

/-! ## Global declarations -/

/-- The size and sign for a bit-field of a type and width. For an enumeration
    C2C prefers an unsigned one, if it has all values. -/
def Names.carrier (N : Names) (t : C.typ) (width : Int) : Option (Ctypes.intsize × Ctypes.signedness) :=
  match N.unroll t with
  | .TEnum id _ => do
      let vs ← N.enums.lookup id.stamp
      return (.I32, if vs.all (Cutil.int_representable · width.toNat false) then .Unsigned else .Signed)
  | _ => match N.type t with
      | some (.Tint sz sg _) => some (sz, sg)
      | _ => none

/-- A field or bit-field, as C2C converts it. -/
def field (N : Names) (f : C.field) : Option Ctypes.member :=
  match f.fld_bitfield with
  | none => do
      guard (f.fld_name != "")
      return .Member_plain (N.atom f.fld_name) (← N.type f.fld_typ)
  | some width => do
      let (sz, sg) ← N.carrier f.fld_typ width
      return .Member_bitfield (N.atom f.fld_name) sz sg Ctypes.noattr width (f.fld_name == "")

def members (N : Names) : List C.field → Option Ctypes.members
  | [] => some []
  | f :: fs => do return (← field N f) :: (← members N fs)

/-- The names that a global declaration adds. An access to a volatile global
    is an event whose value the environment chooses, so a unit that defines
    one has no names. -/
def Names.add (N : Names) (g : C.globdecl) : Option Names :=
  match g.gdesc with
  | .Gtypedef id t => do
      return { N with
        types := (id.stamp, ⟨N.unroll t, ← N.type t, N.const t, N.zero t⟩) :: N.types
        volatiles := if N.volatile t then id.stamp :: N.volatiles else N.volatiles }
  | .Gcompositedef su id a fs => do
      guard (a.all fun a => aligning a || aliasing a)
      let ms ← members N fs
      let d := .Composite (N.tag id.stamp)
        (match su with | .Struct => .Struct | .Union => .Union) ms { Ctypes.noattr with attr_alignas := alignment a }
      let .ok env := Ctypes.add_composite_definitions N.env [d] | none
      return { N with env, defs := N.defs ++ [d], zeros := (id.stamp, N.zeroFields su fs) :: N.zeros }
  | .Genumdef id _ es => some { N with enums := (id.stamp, es.map (·.2.1)) :: N.enums }
  | .Gdecl (.mk sto _ t _) => if sto != .Storage_extern && N.volatile t then none else some N
  | _ => some N

/-- All names of a unit, for a choice of atoms. -/
def names (p : C.program) (N : Names := {}) : Option Names := p.foldlM Names.add N

end LCC.Cparser.CSemantics.Objects
