/- 
  LCC — Lean C Compiler
  Core pure port of \`cparser/Cutil.ml\`.

  This is the C-type and C-AST utility layer.  The OCaml implementation
  relies on exceptions, mutable attribute registration, and a machine
  configuration reference.  Lean uses total lookups with conservative
  fallbacks, an explicit immutable attribute registry, and the fixed target
  configuration from \`Cparser.Machine\`.
-/
import Std.Data.TreeMap
import LCC.Cparser.C
import LCC.Cparser.Env
import LCC.Cparser.Machine

namespace LCC.Cparser.Cutil

open LCC.C
open LCC.Cparser

/-! ## Identifier sets and maps -/

abbrev IdentSet := List ident
abbrev IdentMap (α : Type) := Std.TreeMap ident α compare

namespace IdentSet

def empty : IdentSet := []

def mem (id : ident) (s : IdentSet) : Bool := s.any (fun x => x == id)

def add (id : ident) (s : IdentSet) : IdentSet :=
  if mem id s then s else id :: s

def remove (id : ident) (s : IdentSet) : IdentSet :=
  s.filter (fun x => x != id)

end IdentSet

namespace IdentMap

def empty {α : Type} : IdentMap α := Std.TreeMap.empty

def find {α : Type} (id : ident) (m : IdentMap α) : Option α := m.get? id

def add {α : Type} (id : ident) (value : α) (m : IdentMap α) : IdentMap α :=
  m.insert id value

end IdentMap

/-! ## Attributes -/

def no_loc : location := ("", -1)

private def normalizeAttrName (s : String) : String :=
  if s.startsWith "__" && s.endsWith "__" && s.length ≥ 4 then
    ((s.drop 2).dropEnd 2).toString
  else s

inductive attribute_class : Type where
  | Attr_object
  | Attr_name
  | Attr_type
  | Attr_struct
  | Attr_function
  | Attr_unknown
deriving Repr, DecidableEq, Ord, Inhabited

private def attrIsStandard (a : attribute') : Bool :=
  match a with
  | .AConst | .AVolatile | .ARestrict => true
  | .AAlignas _ | .Attr _ _ => false

/-- Pure counterpart of OCaml's mutable `attr_class` hash table. -/
abbrev attribute_registry := Std.TreeMap String attribute_class compare

/-- Empty custom-attribute registry, corresponding to the initial OCaml table. -/
def empty_attribute_registry : attribute_registry := Std.TreeMap.empty

/-- Pure counterpart of OCaml `Cutil.declare_attribute`.
    Attribute names are normalized at registration time. -/
def declare_attribute (registry : attribute_registry) (name : String)
    (cls : attribute_class) : attribute_registry :=
  registry.insert (normalizeAttrName name) cls

/-- Pure counterpart of OCaml `Cutil.declare_attributes`.
    Later declarations replace earlier declarations of the same normalized name. -/
def declare_attributes (registry : attribute_registry)
    (xs : List (String × attribute_class)) : attribute_registry :=
  xs.foldl (fun acc entry => declare_attribute acc entry.1 entry.2) registry

/-- The GCC attribute classes exposed by `Cparser.GCC`. -/
def builtin_attribute_declarations : List (String × attribute_class) := [
  ("aligned", .Attr_type),
  ("may_alias", .Attr_type),
  ("visibility", .Attr_type),
  ("packed", .Attr_struct),
  ("designated_init", .Attr_struct),
  ("cdecl", .Attr_function),
  ("stdcall", .Attr_function),
  ("fastcall", .Attr_function),
  ("thiscall", .Attr_function),
  ("const", .Attr_function),
  ("noreturn", .Attr_name),
  ("cleanup", .Attr_name),
  ("common", .Attr_name),
  ("nocommon", .Attr_name),
  ("deprecated", .Attr_name),
  ("section", .Attr_name),
  ("shared", .Attr_name),
  ("tls_model", .Attr_name),
  ("unused", .Attr_name),
  ("used", .Attr_name),
  ("weak", .Attr_name),
  ("dllimport", .Attr_name),
  ("dllexport", .Attr_name),
  ("alway_inline", .Attr_name),
  ("gnu_inline", .Attr_name),
  ("artificial", .Attr_name),
  ("flatten", .Attr_name),
  ("error", .Attr_name),
  ("warning", .Attr_name),
  ("constructor", .Attr_name),
  ("destructor", .Attr_name),
  ("externally_visible", .Attr_name),
  ("interrupt", .Attr_name) ]

/-- Immutable form of the fixed GCC table previously built into
    `class_of_attribute`. -/
def builtin_attribute_registry : attribute_registry :=
  declare_attributes empty_attribute_registry builtin_attribute_declarations

/-- The custom attributes installed by upstream `Frontend.init` from
    `C2C.attributes`.  This is the default registry for the CompCert frontend. -/
def frontend_attribute_declarations : List (String × attribute_class) := [
  ("packed", .Attr_struct),
  ("noreturn", .Attr_function),
  ("noinline", .Attr_function),
  ("aligned", .Attr_name),
  ("section", .Attr_object),
  ("unused", .Attr_object) ]

/-- Immutable counterpart of the registry produced by upstream
    `Cutil.declare_attributes C2C.attributes`. -/
def frontend_attribute_registry : attribute_registry :=
  declare_attributes empty_attribute_registry frontend_attribute_declarations

/-- Registry-aware counterpart of OCaml `Cutil.class_of_attribute`. -/
def class_of_attribute_in (registry : attribute_registry) : attribute' → attribute_class
  | .AConst | .AVolatile | .ARestrict => .Attr_type
  | .AAlignas _ => .Attr_object
  | .Attr name _ => (registry.get? (normalizeAttrName name)).getD .Attr_unknown

/-- Classify using the attributes installed by the CompCert frontend. -/
def class_of_attribute : attribute' → attribute_class :=
  class_of_attribute_in frontend_attribute_registry

/-- Registry-aware form of the array-placement classification used by
    `add_attributes_type_in`. -/
def attr_array_applicable_in (registry : attribute_registry) (a : attribute') : Bool :=
  class_of_attribute_in registry a != .Attr_type

def name_of_attribute : attribute' → String
  | .AConst => "const"
  | .AVolatile => "volatile"
  | .ARestrict => "restrict"
  | .AAlignas _ => "_Alignas"
  | .Attr name _ => name

def attr_is_standard := attrIsStandard

def attr_inherited_by_members : attribute' → Bool
  | .AConst | .AVolatile | .ARestrict => true
  | .AAlignas _ | .Attr _ _ => false

private def insertAttribute (a : attribute') : attributes → attributes
  | [] => [a]
  | b :: rest =>
      match compare a b with
      | .lt => a :: b :: rest
      | .eq => b :: rest
      | .gt => b :: insertAttribute a rest

def add_attributes (xs ys : attributes) : attributes :=
  ys.foldl (fun acc a => insertAttribute a acc) xs

def remove_attributes (xs ys : attributes) : attributes :=
  xs.filter (fun a => !ys.any (fun b => a == b))

def incl_attributes (xs ys : attributes) : Bool :=
  xs.all (fun a => ys.any (fun b => a == b))

def find_custom_attributes (names : List String) : attributes → List (List attr_arg)
  | [] => []
  | .Attr name args :: rest =>
      if names.any (fun n => n == name) then args :: find_custom_attributes names rest
      else find_custom_attributes names rest
  | _ :: rest => find_custom_attributes names rest

def remove_custom_attributes (names : List String) : attributes → attributes
  | [] => []
  | .Attr name args :: rest =>
      if names.any (fun n => n == name) then remove_custom_attributes names rest
      else .Attr name args :: remove_custom_attributes names rest
  | a :: rest => a :: remove_custom_attributes names rest

def add_attributes_type_in (registry : attribute_registry) (attr : attributes) : typ → typ
  | .TVoid a => .TVoid (add_attributes attr a)
  | .TInt k a => .TInt k (add_attributes attr a)
  | .TFloat k a => .TFloat k (add_attributes attr a)
  | .TPtr t a => .TPtr t (add_attributes attr a)
  | .TArray t n a =>
      let (arrayAttrs, elementAttrs) := attr.partition (attr_array_applicable_in registry)
      .TArray (add_attributes_type_in registry elementAttrs t) n (add_attributes arrayAttrs a)
  | .TFun ret params vararg a => .TFun ret params vararg (add_attributes attr a)
  | .TNamed id a => .TNamed id (add_attributes attr a)
  | .TStruct id a => .TStruct id (add_attributes attr a)
  | .TUnion id a => .TUnion id (add_attributes attr a)
  | .TEnum id a => .TEnum id (add_attributes attr a)

/-- Add attributes using the CompCert frontend classification defaults. -/
def add_attributes_type (attr : attributes) (t : typ) : typ :=
  add_attributes_type_in frontend_attribute_registry attr t

private def typedef? (env : Env.t) (id : ident) : Option typ :=
  match Env.find_typedef env id with
  | .ok t => some t
  | .error _ => none

private def struct? (env : Env.t) (id : ident) : Option Env.composite_info :=
  match Env.find_struct env id with
  | .ok ci => some ci
  | .error _ => none

private def union? (env : Env.t) (id : ident) : Option Env.composite_info :=
  match Env.find_union env id with
  | .ok ci => some ci
  | .error _ => none

private def enum? (env : Env.t) (id : ident) : Option Env.enum_info :=
  match Env.find_enum env id with
  | .ok ei => some ei
  | .error _ => none

private def unrollFuel : Nat → Env.t → typ → typ
  | 0, _, t => t
  | fuel + 1, env, .TNamed id attrs =>
      match typedef? env id with
      | some t => unrollFuel fuel env (add_attributes_type attrs t)
      | none => .TNamed id attrs
  | _, _, t => t

def unroll (env : Env.t) (t : typ) : typ := unrollFuel 256 env t

def attributes_of_type_no_expand : typ → attributes
  | .TVoid a | .TInt _ a | .TFloat _ a | .TPtr _ a => a
  | .TArray t _ a => add_attributes a (attributes_of_type_no_expand t)
  | .TFun _ _ _ a | .TNamed _ a | .TStruct _ a | .TUnion _ a | .TEnum _ a => a

private def attributesOfTypeFuel : Nat → Env.t → typ → attributes
  | 0, _, t => attributes_of_type_no_expand t
  | fuel + 1, env, .TVoid a => a
  | fuel + 1, env, .TInt _ a => a
  | fuel + 1, env, .TFloat _ a => a
  | fuel + 1, env, .TPtr _ a => a
  | fuel + 1, env, .TArray t _ a => add_attributes a (attributesOfTypeFuel fuel env t)
  | fuel + 1, env, .TFun _ _ _ a => a
  | fuel + 1, env, .TNamed id a =>
      match typedef? env id with
      | some t => add_attributes a (attributesOfTypeFuel fuel env t)
      | none => a
  | fuel + 1, env, .TStruct id a =>
      match struct? env id with
      | some ci => add_attributes ci.ci_attr a
      | none => a
  | fuel + 1, env, .TUnion id a =>
      match union? env id with
      | some ci => add_attributes ci.ci_attr a
      | none => a
  | fuel + 1, env, .TEnum id a =>
      match enum? env id with
      | some ei => add_attributes ei.ei_attr a
      | none => a

def attributes_of_type (env : Env.t) (t : typ) : attributes :=
  attributesOfTypeFuel 256 env t

private def changeAttributesFuel : Nat → Env.t → (attributes → attributes) → typ → typ
  | 0, _, _, t => t
  | fuel + 1, env, f, .TVoid a => .TVoid (f a)
  | fuel + 1, env, f, .TInt k a => .TInt k (f a)
  | fuel + 1, env, f, .TFloat k a => .TFloat k (f a)
  | fuel + 1, env, f, .TPtr t a => .TPtr t (f a)
  | fuel + 1, env, f, .TArray t n a =>
      .TArray (changeAttributesFuel fuel env f t) n (f a)
  | fuel + 1, env, f, .TFun ret params vararg a => .TFun ret params vararg (f a)
  | fuel + 1, env, f, .TNamed id a =>
      let original := .TNamed id a
      let expanded := changeAttributesFuel fuel env f (unroll env original)
      if expanded == unroll env original then original else expanded
  | fuel + 1, env, f, .TStruct id a => .TStruct id (f a)
  | fuel + 1, env, f, .TUnion id a => .TUnion id (f a)
  | fuel + 1, env, f, .TEnum id a => .TEnum id (f a)

def change_attributes_type (env : Env.t) (f : attributes → attributes) (t : typ) : typ :=
  changeAttributesFuel 256 env f t

def remove_attributes_type (env : Env.t) (attrs : attributes) (t : typ) : typ :=
  change_attributes_type env (fun a => remove_attributes a attrs) t

def erase_attributes_type (env : Env.t) (t : typ) : typ :=
  change_attributes_type env (fun _ => []) t

def strip_attributes_type (t : typ) (keep : attributes) : typ :=
  let strip (attrs : attributes) := attrs.filter (fun a => keep.any (fun k => k == a))
  match t with
  | .TVoid a => .TVoid (strip a)
  | .TInt k a => .TInt k (strip a)
  | .TFloat k a => .TFloat k (strip a)
  | .TPtr u a => .TPtr u (strip a)
  | .TArray u n a => .TArray u n (strip a)
  | .TFun r p v a => .TFun r p v (strip a)
  | .TNamed id a => .TNamed id (strip a)
  | .TStruct id a => .TStruct id (strip a)
  | .TUnion id a => .TUnion id (strip a)
  | .TEnum id a => .TEnum id (strip a)

def strip_last_attribute (t : typ) : Option attribute' × typ :=
  let removeLast : attributes → Option attribute' × attributes
    | [] => (none, [])
    | a :: rest => (some a, rest)
  match t with
  | .TVoid a => let (x, r) := removeLast a; (x, .TVoid r)
  | .TInt k a => let (x, r) := removeLast a; (x, .TInt k r)
  | .TFloat k a => let (x, r) := removeLast a; (x, .TFloat k r)
  | .TPtr u a => let (x, r) := removeLast a; (x, .TPtr u r)
  | .TArray u n a => let (x, r) := removeLast a; (x, .TArray u n r)
  | .TFun r p v a => let (x, r') := removeLast a; (x, .TFun r p v r')
  | .TNamed id a => let (x, r) := removeLast a; (x, .TNamed id r)
  | .TStruct id a => let (x, r) := removeLast a; (x, .TStruct id r)
  | .TUnion id a => let (x, r) := removeLast a; (x, .TUnion id r)
  | .TEnum id a => let (x, r) := removeLast a; (x, .TEnum id r)

def has_std_alignas (env : Env.t) (t : typ) : Bool :=
  (attributes_of_type env t).any (fun a => match a with | .AAlignas _ => true | _ => false)

def alignas_attribute (attrs : attributes) : Int :=
  attrs.foldl (init := 0) fun n a =>
    match a with
    | .AAlignas k => max n k
    | .Attr name [.AInt k] =>
        if normalizeAttrName name == "aligned" then max n k else n
    | _ => n

def packing_parameters (attrs : attributes) : Int × Int × Bool :=
  match find_custom_attributes ["packed", "__packed__"] attrs with
  | [[]] => (1, 0, false)
  | [[.AInt n]] => (n, 0, false)
  | [[.AInt n, .AInt p]] => (n, p, false)
  | [[.AInt n, .AInt p, .AInt q]] => (n, p, q == 1)
  | _ => (0, 0, false)

/-! ## Compatibility and sizes -/

inductive attr_handling : Type where
  | AttrCompat
  | AttrIgnoreTop
  | AttrIgnoreAll
deriving Repr, DecidableEq, Inhabited

def enum_ikind : ikind := .IInt

private def combineAttrs (mode : attr_handling) (a b : attributes) : Option attributes :=
  match mode with
  | .AttrCompat =>
      let sa := a.filter attrIsStandard
      let sb := b.filter attrIsStandard
      if sa == sb then some (add_attributes sa (add_attributes (a.filter (fun x => !attrIsStandard x)) (b.filter (fun x => !attrIsStandard x)))) else none
  | .AttrIgnoreTop | .AttrIgnoreAll => some (add_attributes a b)

private def compatibleFuel : Nat → attr_handling → Env.t → typ → typ → Bool
  | 0, _, _, _, _ => false
  | fuel + 1, mode, env, a, b =>
      match a, b with
      | .TVoid x, .TVoid y => (combineAttrs mode x y).isSome
      | .TInt k x, .TInt l y => k == l && (combineAttrs mode x y).isSome
      | .TFloat k x, .TFloat l y => k == l && (combineAttrs mode x y).isSome
      | .TPtr x ax, .TPtr y ay =>
          let m := if mode == .AttrIgnoreTop then .AttrCompat else mode
          compatibleFuel fuel m env x y && (combineAttrs mode ax ay).isSome
      | .TArray x n ax, .TArray y m ay =>
          let sizes := match n, m with | none, _ | _, none => true | some u, some v => u == v
          sizes && compatibleFuel fuel mode env x y && (combineAttrs mode ax ay).isSome
      | .TFun r p v ar, .TFun s q w as =>
          let params := match p, q with
            | none, none => true
            | some ps, some qs => ps.length == qs.length &&
                (List.zipWith (fun (_, x) (_, y) => compatibleFuel fuel .AttrIgnoreTop env x y) ps qs).all id
            | _, _ => false
          params && v == w && compatibleFuel fuel mode env r s && (combineAttrs mode ar as).isSome
      | .TNamed _ _, _ => compatibleFuel fuel mode env (unroll env a) b
      | _, .TNamed _ _ => compatibleFuel fuel mode env a (unroll env b)
      | .TStruct i x, .TStruct j y
      | .TUnion i x, .TUnion j y
      | .TEnum i x, .TEnum j y => i == j && (combineAttrs mode x y).isSome
      | .TEnum i x, .TInt .IInt y
      | .TInt .IInt y, .TEnum i x => (combineAttrs mode x y).isSome
      | _, _ => false

def compatible_types (mode : attr_handling) (env : Env.t) (a b : typ) : Bool :=
  compatibleFuel 256 mode env a b

private def equalFuel : Nat → Env.t → typ → typ → Bool
  | 0, _, _, _ => false
  | fuel + 1, env, a, b =>
      match a, b with
      | .TVoid x, .TVoid y => x == y
      | .TInt k x, .TInt l y => k == l && x == y
      | .TFloat k x, .TFloat l y => k == l && x == y
      | .TPtr x ax, .TPtr y ay => ax == ay && equalFuel fuel env x y
      | .TArray x n ax, .TArray y m ay => ax == ay && n == m && equalFuel fuel env x y
      | .TFun r p v ar, .TFun s q w as =>
          v == w && ar == as && equalFuel fuel env r s &&
          match p, q with
          | none, none => true
          | some ps, some qs => ps.length == qs.length &&
              (List.zipWith (fun (_, x) (_, y) => equalFuel fuel env x y) ps qs).all id
          | _, _ => false
      | .TNamed _ _, _ => equalFuel fuel env (unroll env a) b
      | _, .TNamed _ _ => equalFuel fuel env a (unroll env b)
      | .TStruct i x, .TStruct j y
      | .TUnion i x, .TUnion j y
      | .TEnum i x, .TEnum j y => i == j && x == y
      | _, _ => false

def equal_types (env : Env.t) (a b : typ) : Bool := equalFuel 256 env a b

def sizeof_ikind : ikind → Nat
  | .IBool | .IChar | .ISChar | .IUChar => 1
  | .IInt | .IUInt => Machine.config.sizeof_int
  | .IShort | .IUShort => Machine.config.sizeof_short
  | .ILong | .IULong => Machine.config.sizeof_long
  | .ILongLong | .IULongLong => Machine.config.sizeof_longlong

def sizeof_fkind : fkind → Nat
  | .FFloat16 => 2
  | .FFloat => Machine.config.sizeof_float
  | .FDouble => Machine.config.sizeof_double
  | .FLongDouble => Machine.config.sizeof_longdouble

private def alignof_ikind : ikind → Nat
  | .IBool | .IChar | .ISChar | .IUChar => 1
  | .IInt | .IUInt => Machine.config.alignof_int
  | .IShort | .IUShort => Machine.config.alignof_short
  | .ILong | .IULong => Machine.config.alignof_long
  | .ILongLong | .IULongLong => Machine.config.alignof_longlong

private def alignof_fkind : fkind → Nat
  | .FFloat16 => 2
  | .FFloat => Machine.config.alignof_float
  | .FDouble => Machine.config.alignof_double
  | .FLongDouble => Machine.config.alignof_longdouble

def alignas : Nat → Nat → Nat := fun x boundary =>
  if boundary == 0 then x else ((x + boundary - 1) / boundary) * boundary

private def nonnegNat (n : Int) : Option Nat := if n < 0 then none else some n.toNat

private def sizeofFuel : Nat → Env.t → typ → Option Nat
  | 0, _, _ => none
  | fuel + 1, env, .TVoid _ => Machine.config.sizeof_void
  | _, _, .TInt k _ => some (sizeof_ikind k)
  | _, _, .TFloat k _ => some (sizeof_fkind k)
  | _, _, .TPtr _ _ => some Machine.config.sizeof_ptr
  | _, _, .TArray _ none _ => none
  | fuel + 1, env, .TArray t (some n) _ => do
      let nn ← nonnegNat n
      let ss ← sizeofFuel fuel env t
      return nn * ss
  | _, _, .TFun _ _ _ _ => Machine.config.sizeof_fun
  | fuel + 1, env, .TNamed id attrs => 
      match typedef? env id with
      | some t => sizeofFuel fuel env (add_attributes_type attrs t)
      | none => none
  | _, env, .TStruct id _ => (struct? env id).bind (fun ci => ci.ci_sizeof)
  | _, env, .TUnion id _ => (union? env id).bind (fun ci => ci.ci_sizeof)
  | _, _, .TEnum _ _ => some (sizeof_ikind enum_ikind)

def sizeof (env : Env.t) (t : typ) : Option Nat := sizeofFuel 256 env t

def incomplete_type (env : Env.t) (t : typ) : Bool :=
  match unroll env t with
  | .TVoid _ => true
  | _ => (sizeof env t).isNone

private def alignofFuel : Nat → Env.t → typ → Option Nat
  | 0, _, _ => none
  | fuel + 1, env, t =>
      let u := unroll env t
      let explicit := alignas_attribute (attributes_of_type env t)
      if explicit > 0 then some explicit.toNat
      else match u with
        | .TVoid _ => Machine.config.alignof_void
        | .TInt k _ => some (alignof_ikind k)
        | .TFloat k _ => some (alignof_fkind k)
        | .TPtr _ _ => some Machine.config.alignof_ptr
        | .TArray e _ _ => alignofFuel fuel env e
        | .TFun _ _ _ _ => Machine.config.alignof_fun
        | .TStruct id _ => (struct? env id).bind (fun ci => ci.ci_alignof)
        | .TUnion id _ => (union? env id).bind (fun ci => ci.ci_alignof)
        | .TEnum _ _ => some (alignof_ikind enum_ikind)
        | .TNamed _ _ => none

def alignof (env : Env.t) (t : typ) : Option Nat := alignofFuel 256 env t

def align := alignas

/-- OCaml `Cutil.alignof_struct_union`: natural composite alignment before
    applying packing or a composite-level alignment attribute.  Unnamed
    bit-fields do not contribute to the composite alignment. -/
private def alignof_struct_union (env : Env.t) (members : List field) : Option Nat :=
  members.foldl (init := some 1) fun current member => do
    let current ← current
    if member.fld_name == "" then return current
    let memberAlign ← alignof env member.fld_typ
    return max current memberAlign

/-- OCaml `Cutil.sizeof_union`: maximum member size before final alignment. -/
private def sizeof_union (env : Env.t) (members : List field) : Option Nat :=
  members.foldl (init := some 0) fun current member => do
    let current ← current
    let memberSize ← sizeof env member.fld_typ
    return max current memberSize

/-- OCaml `Cutil.sizeof_layout_struct`: bit-level struct size and byte offsets
    of non-bit-field members, including packed fields and zero-width
    bit-fields. -/
private def sizeof_layout_struct (env : Env.t) (members : List field)
    (maxFieldAlign : Nat) : Option (Nat × List (String × Nat)) :=
  let fieldAlign (alignment : Nat) : Nat :=
    if maxFieldAlign > 0 && alignment > maxFieldAlign then maxFieldAlign else alignment
  let alignBitOffset (position alignment : Nat) : Nat :=
    align position (8 * fieldAlign alignment)
  let recordField (name : String) (position : Nat) : String × Nat :=
    (name, position / 8)
  let layoutMember (position : Nat) (offsets : List (String × Nat))
      (member : field) : Option (Nat × List (String × Nat)) := do
    let memberAlign ← alignof env member.fld_typ
    let memberSize ← sizeof env member.fld_typ
    match member.fld_bitfield with
    | none =>
        let position := alignBitOffset position memberAlign
        return (position + memberSize * 8, recordField member.fld_name position :: offsets)
    | some width =>
        if alignas_attribute (attributes_of_type env member.fld_typ) != 0 then none
        else
          let unitBits := memberAlign * 8
          if unitBits == 0 then none
          else
            let currentUnit := position / unitBits * unitBits
            let nextUnit := currentUnit + memberSize * 8
            let nextPosition :=
              if width ≤ 0 then align position unitBits
              else
                let width := width.toNat
                if position + width ≤ nextUnit then position + width else nextUnit + width
            return (nextPosition, offsets)
  let rec layout (position : Nat) (offsets : List (String × Nat)) :
      List field → Option (Nat × List (String × Nat))
    | [] => some (position, offsets)
    | [member] =>
        match member.fld_typ with
        | .TArray _ none _ => do
            let memberAlign ← alignof env member.fld_typ
            let position := alignBitOffset position memberAlign
            return (position, recordField member.fld_name position :: offsets)
        | _ => do
            let (position, offsets) ← layoutMember position offsets member
            layout position offsets []
    | member :: rest => do
        let (position, offsets) ← layoutMember position offsets member
        layout position offsets rest
  layout 0 [] members

/-- OCaml `Cutil.sizeof_struct`: struct size before final composite alignment. -/
private def sizeof_struct (env : Env.t) (members : List field)
    (maxFieldAlign : Nat) : Option Nat := do
  let (bitSize, _) ← sizeof_layout_struct env members maxFieldAlign
  return (bitSize + 7) / 8

/-- OCaml `Cutil.struct_layout`: byte offsets of all non-bit-field members. -/
private def struct_layout (env : Env.t) (attrs : attributes)
    (members : List field) : List (String × Nat) :=
  let (maxFieldAlign, _, _) := packing_parameters attrs
  let maxFieldAlign := if maxFieldAlign > 0 then maxFieldAlign.toNat else 0
  (sizeof_layout_struct env members maxFieldAlign).map Prod.snd |>.getD []

def composite_info_decl (su : struct_or_union) (attrs : attributes) : Env.composite_info :=
  { ci_kind := su, ci_members := [], ci_alignof := none, ci_sizeof := none, ci_attr := attrs }

def composite_info_def (env : Env.t) (su : struct_or_union) (attrs : attributes)
    (fields : List field) : Env.composite_info :=
  let (maxFieldAlign, minStructAlign, _) := packing_parameters attrs
  let maxFieldAlign := if maxFieldAlign > 0 then maxFieldAlign.toNat else 0
  let minStructAlign := if minStructAlign > 0 then minStructAlign.toNat else 0
  let attrAlign := alignas_attribute attrs
  let naturalAlign := alignof_struct_union env fields
  let compositeAlign :=
    if attrAlign > 0 then some attrAlign.toNat
    else if su == .Union then naturalAlign
    else naturalAlign.map fun alignment =>
      let alignment :=
        if maxFieldAlign > 0 && alignment > maxFieldAlign then maxFieldAlign else alignment
      if minStructAlign > 0 && alignment < minStructAlign then minStructAlign else alignment
  let size :=
    match su with
    | .Struct => sizeof_struct env fields maxFieldAlign
    | .Union => sizeof_union env fields
  { ci_kind := su, ci_members := fields, ci_alignof := compositeAlign,
    ci_sizeof := do let size ← size; let alignment ← compositeAlign; return align size alignment,
    ci_attr := attrs }

def offsetof (env : Env.t) (t : typ) (f : field) : Nat :=
  match unroll env t with
  | .TUnion _ _ => 0
  | .TStruct id _ =>
      match struct? env id with
      | none => 0
      | some ci =>
          (struct_layout env ci.ci_attr ci.ci_members).find?
            (fun entry => entry.1 == f.fld_name) |>.map Prod.snd |>.getD 0
  | _ => 0

/-! ## Focused attribute and composite-layout guards -/

#guard add_attributes [.AVolatile] [.AConst] = [.AConst, .AVolatile]
#guard class_of_attribute (.Attr "__aligned__" [.AInt 8]) = .Attr_name
#guard class_of_attribute (.Attr "__unused__" []) = .Attr_object
#guard class_of_attribute (.Attr "noinline" []) = .Attr_function
#guard class_of_attribute (.Attr "mystery" []) = .Attr_unknown

private def attributeGuardRegistry : attribute_registry :=
  declare_attributes builtin_attribute_registry [
    ("__aligned__", .Attr_name),
    ("noinline", .Attr_function),
    ("duplicate", .Attr_type),
    ("__duplicate__", .Attr_object) ]

private def attributeGuardAligned : attribute' := .Attr "__aligned__" [.AInt 8]

#guard class_of_attribute_in empty_attribute_registry attributeGuardAligned = .Attr_unknown
#guard class_of_attribute_in attributeGuardRegistry attributeGuardAligned = .Attr_name
#guard class_of_attribute_in attributeGuardRegistry (.Attr "noinline" []) = .Attr_function
#guard class_of_attribute_in attributeGuardRegistry (.Attr "duplicate" []) = .Attr_object
#guard add_attributes_type [attributeGuardAligned] (.TArray (.TInt .IInt []) none []) ==
  .TArray (.TInt .IInt []) none [attributeGuardAligned]
#guard add_attributes_type_in builtin_attribute_registry [attributeGuardAligned]
    (.TArray (.TInt .IInt []) none []) ==
  .TArray (.TInt .IInt [attributeGuardAligned]) none []
#guard add_attributes_type_in attributeGuardRegistry [attributeGuardAligned]
    (.TArray (.TInt .IInt []) none []) ==
  .TArray (.TInt .IInt []) none [attributeGuardAligned]

private def layoutGuardInt : typ := .TInt .IInt []
private def layoutGuardChar : typ := .TInt .IChar []
private def layoutGuardField (name : String) (ty : typ)
    (bitfield : Option Int := none) (anonymous : Bool := false) : field :=
  { fld_name := name, fld_typ := ty, fld_bitfield := bitfield, fld_anonymous := anonymous }

private def layoutGuardBitfields : List field :=
  [ layoutGuardField "head" layoutGuardInt
  , layoutGuardField "low" layoutGuardInt (some 3)
  , layoutGuardField "high" layoutGuardInt (some 5)
  , layoutGuardField "tail" layoutGuardChar ]

private def layoutGuardBitfieldInfo : Env.composite_info :=
  composite_info_def Env.empty .Struct [] layoutGuardBitfields

#guard layoutGuardBitfieldInfo.ci_alignof = some 4
#guard layoutGuardBitfieldInfo.ci_sizeof = some 8
#guard struct_layout Env.empty [] layoutGuardBitfields = [("tail", 5), ("head", 0)]

private def layoutGuardZeroWidth : List field :=
  [ layoutGuardField "a" layoutGuardChar
  , layoutGuardField "" layoutGuardInt (some 0)
  , layoutGuardField "b" layoutGuardChar ]

#guard (composite_info_def Env.empty .Struct [] layoutGuardZeroWidth).ci_sizeof = some 5
#guard struct_layout Env.empty [] layoutGuardZeroWidth = [("b", 4), ("a", 0)]

private def layoutGuardPackedAttrs : attributes := [.Attr "packed" []]
private def layoutGuardPackedFields : List field :=
  [layoutGuardField "byte" layoutGuardChar, layoutGuardField "word" layoutGuardInt]

#guard (composite_info_def Env.empty .Struct layoutGuardPackedAttrs
  layoutGuardPackedFields).ci_alignof = some 1
#guard (composite_info_def Env.empty .Struct layoutGuardPackedAttrs
  layoutGuardPackedFields).ci_sizeof = some 5
#guard struct_layout Env.empty layoutGuardPackedAttrs layoutGuardPackedFields =
  [("word", 1), ("byte", 0)]
#guard (composite_info_def Env.empty .Union layoutGuardPackedAttrs
  layoutGuardPackedFields).ci_alignof = some 4

private def layoutGuardFlexibleFields : List field :=
  [ layoutGuardField "count" layoutGuardInt
  , layoutGuardField "data" (.TArray layoutGuardChar none []) ]

#guard (composite_info_def Env.empty .Struct [] layoutGuardFlexibleFields).ci_sizeof = some 4
#guard struct_layout Env.empty [] layoutGuardFlexibleFields = [("data", 4), ("count", 0)]

private def layoutGuardInnerId : ident := { name := "", stamp := 9100 }
private def layoutGuardOuterId : ident := { name := "outer", stamp := 9101 }
private def layoutGuardInnerField : field := layoutGuardField "value" layoutGuardInt
private def layoutGuardInnerInfo : Env.composite_info :=
  composite_info_def Env.empty .Struct [] [layoutGuardInnerField]
private def layoutGuardAnonymousField : field :=
  layoutGuardField "<anon>_0" (.TStruct layoutGuardInnerId []) none true
private def layoutGuardOuterFields : List field :=
  [layoutGuardField "tag" layoutGuardChar, layoutGuardAnonymousField]
private def layoutGuardAnonymousEnv : Env.t :=
  let env := Env.add_composite Env.empty layoutGuardInnerId layoutGuardInnerInfo
  let outerInfo := composite_info_def env .Struct [] layoutGuardOuterFields
  Env.add_composite env layoutGuardOuterId outerInfo

#guard offsetof layoutGuardAnonymousEnv (.TStruct layoutGuardOuterId [])
  layoutGuardAnonymousField = 4
#guard (Env.find_struct_member layoutGuardAnonymousEnv layoutGuardOuterId "value").toOption ==
  some [layoutGuardInnerField, layoutGuardAnonymousField]

def cautious_mul (a : Int) (b : Int) : Option Int :=
  if b == 0 then some 0 else some (a * b)

def int_representable (v : Int) (bits : Nat) (signed : Bool) : Bool :=
  if bits ≥ 64 then true
  else if signed then
    let p := (2 : Int) ^ (bits - 1)
    ((-p) ≤ v && v < p)
  else 0 ≤ v && v < (2 : Int) ^ bits

def valid_array_size (env : Env.t) (t : typ) (v : Int) : Bool :=
  if v < 0 then false
  else match sizeof env t with
    | none => true
    | some s => int_representable (v * Int.ofNat s) (Machine.config.sizeof_ptr * 8 - 1) true

/-! ## Type classification and conversions -/

def is_signed_ikind : ikind → Bool
  | .IBool => false
  | .IChar => Machine.config.char_signed
  | .ISChar | .IInt | .IShort | .ILong | .ILongLong => true
  | .IUChar | .IUInt | .IUShort | .IULong | .IULongLong => false

def unsigned_ikind_of : ikind → ikind
  | .IBool => .IBool
  | .IChar | .ISChar | .IUChar => .IUChar
  | .IInt | .IUInt => .IUInt
  | .IShort | .IUShort => .IUShort
  | .ILong | .IULong => .IULong
  | .ILongLong | .IULongLong => .IULongLong

def signed_ikind_of : ikind → ikind
  | .IBool => .IBool
  | .IChar | .ISChar | .IUChar => .ISChar
  | .IInt | .IUInt => .IInt
  | .IShort | .IUShort => .IShort
  | .ILong | .IULong => .ILong
  | .ILongLong | .IULongLong => .ILongLong

def integer_rank : ikind → Nat
  | .IBool => 1
  | .IChar | .ISChar | .IUChar => 2
  | .IShort | .IUShort => 3
  | .IInt | .IUInt => 4
  | .ILong | .IULong => 5
  | .ILongLong | .IULongLong => 6

def float_rank : fkind → Nat
  | .FFloat16 => 0
  | .FFloat => 1
  | .FDouble => 2
  | .FLongDouble => 3

def is_void_type (env : Env.t) (t : typ) : Bool := match unroll env t with | .TVoid _ => true | _ => false
def is_integer_type (env : Env.t) (t : typ) : Bool := match unroll env t with | .TInt _ _ | .TEnum _ _ => true | _ => false
def is_float_type (env : Env.t) (t : typ) : Bool := match unroll env t with | .TFloat _ _ => true | _ => false
def is_arith_type (env : Env.t) (t : typ) : Bool := match unroll env t with | .TInt _ _ | .TFloat _ _ | .TEnum _ _ => true | _ => false
def is_pointer_type (env : Env.t) (t : typ) : Bool := match unroll env t with | .TPtr _ _ => true | _ => false
def is_scalar_type (env : Env.t) (t : typ) : Bool := match unroll env t with | .TInt _ _ | .TFloat _ _ | .TPtr _ _ | .TArray _ _ _ | .TFun _ _ _ _ | .TEnum _ _ => true | _ => false
def is_composite_type (env : Env.t) (t : typ) : Bool := match unroll env t with | .TStruct _ _ | .TUnion _ _ => true | _ => false
def is_array_type (env : Env.t) (t : typ) : Bool := match unroll env t with | .TArray _ _ _ => true | _ => false
def is_function_type (env : Env.t) (t : typ) : Bool := match unroll env t with | .TFun _ _ _ _ => true | _ => false
def is_function_pointer_type (env : Env.t) (t : typ) : Bool := match unroll env t with | .TPtr u _ => is_function_type env u | _ => false

def is_anonymous_composite : typ → Bool
  | .TStruct id _ | .TUnion id _ => id.name == ""
  | _ => false

def is_anonymous_type : typ → Bool
  | .TEnum id _ | .TStruct id _ | .TUnion id _ => id.name == ""
  | _ => false

def is_qualified_array : typ → Bool
  | .TArray t _ attrs => attrs.any attrIsStandard || is_qualified_array t
  | .TPtr t _ | .TFun t _ _ _ => is_qualified_array t
  | _ => false

def pointer_decay (env : Env.t) (t : typ) : typ :=
  let u := unroll env t
  match u with
  | .TArray u _ _ => .TPtr u []
  | .TFun _ _ _ _ => .TPtr u []
  | u => u

def unary_conversion (env : Env.t) (t : typ) : typ :=
  let u := unroll env t
  match u with
  | .TInt k _ =>
      match k with
      | .IBool | .IChar | .ISChar | .IUChar | .IShort | .IUShort => .TInt .IInt []
      | _ => .TInt k []
  | .TEnum _ _ => .TInt .IInt []
  | .TArray u _ _ => .TPtr u []
  | .TFun _ _ _ _ => .TPtr u []
  | .TFloat k _ => .TFloat k []
  | .TPtr u _ => .TPtr u []
  | u => u

def binary_conversion (env : Env.t) (a b : typ) : typ :=
  let a := unary_conversion env a
  let b := unary_conversion env b
  match unroll env a, unroll env b with
  | .TFloat .FLongDouble _, _ => a
  | _, .TFloat .FLongDouble _ => b
  | .TFloat .FDouble _, _ => a
  | _, .TFloat .FDouble _ => b
  | .TFloat .FFloat _, _ => a
  | _, .TFloat .FFloat _ => b
  | .TFloat .FFloat16 _, _ => a
  | _, .TFloat .FFloat16 _ => b
  | .TInt ka _, .TInt kb _ =>
      if ka == kb then a
      else if is_signed_ikind ka == is_signed_ikind kb then if integer_rank ka ≥ integer_rank kb then a else b
      else if !is_signed_ikind ka && integer_rank ka ≥ integer_rank kb then a
      else if is_signed_ikind ka && integer_rank kb ≥ integer_rank ka then b
      else if !is_signed_ikind ka && sizeof_ikind kb > sizeof_ikind ka then b
      else if is_signed_ikind ka && sizeof_ikind ka > sizeof_ikind kb then a
      else .TInt (if is_signed_ikind ka then unsigned_ikind_of ka else unsigned_ikind_of kb) []
  | _, _ => a

def argument_conversion (env : Env.t) (t : typ) : typ :=
  let u := unroll env t
  match u with
  | .TArray u _ attrs => .TPtr u attrs
  | .TFun _ _ _ _ => .TPtr u []
  -- `cparser/Cutil.ml:967` is `| _ -> t (* preserve typedefs *)`: the
  -- *original* type is returned, not the unrolled one, so a parameter
  -- declared `size_t n` keeps the name `size_t` in the elaborated AST.
  | _ => t

private def argumentConversionGuardId : ident := { name := "size_t", stamp := 9200 }
private def argumentConversionGuardType : typ := .TNamed argumentConversionGuardId [.AConst]
private def argumentConversionGuardEnv : Env.t :=
  Env.add_typedef Env.empty argumentConversionGuardId (.TInt .IULong [])

#guard argument_conversion argumentConversionGuardEnv argumentConversionGuardType ==
  argumentConversionGuardType

def default_argument_conversion (env : Env.t) (t : typ) : typ :=
  match unary_conversion env t with
  | .TFloat .FFloat attrs => .TFloat .FDouble attrs
  | u => u

def pointer_arithmetic_ok (env : Env.t) (t : typ) : Bool :=
  match unroll env t with
  | .TVoid _ | .TFun _ _ _ _ => false
  | _ => !incomplete_type env t

def wchar_ikind (_ : Unit) : ikind := Machine.config.wchar_ikind
def size_t_ikind (_ : Unit) : ikind :=
  if Machine.config.sizeof_size_t == Machine.config.sizeof_short then .IUShort
  else if Machine.config.sizeof_size_t == Machine.config.sizeof_int then .IUInt
  else if Machine.config.sizeof_size_t == Machine.config.sizeof_long then .IULong
  else .IULongLong
def ptr_t_ikind (_ : Unit) : ikind :=
  if Machine.config.sizeof_ptr == Machine.config.sizeof_short then .IUShort
  else if Machine.config.sizeof_ptr == Machine.config.sizeof_int then .IUInt
  else if Machine.config.sizeof_ptr == Machine.config.sizeof_long then .IULong
  else .IULongLong
def ptrdiff_t_ikind (_ : Unit) : ikind :=
  if Machine.config.sizeof_ptrdiff_t == Machine.config.sizeof_int then .IInt
  else if Machine.config.sizeof_ptrdiff_t == Machine.config.sizeof_long then .ILong
  else .ILongLong

def type_of_constant : constant → typ
  | .CInt _ k _ => .TInt k []
  | .CFloat _ k => .TFloat k []
  | .CStr s => .TArray (.TInt .IChar []) (some (Int.ofNat (s.length + 1))) []
  | .CWStr s k => .TArray (.TInt k []) (some (Int.ofNat (s.length + 1))) []
  | .CEnum _ _ => .TInt .IInt []

def fundef_typ (f : fundef) : typ := .TFun f.fd_ret (some f.fd_params) f.fd_vararg f.fd_attrib

def type_of_member (env : Env.t) (f : field) : typ :=
  match f.fld_bitfield, unroll env f.fld_typ with
  | none, _ => f.fld_typ
  | some width, .TInt k attrs =>
      if width < Int.ofNat (sizeof_ikind k * 8) then .TInt (signed_ikind_of k) attrs else f.fld_typ
  | some width, .TEnum _ attrs =>
      if width < Int.ofNat (sizeof_ikind enum_ikind * 8) then .TInt (signed_ikind_of enum_ikind) attrs else f.fld_typ
  | _, _ => f.fld_typ

def field_of_dot_access (env : Env.t) (t : typ) (name : String) : Option field :=
  match unroll env t with
  | .TStruct id _ => (Env.find_struct_member env id name).toOption.bind List.getLast?
  | .TUnion id _ => (Env.find_union_member env id name).toOption.bind List.getLast?
  | _ => none

def field_of_arrow_access (env : Env.t) (t : typ) (name : String) : Option field :=
  match unroll env t with
  | .TPtr u _ | .TArray u _ _ => field_of_dot_access env u name
  | _ => none

/-! ## Expression and statement helpers -/

def is_lvalue : exp → Bool
  | ⟨.EVar _, _⟩ | ⟨.ECompound _ _, _⟩ => true
  | ⟨.EConst (.CStr _), _⟩ | ⟨.EConst (.CWStr _ _), _⟩ => true
  | ⟨.EUnop .Oderef _, _⟩ => true
  | ⟨.EUnop (.Oarrow _) _, _⟩ => true
  | ⟨.EUnop (.Odot _) e, _⟩ => is_lvalue e
  | ⟨.EBinop .Oindex _ _ _, _⟩ => true
  | _ => false

def is_literal_0 : exp → Bool
  | ⟨.EConst (.CInt v _ _), _⟩ => v == 0
  | _ => false

def is_call_to_fun (e : exp) (name : String) : Bool :=
  match e with | ⟨.EVar id, _⟩ => id.name == name | _ => false

def is_debug_stmt (s : stmt) : Bool :=
  match s.sdesc with
  | .Sdo ⟨.ECall ⟨.EVar id, _⟩ _, _⟩ => id.name == "__builtin_debug"
  | _ => false

def int_pointer_conversion (env : Env.t) (a b : typ) : Bool :=
  match unroll env a, unroll env b with
  | .TInt _ _, .TPtr _ _ => true
  | .TEnum _ _, .TPtr _ _ => true
  | .TPtr _ _, .TInt _ _ => true
  | .TPtr _ _, .TEnum _ _ => true
  | _, _ => false

def valid_cast (env : Env.t) (a b : typ) : Bool :=
  match unroll env a, unroll env b with
  | _, .TVoid _ => true
  | .TInt _ _, .TInt _ _ => true
  | .TInt _ _, .TPtr _ _ => true
  | .TInt _ _, .TEnum _ _ => true
  | .TPtr _ _, .TInt _ _ => true
  | .TPtr _ _, .TPtr _ _ => true
  | .TPtr _ _, .TEnum _ _ => true
  | .TArray _ _ _, .TInt _ _ => true
  | .TArray _ _ _, .TPtr _ _ => true
  | .TArray _ _ _, .TEnum _ _ => true
  | .TFun _ _ _ _, .TInt _ _ => true
  | .TFun _ _ _ _, .TPtr _ _ => true
  | .TFun _ _ _ _, .TEnum _ _ => true
  | .TEnum _ _, .TInt _ _ => true
  | .TEnum _ _, .TPtr _ _ => true
  | .TEnum _ _, .TEnum _ _ => true
  | .TFloat _ _, .TInt _ _ => true
  | .TFloat _ _, .TFloat _ _ => true
  | .TFloat _ _, .TEnum _ _ => true
  | .TInt _ _, .TFloat _ _ => true
  | .TEnum _ _, .TFloat _ _ => true
  | _, _ => false

private def isConstTypeFuel : Nat → Env.t → typ → Bool
  | 0, _, _ => false
  | fuel + 1, env, t =>
      let attrs := attributes_of_type env t
      if attrs.any (fun a => a == .AConst) then true
      else match unroll env t with
        | .TStruct id _ =>
            match struct? env id with
            | some ci => ci.ci_members.any (fun f => isConstTypeFuel fuel env f.fld_typ)
            | none => false
        | .TUnion id _ =>
            match union? env id with
            | some ci => ci.ci_members.any (fun f => isConstTypeFuel fuel env f.fld_typ)
            | none => false
        | _ => false

def is_modifiable_lvalue (env : Env.t) (e : exp) : Bool :=
  is_lvalue e && !incomplete_type env e.etyp && !isConstTypeFuel 256 env e.etyp &&
    match unroll env e.etyp with
    | .TFun _ _ _ _ | .TArray _ _ _ => false
    | _ => true

private def validAssignmentAttrs (fromAttrs toAttrs : attributes) : Bool :=
  let fromStd := fromAttrs.filter attrIsStandard
  let toStd := toAttrs.filter attrIsStandard
  incl_attributes fromStd toStd

def valid_assignment (env : Env.t) (source : exp) (toType : typ) : Bool :=
  match pointer_decay env source.etyp, pointer_decay env toType with
  | .TInt _ _, .TInt _ _ | .TInt _ _, .TFloat _ _ | .TInt _ _, .TEnum _ _ => true
  | .TFloat _ _, .TInt _ _ | .TFloat _ _, .TFloat _ _ | .TFloat _ _, .TEnum _ _ => true
  | .TEnum _ _, .TInt _ _ | .TEnum _ _, .TFloat _ _ | .TEnum _ _, .TEnum _ _ => true
  | .TInt _ _, .TPtr _ _ => is_literal_0 source
  | .TPtr fromElem _, .TPtr toElem _ =>
      validAssignmentAttrs (attributes_of_type env fromElem) (attributes_of_type env toElem) &&
        (is_void_type env fromElem || is_void_type env toElem ||
          compatible_types .AttrIgnoreTop env fromElem toElem)
  | .TStruct a _, .TStruct b _ => a == b
  | .TUnion a _, .TUnion b _ => a == b
  | _, _ => false

def is_bitfield (env : Env.t) (e : exp) : Bool :=
  match e with
  | ⟨.EUnop (.Odot name) base, _⟩ =>
      match field_of_dot_access env base.etyp name with
      | some f => f.fld_bitfield.isSome
      | none => false
  | ⟨.EUnop (.Oarrow name) base, _⟩ =>
      match field_of_arrow_access env base.etyp name with
      | some f => f.fld_bitfield.isSome
      | none => false
  | _ => false

def contains_flex_array_mem (env : Env.t) (t : typ) : Bool :=
  match unroll env t with
  | .TStruct id _ =>
      match struct? env id with
      | some ci =>
          match ci.ci_members.reverse with
          | f :: _ => match f.fld_typ with | .TArray _ none _ => true | _ => false
          | [] => false
      | none => false
  | _ => false

def is_volatile_variable (env : Env.t) (e : exp) : Bool :=
  match e with
  | ⟨.EVar _, _⟩ => (attributes_of_type env e.etyp).any (fun a => a == .AVolatile)
  | _ => false

def ecast (t : typ) (e : exp) : exp := ⟨.ECast t e, t⟩
def intconst (v : Int) (k : ikind) : exp := ⟨.EConst (.CInt v k ""), .TInt k []⟩
def floatconst0 : exp := ⟨.EConst (.CFloat { hex := false, intPart := "0", fracPart := "0", exp := "0" } .FDouble), .TFloat .FDouble []⟩
def nullconst : exp := ecast (.TPtr (.TVoid []) []) (intconst 0 .IInt)
def eassign (a b : exp) : exp := ⟨.EBinop .Oassign a b a.etyp, a.etyp⟩

def ecomma : exp → exp → exp
  | a, ⟨.EBinop .Ocomma b c _, _⟩ => ecomma (ecomma a b) c
  | a, b => ⟨.EBinop .Ocomma a b b.etyp, b.etyp⟩

def ecommalist (xs : List exp) (e : exp) : exp :=
  match xs with | [] => e | x :: rest => ecomma (rest.foldl ecomma x) e

def eaddrof : exp → exp
  | ⟨.EUnop .Oderef e, _⟩ => e
  | ⟨.EBinop .Ocomma a b _, _⟩ => ecomma a (eaddrof b)
  | ⟨.EConditional c a b, t⟩ => ⟨.EConditional c (eaddrof a) (eaddrof b), .TPtr t []⟩
  | e => ⟨.EUnop .Oaddrof e, .TPtr e.etyp []⟩

def sskip : stmt := ⟨.Sskip, no_loc⟩

def sseq (loc : location) (a b : stmt) : stmt :=
  match a.sdesc, b.sdesc with
  | .Sskip, _ => b
  | _, .Sskip => a
  | _, .Sblock xs => ⟨.Sblock (a :: xs), loc⟩
  | _, _ => ⟨.Sseq a b, loc⟩

def sassign (loc : location) (a b : exp) : stmt := ⟨.Sdo (eassign a b), loc⟩

def formatloc (loc : location) : String :=
  if loc.1 == "" then ""
  else s!"{loc.1}:{loc.2}: "

/-! ## Recursion budgets of the C-to-C passes

    Lean needs a decreasing argument for the mutually recursive traversals of
    the C AST, so the emulation passes (`PackedStructs`, `StructPassing`,
    `Rename`, `Cleanup`, `Checks`, `Transform`, `Cprint`) thread a `Nat` fuel
    through their recursion.  The budget must be an upper bound of the
    recursion depth: when it reaches zero a traversal returns its input
    unchanged (or a placeholder), silently leaving the rest of the function
    untransformed.  A fixed budget is not such a bound: after `Unblock` a
    function body is a right-nested chain of `Sseq` with one level per
    statement, and the list traversals of `Rename` and `Cleanup` spend one
    unit per element.  Csmith-generated functions with thousands of
    statements exhausted the former seeds (256, 512, 10000): `StructPassing`
    left `return` of a struct untransformed and replaced calls by `0`,
    `Rename` left shadowed locals and `_res` temporaries with their
    original names (which `C2C` then merged by name).

    The measures below count the nodes a traversal can descend through; a
    pass seeds its fuel with the matching `*_budget`, which allots eight
    units per node (no traversal spends more than four on any node:
    expression → call → argument list → assignment) plus a slack for the
    nesting of types, which the node counts leave out. -/

mutual

  /-- Number of expression and initializer nodes of `e`. -/
  def exp_nodes : exp → Nat
    | ⟨desc, _⟩ =>
        1 + match desc with
          | .EConst _ | .ESizeof _ | .EAlignof _ | .EVar _ => 0
          | .EUnop _ e => exp_nodes e
          | .EBinop _ a b _ => exp_nodes a + exp_nodes b
          | .EConditional c a b => exp_nodes c + exp_nodes a + exp_nodes b
          | .ECast _ e => exp_nodes e
          | .ECompound _ i => init_nodes i
          | .ECall f args => exp_nodes f + exp_list_nodes args

  def exp_list_nodes : List exp → Nat
    | [] => 0
    | e :: rest => exp_nodes e + exp_list_nodes rest

  /-- Number of initializer and expression nodes of `i`. -/
  def init_nodes : init → Nat
    | .Init_single e => 1 + exp_nodes e
    | .Init_array il => 1 + init_list_nodes il
    | .Init_struct _ fl => 1 + field_init_list_nodes fl
    | .Init_union _ _ i => 1 + init_nodes i

  def init_list_nodes : List init → Nat
    | [] => 0
    | i :: rest => init_nodes i + init_list_nodes rest

  def field_init_list_nodes : List (field × init) → Nat
    | [] => 0
    | (_, i) :: rest => 1 + init_nodes i + field_init_list_nodes rest

end

/-- Number of nodes of a declaration: the declaration and its initializer. -/
def decl_nodes (d : decl) : Nat :=
  1 + match d.init with
    | none => 0
    | some i => init_nodes i

mutual

  /-- Number of statement, declaration, initializer and expression nodes
      of `s`. -/
  def stmt_nodes : stmt → Nat
    | ⟨desc, _⟩ =>
        1 + match desc with
          | .Sskip | .Sbreak | .Scontinue | .Sgoto _ | .Sreturn none => 0
          | .Sdo e | .Sreturn (some e) => exp_nodes e
          | .Sseq a b => stmt_nodes a + stmt_nodes b
          | .Sif c a b => exp_nodes c + stmt_nodes a + stmt_nodes b
          | .Swhile c body => exp_nodes c + stmt_nodes body
          | .Sdowhile body c => stmt_nodes body + exp_nodes c
          | .Sfor init c next body =>
              stmt_nodes init + exp_nodes c + stmt_nodes next + stmt_nodes body
          | .Sswitch e body => exp_nodes e + stmt_nodes body
          | .Slabeled (.Scase e _) body => exp_nodes e + stmt_nodes body
          | .Slabeled _ body => stmt_nodes body
          | .Sblock sl => stmt_list_nodes sl
          | .Sdecl d => decl_nodes d
          | .Sasm _ _ outputs inputs _ =>
              asm_operand_list_nodes outputs + asm_operand_list_nodes inputs

  def stmt_list_nodes : List stmt → Nat
    | [] => 0
    | s :: rest => stmt_nodes s + stmt_list_nodes rest

  def asm_operand_list_nodes : List asm_operand → Nat
    | [] => 0
    | op :: rest => 1 + exp_nodes op.2.2 + asm_operand_list_nodes rest

end

/-- Number of nodes of a function definition: parameters, locals and body. -/
def fundef_nodes (f : fundef) : Nat :=
  1 + f.fd_params.length + f.fd_locals.foldl (fun n d => n + decl_nodes d) 0 +
    stmt_nodes f.fd_body

/-- Number of nodes of an enumerator list: the items and their values. -/
def enumerators_nodes (items : List enumerator) : Nat :=
  items.foldl (fun n item => n + 1 + (item.2.2.map exp_nodes).getD 0) 0

/-- Number of nodes of a global declaration. -/
def globdecl_nodes (g : globdecl) : Nat :=
  1 + match g.gdesc with
    | .Gdecl d => decl_nodes d
    | .Gfundef f => fundef_nodes f
    | .Gcompositedecl _ _ _ => 0
    | .Gcompositedef _ _ _ fields => fields.length
    | .Gtypedef _ _ => 0
    | .Genumdef _ _ items => enumerators_nodes items
    | .Gpragma _ => 0

/-- Number of nodes of a program. -/
def program_nodes (p : program) : Nat :=
  p.foldl (fun n g => n + globdecl_nodes g) 0

/-- Fuel for a traversal of `n` nodes: eight units per node plus a slack for
    the nesting of types (and the parameter lists of function types), which
    the node counts leave out. -/
def budget_of_nodes (n : Nat) : Nat := 8 * n + 1024

def exp_budget (e : exp) : Nat := budget_of_nodes (exp_nodes e)
def init_budget (i : init) : Nat := budget_of_nodes (init_nodes i)
def decl_budget (d : decl) : Nat := budget_of_nodes (decl_nodes d)
def stmt_budget (s : stmt) : Nat := budget_of_nodes (stmt_nodes s)
def fundef_budget (f : fundef) : Nat := budget_of_nodes (fundef_nodes f)
def program_budget (p : program) : Nat := budget_of_nodes (program_nodes p)

/-! ## Pure substitution -/

mutual

private def substExprFuel : Nat → IdentMap exp → exp → exp
  | 0, _, e => e
  | fuel + 1, phi, ⟨.EConst c, t⟩ => ⟨.EConst c, t⟩
  | fuel + 1, phi, ⟨.ESizeof t, et⟩ => ⟨.ESizeof t, et⟩
  | fuel + 1, phi, ⟨.EAlignof t, et⟩ => ⟨.EAlignof t, et⟩
  | fuel + 1, phi, ⟨.EVar id, t⟩ => (IdentMap.find id phi).getD ⟨.EVar id, t⟩
  | fuel + 1, phi, ⟨.EUnop op e, t⟩ => ⟨.EUnop op (substExprFuel fuel phi e), t⟩
  | fuel + 1, phi, ⟨.EBinop op a b ty, t⟩ =>
      ⟨.EBinop op (substExprFuel fuel phi a) (substExprFuel fuel phi b) ty, t⟩
  | fuel + 1, phi, ⟨.EConditional c a b, t⟩ =>
      ⟨.EConditional (substExprFuel fuel phi c) (substExprFuel fuel phi a)
        (substExprFuel fuel phi b), t⟩
  | fuel + 1, phi, ⟨.ECast ty e, t⟩ => ⟨.ECast ty (substExprFuel fuel phi e), t⟩
  | fuel + 1, phi, ⟨.ECompound ty i, t⟩ =>
      ⟨.ECompound ty (substInitFuel fuel phi i), t⟩
  | fuel + 1, phi, ⟨.ECall f args, t⟩ =>
      ⟨.ECall (substExprFuel fuel phi f) (args.map (substExprFuel fuel phi)), t⟩

private def substInitFuel : Nat → IdentMap exp → init → init
  | 0, _, i => i
  | fuel + 1, phi, .Init_single e => .Init_single (substExprFuel fuel phi e)
  | fuel + 1, phi, .Init_array xs => .Init_array (xs.map (substInitFuel fuel phi))
  | fuel + 1, phi, .Init_struct id xs =>
      .Init_struct id (xs.map (fun (f, i) => (f, substInitFuel fuel phi i)))
  | fuel + 1, phi, .Init_union id f i => .Init_union id f (substInitFuel fuel phi i)

end

def subst_expr (phi : IdentMap exp) (e : exp) : exp := substExprFuel (exp_budget e) phi e
def subst_init (phi : IdentMap exp) (i : init) : init := substInitFuel (init_budget i) phi i

def subst_decl (phi : IdentMap exp) (d : decl) : decl :=
  match d with
  | .mk sto id t none => .mk sto id t none
  | .mk sto id t (some i) => .mk sto id t (some (subst_init phi i))

def subst_stmt (phi : IdentMap exp) : stmt → stmt
  | ⟨.Sskip, l⟩ => ⟨.Sskip, l⟩
  | ⟨.Sdo e, l⟩ => ⟨.Sdo (subst_expr phi e), l⟩
  | ⟨.Sseq a b, l⟩ => ⟨.Sseq (subst_stmt phi a) (subst_stmt phi b), l⟩
  | ⟨.Sif e a b, l⟩ => ⟨.Sif (subst_expr phi e) (subst_stmt phi a) (subst_stmt phi b), l⟩
  | ⟨.Swhile e a, l⟩ => ⟨.Swhile (subst_expr phi e) (subst_stmt phi a), l⟩
  | ⟨.Sdowhile a e, l⟩ => ⟨.Sdowhile (subst_stmt phi a) (subst_expr phi e), l⟩
  | ⟨.Sfor a e b c, l⟩ => ⟨.Sfor (subst_stmt phi a) (subst_expr phi e) (subst_stmt phi b) (subst_stmt phi c), l⟩
  | ⟨.Sbreak, l⟩ => ⟨.Sbreak, l⟩
  | ⟨.Scontinue, l⟩ => ⟨.Scontinue, l⟩
  | ⟨.Sswitch e a, l⟩ => ⟨.Sswitch (subst_expr phi e) (subst_stmt phi a), l⟩
  | ⟨.Slabeled lbl a, l⟩ =>
      let lbl := match lbl with | .Scase e n => .Scase (subst_expr phi e) n | x => x
      ⟨.Slabeled lbl (subst_stmt phi a), l⟩
  | ⟨.Sgoto x, l⟩ => ⟨.Sgoto x, l⟩
  | ⟨.Sreturn none, l⟩ => ⟨.Sreturn none, l⟩
  | ⟨.Sreturn (some e), l⟩ => ⟨.Sreturn (some (subst_expr phi e)), l⟩
  | ⟨.Sblock xs, l⟩ => ⟨.Sblock (xs.map (subst_stmt phi)), l⟩
  | ⟨.Sdecl d, l⟩ => ⟨.Sdecl (subst_decl phi d), l⟩
  | ⟨.Sasm attrs template outputs inputs clobbers, l⟩ =>
      let sub (x : asm_operand) := (x.1, x.2.1, subst_expr phi x.2.2)
      ⟨.Sasm attrs template (outputs.map sub) (inputs.map sub) clobbers, l⟩

mutual

private def defaultInitFuel : Nat → Env.t → typ → Option init
  | 0, _, _ => none
  | fuel + 1, env, t =>
      match unroll env t with
      | .TInt _ _ | .TEnum _ _ => some (.Init_single (intconst 0 .IInt))
      | .TFloat _ _ => some (.Init_single floatconst0)
      | .TPtr _ _ => some (.Init_single nullconst)
      | .TArray _ _ _ => some (.Init_array [])
      | .TStruct id _ => do
          let ci ← struct? env id
          let xs ← defaultFieldsFuel fuel env ci.ci_members
          return .Init_struct id xs
      | .TUnion id _ => do
          let ci ← union? env id
          let f ← ci.ci_members.find? (fun x => x.fld_name != "")
          let i ← defaultInitFuel fuel env f.fld_typ
          return .Init_union id f i
      | _ => none

private def defaultFieldsFuel : Nat → Env.t → List field → Option (List (field × init))
  | 0, _, _ => none
  | fuel + 1, env, fields =>
      match fields with
      | [] => some []
      | f :: rest =>
          if f.fld_name == "" then defaultFieldsFuel fuel env rest
          else do
            let i ← defaultInitFuel fuel env f.fld_typ
            let xs ← defaultFieldsFuel fuel env rest
            return (f, i) :: xs

end

def default_init (env : Env.t) (t : typ) : Option init := defaultInitFuel 256 env t

/-! ## `combine_types` (OCaml `Cutil.combine_types`)

Added for `Elab` (which needs the combined type, not just the Boolean
`compatible_types`).  A faithful port of the OCaml function: `Incompat`
becomes `none`.  Recursion is fuel-bounded like the rest of this file. -/

private def combAttr (m : attr_handling) (a1 a2 : attributes) : Option attributes :=
  if a1 == a2 then some a2 else
  match m with
  | .AttrCompat =>
      let (a1std, a1other) := a1.partition attrIsStandard
      let (a2std, a2other) := a2.partition attrIsStandard
      if a1std == a2std then some (add_attributes a1std (add_attributes a1other a2other))
      else none
  | .AttrIgnoreTop | .AttrIgnoreAll => some (add_attributes a1 a2)

private def combArraySize : Option Int → Option Int → Option (Option Int)
  | none, sz2 => some sz2
  | sz1, none => some sz1
  | some n1, some n2 => if n1 == n2 then some (some n2) else none

/-- OCaml inner `comp_conv`: an unprototyped declaration is only compatible
    with a prototype whose parameters are unaffected by default argument
    promotion. -/
private def combConv (env : Env.t) (p : ident × typ) : Bool :=
  match unroll env p.2 with
  | .TInt k _ =>
      match k with
      | .IBool | .IChar | .ISChar | .IUChar | .IShort | .IUShort => false
      | _ => true
  | .TFloat .FFloat _ => false
  | _ => true

private def combineFuel : Nat → attr_handling → Env.t → typ → typ → Option typ
  | 0, _, _, _, _ => none
  | fuel + 1, m, env, t1, t2 =>
      match t1, t2 with
      | .TVoid a1, .TVoid a2 => (combAttr m a1 a2).map .TVoid
      | .TInt ik1 a1, .TInt ik2 a2 =>
          if ik1 == ik2 then (combAttr m a1 a2).map (.TInt ik2) else none
      | .TFloat fk1 a1, .TFloat fk2 a2 =>
          if fk1 == fk2 then (combAttr m a1 a2).map (.TFloat fk2) else none
      | .TPtr ty1 a1, .TPtr ty2 a2 => do
          let m' := if m == .AttrIgnoreTop then .AttrCompat else m
          let ty ← combineFuel fuel m' env ty1 ty2
          let a ← combAttr m a1 a2
          return .TPtr ty a
      | .TArray ty1 sz1 a1, .TArray ty2 sz2 a2 => do
          let ty ← combineFuel fuel m env ty1 ty2
          let sz ← combArraySize sz1 sz2
          let a ← combAttr m a1 a2
          return .TArray ty sz a
      | .TFun ty1 params1 vararg1 a1, .TFun ty2 params2 vararg2 a2 => do
          let pv : Option (Option (List (ident × typ)) × Bool) :=
            match params1, params2 with
            | none, none => some (none, false)
            | none, some l2 => if l2.all (combConv env) then some (params2, vararg2) else none
            | some l1, none => if l1.all (combConv env) then some (params1, vararg1) else none
            | some l1, some l2 =>
                if l1.length != l2.length then none
                else if vararg1 != vararg2 then none
                else
                  let ps : Option (List (ident × typ)) :=
                    (List.zip l1 l2).mapM fun ((_, ty1), (id2, ty2)) =>
                      (combineFuel fuel .AttrIgnoreTop env ty1 ty2).map fun ty => (id2, ty)
                  ps.map fun ps => (some ps, vararg2)
          let (params, vararg) ← pv
          let m' := if m == .AttrIgnoreTop then .AttrCompat else m
          let ty ← combineFuel fuel m' env ty1 ty2
          let a ← combAttr m a1 a2
          return .TFun ty params vararg a
      | .TNamed _ _, _ => combineFuel fuel m env (unroll env t1) t2
      | _, .TNamed _ _ => combineFuel fuel m env t1 (unroll env t2)
      | .TStruct s1 a1, .TStruct s2 a2 =>
          if s1 == s2 then (combAttr m a1 a2).map (.TStruct s2) else none
      | .TUnion s1 a1, .TUnion s2 a2 =>
          if s1 == s2 then (combAttr m a1 a2).map (.TUnion s2) else none
      | .TEnum s1 a1, .TEnum s2 a2 =>
          if s1 == s2 then (combAttr m a1 a2).map (.TEnum s2) else none
      | .TEnum s a1, .TInt ik a2 =>
          if ik == enum_ikind then (combAttr m a1 a2).map (.TEnum s) else none
      | .TInt ik a2, .TEnum s a1 =>
          if ik == enum_ikind then (combAttr m a1 a2).map (.TEnum s) else none
      | _, _ => none

/-- OCaml `Cutil.combine_types mode env t1 t2`: check that `t1` and `t2`
    are compatible and produce a type that combines the information in
    both (e.g. the prototype of a prototyped declaration is kept when
    combined with an unprototyped one).  `none` ↔ OCaml `Incompat`. -/
def combine_types (mode : attr_handling) (env : Env.t) (t1 t2 : typ) : Option typ :=
  combineFuel 256 mode env t1 t2

end LCC.Cparser.Cutil
