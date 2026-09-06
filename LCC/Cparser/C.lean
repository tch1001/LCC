/-
  LCC — Lean C Compiler
  Port of `cparser/C.mli` — the "C" intermediate abstract syntax produced by
  the elaborator (`Elab`) and consumed by `C2C` and the C-level
  transformations.  UNVERIFIED GLUE (CompCert has it in OCaml too).

  Conventions of the port (see `docs/progress/Cparser-foundation.md`):
  - OCaml `int64` and OCaml native `int` are both rendered as Lean `Int`.
    Values coming from the OCaml world are always kept in the signed 64-bit
    range `[-2^63, 2^63)`; `Ceval` re-normalizes after every operation.
  - `ident.stamp` is a `Nat` (OCaml: `int`), allocated by the gensym threaded
    through `Env` (there is no global counter in Lean).
  - `location` is `String × Int` (filename, line).  The sentinel lines
    `-1` (`no_loc`) and `-10` (`file_loc`) of `Diagnostics` are the reason
    the line is an `Int` rather than a `Nat`.
  - Every OCaml type constructor keeps its name.  Deriving: `Repr` and
    `BEq` everywhere; `DecidableEq`/`Ord`/`Hashable` where Lean's deriving
    handlers support them (non-nested inductives).
-/
namespace LCC.C

/-- OCaml `C.location = string * int` (filename, line number). -/
abbrev location : Type := String × Int

/-- OCaml `C.ident`: an identifier with its unique stamp. -/
structure ident : Type where
  /-- Name as in the source. -/
  name : String
  /-- Unique ID (unique across a whole elaboration; see `Env.fresh_ident`). -/
  stamp : Nat
deriving Repr, DecidableEq, Ord, Hashable

instance : Inhabited ident := ⟨{ name := "", stamp := 0 }⟩

/-- OCaml `C.ikind`: kinds of integers. -/
inductive ikind : Type where
  | IBool       -- `_Bool`
  | IChar       -- `char`
  | ISChar      -- `signed char`
  | IUChar      -- `unsigned char`
  | IInt        -- `int`
  | IUInt       -- `unsigned int`
  | IShort      -- `short`
  | IUShort     -- `unsigned short`
  | ILong       -- `long`
  | IULong      -- `unsigned long`
  | ILongLong   -- `long long`
  | IULongLong  -- `unsigned long long`
deriving Repr, DecidableEq, Ord, Hashable, Inhabited

/-- OCaml `C.fkind`: kinds of floating-point numbers. -/
inductive fkind : Type where
  | FFloat16    -- `_Float16`
  | FFloat      -- `float`
  | FDouble     -- `double`
  | FLongDouble -- `long double`
deriving Repr, DecidableEq, Ord, Hashable, Inhabited

/-- OCaml `C.float_cst`: a floating-point literal, kept textually
    (compare `Cabs.floatInfo`, of which this is the elaborated form: the
    optional parts are made mandatory and the suffix is folded into the
    `fkind` of `CFloat`). -/
structure float_cst : Type where
  hex : Bool
  intPart : String
  fracPart : String
  exp : String
deriving Repr, DecidableEq, Ord, Hashable

/-- OCaml `C.constant`. -/
inductive constant : Type where
  /-- `CInt (value, kind, textual representation as in the source)`. -/
  | CInt (v : Int) (ik : ikind) (text : String)
  | CFloat (f : float_cst) (fk : fkind)
  | CStr (s : String)
  | CWStr (chars : List Int) (ik : ikind)
  /-- `CEnum (enum tag, integer value)`. -/
  | CEnum (id : ident) (v : Int)
deriving Repr, DecidableEq, Ord, Hashable

/-- OCaml `C.attr_arg`. -/
inductive attr_arg : Type where
  | AIdent (s : String)
  | AInt (n : Int)
  | AString (s : String)
deriving Repr, DecidableEq, Ord, Hashable

/-- OCaml `C.attribute` (named `attribute'` because `attribute` is a Lean
    keyword; same convention as `Cabs.attribute'`).

    The derived `Ord` instance reproduces OCaml's polymorphic `compare` on
    this type (constant constructors first, in declaration order, then the
    non-constant ones in declaration order, arguments compared
    lexicographically), which `Cutil.add_attributes` relies on: attribute
    lists are kept sorted in increasing order. -/
inductive attribute' : Type where
  | AConst
  | AVolatile
  | ARestrict
  /-- `AAlignas n`: always a power of 2. -/
  | AAlignas (n : Int)
  | Attr (name : String) (args : List attr_arg)
deriving Repr, DecidableEq, Ord, Hashable

/-- OCaml `C.attributes`. -/
abbrev attributes : Type := List attribute'

/-- OCaml `C.storage`. -/
inductive storage : Type where
  | Storage_default   -- used for toplevel names without explicit storage
  | Storage_extern
  | Storage_static
  | Storage_auto      -- used for block-scoped names without explicit storage
  | Storage_register
deriving Repr, DecidableEq, Ord, Hashable, Inhabited

/-- OCaml `C.unary_operator`. -/
inductive unary_operator : Type where
  | Ominus     -- unary "-"
  | Oplus      -- unary "+"
  | Olognot    -- "!"
  | Onot       -- "~"
  | Oderef     -- unary "*"
  | Oaddrof    -- "&"
  | Opreincr   -- "++" prefix
  | Opredecr   -- "--" prefix
  | Opostincr  -- "++" postfix
  | Opostdecr  -- "--" postfix
  | Odot (field : String)    -- ".field"
  | Oarrow (field : String)  -- "->field"
deriving Repr, DecidableEq, Ord, Hashable

/-- OCaml `C.binary_operator`. -/
inductive binary_operator : Type where
  | Oadd        -- binary "+"
  | Osub        -- binary "-"
  | Omul        -- binary "*"
  | Odiv        -- "/"
  | Omod        -- "%"
  | Oand        -- "&"
  | Oor         -- "|"
  | Oxor        -- "^"
  | Oshl        -- "<<"
  | Oshr        -- ">>"
  | Oeq         -- "=="
  | One         -- "!="
  | Olt         -- "<"
  | Ogt         -- ">"
  | Ole         -- "<="
  | Oge         -- ">="
  | Oindex      -- "a[i]"
  | Oassign     -- "="
  | Oadd_assign -- "+="
  | Osub_assign -- "-="
  | Omul_assign -- "*="
  | Odiv_assign -- "/="
  | Omod_assign -- "%="
  | Oand_assign -- "&="
  | Oor_assign  -- "|="
  | Oxor_assign -- "^="
  | Oshl_assign -- "<<="
  | Oshr_assign -- ">>="
  | Ocomma      -- ","
  | Ologand     -- "&&"
  | Ologor      -- "||"
deriving Repr, DecidableEq, Ord, Hashable

/-- OCaml `C.typ`. -/
inductive typ : Type where
  | TVoid (a : attributes)
  | TInt (ik : ikind) (a : attributes)
  | TFloat (fk : fkind) (a : attributes)
  | TPtr (ty : typ) (a : attributes)
  | TArray (ty : typ) (size : Option Int) (a : attributes)
  /-- `TFun (return type, parameters if prototyped, vararg?, attributes)`. -/
  | TFun (ret : typ) (params : Option (List (ident × typ))) (vararg : Bool)
      (a : attributes)
  | TNamed (id : ident) (a : attributes)
  | TStruct (id : ident) (a : attributes)
  | TUnion (id : ident) (a : attributes)
  | TEnum (id : ident) (a : attributes)
deriving Repr, BEq, Inhabited

/-- OCaml `C.field`: struct or union field. -/
structure field : Type where
  fld_name : String
  fld_typ : typ
  fld_bitfield : Option Int
  fld_anonymous : Bool
deriving Repr, BEq, Inhabited

/-- OCaml `C.struct_or_union`. -/
inductive struct_or_union : Type where
  | Struct
  | Union
deriving Repr, DecidableEq, Ord, Hashable, Inhabited

mutual

/-- OCaml `C.exp`: a typed expression. -/
inductive exp : Type where
  | mk (edesc : exp_desc) (etyp : typ)

/-- OCaml `C.exp_desc`. -/
inductive exp_desc : Type where
  | EConst (c : constant)
  | ESizeof (ty : typ)
  | EAlignof (ty : typ)
  | EVar (id : ident)
  | EUnop (op : unary_operator) (e : exp)
  /-- `EBinop (op, e1, e2, ty)`: `ty` is the type at which the operation is
      performed. -/
  | EBinop (op : binary_operator) (e1 e2 : exp) (ty : typ)
  | EConditional (c e1 e2 : exp)
  | ECast (ty : typ) (e : exp)
  | ECompound (ty : typ) (i : init)
  | ECall (f : exp) (args : List exp)

/-- OCaml `C.init`: initializers. -/
inductive init : Type where
  | Init_single (e : exp)
  | Init_array (il : List init)
  | Init_struct (id : ident) (fl : List (field × init))
  | Init_union (id : ident) (f : field) (i : init)

end

deriving instance Repr for exp, exp_desc, init
deriving instance BEq for exp, exp_desc, init

/-- OCaml record field `exp.edesc`. -/
@[simp] def exp.edesc : exp → exp_desc
  | .mk d _ => d

/-- OCaml record field `exp.etyp`. -/
@[simp] def exp.etyp : exp → typ
  | .mk _ t => t

instance : Inhabited exp := ⟨.mk (.EConst (.CInt 0 .IInt "")) (.TInt .IInt [])⟩
instance : Inhabited exp_desc := ⟨.EConst (.CInt 0 .IInt "")⟩
instance : Inhabited init := ⟨.Init_array []⟩

/-- OCaml `C.asm_operand = string option * string * exp` (GCC extended asm):
    optional symbolic name, constraint, expression. -/
abbrev asm_operand : Type := Option String × String × exp

mutual

/-- OCaml `C.stmt`: a located statement. -/
inductive stmt : Type where
  | mk (sdesc : stmt_desc) (sloc : location)

/-- OCaml `C.stmt_desc`. -/
inductive stmt_desc : Type where
  | Sskip
  | Sdo (e : exp)
  | Sseq (s1 s2 : stmt)
  | Sif (c : exp) (s1 s2 : stmt)
  | Swhile (c : exp) (body : stmt)
  | Sdowhile (body : stmt) (c : exp)
  | Sfor (init : stmt) (c : exp) (next : stmt) (body : stmt)
  | Sbreak
  | Scontinue
  | Sswitch (e : exp) (body : stmt)
  | Slabeled (lbl : slabel) (s : stmt)
  | Sgoto (lbl : String)
  | Sreturn (e : Option exp)
  | Sblock (sl : List stmt)
  | Sdecl (d : decl)
  /-- `Sasm (attributes, template, outputs, inputs, clobbers)`. -/
  | Sasm (a : attributes) (template : String) (outputs : List asm_operand)
      (inputs : List asm_operand) (clobbers : List String)

/-- OCaml `C.slabel`. -/
inductive slabel : Type where
  | Slabel (lbl : String)
  | Scase (e : exp) (v : Int)
  | Sdefault

/-- OCaml `C.decl = storage * ident * typ * init option`.
    Rendered as a one-constructor inductive (rather than a tuple) so that it
    can take part in the mutual block. -/
inductive decl : Type where
  | mk (sto : storage) (id : ident) (ty : typ) (i : Option init)

end

deriving instance Repr for stmt, stmt_desc, slabel, decl
deriving instance BEq for stmt, stmt_desc, slabel, decl

/-- OCaml record field `stmt.sdesc`. -/
@[simp] def stmt.sdesc : stmt → stmt_desc
  | .mk d _ => d

/-- OCaml record field `stmt.sloc`. -/
@[simp] def stmt.sloc : stmt → location
  | .mk _ l => l

/-- Storage class of an OCaml `decl` tuple (component 1). -/
@[simp] def decl.sto : decl → storage
  | .mk s _ _ _ => s

/-- Identifier of an OCaml `decl` tuple (component 2). -/
@[simp] def decl.id : decl → ident
  | .mk _ i _ _ => i

/-- Type of an OCaml `decl` tuple (component 3). -/
@[simp] def decl.ty : decl → typ
  | .mk _ _ t _ => t

/-- Initializer of an OCaml `decl` tuple (component 4). -/
@[simp] def decl.init : decl → Option init
  | .mk _ _ _ i => i

instance : Inhabited stmt := ⟨.mk .Sskip ("", -1)⟩
instance : Inhabited stmt_desc := ⟨.Sskip⟩
instance : Inhabited slabel := ⟨.Sdefault⟩
instance : Inhabited decl := ⟨.mk .Storage_default default (.TVoid []) none⟩

/-- OCaml `C.fundef`: function definitions. -/
structure fundef : Type where
  fd_storage : storage
  fd_inline : Bool
  fd_name : ident
  fd_attrib : attributes
  /-- Return type. -/
  fd_ret : typ
  /-- Formal parameters. -/
  fd_params : List (ident × typ)
  /-- Variable arguments? -/
  fd_vararg : Bool
  /-- Local variables. -/
  fd_locals : List decl
  fd_body : stmt
deriving Repr, BEq, Inhabited

/-- OCaml `C.enumerator = ident * int64 * exp option`: element of an
    enumeration (tag, value, optional explicit value expression). -/
abbrev enumerator : Type := ident × Int × Option exp

/-- OCaml `C.globdecl_desc`. -/
inductive globdecl_desc : Type where
  /-- Variable declaration, function prototype. -/
  | Gdecl (d : decl)
  /-- Function definition. -/
  | Gfundef (fd : fundef)
  /-- Struct/union declaration. -/
  | Gcompositedecl (su : struct_or_union) (id : ident) (a : attributes)
  /-- Struct/union definition. -/
  | Gcompositedef (su : struct_or_union) (id : ident) (a : attributes)
      (fields : List field)
  /-- Typedef. -/
  | Gtypedef (id : ident) (ty : typ)
  /-- Enum definition. -/
  | Genumdef (id : ident) (a : attributes) (items : List enumerator)
  /-- `#pragma` directive. -/
  | Gpragma (s : String)
deriving Repr, BEq, Inhabited

/-- OCaml `C.globdecl`: a located global declaration. -/
structure globdecl : Type where
  gdesc : globdecl_desc
  gloc : location
deriving Repr, BEq, Inhabited

/-- OCaml `C.program`. -/
abbrev program : Type := List globdecl

/-- OCaml `C.builtins`: builtin types and functions. -/
structure builtins : Type where
  builtin_typedefs : List (String × typ)
  /-- `(name, (return type, argument types, vararg?))`. -/
  builtin_functions : List (String × (typ × List typ × Bool))
deriving Repr, Inhabited

end LCC.C
