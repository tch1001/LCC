/-
  Types and scopes in the Cabs semantics with objects in memory: the
  meaning of specifiers and declarators, typedefs, tags and enumeration
  constants, constant expressions, and the type of every expression. The
  rules are written from the standard and do not use Elab. Types are those
  of CompCert C, and arithmetic on them is that of `Ctyping`.
-/
import LCC.Cparser.ElabScalarSemantics
import LCC.Cparser.ObjectTemp
import LCC.Cfrontend.Ctyping

namespace LCC.Cparser.ElabProof.Objects

open Scalars (Kind machineType Words literal number character isComparison)

abbrev Ty := Ctypes.type

def int : Ty := machineType .IInt

def ok {α} : Res α → Option α
  | .ok a => some a
  | .error _ => none

/-! ## Names -/

/-- An object or function with static storage. One declared in a block is
    known by its function and by the position of its declaration there. -/
inductive Symbol where
  | file (x : String)
  | block (f : String) (i : Nat)
  deriving DecidableEq

/-- Where the object of a name is. The local objects of an activation are
    known by the positions of their declarations. -/
inductive Ref where
  | slot (i : Nat)
  | symbol (s : Symbol)
  deriving DecidableEq

/-- The qualifiers of an object that matter for its place in memory. -/
structure Quals where
  const : Bool := false
  volatile : Bool := false
  deriving DecidableEq

def Quals.or (c d : Quals) : Quals := ⟨c.const || d.const, c.volatile || d.volatile⟩

/-- The name of a declaration outside the fragment is `unknown`. It cannot
    be used. For a typedef of an enumerated type, `values` has the values of
    its constants. -/
inductive Meaning where
  | object (t : Ty) (r : Ref)
  | constant (n : Int)
  | alias (t : Ty) (c : Quals) (values : Option (List Int) := none)
  | unknown

/-- What a tag stands for. A structure or union may still be without a
    definition. An enumerated type is compatible with int. Its constants have
    the values `vs`. -/
inductive Tag where
  | composite (su : Ctypes.struct_or_union) (id : Ident)
  | enumeration (vs : List Int)

/-- The names in scope, latest first, and the layout of the structures that
    are complete. `part` is zero at file scope and the number of the function
    otherwise, whose name is `owner`. `next` counts the names and tags in the
    text of the part so far.

    With `temps`, functions can return structures: they get the address of a
    new object for the result as first argument. In the body of such a
    function `out` is the type of its result, and the first object has this
    address. -/
structure Scope where
  names : List (String × Meaning) := []
  tags : List (String × Tag) := []
  env : Ctypes.composite_env := PTree.empty _
  owner : String := ""
  part : Nat := 0
  next : Nat := 0
  temps : Bool := false
  out : Option Ty := none

def Scope.find (ρ : Scope) (x : String) : Option Meaning := ρ.names.lookup x

def Scope.enter (ρ : Scope) (x : String) (a : Meaning) : Scope :=
  { ρ with names := (x, a) :: ρ.names }

/-- The place after a text with `n` names and tags. -/
def Scope.past (ρ : Scope) (n : Nat) : Scope := { ρ with next := ρ.next + n }

/-! ## Specifiers -/

/-- The integer types among the specifiers. -/
def arithmetic (ts : List typeSpecifier) : Option Ty := do
  return machineType (← (← (ts.map .SpecType).foldlM Words.add {}).kind)

inductive Storage where
  | plain | automatic | register | static | extern | typedef
  deriving DecidableEq

/-- The parts of a specifier. -/
structure Specifier where
  storage : Storage := .plain
  quals : Quals := {}
  inline : Bool := false
  types : List typeSpecifier := []
  /-- The alignments that are asked for the declared objects or members. -/
  aligns : List expression := []

def Specifier.store (s : Specifier) (c : Storage) : Option Specifier :=
  if s.storage = .plain then some { s with storage := c } else none

/-- The alignments in an attribute, which has no other meaning for the program. -/
def aligning : attribute' → Option (List expression)
  | .GCC_ATTR as _ => do
      return (← as.mapM fun
        | .GCC_ATTR_NOARGS (.GCC_ATTR_IDENT w) =>
            if CSemantics.Objects.hint (.Attr w []) || CSemantics.Objects.aliasing (.Attr w []) then some []
            else none
        | .GCC_ATTR_ARGS (.GCC_ATTR_IDENT w) es =>
            if w = "aligned" ∨ w = "__aligned__" then if es.length = 1 then some es else none
            else if CSemantics.Objects.hint (.Attr w []) then some [] else none
        | .GCC_ATTR_NOARGS .GCC_ATTR_CONST | .GCC_ATTR_EMPTY => some []
        | _ => none).flatten
  | .ALIGNAS_ATTR [e] _ => some [e]
  | _ => none

/-- The alignments in a list of attributes. -/
def alignings (as : List attribute') : Option (List expression) := do
  return (← as.mapM aligning).flatten

/-- Attributes without a meaning for the program. -/
def isHint (a : attribute') : Bool := match aligning a with | some [] => true | _ => false

def Specifier.add (s : Specifier) : spec_elem → Option Specifier
  | .SpecStorage .AUTO => s.store .automatic
  | .SpecStorage .REGISTER => s.store .register
  | .SpecStorage .STATIC => s.store .static
  | .SpecStorage .EXTERN => s.store .extern
  | .SpecStorage .TYPEDEF => s.store .typedef
  | .SpecCV .CV_CONST => some { s with quals := s.quals.or { const := true } }
  | .SpecCV .CV_VOLATILE => some { s with quals := s.quals.or { volatile := true } }
  | .SpecCV (.CV_ATTR a) => do return { s with aligns := s.aligns ++ (← aligning a) }
  | .SpecFunction .INLINE => some { s with inline := true }
  | .SpecType t => some { s with types := s.types ++ [t] }
  | _ => none

def specifier (ss : List spec_elem) : Option Specifier := ss.foldlM Specifier.add {}

/-- The type that the words of a specifier name, with the qualifiers of a
    typedef. A tag must be known. -/
def Scope.base (ρ : Scope) : List typeSpecifier → Option (Ty × Quals)
  | [.Tvoid] => some (.Tvoid, {})
  | [.Tfloat] => some (.Tfloat .F32 Ctypes.noattr, {})
  | [.Tdouble] => some (.Tfloat .F64 Ctypes.noattr, {})
  | [.Tnamed x] =>
      match ρ.find x with
      | some (.alias t c _) => some (t, c)
      | _ => none
  | [.Tstruct_union su (some x) none []] =>
      match su, ρ.tags.lookup x with
      | .STRUCT, some (.composite .Struct id) => some (.Tstruct id Ctypes.noattr, {})
      | .UNION, some (.composite .Union id) => some (.Tunion id Ctypes.noattr, {})
      | _, _ => none
  | [.Tenum (some x) none []] =>
      match ρ.tags.lookup x with
      | some (.enumeration _) => some (int, {})
      | _ => none
  | ts => do return (← arithmetic ts, {})

/-- The values of the constants, if the words name an enumerated type. -/
def Scope.values (ρ : Scope) : List typeSpecifier → Option (List Int)
  | [.Tnamed x] =>
      match ρ.find x with
      | some (.alias _ _ vs) => vs
      | _ => none
  | [.Tenum (some x) none []] =>
      match ρ.tags.lookup x with
      | some (.enumeration vs) => some vs
      | _ => none
  | _ => none

def Specifier.type (s : Specifier) (ρ : Scope) : Option (Ty × Quals) := do
  let (t, c) ← ρ.base s.types
  return (t, c.or s.quals)

/-- The type and qualifiers that the specifiers of a parameter, a field or a
    type name give. -/
def plainType (ρ : Scope) (register : Bool) (ss : List spec_elem) : Option (Ty × Quals) := do
  let s ← specifier ss
  guard (!s.inline && s.aligns.isEmpty && (s.storage = .plain || register && s.storage = .register))
  s.type ρ

/-! ## Operators on types -/

/-- The qualifiers of a pointer. A hint after the `*`, as in
    `char *__attribute__((noinline)) f(void)`, has no meaning. -/
def pointerQuals : List cvspec → Option Quals
  | [] => some {}
  | .CV_CONST :: cs => do return (← pointerQuals cs).or { const := true }
  | .CV_VOLATILE :: cs => do return (← pointerQuals cs).or { volatile := true }
  | .CV_RESTRICT :: cs => pointerQuals cs
  | .CV_ATTR a :: cs => if isHint a then pointerQuals cs else none

/-- An array or a function as an operand is a pointer. Parameters of such a
    type are declared as pointers. -/
def decay : Ty → Ty
  | .Tarray t _ _ => .Tpointer t Ctypes.noattr
  | .Tfunction ts t cc => .Tpointer (.Tfunction ts t cc) Ctypes.noattr
  | t => t

/-- A field name as an atom, whatever structure it belongs to. -/
def field (f : String) : Ident :=
  Pos.ofNat2 (f.toList.foldl (fun n c => n * 0x110000 + c.toNat) 1)

def isPointer (t : Ty) : Bool := match decay t with | .Tpointer .. => true | _ => false
def isFunction : Ty → Bool | .Tfunction .. => true | _ => false
def isArray : Ty → Bool | .Tarray .. => true | _ => false

/-- An array without a size, `t x[]`, or of size zero. It has no elements for
    CompCert C. -/
def isUnsized : Ty → Bool | .Tarray _ n _ => decide (n ≤ 0) | _ => false

/-- A function declared without a prototype, as `t f()`. -/
def unprototyped (t : Ty) : Ty := .Tfunction [] t { cc_default with cc_unproto := true }
def isStructure : Ty → Bool | .Tstruct .. | .Tunion .. => true | _ => false

/-- The type of a function with parameters of the types `ts` and the result
    type `t`. With `temps`, one that returns a structure gets the address of
    the object for it as first argument. -/
def functionType (temps : Bool) (ts : List Ty) (t : Ty) (variadic : Bool) : Ty :=
  let hidden := temps && isStructure t
  let ts := if hidden then .Tpointer t Ctypes.noattr :: ts else ts
  let cc := if variadic then { cc_default with cc_vararg := some ts.length } else cc_default
  .Tfunction ts (if hidden then .Tvoid else t) { cc with cc_structret := hidden }

/-- The type of a call of a function of type `t`. -/
def resultType (t : Ty) : Option Ty :=
  match CSemantics.Objects.Temp.result t, Cop.classify_fun t with
  | some s, _ => some s
  | none, .fun_case_f _ r _ => some r
  | none, _ => none

/-- The value and type of a character constant (6.4.4.4). Several characters
    without a prefix are the digits of a number in base 256. -/
def charConstant : encoding → List char_code → Option (Int × Kind)
  | .EncNone, [c] => do return (← character c, .IInt)
  | .EncNone, cs => do
      guard (2 ≤ cs.length && cs.length ≤ 4 && cs.all (· < 256))
      return (Int.ofNat (cs.foldl (· * 256 + ·) 0), .IInt)
  | .EncWide, [c] => do guard (c < 2 ^ 32); return (Int.ofNat c, Machine.config.wchar_ikind)
  | .EncU16, [c] => do guard (c < 2 ^ 16); return (Int.ofNat c, .IUShort)
  | .EncU32, [c] => do guard (c < 2 ^ 32); return (Int.ofNat c, .IUInt)
  | _, _ => none

/-- A constant zero, which next to a pointer stands for the null pointer. -/
def isZero : expression → Bool
  | .CONSTANT (.CONST_INT s) => (literal s).any (·.1 == 0)
  | .CONSTANT (.CONST_CHAR enc cs) => (charConstant enc cs).any (·.1 == 0)
  | _ => false

def pointerToVoid : Ty := .Tpointer .Tvoid Ctypes.noattr

/-- The fields of a structure or union. -/
def fields (ce : Ctypes.composite_env) : Ty → Option Ctypes.members
  | .Tstruct s _ | .Tunion s _ => Ctypes.composite.co_members <$> PTree.get s ce
  | _ => none

/-- The type of a member. A bit-field has a signed type if this type has all
    its values, so that the promotions make it an int (6.3.1.1). -/
def memberType (ce : Ctypes.composite_env) (t : Ty) (f : String) : Option Ty := do
  ok (Ctypes.field_type (field f) (← fields ce t))

/-- The name of the member number `i` among those that are structures or
    unions without a name and a tag. It is no identifier. -/
def anonymous (i : Nat) : String := s!"<anon>_{i}"

/-- The members of an anonymous member count as members of the structure or
    union around it (6.7.2.1). The names on the way from the type `t` to its
    member `f`, the last one first. `n` bounds the nesting. -/
def path (ce : Ctypes.composite_env) (f : String) : Nat → Ty → Option (List String)
  | 0, _ => none
  | n+1, t => do
      let ms ← fields ce t
      if ms.any (Ctypes.name_member · == field f) then return [f]
      (List.range ms.length).findSome? fun i => do
        return (← path ce f n (← memberType ce t (anonymous i))) ++ [anonymous i]

def way (ce : Ctypes.composite_env) (t : Ty) (f : String) : Option (List String) :=
  path ce f (Ctypes.rank_type ce t + 1) t

/-- The offset of a member that is no bit-field. -/
def memberOffset (ce : Ctypes.composite_env) (t : Ty) (f : String) : Option Int := do
  let ms ← fields ce t
  let r ← match t with
    | .Tstruct .. => ok (Ctypes.field_offset ce (field f) ms)
    | _ => ok (Ctypes.union_field_offset ce (field f) ms)
  match r with
  | (d, .Full) => some d
  | _ => none

/-- The type of `e.f` or `e->f` for an expression of type `t`. -/
def accessType (ce : Ctypes.composite_env) (t : Ty) : C.unary_operator → Option Ty
  | .Odot f => memberType ce t f
  | .Oarrow f => do memberType ce (← ok (Ctyping.type_deref t)) f
  | _ => none

/-- The type after the accesses `ops`, of which the last one is the first. -/
def accessedType (ce : Ctypes.composite_env) (t : Ty) : List C.unary_operator → Option Ty
  | [] => some t
  | op :: ops => do accessType ce (← accessedType ce t ops) op

/-- The accesses that `e.f` stands for, or `e->f` with `arrow`. -/
def accesses (ce : Ctypes.composite_env) (arrow : Bool) (t : Ty) (f : String) :
    Option (List C.unary_operator) := do
  let fs ← way ce (← if arrow then ok (Ctyping.type_deref t) else some t) f
  let g ← fs.getLast?
  return fs.dropLast.map .Odot ++ [if arrow then .Oarrow g else .Odot g]

/-- The type of a string literal is an array with room for the final zero. -/
def stringType (cs : List char_code) : Ty :=
  .Tarray (machineType .IChar) (cs.length + 1) Ctypes.noattr

/-- The type of `c ? a : b` for branches of the types s and t. -/
def branchType (s t : Ty) (a b : expression) : Option Ty :=
  if isPointer s && isZero b then some (decay s)
  else if isPointer t && isZero a then some (decay t)
  else ok (Ctyping.type_conditional s t)

/-- The value and type of a floating constant. `real` rounds its digits. A
    long double is not supported. -/
def floating (f : floatInfo) : Option (Ty × Val) := do
  let c : C.float_cst := ⟨f.isHex_FI, f.integer_FI.getD "0", f.fraction_FI.getD "0",
    f.exponent_FI.getD "0"⟩
  match f.suffix_FI with
  | none => return (.Tfloat .F64 Ctypes.noattr, ← CSemantics.Objects.real c .FDouble)
  | some "f" | some "F" => return (.Tfloat .F32 Ctypes.noattr, ← CSemantics.Objects.real c .FFloat)
  | _ => none

/-- The number that a value of an integer type stands for. -/
def integer : Ty × Val → Option Int
  | (.Tint _ .Unsigned _, .Vint n) => some (I32.unsigned n)
  | (.Tint _ .Signed _, .Vint n) => some (I32.signed n)
  | (.Tlong .Unsigned _, .Vlong n) => some (I64.unsigned n)
  | (.Tlong .Signed _, .Vlong n) => some (I64.signed n)
  | _ => none

/-- A constant of type `size_t`. -/
def size (n : Int) : Ty × Val := (Ctyping.size_t, Vptrofs (POfs.repr n))

/-- The type of the characters of an array, and their number. -/
def charArray : Ty → Option (Ty × Nat)
  | .Tarray (.Tint .I8 s a) n _ => some (.Tint .I8 s a, n.toNat)
  | _ => none

/-- A string literal for an array of characters. -/
def stringFor (t : Ty) : expression → Option (List char_code)
  | .CONSTANT (.CONST_STRING .EncNone cs) => do let _ ← charArray t; return cs
  | _ => none

/-- The operand of sizeof and _Alignof must have a complete object type. -/
def sized (ce : Ctypes.composite_env) (t : Option Ty) : Option Ty :=
  t.filter fun t => Ctypes.complete_type ce t && !isUnsized t

/-! ## Generic selections

Different types of C can be the same type of CompCert C: char and signed
char, long and long long, int and an enumerated type, or pointers to
differently qualified types. A selection between them is not supported. -/

def kinds : List Kind :=
  [.IBool, .IChar, .ISChar, .IUChar, .IShort, .IUShort, .IInt, .IUInt, .ILong, .IULong,
    .ILongLong, .IULongLong]

/-- A type name with the words `ts` and the qualifiers `c`, whose type in
    CompCert C is that of the value, `t`, is known to have this type in C. -/
def sameType (ts : List typeSpecifier) (c : Quals) (t : Ty) : Bool :=
  decide (c = {}) && match t with
    | .Tint .. | .Tlong .. =>
        (kinds.filter (machineType · = t)).length == 1 && (decide (t ≠ int) || (arithmetic ts).isSome)
    | .Tfloat .. | .Tstruct .. | .Tunion .. => true
    | _ => false

/-- The association that a generic selection takes (6.5.1.1): the only one
    whose type is that of the value, or else the default. `ms` says which types
    are that of the value. -/
def choice (ms : List (Option Bool)) : Option Nat :=
  match ms.count (some true), ms.count none with
  | 0, 1 => ms.idxOf? none
  | 1, 0 | 1, 1 => ms.idxOf? (some true)
  | _, _ => none

/-- The expression of the association. -/
def chosen {α} (ms : List (Option Bool)) (as : List (α × expression)) : Option expression := do
  return (← as[← choice ms]?).2

theorem chosen_size {α} [SizeOf α] {ms} {as : List (α × expression)} {e}
    (h : chosen ms as = some e) : sizeOf e < sizeOf as := by
  simp only [chosen, bind, Option.bind_eq_some_iff] at h
  obtain ⟨i, _, ⟨x, e'⟩, hi, h⟩ := h
  cases h
  have := List.sizeOf_lt_of_mem (List.mem_of_getElem? hi)
  change sizeOf e' < _
  simp only [Prod.mk.sizeOf_spec] at this
  omega

/-! ## Declarators, constant expressions and types of expressions

A declarator can contain a constant expression as the size of an array, and
an expression can contain a type name. -/

mutual
/-- The type of a declarator around the type `t` with the qualifiers `c`. An
    outermost array without a size gets the size `n`. A pointer can also point
    to an array without a size. -/
def declared (ρ : Scope) (n : Option Int) (t : Ty) (c : Quals) :
    decl_type → Option (Ty × Quals)
  | .JUSTBASE => some (t, c)
  | .PTR cs d => do declared ρ n (.Tpointer t Ctypes.noattr) (← pointerQuals cs) d
  | .ARRAY .JUSTBASE [] false none => do return (.Tarray t (← n) Ctypes.noattr, c)
  | .ARRAY (.PTR cs d) [] false none => do
      declared ρ n (.Tpointer (.Tarray t 0 Ctypes.noattr) Ctypes.noattr) (← pointerQuals cs) d
  | .ARRAY d [] false (some e) => do
      let n' ← integer (← constant ρ e)
      -- An array of size zero is an extension of GNU C that CompCert C has. It is
      -- treated as one without a size: it has no elements and no `sizeof`.
      guard (0 ≤ n')
      declared ρ n (.Tarray t n' Ctypes.noattr) c d
  | .PROTO d (ps, variadic) => do
      let ps ← parameters ρ ps
      declared ρ n (functionType ρ.temps (ps.map Prod.snd) t variadic) {} d
  | .PROTO_OLD d [] => do
      guard (!isStructure t)
      declared ρ n (unprototyped t) {} d
  | _ => none
termination_by d => (sizeOf d, 0)
decreasing_by all_goals (simp_wf <;> omega)

/-- The names and types of parameters. The names may be
    omitted in a prototype. -/
def parameters (ρ : Scope) (ps : List parameter) : Option (List (Option String × Ty)) :=
  match ps with
  | [] => none
  | [.PARAM [.SpecType .Tvoid] none .JUSTBASE [] _] => some []
  | [p] => do return [← param ρ p]
  | p :: ps => do return (← param ρ p) :: (← parameters ρ ps)
termination_by (sizeOf ps, 0)
decreasing_by all_goals (simp_wf <;> omega)

def param (ρ : Scope) (p : parameter) : Option (Option String × Ty) :=
  match p with
  | .PARAM ss x d as _ => do
      guard (as.all isHint)
      let (t, c) ← plainType ρ true ss
      let (t, _) ← declared ρ (some 0) t c d
      return (x, decay t)
termination_by (sizeOf p, 0)
decreasing_by all_goals (simp_wf <;> omega)

/-- The type that a type name stands for. -/
def typeName (ρ : Scope) (n : List spec_elem × decl_type) : Option Ty :=
  match n with
  | (ss, d) => do
      let (t, c) ← plainType ρ false ss
      return (← declared ρ none t c d).1
termination_by (sizeOf n, 0)
decreasing_by all_goals (simp_wf <;> omega)

/-- A constant expression, with its type. -/
def constant (ρ : Scope) : expression → Option (Ty × Val)
  | .CONSTANT (.CONST_INT s) => do
      let (n, k) ← literal s
      return (machineType k, number k n)
  | .CONSTANT (.CONST_CHAR enc cs) => do
      let (n, k) ← charConstant enc cs
      return (machineType k, number k n)
  | .CONSTANT (.CONST_FLOAT f) => floating f
  | .VARIABLE x =>
      match ρ.find x with
      | some (.constant n) => some (int, number .IInt n)
      | _ => none
  | .EXPR_SIZEOF a => do return size (Ctypes.sizeof ρ.env (← sized ρ.env (typeOf ρ.env ρ a)))
  | .TYPE_SIZEOF n => do return size (Ctypes.sizeof ρ.env (← sized ρ.env (typeName ρ n)))
  | .ALIGNOF n => do return size (Ctypes.alignof ρ.env (← sized ρ.env (typeName ρ n)))
  | .BUILTIN_OFFSETOF n ws => do return size (← offsetIn ρ (← sized ρ.env (typeName ρ n)) ws)
  | .UNARY op a =>
      match Scalars.unary op with
      | .value u => do
          let (t, v) ← constant ρ a
          return (← ok (Ctyping.type_unop u t), ← Cop.sem_unary_operation u v t Mem.empty)
      | .plus => do
          let (t, v) ← constant ρ a
          return (Ctypes.typeconv t, v)
      | _ => none
  | .BINARY op a b => do
      let (t, v) ← constant ρ a
      let (s, w) ← constant ρ b
      match Scalars.binary op with
      | .value u =>
          return (← if isComparison u then some int else ok (Ctyping.type_binop u t s),
            ← Cop.sem_binary_operation (PTree.empty _) u v t w s Mem.empty)
      | .both => return (int, Val.of_bool ((← Cop.bool_val v t Mem.empty) && (← Cop.bool_val w s Mem.empty)))
      | .either =>
          return (int, Val.of_bool ((← Cop.bool_val v t Mem.empty) || (← Cop.bool_val w s Mem.empty)))
      | _ => none
  | .QUESTION c a b => do
      let (q, x) ← constant ρ c
      let (t, v) ← constant ρ a
      let (s, w) ← constant ρ b
      let u ← ok (Ctyping.type_conditional t s)
      let r ← if ← Cop.bool_val x q Mem.empty then Cop.sem_cast v t u Mem.empty
        else Cop.sem_cast w s u Mem.empty
      return (u, r)
  | .CAST n (.SINGLE_INIT a) => do
      let t ← typeName ρ n
      let (s, v) ← constant ρ a
      return (t, ← Cop.sem_cast v s t Mem.empty)
  | _ => none
termination_by e => (sizeOf e, 0)
decreasing_by all_goals (simp_wf <;> omega)

/-- The offset of the part that the designators of `offsetof` select. -/
def offsetIn (ρ : Scope) (t : Ty) (ws : List initwhat) : Option Int :=
  match ws with
  | [] => some 0
  | .INFIELD_INIT f :: ws => do
      let (u, n) ← (← way ρ.env t f).foldrM (init := (t, 0)) fun g (u, n) => do
        return (← memberType ρ.env u g, n + (← memberOffset ρ.env u g))
      return n + (← offsetIn ρ u ws)
  | .ATINDEX_INIT e :: ws => do
      let .Tarray u _ _ := t | none
      let i ← integer (← constant ρ e)
      return i * Ctypes.sizeof ρ.env u + (← offsetIn ρ u ws)
termination_by (sizeOf ws, 0)
decreasing_by all_goals (simp_wf <;> omega)

/-- The type of an expression, before an array or function becomes a
    pointer. C fixes it without evaluation. -/
def typeOf (ce : Ctypes.composite_env) (ρ : Scope) : expression → Option Ty
  | .CONSTANT (.CONST_INT s) => do return machineType (← literal s).2
  | .CONSTANT (.CONST_CHAR enc cs) => do return machineType (← charConstant enc cs).2
  | .CONSTANT (.CONST_FLOAT f) => do return (← floating f).1
  | .CONSTANT (.CONST_STRING .EncNone cs) => some (stringType cs)
  | .VARIABLE x =>
      match ρ.find x with
      | some (.object t _) => some t
      | some (.constant _) => some int
      | _ => none
  | .EXPR_SIZEOF _ | .TYPE_SIZEOF _ | .ALIGNOF _ | .BUILTIN_OFFSETOF .. => some Ctyping.size_t
  | .UNARY op a => do
      let t ← typeOf ce ρ a
      match op with
      | .MEMOF => ok (Ctyping.type_deref t)
      | .ADDROF => if isUnsized t then none else some (.Tpointer t Ctypes.noattr)
      | op =>
          match Scalars.unary op with
          | .value u => ok (Ctyping.type_unop u t)
          | .plus => some (Ctypes.typeconv t)
          | .step _ _ => some t
          | .none => none
  | .BINARY op a b => do
      let s ← typeOf ce ρ a
      let t ← typeOf ce ρ b
      match Scalars.binary op with
      | .value u => if isComparison u then some int else ok (Ctyping.type_binop u s t)
      | .comma => some (decay t)
      | .both | .either => some int
      | .assign | .update _ => some s
  | .INDEX a b => do
      ok (Ctyping.type_deref (← ok (Ctyping.type_binop .Oadd (← typeOf ce ρ a) (← typeOf ce ρ b))))
  | .MEMBEROF a f => do
      let t ← typeOf ce ρ a
      accessedType ce t (← accesses ce false t f)
  | .MEMBEROFPTR a f => do
      let t ← typeOf ce ρ a
      accessedType ce t (← accesses ce true t f)
  | .QUESTION _ a b => do branchType (← typeOf ce ρ a) (← typeOf ce ρ b) a b
  | .CAST n (.SINGLE_INIT _) => typeName ρ n
  | .CAST (ss, d) (.COMPOUND_INIT is) => do
      let (t, c) ← plainType ρ false ss
      let (u, _) ← declared ρ (some 0) t c d
      return (← declared ρ (elementCount ce ρ u is) t c d).1
  | .CALL f _ => do resultType (← typeOf ce ρ f)
  | .GENERIC a as => do
      match _h : chosen (← associations ρ (decay (← typeOf ce ρ a)) as) as with
      | some e => typeOf ce ρ e
      | none => none
  | _ => none
termination_by e => (sizeOf e, 0)
decreasing_by all_goals (try have := chosen_size _h); (simp_wf <;> omega)

/-- For each association of a generic selection, is its type that of the
    value, `t`? The default has none. -/
def associations (ρ : Scope) (t : Ty)
    (as : List (Option (List spec_elem × decl_type) × expression)) : Option (List (Option Bool)) :=
  match as with
  | [] => some []
  | (none, _) :: as => do return none :: (← associations ρ t as)
  | (some (ss, d), _) :: as => do
      let (u, c) ← plainType ρ false ss
      let (u, c) ← declared ρ none u c d
      guard (decide (u ≠ t) || sameType (← specifier ss).types c t)
      return some (decide (u = t)) :: (← associations ρ t as)
termination_by (sizeOf as, 0)
decreasing_by all_goals (simp_wf <;> omega)

/-- The number of elements that a compound literal gives to an array `t`
    without a size. -/
def elementCount (ce : Ctypes.composite_env) (ρ : Scope) (t : Ty)
    (is : List (List initwhat × init_expression)) : Option Int :=
  match is with
  | [([], .SINGLE_INIT e)] =>
      match stringFor t e with
      | some cs => some (cs.length + 1)
      | none => elementsOf ce ρ t [([], .SINGLE_INIT e)]
  | [] => none
  | is => elementsOf ce ρ t is
termination_by (sizeOf is, 1)
decreasing_by all_goals (simp_wf <;> omega)

/-- Each element must have an initializer of its own, without a designator. -/
def elementsOf (ce : Ctypes.composite_env) (ρ : Scope) (t : Ty)
    (is : List (List initwhat × init_expression)) : Option Int :=
  match is with
  | [] => some 0
  | ([], .COMPOUND_INIT _) :: is => do return (← elementsOf ce ρ t is) + 1
  | ([], .SINGLE_INIT e) :: is => do
      let .Tarray u _ _ := t | none
      guard ((stringFor u e).isSome || !(isArray u || isStructure u) || typeOf ce ρ e == some u)
      return (← elementsOf ce ρ t is) + 1
  | _ => none
termination_by (sizeOf is, 0)
decreasing_by all_goals (simp_wf <;> omega)
end

/-- The expression that a generic selection stands for. The first operand is
    not evaluated. -/
def selection (ce : Ctypes.composite_env) (ρ : Scope) (a : expression)
    (as : List (Option (List spec_elem × decl_type) × expression)) : Option expression := do
  chosen (← associations ρ (decay (← typeOf ce ρ a)) as) as

theorem selection_size {ce ρ a as e} (h : selection ce ρ a as = some e) : sizeOf e < sizeOf as := by
  simp only [selection, bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, _, _, _, h⟩ := h
  exact chosen_size h

theorem typeOf_generic {ce ρ a as e} (h : selection ce ρ a as = some e) :
    typeOf ce ρ (.GENERIC a as) = typeOf ce ρ e := by
  simp only [selection, bind, Option.bind_eq_some_iff] at h
  obtain ⟨t, ht, ms, hm, h⟩ := h
  rw [typeOf, ht]
  simp only [bind, Option.bind_some, hm]
  split
  · rename_i h'; cases h.symm.trans h'; rfl
  · rename_i h'; cases h.symm.trans h'

/-- The condition of a static assertion holds. -/
def asserted (ρ : Scope) (e : expression) : Bool := ((constant ρ e).bind integer).any (· ≠ 0)

/-- The strictest of some alignments, as a power of two. Zero has no effect (6.7.5). -/
def Scope.alignment (ρ : Scope) (es : List expression) : Option (Option Nat) := do
  let ns ← es.mapM fun e => (constant ρ e).bind integer
  guard (ns.all fun n => decide (0 ≤ n) && (n = 0 || 2 ^ Nat.log2 n.toNat == n.toNat))
  let n := ns.foldl max 0
  return if n = 0 then none else some (Nat.log2 n.toNat)

/-- A type with the alignment that is asked for. -/
def Scope.aligned (ρ : Scope) (es : List expression) (t : Ty) : Option Ty := do
  match ← ρ.alignment es with
  | none => some t
  | some n => some (Ctypes.change_attributes ({ · with attr_alignas := some n }) t)

/-! ## Definitions of tags and enumeration constants -/

/-- An atom for a tag, from its place in the text of a part of the unit. -/
def tagAtom (part next : Nat) : Ident :=
  Pos.ofNat2 ((part + next) * (part + next + 1) / 2 + next + 1)

/-- The composite type of two declarations of one object or function
    (6.2.7): the size of an array and the prototype of a function can come
    from either of them. -/
def composed (t u : Ty) : Option Ty :=
  if t = u then some t else match t, u with
  | .Tarray a m _, .Tarray b n _ =>
      if a = b ∧ m ≤ 0 then some u else if a = b ∧ n ≤ 0 then some t else none
  | .Tfunction _ r cc, .Tfunction _ s dd =>
      if r ≠ s ∨ cc.cc_vararg.isSome ∨ dd.cc_vararg.isSome then none
      else if cc.cc_unproto then some u else if dd.cc_unproto then some t else none
  | _, _ => none

/-- At file scope a repeated declaration of an object or function must have a
    compatible type, and another repeated name is an error. In a block the new
    name hides the old one. -/
def Scope.declare (ρ : Scope) (x : String) (a : Meaning) : Option Scope :=
  match ρ.part, ρ.find x, a with
  | 0, some .unknown, _ | 0, _, .unknown => some (ρ.enter x a)
  | 0, some (.object t _), .object u r => do
      let v ← composed t u
      return if v = t then ρ else ρ.enter x (.object v r)
  | 0, some _, _ => none
  | _, _, _ => some (ρ.enter x a)

/-- The constants of an enumeration, counted from `n`, and their values. -/
def enumerators (ρ : Scope) (n : Int) :
    List ((String × Option expression) × loc) → Option (Scope × List Int)
  | [] => some (ρ, [])
  | ((x, e), _) :: is => do
      let n ← match e with
        | none => some n
        | some e => integer (← constant ρ e)
      let (ρ, vs) ← enumerators (← ρ.declare x (.constant n)) (n + 1) is
      return (ρ, n :: vs)

def structKind : structOrUnion → Ctypes.struct_or_union
  | .STRUCT => .Struct
  | .UNION => .Union

/-- The scope in which the tag `x` of a structure is defined, with its atom.
    At file scope a tag can be used before its definition. In a block a new
    tag hides a complete one. -/
def Scope.tagFor (ρ : Scope) (su : Ctypes.struct_or_union) (x : String) : Option (Scope × Ident) :=
  let id := tagAtom ρ.part ρ.next
  let fresh := ({ ρ with tags := (x, .composite su id) :: ρ.tags }, id)
  match ρ.tags.lookup x with
  | none => some fresh
  | some (.composite su' id') =>
      if (PTree.get id' ρ.env).isNone then
        if ρ.part = 0 ∧ su = su' then some (ρ, id') else none
      else if ρ.part = 0 then none else some fresh
  | some (.enumeration _) => if ρ.part = 0 then none else some fresh

/-- A specifier that defines a structure or union without a tag. -/
def isUntagged (ss : List spec_elem) : Bool := ss.any fun
  | .SpecType (.Tstruct_union _ none (some _) _) => true
  | _ => false

/-- The atom of an unnamed member until it gets its number. -/
def unnamed : Ident := field ""

/-- Number the anonymous members from `i` on. -/
def numberMembers (i : Nat) : Ctypes.members → Ctypes.members
  | [] => []
  | .Member_plain x t :: ms =>
      if x = unnamed then .Member_plain (field (anonymous i)) t :: numberMembers (i + 1) ms
      else .Member_plain x t :: numberMembers i ms
  | m :: ms => m :: numberMembers i ms

/-- A bit-field with the width `e` and the declared type `t` (6.7.2.1). For
    an enumerated type with the constants `vs` the sign is up to the
    implementation: unsigned if this gives all of them. One without a name
    only takes room. -/
def bitField (ρ : Scope) (x : Option String) (t : Ty) (vs : Option (List Int)) (e : expression) :
    Option Ctypes.member := do
  let .Tint sz sg _ := t | none
  let w ← integer (← constant ρ e)
  guard (if x.isSome then 0 < w else 0 ≤ w)
  guard (w ≤ Ctypes.bitsize_intsize sz)
  let sg := match vs with
    | some vs => if vs.all fun v => decide (0 ≤ v) && decide (v < 2 ^ w.toNat) then .Unsigned else .Signed
    | none => sg
  return .Member_bitfield (field (x.getD "")) sz sg Ctypes.noattr w x.isNone

/-- The fields that a list of declarators declares. `vs` has the constants of
    the type if it is an enumerated one. An array can have no size (see
    `laidOut`). `es` has the alignments of all of them. -/
def fieldNames (ρ : Scope) (t : Ty) (c : Quals) (vs : Option (List Int)) (es : List expression) :
    List (Option name × Option expression) → Option Ctypes.members
  | [] => some []
  | (some (.Name x d as _), none) :: ns => do
      let (u, _) ← declared ρ (some 0) t c d
      let u ← ρ.aligned (es ++ (← alignings as)) u
      return .Member_plain (field x) u :: (← fieldNames ρ t c vs es ns)
  | (some (.Name x .JUSTBASE [] _), some e) :: ns => do
      guard es.isEmpty
      return (← bitField ρ x t vs e) :: (← fieldNames ρ t c vs es ns)
  | (none, some e) :: ns => do
      guard es.isEmpty
      return (← bitField ρ none t vs e) :: (← fieldNames ρ t c vs es ns)
  | _ => none

/-- Only the last member of a structure can be an array without a size, and
    not the only one (6.7.2.1). -/
def laidOut (su : Ctypes.struct_or_union) (ms : Ctypes.members) : Bool :=
  let sized := fun m => !isUnsized (Ctypes.type_member m)
  ms.dropLast.all sized && (ms.all sized || decide (su = .Struct) && 1 < ms.length)

abbrev Defs := List Ctypes.composite_definition

mutual
/-- Enter the tags of a specifier into the scope. A specifier that defines a
    tag is replaced by one that names it. Without a tag it gets a name that no
    identifier has. -/
def define (ρ : Scope) (s : spec_elem) : Option (Scope × Defs × spec_elem) :=
  match s with
  | .SpecType (.Tstruct_union su x fs as) => do
      let x := x.getD s!"#{ρ.next}"
      let s := .SpecType (.Tstruct_union su (some x) none [])
      match fs with
      | none =>
          guard as.isEmpty
          if (ρ.tags.lookup x).isSome then return (ρ.past 1, [], s)
          return ((← ρ.tagFor (structKind su) x).1.past 1, [], s)
      | some gs => do
          let (σ, id) ← ρ.tagFor (structKind su) x
          let (σ, ds, ms) ← defineFields (σ.past 1) gs
          guard (laidOut (structKind su) ms)
          let a ← σ.alignment (← alignings as)
          let d := .Composite id (structKind su) (numberMembers 0 ms) { Ctypes.noattr with attr_alignas := a }
          return ({ σ with env := ← ok (Ctypes.add_composite_definitions σ.env [d]) }, ds ++ [d], s)
  | .SpecType (.Tenum x (some is) []) => do
      let (σ, vs) ← enumerators ρ 0 is
      let x := x.getD s!"#enum{ρ.tags.length}"
      guard (ρ.part ≠ 0 ∨ (ρ.tags.lookup x).isNone)
      return ({ σ with tags := (x, .enumeration vs) :: σ.tags }, [], .SpecType (.Tenum (some x) none []))
  | s => some (ρ, [], s)
termination_by sizeOf s
decreasing_by all_goals (simp_wf <;> omega)

def defineAll (ρ : Scope) (ss : List spec_elem) : Option (Scope × Defs × List spec_elem) :=
  match ss with
  | [] => some (ρ, [], [])
  | s :: ss => do
      let (ρ, ds, s) ← define ρ s
      let (ρ, es, ss) ← defineAll ρ ss
      return (ρ, ds ++ es, s :: ss)
termination_by sizeOf ss
decreasing_by all_goals (simp_wf <;> omega)

def defineFields (ρ : Scope) (gs : List field_group) : Option (Scope × Defs × Ctypes.members) :=
  match gs with
  | [] => some (ρ, [], [])
  | .Field_group ss' ns _ :: gs => do
      let (ρ, ds, ss) ← defineAll ρ ss'
      let s ← specifier ss
      guard (!s.inline && s.storage = .plain)
      let (t, c) ← s.type ρ
      let ms ← match ns with
        | [(none, none)] => if isUntagged ss' && s.aligns.isEmpty then some [.Member_plain unnamed t] else none
        | ns => fieldNames ρ t c (ρ.values s.types) s.aligns ns
      let (ρ, es, ms') ← defineFields ρ gs
      return (ρ, ds ++ es, ms ++ ms')
  | _ => none
termination_by sizeOf gs
decreasing_by all_goals (simp_wf <;> omega)
end

/-- An attribute in GCC's notation among the specifiers. -/
def gccAttribute : spec_elem → Option attribute'
  | .SpecCV (.CV_ATTR (.GCC_ATTR l loc)) => some (.GCC_ATTR l loc)
  | _ => none

/-- The specifiers of a declaration that defines a structure or a union, with
    the attributes in GCC's notation that follow the closing brace moved into
    the definition: `struct s { … } __attribute__((aligned(16))) x;` asks the
    alignment for the type and not for `x`. CompCert C gives every such
    alignment of the specifiers to the type that they define
    (`get_definition_attrs` in `cparser/Elab.ml`), GCC only those that follow
    the brace. A text where the two differ, with such an alignment elsewhere
    among the specifiers, has no meaning here. `_Alignas` stays with the
    declared objects. -/
def gather (ss : List spec_elem) : Option (List spec_elem) :=
  let plain := fun s => match gccAttribute s with | some a => isHint a | none => true
  match ss.span fun | .SpecType (.Tstruct_union _ _ (some _) _) => false | _ => true with
  | (before, .SpecType (.Tstruct_union su x (some gs) as) :: after) =>
      let rest := after.dropWhile fun s => (gccAttribute s).isSome
      if (before ++ rest).all plain then
        let follow := (after.takeWhile fun s => (gccAttribute s).isSome).filterMap gccAttribute
        some (before ++ .SpecType (.Tstruct_union su x (some gs) (as ++ follow)) :: rest)
      else none
  | _ => some ss

/-- The tags of the specifiers of a declaration (see `gather`). -/
def defineSpecifiers (ρ : Scope) (ss : List spec_elem) : Option (Scope × Defs × List spec_elem) := do
  defineAll ρ (← gather ss)

/-! ## The size of a text

Every declared name and every structure or union specifier counts. -/

mutual
def specWidth : List spec_elem → Nat
  | [] => 0
  | .SpecType (.Tstruct_union _ _ (some gs) _) :: ss => 1 + fieldWidth gs + specWidth ss
  | .SpecType (.Tstruct_union ..) :: ss => 1 + specWidth ss
  | _ :: ss => specWidth ss
termination_by ss => sizeOf ss
decreasing_by all_goals (simp_wf <;> omega)

def fieldWidth : List field_group → Nat
  | [] => 0
  | .Field_group ss _ _ :: gs => specWidth ss + fieldWidth gs
  | _ :: gs => fieldWidth gs
termination_by gs => sizeOf gs
decreasing_by all_goals (simp_wf <;> omega)
end

def width : definition → Nat
  | .DECDEF (ss, ns) _ => specWidth ss + ns.length
  | _ => 0

mutual
/-- The names and tags declared in a statement. -/
def extent : statement → Nat
  | .DEFINITION d => width d
  | .LABEL _ s _ | .CASE _ s _ | .DEFAULT s _ | .WHILE _ s _ | .DOWHILE _ s _
  | .SWITCH _ s _ | .If _ s none _ => extent s
  | .If _ a (some b) _ => extent a + extent b
  | .FOR (some (.FC_DECL d)) _ _ s _ => width d + extent s
  | .FOR _ _ _ s _ => extent s
  | .BLOCK ss _ => extentList ss
  | _ => 0
termination_by s => sizeOf s
decreasing_by all_goals (simp_wf <;> omega)

def extentList : List statement → Nat
  | [] => 0
  | s :: ss => extent s + extentList ss
termination_by ss => sizeOf ss
decreasing_by all_goals (simp_wf <;> omega)
end

end LCC.Cparser.ElabProof.Objects
