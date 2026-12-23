/-
  Types and scopes in the Cabs semantics with objects in memory: the
  meaning of specifiers and declarators, file-scope typedefs, tags and
  enumeration constants, constant expressions, and the type of every
  expression. The rules are written from the standard and do not use Elab.
  Types are those of CompCert C, and arithmetic on them is that of
  `Ctyping`.
-/
import LCC.Cparser.ElabScalarSemantics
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

inductive Meaning where
  | object (t : Ty) (r : Ref)
  | constant (n : Int)
  | alias (t : Ty) (const : Bool)

/-- What a tag stands for. An enumerated type is compatible with int. -/
inductive Tag where
  | composite (su : Ctypes.struct_or_union) (id : Ident)
  | enumeration

/-- The names in scope, latest first, and the number of variables declared
    in the text of the function so far. -/
structure Scope where
  names : List (String × Meaning) := []
  tags : List (String × Tag) := []
  next : Nat := 0

def Scope.find (ρ : Scope) (x : String) : Option Meaning := ρ.names.lookup x

def Scope.enter (ρ : Scope) (x : String) (a : Meaning) : Scope :=
  { ρ with names := (x, a) :: ρ.names }

/-- The place after a statement whose text declares `n` variables. -/
def Scope.past (ρ : Scope) (n : Nat) : Scope := { ρ with next := ρ.next + n }

/-! ## Constant expressions -/

/-- The integer types among the specifiers. -/
def arithmetic (ts : List typeSpecifier) : Option Ty := do
  return machineType (← (← (ts.map .SpecType).foldlM Words.add {}).kind)

/-- The words of a specifier that has nothing else. -/
def words : List spec_elem → Option (List typeSpecifier)
  | [] => some []
  | .SpecType t :: ss => (t :: ·) <$> words ss
  | _ => none

/-- An integer constant expression, with its type. Casts to typedef names
    and sizeof are not supported here. -/
def constant (ρ : Scope) : expression → Option (Ty × Val)
  | .CONSTANT (.CONST_INT s) => do
      let (n, k) ← literal s
      return (machineType k, number k n)
  | .CONSTANT (.CONST_CHAR .EncNone [c]) => do return (int, number .IInt (← character c))
  | .VARIABLE x =>
      match ρ.find x with
      | some (.constant n) => some (int, number .IInt n)
      | _ => none
  | .UNARY op a =>
      match Scalars.unary op with
      | .value u => do
          let (t, v) ← constant ρ a
          return (← ok (Ctyping.type_unop u t), ← Cop.sem_unary_operation u v t Mem.empty)
      | .plus => do
          let (t, v) ← constant ρ a
          return (Ctypes.typeconv t, v)
      | _ => none
  | .BINARY op a b =>
      match Scalars.binary op with
      | .value u => do
          let (t, v) ← constant ρ a
          let (s, w) ← constant ρ b
          return (← ok (Ctyping.type_binop u t s),
            ← Cop.sem_binary_operation (PTree.empty _) u v t w s Mem.empty)
      | _ => none
  | .CAST (ss, .JUSTBASE) (.SINGLE_INIT a) => do
      let t ← arithmetic (← words ss)
      let (s, v) ← constant ρ a
      return (t, ← Cop.sem_cast v s t Mem.empty)
  | _ => none

/-- The number that a value of an integer type stands for. -/
def integer : Ty × Val → Option Int
  | (.Tint _ .Unsigned _, .Vint n) => some (I32.unsigned n)
  | (.Tint _ .Signed _, .Vint n) => some (I32.signed n)
  | (.Tlong .Unsigned _, .Vlong n) => some (I64.unsigned n)
  | (.Tlong .Signed _, .Vlong n) => some (I64.signed n)
  | _ => none

def size (ρ : Scope) (e : expression) : Option Int := do
  let n ← integer (← constant ρ e)
  guard (0 < n)
  return n

/-! ## Specifiers -/

inductive Storage where
  | plain | static | extern | typedef
  deriving DecidableEq

/-- The parts of a specifier. Volatile, inline, auto and register are not
    supported. -/
structure Specifier where
  storage : Storage := .plain
  const : Bool := false
  types : List typeSpecifier := []

def Specifier.store (s : Specifier) (c : Storage) : Option Specifier :=
  if s.storage = .plain then some { s with storage := c } else none

def Specifier.add (s : Specifier) : spec_elem → Option Specifier
  | .SpecStorage .STATIC => s.store .static
  | .SpecStorage .EXTERN => s.store .extern
  | .SpecStorage .TYPEDEF => s.store .typedef
  | .SpecCV .CV_CONST => some { s with const := true }
  | .SpecType t => some { s with types := s.types ++ [t] }
  | _ => none

def specifier (ss : List spec_elem) : Option Specifier := ss.foldlM Specifier.add {}

/-- The type that the words of a specifier name, and whether it is
    constant. A tag must have been defined before. -/
def Scope.base (ρ : Scope) : List typeSpecifier → Option (Ty × Bool)
  | [.Tvoid] => some (.Tvoid, false)
  | [.Tnamed x] =>
      match ρ.find x with
      | some (.alias t c) => some (t, c)
      | _ => none
  | [.Tstruct_union su (some x) none []] =>
      match su, ρ.tags.lookup x with
      | .STRUCT, some (.composite .Struct id) => some (.Tstruct id Ctypes.noattr, false)
      | .UNION, some (.composite .Union id) => some (.Tunion id Ctypes.noattr, false)
      | _, _ => none
  | [.Tenum (some x) none []] =>
      match ρ.tags.lookup x with
      | some .enumeration => some (int, false)
      | _ => none
  | ts => do return (← arithmetic ts, false)

def Specifier.type (s : Specifier) (ρ : Scope) : Option (Ty × Bool) := do
  let (t, c) ← ρ.base s.types
  return (t, c || s.const)

/-! ## Declarators -/

/-- Const and restrict on a pointer. The result says whether the pointer is
    constant. -/
def pointerConst : List cvspec → Option Bool
  | [] => some false
  | .CV_CONST :: cs => do let _ ← pointerConst cs; return true
  | .CV_RESTRICT :: cs => pointerConst cs
  | _ => none

/-- The type of a parameter that is declared as an array or function. -/
def adjust : Ty → Ty
  | .Tarray t _ _ => .Tpointer t Ctypes.noattr
  | .Tfunction ts t cc => .Tpointer (.Tfunction ts t cc) Ctypes.noattr
  | t => t

mutual
/-- The type of a declarator around the type `t`, which is constant if `c`
    is true. An outermost array without a size gets the size `n`. -/
def declared (ρ : Scope) (n : Option Int) (t : Ty) (c : Bool) : decl_type → Option (Ty × Bool)
  | .JUSTBASE => some (t, c)
  | .PTR cs d => do declared ρ n (.Tpointer t Ctypes.noattr) (← pointerConst cs) d
  | .ARRAY .JUSTBASE [] false none => do return (.Tarray t (← n) Ctypes.noattr, c)
  | .ARRAY d [] false (some e) => do declared ρ n (.Tarray t (← size ρ e) Ctypes.noattr) c d
  | .PROTO d (ps, false) => do
      let ps ← parameters ρ ps
      declared ρ n (.Tfunction (ps.map Prod.snd) t cc_default) false d
  | _ => none
termination_by d => sizeOf d
decreasing_by all_goals simp_wf; omega

/-- The names and the adjusted types of parameters. The names may be
    omitted in a prototype. -/
def parameters (ρ : Scope) (ps : List parameter) : Option (List (Option String × Ty)) :=
  match ps with
  | [] => none
  | [.PARAM [.SpecType .Tvoid] none .JUSTBASE [] _] => some []
  | [p] => do return [← param ρ p]
  | p :: ps => do return (← param ρ p) :: (← parameters ρ ps)
termination_by sizeOf ps
decreasing_by all_goals simp_wf; omega

def param (ρ : Scope) (p : parameter) : Option (Option String × Ty) :=
  match p with
  | .PARAM ss x d [] _ => do
      let s ← specifier ss
      guard (s.storage = .plain)
      let (t, c) ← s.type ρ
      let (t, _) ← declared ρ (some 0) t c d
      return (x, adjust t)
  | _ => none
termination_by sizeOf p
decreasing_by all_goals simp_wf; omega
end

/-- The type that a type name stands for. -/
def typeName (ρ : Scope) (n : List spec_elem × decl_type) : Option Ty := do
  let s ← specifier n.1
  guard (s.storage = .plain)
  let (t, c) ← s.type ρ
  return (← declared ρ none t c n.2).1

/-! ## Types of expressions -/

/-- A field name as an atom, whatever structure it belongs to. -/
def field (f : String) : Ident :=
  Pos.ofNat2 (f.toList.foldl (fun n c => n * 0x110000 + c.toNat) 1)

/-- An array or a function as an operand is a pointer. -/
def decay : Ty → Ty
  | .Tarray t _ _ => .Tpointer t Ctypes.noattr
  | .Tfunction ts t cc => .Tpointer (.Tfunction ts t cc) Ctypes.noattr
  | t => t

def isPointer (t : Ty) : Bool := match decay t with | .Tpointer .. => true | _ => false
def isFunction : Ty → Bool | .Tfunction .. => true | _ => false

/-- A constant zero, which next to a pointer stands for the null pointer. -/
def isZero : expression → Bool
  | .CONSTANT (.CONST_INT s) => (literal s).any (·.1 == 0)
  | .CONSTANT (.CONST_CHAR .EncNone [c]) => c == 0
  | _ => false

def pointerToVoid : Ty := .Tpointer .Tvoid Ctypes.noattr

/-- The fields of a structure or union. -/
def fields (ce : Ctypes.composite_env) : Ty → Option Ctypes.members
  | .Tstruct s _ | .Tunion s _ => Ctypes.composite.co_members <$> PTree.get s ce
  | _ => none

def memberType (ce : Ctypes.composite_env) (t : Ty) (f : String) : Option Ty := do
  ok (Ctypes.field_type (field f) (← fields ce t))

/-- The type of a string literal is an array with room for the final zero. -/
def stringType (cs : List char_code) : Ty :=
  .Tarray (machineType .IChar) (cs.length + 1) Ctypes.noattr

/-- The type of `c ? a : b` for branches of the types s and t. -/
def branchType (s t : Ty) (a b : expression) : Option Ty :=
  if isPointer s && isZero b then some (decay s)
  else if isPointer t && isZero a then some (decay t)
  else ok (Ctyping.type_conditional s t)

/-- The type of an expression, before an array or function becomes a
    pointer. C fixes it without evaluation. -/
def typeOf (ce : Ctypes.composite_env) (ρ : Scope) : expression → Option Ty
  | .CONSTANT (.CONST_INT s) => do return machineType (← literal s).2
  | .CONSTANT (.CONST_CHAR .EncNone [_]) => some int
  | .CONSTANT (.CONST_STRING .EncNone cs) => some (stringType cs)
  | .VARIABLE x =>
      match ρ.find x with
      | some (.object t _) => some t
      | some (.constant _) => some int
      | _ => none
  | .EXPR_SIZEOF _ | .TYPE_SIZEOF _ | .ALIGNOF _ => some Ctyping.size_t
  | .UNARY op a => do
      let t ← typeOf ce ρ a
      match op with
      | .MEMOF => ok (Ctyping.type_deref t)
      | .ADDROF => some (.Tpointer t Ctypes.noattr)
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
  | .MEMBEROF a f => do memberType ce (← typeOf ce ρ a) f
  | .MEMBEROFPTR a f => do
      memberType ce (← ok (Ctyping.type_deref (← typeOf ce ρ a))) f
  | .QUESTION _ a b => do branchType (← typeOf ce ρ a) (← typeOf ce ρ b) a b
  | .CAST n (.SINGLE_INIT _) => typeName ρ n
  | .CALL f _ => do
      match Cop.classify_fun (← typeOf ce ρ f) with
      | .fun_case_f _ t _ => some t
      | _ => none
  | _ => none

end LCC.Cparser.ElabProof.Objects
