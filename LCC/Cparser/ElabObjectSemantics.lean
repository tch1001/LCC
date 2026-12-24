/-
  Source semantics of expressions and initializers over objects in memory,
  on the parser's Cabs tree. Names are resolved in the scope of the
  expression, and types are computed from the declarations.

  The memory, the log of accesses and the rules of the operators on
  evaluated operands are those of `CSemantics.Objects`. Everything that
  depends on the text is defined here: scopes, declared types, the types of
  expressions, conversions, null pointer constants and initializers.
-/
import LCC.Cparser.ElabObjectTypes
import LCC.Cparser.ObjectRun

namespace LCC.Cparser.ElabProof.Objects

open Scalars (machineType literal number character)
open CSemantics.Objects (Item Out Log Oracle Composites apart effects after rvalue converted
  assign evalUnary evalBinary evalConditional evalCall evalMore)

/-- What an activation knows. `slots` has its local objects by position,
    each with its block and its size. `temps` says whether expressions can
    make objects. -/
structure Ctx where
  env : Ctypes.composite_env
  symbol : Symbol → Option Block
  literal : C.constant → Option Block
  call : Oracle
  slots : List (Nat × Block × Int)
  temps : Bool

/-- The layout of structures, for the shared rules. -/
def layout (ce : Ctypes.composite_env) : Composites := { env := ce }

def Ctx.object (Γ : Ctx) : Ref → Option Block
  | .slot i => (Γ.slots.lookup i).map (·.1)
  | .symbol s => Γ.symbol s

/-- The type of the object that a call of a function of type `t` makes. -/
def Ctx.result (Γ : Ctx) (t : Ty) : Option Ty := if Γ.temps then CSemantics.Objects.Temp.result t else none

/-- The bytes of a string literal. -/
def text (cs : List char_code) : C.constant :=
  .CStr (String.ofList (cs.map fun c => Char.ofNat (c % 256)))

/-! ## Operators -/

/-- The operators whose rules `CSemantics.Objects` has. -/
def unaryTo : unary_operator → C.unary_operator
  | .MINUS => .Ominus | .PLUS => .Oplus | .NOT => .Olognot | .BNOT => .Onot
  | .MEMOF => .Oderef | .ADDROF => .Oaddrof
  | .PREINCR => .Opreincr | .POSINCR => .Opostincr
  | .PREDECR => .Opredecr | .POSDECR => .Opostdecr

def binaryTo : binary_operator → C.binary_operator
  | .ADD => .Oadd | .SUB => .Osub | .MUL => .Omul | .DIV => .Odiv | .MOD => .Omod
  | .AND => .Ologand | .OR => .Ologor | .BAND => .Oand | .BOR => .Oor | .XOR => .Oxor
  | .SHL => .Oshl | .SHR => .Oshr
  | .EQ => .Oeq | .NE => .One | .LT => .Olt | .GT => .Ogt | .LE => .Ole | .GE => .Oge
  | .ASSIGN => .Oassign
  | .ADD_ASSIGN => .Oadd_assign | .SUB_ASSIGN => .Osub_assign | .MUL_ASSIGN => .Omul_assign
  | .DIV_ASSIGN => .Odiv_assign | .MOD_ASSIGN => .Omod_assign | .BAND_ASSIGN => .Oand_assign
  | .BOR_ASSIGN => .Oor_assign | .XOR_ASSIGN => .Oxor_assign | .SHL_ASSIGN => .Oshl_assign
  | .SHR_ASSIGN => .Oshr_assign
  | .COMMA => .Ocomma

def isCompare : binary_operator → Bool
  | .EQ | .NE | .LT | .GT | .LE | .GE => true
  | _ => false

def isDeref : unary_operator → Bool | .MEMOF => true | _ => false

/-- An operand that is a constant zero becomes a null pointer if the other
    one is a pointer of the type `t`. -/
def isNull (t : Ty) (e : expression) : Bool := isPointer t && isZero e

/-- The null pointer that a constant zero becomes. -/
def nullItem (K : Composites) (m : Mem) : Option (Out Item) := do
  let (v, m, X) ← converted K int pointerToVoid (some (.value (number .IInt 0), m, []))
  return (.value v, m, X)

def orNull (K : Composites) (null : Bool) (m : Mem) (r : Option (Out Item)) : Option (Out Item) :=
  if null then nullItem K m else r

def orNullType (null : Bool) (t : Ty) : Ty := if null then pointerToVoid else t

/-- The type in which a compound assignment computes. -/
def computeType (op : binary_operator) (s t : Ty) : Option Ty :=
  match Scalars.binary op with
  | .update u => ok (Ctyping.type_binop u s t)
  | _ => none

/-- The types of the arguments after the parameters of a function of type
    `t`. The default promotions apply to them. Only a function with variable
    arguments has them. -/
def further (ce : Ctypes.composite_env) (ρ : Scope) (t : Ty) (as : List expression) :
    Option (List Ty) :=
  match Cop.classify_fun t with
  | .fun_case_f ts _ cc =>
      if cc.cc_vararg.isSome then
        (as.drop ts.length).mapM fun a => (typeOf ce ρ a).map Ctypes.default_argument_conversion
      else some []
  | .fun_default => some []

/-! ## Expressions -/

mutual
/-- The object or value that an expression denotes, the memory after its
    side effects, and its accesses. The left operand goes first where C
    leaves the order open, and conflicting operands have no value. -/
def eval (Γ : Ctx) (ρ : Scope) (m : Mem) : expression → Option (Out Item)
  | .CONSTANT (.CONST_INT s) => do
      let (n, k) ← literal s
      return (.value (number k n), m, [])
  | .CONSTANT (.CONST_CHAR .EncNone [c]) => do
      return (.value (number .IInt (← character c)), m, [])
  | .CONSTANT (.CONST_FLOAT f) => do return (.value (← floating f).2, m, [])
  | .CONSTANT (.CONST_STRING .EncNone cs) => do
      return (.place (← Γ.literal (text cs)) POfs.zero, m, [])
  | .VARIABLE x =>
      match ρ.find x with
      | some (.object _ r) => do return (.place (← Γ.object r) POfs.zero, m, [])
      | some (.constant n) => some (.value (number .IInt n), m, [])
      | _ => none
  | .EXPR_SIZEOF a => do
      let t ← sized Γ.env (typeOf Γ.env ρ a)
      return (.value (Vptrofs (POfs.repr (Ctypes.sizeof Γ.env t))), m, [])
  | .TYPE_SIZEOF n => do
      let t ← sized Γ.env (typeName ρ n)
      return (.value (Vptrofs (POfs.repr (Ctypes.sizeof Γ.env t))), m, [])
  | .ALIGNOF n => do
      let t ← sized Γ.env (typeName ρ n)
      return (.value (Vptrofs (POfs.repr (Ctypes.alignof Γ.env t))), m, [])
  | .UNARY op a => do
      let t ← typeOf Γ.env ρ a
      -- `*f` for a function is the function.
      if isDeref op && isFunction t then eval Γ ρ m a
      else evalUnary (layout Γ.env) (unaryTo op) t (eval Γ ρ m a)
  | .BINARY op a b => do
      let s ← typeOf Γ.env ρ a
      let t ← typeOf Γ.env ρ b
      let left := isCompare op && isNull t a
      let right := isCompare op && isNull s b
      evalBinary (layout Γ.env) (binaryTo op) (orNullType left s) (orNullType right t)
        (computeType op s t) (orNull (layout Γ.env) left m (eval Γ ρ m a))
        fun m => orNull (layout Γ.env) right m (eval Γ ρ m b)
  | .INDEX a b => do
      evalBinary (layout Γ.env) .Oindex (← typeOf Γ.env ρ a) (← typeOf Γ.env ρ b) none
        (eval Γ ρ m a) fun m => eval Γ ρ m b
  | .MEMBEROF a f => do
      evalUnary (layout Γ.env) (.Odot f) (← typeOf Γ.env ρ a) (eval Γ ρ m a)
  | .MEMBEROFPTR a f => do
      evalUnary (layout Γ.env) (.Oarrow f) (← typeOf Γ.env ρ a) (eval Γ ρ m a)
  | .QUESTION c a b => do
      let s ← typeOf Γ.env ρ a
      let t ← typeOf Γ.env ρ b
      evalConditional (layout Γ.env) (← typeOf Γ.env ρ c) (orNullType (isNull t a) s)
        (orNullType (isNull s b) t) (← branchType s t a b) (eval Γ ρ m c)
        (fun m => orNull (layout Γ.env) (isNull t a) m (eval Γ ρ m a))
        fun m => orNull (layout Γ.env) (isNull s b) m (eval Γ ρ m b)
  | .CAST n (.SINGLE_INIT a) => do
      let (v, m, X) ← converted (layout Γ.env) (← typeOf Γ.env ρ a) (← typeName ρ n) (eval Γ ρ m a)
      return (.value v, m, X)
  | .CALL f as => do
      let t ← typeOf Γ.env ρ f
      match Γ.result t with
      | some s =>
          -- The value of the call is a new object, which the function fills.
          CSemantics.Objects.Temp.content (layout Γ.env) s
            (CSemantics.Objects.Temp.fill (layout Γ.env) Γ.call t s (eval Γ ρ m f) fun m ts => evalArgs Γ ρ m as ts)
      | none =>
          let us ← further Γ.env ρ t as
          evalCall (layout Γ.env) Γ.call t (eval Γ ρ m f) fun m ts => evalArgs Γ ρ m as (ts ++ us)
  | _ => none
termination_by e => sizeOf e
decreasing_by all_goals (simp_wf <;> omega)

/-- Arguments are converted to the types of the parameters. -/
def evalArgs (Γ : Ctx) (ρ : Scope) (m : Mem) :
    List expression → List Ty → Option (Out (List Val))
  | [], [] => some ([], m, [])
  | a :: as, t :: ts => do
      evalMore (converted (layout Γ.env) (← typeOf Γ.env ρ a) t (eval Γ ρ m a))
        fun m => evalArgs Γ ρ m as ts
  | _, _ => none
termination_by es => sizeOf es
decreasing_by all_goals (simp_wf <;> omega)
end

/-- The value of an expression. -/
def value (Γ : Ctx) (ρ : Scope) (m : Mem) (e : expression) : Option (Out Val) := do
  rvalue (layout Γ.env) (← typeOf Γ.env ρ e) (eval Γ ρ m e)

/-- The value of an expression converted to a type. -/
def valueAt (Γ : Ctx) (ρ : Scope) (t : Ty) (m : Mem) (e : expression) : Option (Out Val) := do
  converted (layout Γ.env) (← typeOf Γ.env ρ e) t (eval Γ ρ m e)

/-- An omitted test is true. -/
def test (Γ : Ctx) (ρ : Scope) (m : Mem) : Option expression → Option (Out Bool)
  | none => some (true, m, [])
  | some e => do
      let (v, m, X) ← value Γ ρ m e
      return (← Cop.bool_val v (← typeOf Γ.env ρ e) m, m, X)

/-! ## Initializers -/

/-- What a part of an object is set to. `real` is the constant 0.0. -/
inductive Source where
  | expr (e : expression)
  | number (n : Int)
  | real
  | null

/-- The initialization of a part of the type `type` at an offset. -/
structure Step where
  offset : Ptrofs
  type : Ty
  source : Source

/-- The offset of an array element of type `t`. -/
def element (ce : Ctypes.composite_env) (t : Ty) (o : Ptrofs) (i : Nat) : Ptrofs :=
  POfs.add o (I64.mul (POfs.repr (Ctypes.sizeof ce t))
    (Cop.ptrofs_of_int .Signed (I32.repr (i : Int))))

/-- The offset of a field. -/
def fieldAt (ce : Ctypes.composite_env) (t : Ty) (f : Ident) (o : Ptrofs) : Option Ptrofs := do
  let ms ← fields ce t
  let r ← match t with
    | .Tstruct .. => ok (Ctypes.field_offset ce f ms)
    | _ => ok (Ctypes.union_field_offset ce f ms)
  match r with
  | (d, .Full) => some (POfs.add o (POfs.repr d))
  | _ => none

/-- A part without an initializer becomes zero, a union through its first
    member. With `fill`, so do the elements of an array. Without it they are
    zero already, since the object has static storage. `d` bounds the nesting
    of arrays and structures. -/
def blank (ce : Ctypes.composite_env) (fill : Bool) : Nat → Ptrofs → Ty → Option (List Step)
  | _, o, .Tint s i a => some [⟨o, .Tint s i a, .number 0⟩]
  | _, o, .Tlong s a => some [⟨o, .Tlong s a, .number 0⟩]
  | _, o, .Tfloat s a => some [⟨o, .Tfloat s a, .real⟩]
  | _, o, .Tpointer t a => some [⟨o, .Tpointer t a, .null⟩]
  | d+1, o, .Tarray t n _ =>
      if fill then do
        return (← (List.range n.toNat).mapM fun i => blank ce fill d (element ce t o i) t).flatten
      else some []
  | d+1, o, .Tstruct i a => do
      let ms ← fields ce (.Tstruct i a)
      return (← ms.mapM fun m => do
        blank ce fill d (← fieldAt ce (.Tstruct i a) (Ctypes.name_member m) o)
          (Ctypes.type_member m)).flatten
  | d+1, o, .Tunion i a => do
      let m ← (← fields ce (.Tunion i a)).head?
      blank ce fill d (← fieldAt ce (.Tunion i a) (Ctypes.name_member m) o) (Ctypes.type_member m)
  | _, _, _ => none

/-- The characters of a string that initializes an array of `n` of them,
    with zeros behind. -/
def characters (cs : List char_code) (n : Nat) : List Int :=
  (List.range n).map fun i => if i < cs.length then Int.ofNat (cs[i]! % 256) else 0

/-- The type of the characters of an array, and their number. -/
def charArray : Ty → Option (Ty × Nat)
  | .Tarray (.Tint .I8 s a) n _ => some (.Tint .I8 s a, n.toNat)
  | _ => none

/-- A string literal for an array of characters. -/
def stringFor (t : Ty) : expression → Option (List char_code)
  | .CONSTANT (.CONST_STRING .EncNone cs) => do let _ ← charArray t; return cs
  | _ => none

def isUnion : Ty → Bool | .Tunion .. => true | _ => false

/-- What the parts of an object are set to: nothing, a value, a character,
    the characters of a string, the first elements or fields, or one member
    of a union. -/
inductive Init where
  | blank
  | expr (e : expression)
  | code (c : Int)
  | text (cs : List char_code)
  | parts (is : List Init)
  | member (k : Nat) (i : Init)

/-- The initializer of an object of type `t` as those of its parts. The
    parts of a value cannot be changed. -/
def Init.split (t : Ty) : Init → Option Init
  | .text cs => do return .parts ((characters cs (← charArray t).2).map .code)
  | .expr _ | .code _ => none
  | i => some i

/-- The present initializer of the part `k`. -/
def Init.part (k : Nat) : Init → Init
  | .parts is => is[k]?.getD .blank
  | .member j i => if j = k then i else .blank
  | _ => .blank

/-- Set the part `k`. The other members of a union are forgotten. -/
def Init.set (i : Init) (union : Bool) (k : Nat) (x : Init) : Init :=
  if union then .member k x
  else
    let is := match i with | .parts is => is | _ => []
    .parts ((is ++ List.replicate (k + 1 - is.length) .blank).set k x)

/-- The type of the element or member `k`. -/
def partType (ce : Ctypes.composite_env) (t : Ty) (k : Nat) : Option Ty :=
  match t with
  | .Tarray u n _ => if (k : Int) < n then some u else none
  | t => do return Ctypes.type_member (← (← fields ce t)[k]?)

/-- The element or member that a designator selects. -/
def designated (ρ : Scope) (ce : Ctypes.composite_env) (t : Ty) : initwhat → Option Nat
  | .ATINDEX_INIT e => do
      guard (isArray t)
      let n ← integer (← constant ρ e)
      guard (0 ≤ n)
      return n.toNat
  | .INFIELD_INIT f => do (← fields ce t).findIdx? fun m => Ctypes.name_member m == field f

abbrev Items := List (List initwhat × init_expression)

/-- The items that are left of `is`. -/
abbrev Rest (is : Items) := {r : Items // sizeOf r ≤ sizeOf is}

/-! The initializers in braces are given to the parts in order (6.7.9). A part
that has parts itself, but no braces, takes as many of them as it needs. A
designator selects the next part. `d` bounds the nesting of types. -/

mutual
/-- An object of type `t` takes the initializer `i`, and more if it needs
    them. -/
def consume (ρ : Scope) (ce : Ctypes.composite_env) (d : Nat) (t : Ty) (i : init_expression)
    (is : Items) : Option (Init × Rest is) :=
  match i with
  | .NO_INIT => none
  | .COMPOUND_INIT js => do return (← braces ρ ce d t js, ⟨is, Nat.le_refl _⟩)
  | .SINGLE_INIT e =>
      match stringFor t e with
      | some cs => some (.text cs, ⟨is, Nat.le_refl _⟩)
      | none =>
          if !(isArray t || isStructure t) || isStructure t && typeOf ρ.env ρ e == some t then
            some (.expr e, ⟨is, Nat.le_refl _⟩)
          else match d with
            | 0 => none
            | d+1 => do
                let (x, ⟨r, h⟩) ← consume ρ ce d (← partType ce t 0) (.SINGLE_INIT e) is
                let (y, ⟨q, h'⟩) ← following ρ ce d t (Init.blank.set (isUnion t) 0 x) 0 r
                return (y, ⟨q, Nat.le_trans h' h⟩)
termination_by (sizeOf i + sizeOf is, 2 * d)
decreasing_by all_goals (simp_wf <;> omega)

/-- The parts after `k` take items up to the next designator. -/
def following (ρ : Scope) (ce : Ctypes.composite_env) (d : Nat) (t : Ty) (y : Init) (k : Nat)
    (is : Items) : Option (Init × Rest is) :=
  match is with
  | ([], i) :: is =>
      match if isUnion t then none else partType ce t (k + 1) with
      | none => some (y, ⟨([], i) :: is, Nat.le_refl _⟩)
      | some u => do
          let (x, ⟨r, h⟩) ← consume ρ ce d u i is
          let (z, ⟨q, h'⟩) ← following ρ ce d t (y.set false (k + 1) x) (k + 1) r
          return (z, ⟨q, by simp; omega⟩)
  | is => some (y, ⟨is, Nat.le_refl _⟩)
termination_by (sizeOf is, 2 * d)
decreasing_by all_goals (simp_wf <;> omega)

/-- Set the part `k`, or the part of it that the designators `ws` select, and
    go on behind it. -/
def place (ρ : Scope) (ce : Ctypes.composite_env) (d : Nat) (t : Ty) (y : Init) (k : Nat)
    (ws : List initwhat) (i : init_expression) (is : Items) : Option (Init × Rest is) :=
  match d with
  | 0 => none
  | d+1 => do
      let y ← y.split t
      let u ← partType ce t k
      let (x, ⟨r, h⟩) ← match ws with
        | [] => consume ρ ce d u i is
        | w :: ws => place ρ ce d u (y.part k) (← designated ρ ce u w) ws i is
      let (z, ⟨q, h'⟩) ← following ρ ce d t (y.set (isUnion t) k x) k r
      return (z, ⟨q, Nat.le_trans h' h⟩)
termination_by (1 + sizeOf i + sizeOf is + sizeOf ws, 2 * d)
decreasing_by all_goals (simp_wf <;> omega)

/-- An initializer in braces. -/
def braces (ρ : Scope) (ce : Ctypes.composite_env) (d : Nat) (t : Ty) (js : Items) : Option Init :=
  if isArray t || isStructure t then
    match js with
    | [([], .SINGLE_INIT e)] =>
        match stringFor t e with
        | some cs => some (.text cs)
        | none => fill ρ ce d t .blank true [([], .SINGLE_INIT e)]
    | js => fill ρ ce d t .blank true js
  else match js with
    | [([], .SINGLE_INIT e)] => some (.expr e)
    | _ => none
termination_by (sizeOf js, 2 * d + 1)
decreasing_by all_goals (simp_wf <;> omega)

/-- Only the first item needs no designator here, since `following` takes
    the others. What it leaves is too much. -/
def fill (ρ : Scope) (ce : Ctypes.composite_env) (d : Nat) (t : Ty) (y : Init) (first : Bool)
    (js : Items) : Option Init :=
  match js with
  | [] => some y
  | ([], i) :: is => do
      guard first
      let (z, ⟨r, _⟩) ← place ρ ce d t y 0 [] i is
      fill ρ ce d t z false r
  | (w :: ws, i) :: is => do
      let (z, ⟨r, _⟩) ← place ρ ce d t y (← designated ρ ce t w) ws i is
      fill ρ ce d t z false r
termination_by (sizeOf js, 2 * d)
decreasing_by all_goals (simp_wf <;> omega)
end

mutual
/-- The assignments to the parts of an object, in the order of the parts. -/
def Init.steps (ce : Ctypes.composite_env) (fill : Bool) (d : Nat) (t : Ty) (o : Ptrofs)
    (i : Init) : Option (List Step) :=
  match i with
  | .blank => Objects.blank ce fill d o t
  | .expr e => some [⟨o, t, .expr e⟩]
  | .code c => some [⟨o, t, .number c⟩]
  | .text cs => do
      let (u, n) ← charArray t
      return (characters cs n).zipIdx.map fun (c, i) => ⟨element ce u o i, u, .number c⟩
  | .parts is =>
      match d, t with
      | d+1, .Tarray u n _ => elementSteps ce fill d u n.toNat o 0 is
      | d+1, .Tstruct s a => do memberSteps ce fill d (.Tstruct s a) o (← fields ce (.Tstruct s a)) is
      | _, _ => none
  | .member k i =>
      match d with
      | 0 => none
      | d+1 => do
          let m ← (← fields ce t)[k]?
          i.steps ce fill d (Ctypes.type_member m) (← fieldAt ce t (Ctypes.name_member m) o)
termination_by (sizeOf i, 0)
decreasing_by all_goals (simp_wf <;> omega)

/-- Elements from number `k` on, of `n`. -/
def elementSteps (ce : Ctypes.composite_env) (fill : Bool) (d : Nat) (t : Ty) (n : Nat) (o : Ptrofs)
    (k : Nat) (is : List Init) : Option (List Step) :=
  match is with
  | [] =>
      if fill then do
        return (← (List.range (n - k)).mapM fun i =>
          blank ce fill d (element ce t o (k + i)) t).flatten
      else some []
  | i :: is => do
      guard (k < n)
      return (← i.steps ce fill d t (element ce t o k)) ++ (← elementSteps ce fill d t n o (k + 1) is)
termination_by (sizeOf is, 0)
decreasing_by all_goals (simp_wf <;> omega)

/-- The fields `ms` of a structure of type `t`. -/
def memberSteps (ce : Ctypes.composite_env) (fill : Bool) (d : Nat) (t : Ty) (o : Ptrofs)
    (ms : Ctypes.members) (is : List Init) : Option (List Step) :=
  match ms, is with
  | [], [] => some []
  | m :: ms, [] => do
      let p ← fieldAt ce t (Ctypes.name_member m) o
      return (← blank ce fill d p (Ctypes.type_member m)) ++ (← memberSteps ce fill d t o ms [])
  | m :: ms, i :: is => do
      let p ← fieldAt ce t (Ctypes.name_member m) o
      return (← i.steps ce fill d (Ctypes.type_member m) p) ++ (← memberSteps ce fill d t o ms is)
  | _, _ => none
termination_by (sizeOf is, sizeOf ms)
decreasing_by all_goals (simp_wf <;> omega)
end

/-- An initializer as assignments to the parts of an object, in order. -/
def plan (ρ : Scope) (ce : Ctypes.composite_env) (fill : Bool) (t : Ty) (o : Ptrofs) :
    init_expression → Option (List Step)
  | .NO_INIT => none
  | .SINGLE_INIT e =>
      match stringFor t e with
      | some cs => (Init.text cs).steps ce fill 0 t o
      | none => if isArray t then none else some [⟨o, t, .expr e⟩]
  | .COMPOUND_INIT is => do
      let d := Ctypes.rank_type ce t
      (← braces ρ ce d t is).steps ce fill d t o

/-- The number of elements that an initializer gives to an array of the type
    `t` without a size. -/
def measure (ρ : Scope) (t : Ty) (i : init_expression) : Option Int := do
  let .Tarray u _ a := t | none
  let t := .Tarray u (2 ^ 40) a
  match i with
  | .SINGLE_INIT e => return (← stringFor t e).length + 1
  | .COMPOUND_INIT is =>
      match ← braces ρ ρ.env (Ctypes.rank_type ρ.env t) t is with
      | .text cs => return cs.length + 1
      | .parts is => return is.length
      | _ => none
  | .NO_INIT => none

/-- The type of a declarator with the initializer `i`. -/
def initialized (ρ : Scope) (t : Ty) (c : Quals) (d : decl_type) (i : init_expression) :
    Option (Ty × Quals) := do
  let (u, _) ← declared ρ (some 0) t c d
  declared ρ (measure ρ u i) t c d

/-- The value for a part of the type `t`. -/
def Source.valueAt (Γ : Ctx) (ρ : Scope) (t : Ty) (m : Mem) : Source → Option (Out Val)
  | .expr e => Objects.valueAt Γ ρ t m e
  | .number n => converted (layout Γ.env) int t (some (.value (Scalars.number .IInt n), m, []))
  | .real => do
      let v ← CSemantics.Objects.real ⟨false, "0", "0", "0"⟩ .FDouble
      converted (layout Γ.env) (.Tfloat .F64 Ctypes.noattr) t (some (.value v, m, []))
  | .null => converted (layout Γ.env) pointerToVoid t (nullItem (layout Γ.env) m)

/-- Each part is assigned by a full expression. -/
def assignAll (Γ : Ctx) (ρ : Scope) (b : Block) : List Step → Mem → Option (Out Unit)
  | [], m => some ((), m, [])
  | s :: ss, m => do
      let (v, m, X) ← s.source.valueAt Γ ρ s.type m
      let (_, m, Y) ← assign (layout Γ.env) s.type b s.offset v m
      guard (apart (effects X) Y)
      after (X ++ Y) (assignAll Γ ρ b ss m)

end LCC.Cparser.ElabProof.Objects
