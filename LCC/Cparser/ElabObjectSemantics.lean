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
    each with its block and its size. -/
structure Ctx where
  env : Ctypes.composite_env
  symbol : Symbol → Option Block
  literal : C.constant → Option Block
  call : Oracle
  slots : List (Nat × Block × Int)

/-- The layout of structures, for the shared rules. -/
def layout (ce : Ctypes.composite_env) : Composites := { env := ce }

def Ctx.object (Γ : Ctx) : Ref → Option Block
  | .slot i => (Γ.slots.lookup i).map (·.1)
  | .symbol s => Γ.symbol s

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
  | .CONSTANT (.CONST_STRING .EncNone cs) => do
      return (.place (← Γ.literal (text cs)) POfs.zero, m, [])
  | .VARIABLE x =>
      match ρ.find x with
      | some (.object _ r) => do return (.place (← Γ.object r) POfs.zero, m, [])
      | some (.constant n) => some (.value (number .IInt n), m, [])
      | _ => none
  | .EXPR_SIZEOF a => do
      return (.value (Vptrofs (POfs.repr (Ctypes.sizeof Γ.env (← typeOf Γ.env ρ a)))), m, [])
  | .TYPE_SIZEOF n => do
      return (.value (Vptrofs (POfs.repr (Ctypes.sizeof Γ.env (← typeName ρ n)))), m, [])
  | .ALIGNOF n => do
      return (.value (Vptrofs (POfs.repr (Ctypes.alignof Γ.env (← typeName ρ n)))), m, [])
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
      evalCall (layout Γ.env) Γ.call (← typeOf Γ.env ρ f) (eval Γ ρ m f)
        fun m ts => evalArgs Γ ρ m as ts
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

/-- What a part of an object is set to. -/
inductive Source where
  | expr (e : expression)
  | number (n : Int)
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

/-- A part without an initializer becomes zero. With `fill`, so do the
    elements of an array. Without it they are zero already, since the
    object has static storage. Structures are not supported here. -/
def blank (ce : Ctypes.composite_env) (fill : Bool) (o : Ptrofs) : Ty → Option (List Step)
  | .Tint s i a => some [⟨o, .Tint s i a, .number 0⟩]
  | .Tlong s a => some [⟨o, .Tlong s a, .number 0⟩]
  | .Tpointer t a => some [⟨o, .Tpointer t a, .null⟩]
  | .Tarray t n _ =>
      if fill then do
        return (← (List.range n.toNat).mapM fun i => blank ce fill (element ce t o i) t).flatten
      else some []
  | _ => none

/-- The characters of a string that initializes an array of `n` of them,
    with zeros behind. -/
def characters (cs : List char_code) (n : Nat) : List Int :=
  (List.range n).map fun i => if i < cs.length then Int.ofNat (cs[i]! % 256) else 0

/-- A string literal for an array of characters. -/
def stringFor : Ty → expression → Option (Ty × Nat × List char_code)
  | .Tarray (.Tint .I8 s a) n _, .CONSTANT (.CONST_STRING .EncNone cs) =>
      some (.Tint .I8 s a, n.toNat, cs)
  | _, _ => none

def isArray : Ty → Bool | .Tarray .. => true | _ => false

mutual
/-- An initializer as assignments to the parts of an object, in order.
    Inner arrays and structures need their own braces, and designators are
    not supported. -/
def plan (ce : Ctypes.composite_env) (fill : Bool) (t : Ty) (o : Ptrofs)
    (i : init_expression) : Option (List Step) :=
  match i with
  | .SINGLE_INIT e =>
      match stringFor t e with
      | some (u, n, cs) =>
          some ((characters cs n).zipIdx.map fun (c, i) => ⟨element ce u o i, u, .number c⟩)
      | none => if isArray t then none else some [⟨o, t, .expr e⟩]
  | .COMPOUND_INIT is =>
      match t with
      | .Tarray u n _ => planElements ce fill u n.toNat o 0 is
      | .Tstruct s a => do planFields ce fill (.Tstruct s a) o (← fields ce (.Tstruct s a)) is
      | .Tunion .. => none
      | t => match is with
          | [([], .SINGLE_INIT e)] => some [⟨o, t, .expr e⟩]
          | _ => none
  | .NO_INIT => none
termination_by (sizeOf i, 0)
decreasing_by all_goals (simp_wf <;> omega)

/-- Elements from number `k` on, of `n`. -/
def planElements (ce : Ctypes.composite_env) (fill : Bool) (t : Ty) (n : Nat) (o : Ptrofs)
    (k : Nat) (is : List (List initwhat × init_expression)) : Option (List Step) :=
  match is with
  | [] =>
      if fill then do
        return (← (List.range (n - k)).mapM fun i =>
          blank ce fill (element ce t o (k + i)) t).flatten
      else some []
  | ([], i) :: is => do
      guard (k < n)
      return (← plan ce fill t (element ce t o k) i) ++ (← planElements ce fill t n o (k + 1) is)
  | _ => none
termination_by (sizeOf is, 0)
decreasing_by all_goals (simp_wf <;> omega)

/-- The fields `ms` of a structure of type `t`. -/
def planFields (ce : Ctypes.composite_env) (fill : Bool) (t : Ty) (o : Ptrofs)
    (ms : Ctypes.members) (is : List (List initwhat × init_expression)) : Option (List Step) :=
  match ms, is with
  | [], [] => some []
  | m :: ms, [] => do
      let p ← fieldAt ce t (Ctypes.name_member m) o
      return (← blank ce fill p (Ctypes.type_member m)) ++ (← planFields ce fill t o ms [])
  | m :: ms, ([], i) :: is => do
      let p ← fieldAt ce t (Ctypes.name_member m) o
      return (← plan ce fill (Ctypes.type_member m) p i) ++ (← planFields ce fill t o ms is)
  | _, _ => none
termination_by (sizeOf is, sizeOf ms)
decreasing_by all_goals (simp_wf <;> omega)
end

/-- The value for a part of the type `t`. -/
def Source.valueAt (Γ : Ctx) (ρ : Scope) (t : Ty) (m : Mem) : Source → Option (Out Val)
  | .expr e => Objects.valueAt Γ ρ t m e
  | .number n => converted (layout Γ.env) int t (some (.value (Scalars.number .IInt n), m, []))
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
