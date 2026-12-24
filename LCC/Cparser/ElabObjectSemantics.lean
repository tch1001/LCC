/-
  Source semantics of expressions and initializers over objects in memory,
  on the parser's Cabs tree. Names are resolved in the scope of the
  expression, and types are computed from the declarations.

  The memory, the log of accesses and the rules of the operators on
  evaluated operands are those of `CSemantics.Objects`. Everything that
  depends on the text is defined here: scopes, declared types, the types of
  expressions, conversions, null pointer constants and initializers.
-/
import LCC.Cparser.ElabObjectPlan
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
