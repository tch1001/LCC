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

open Scalars (machineType literal number)
open CSemantics.Objects (Item Out Log Oracle Composites apart effects after load rvalue converted
  store evalUnary evalBinary evalConditional evalCall evalMore)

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

/-- The part of the object `b` at a place. -/
def Spot.item (o : Spot) (b : Block) : Item :=
  match o.bits with
  | .Full => .place b o.offset
  | .Bits sz sg pos width => .bits b o.offset sz sg pos width

/-- The type to which the value for a part is converted. For a bit-field it is
    not the declared type. -/
def Step.goal (s : Step) : Ty := (s.spot.item .xH).type s.type

/-- The right side of an assignment: the value of an operand of type `s`,
    converted to `t`. An initializer is one too. -/
def assigned (K : Composites) (s t : Ty) (r : Option (Out Item)) : Option (Out Val) := do
  let (v, m, X) ← rvalue K s r
  return (← Cop.sem_cast v s t m, m, X)

/-- The value of a constant for a part of the type `t`. -/
def Source.constantAt (K : Composites) (t : Ty) (m : Mem) : Source → Option (Out Val)
  | .expr _ => none
  | .number n => assigned K int t (some (.value (Scalars.number .IInt n), m, []))
  | .real => do
      let v ← CSemantics.Objects.real ⟨false, "0", "0", "0"⟩ .FDouble
      assigned K (.Tfloat .F64 Ctypes.noattr) t (some (.value v, m, []))
  | .null => assigned K pointerToVoid t (nullItem K m)

/-- The object after the accesses `ops` to `r`, an object of type `t` or a
    pointer. The last one is the first. -/
def evalAccesses (K : Composites) (t : Ty) (r : Option (Out Item)) :
    List C.unary_operator → Option (Out Item)
  | [] => r
  | op :: ops => do evalUnary K op (← accessedType K.env t ops) (evalAccesses K t r ops)

mutual
/-- The object or value that an expression denotes, the memory after its
    side effects, and its accesses. The left operand goes first where C
    leaves the order open, and conflicting operands have no value. -/
def eval (Γ : Ctx) (ρ : Scope) (m : Mem) : expression → Option (Out Item)
  | .CONSTANT (.CONST_INT s) => do
      let (n, k) ← literal s
      return (.value (number k n), m, [])
  | .CONSTANT (.CONST_CHAR enc cs) => do
      let (n, k) ← charConstant enc cs
      return (.value (number k n), m, [])
  | .CONSTANT (.CONST_FLOAT f) => do return (.value (← floating f).2, m, [])
  | .CONSTANT (.CONST_STRING .EncNone cs) => do
      return (.place (← Γ.literal (text cs)) POfs.zero, m, [])
  | .VARIABLE x =>
      match ρ.find x with
      | some (.object _ r) => do return (.place (← Γ.object r) POfs.zero, m, [])
      | some (.constant n) => some (.value (number .IInt n), m, [])
      | _ => none
  | .EXPR_SIZEOF a => do
      let t ← sized Γ.env (typeOf ρ.env ρ a)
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
  | .BUILTIN_OFFSETOF n ws => do return (.value (← constant ρ (.BUILTIN_OFFSETOF n ws)).2, m, [])
  | .MEMBEROF a f => do
      let t ← typeOf Γ.env ρ a
      evalAccesses (layout Γ.env) t (eval Γ ρ m a) (← accesses Γ.env false t f)
  | .MEMBEROFPTR a f => do
      let t ← typeOf Γ.env ρ a
      evalAccesses (layout Γ.env) t (eval Γ ρ m a) (← accesses Γ.env true t f)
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
  | .CAST n (.COMPOUND_INIT is) => do
      -- A new object, unless expressions cannot make objects.
      guard Γ.temps
      let t ← typeOf Γ.env ρ (.CAST n (.COMPOUND_INIT is))
      match h : plan ρ Γ.env true t {} (.COMPOUND_INIT is) with
      | none => none
      | some ss =>
          let (m, b) := Mem.alloc m 0 (Ctypes.sizeof Γ.env t)
          let (_, m, X) ← evalParts Γ ρ b (.COMPOUND_INIT is) ss (plan_within h) m
          return (.place b POfs.zero, m, CSemantics.Objects.Temp.mark b :: CSemantics.Objects.settle X)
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
  | .GENERIC a as =>
      match _h : selection Γ.env ρ a as with
      | some e => eval Γ ρ m e
      | none => none
  | _ => none
termination_by e => (sizeOf e, 0)
decreasing_by all_goals (try have := selection_size _h); (simp_wf <;> omega)

/-- Arguments are converted to the types of the parameters. -/
def evalArgs (Γ : Ctx) (ρ : Scope) (m : Mem) :
    List expression → List Ty → Option (Out (List Val))
  | [], [] => some ([], m, [])
  | a :: as, t :: ts => do
      evalMore (converted (layout Γ.env) (← typeOf Γ.env ρ a) t (eval Γ ρ m a))
        fun m => evalArgs Γ ρ m as ts
  | _, _ => none
termination_by es => (sizeOf es, 0)
decreasing_by all_goals (simp_wf <;> omega)

/-- Set the parts of the new object `b`, as `assignAll` does. The expressions
    are parts of the initializer `i`. -/
def evalParts (Γ : Ctx) (ρ : Scope) (b : Block) (i : init_expression) (ss : List Step)
    (within : ∀ s ∈ ss, s.Within (sizeOf i)) (m : Mem) : Option (Out Unit) :=
  match ss with
  | [] => some ((), m, [])
  | s :: ss => do
      let (v, m, X) ← match _h : s.source with
        | .expr e => do assigned (layout Γ.env) (← typeOf Γ.env ρ e) s.goal (eval Γ ρ m e)
        | c => c.constantAt (layout Γ.env) s.goal m
      let (_, m, Y) ← store (layout Γ.env) s.type (s.spot.item b) v m
      guard (apart (effects X) Y)
      after (X ++ Y) (evalParts Γ ρ b i ss (fun s hs => within s (List.mem_cons_of_mem _ hs)) m)
termination_by (sizeOf i, ss.length)
decreasing_by
  · simp_wf; omega
  · have := within s List.mem_cons_self _ _h
    simp_wf; omega
end

/-- The value of an expression. -/
def value (Γ : Ctx) (ρ : Scope) (m : Mem) (e : expression) : Option (Out Val) := do
  load (layout Γ.env) (← typeOf Γ.env ρ e) (eval Γ ρ m e)

/-- The value of an expression converted to a type. -/
def valueAt (Γ : Ctx) (ρ : Scope) (t : Ty) (m : Mem) (e : expression) : Option (Out Val) := do
  converted (layout Γ.env) (← typeOf Γ.env ρ e) t (eval Γ ρ m e)

/-- An omitted test is true. -/
def test (Γ : Ctx) (ρ : Scope) (m : Mem) : Option expression → Option (Out Bool)
  | none => some (true, m, [])
  | some e => do
      let t ← typeOf Γ.env ρ e
      let (v, m, X) ← rvalue (layout Γ.env) t (eval Γ ρ m e)
      return (← Cop.bool_val v t m, m, X)

/-! ## Initializers -/

/-- The value for a part of the type `t`. -/
def Source.valueAt (Γ : Ctx) (ρ : Scope) (t : Ty) (m : Mem) : Source → Option (Out Val)
  | .expr e => do assigned (layout Γ.env) (← typeOf Γ.env ρ e) t (eval Γ ρ m e)
  | c => c.constantAt (layout Γ.env) t m

/-- Each part is assigned in turn. -/
def assignAll (Γ : Ctx) (ρ : Scope) (b : Block) : List Step → Mem → Option (Out Unit)
  | [], m => some ((), m, [])
  | s :: ss, m => do
      let (v, m, X) ← s.source.valueAt Γ ρ s.goal m
      let (_, m, Y) ← store (layout Γ.env) s.type (s.spot.item b) v m
      guard (apart (effects X) Y)
      after (X ++ Y) (assignAll Γ ρ b ss m)

theorem evalParts_eq (Γ : Ctx) (ρ : Scope) (b : Block) (i : init_expression) (ss : List Step)
    (h : ∀ s ∈ ss, s.Within (sizeOf i)) (m : Mem) : evalParts Γ ρ b i ss h m = assignAll Γ ρ b ss m := by
  induction ss generalizing m with
  | nil => rw [evalParts]; rfl
  | cons s ss ih =>
      obtain ⟨o, t, _ | _ | _ | _⟩ := s <;>
        simp only [evalParts, assignAll, Source.valueAt, ih, bind, Option.bind_assoc]

theorem eval_generic {Γ : Ctx} {ρ : Scope} {a as e} (h : selection Γ.env ρ a as = some e) (m : Mem) :
    eval Γ ρ m (.GENERIC a as) = eval Γ ρ m e := by
  rw [eval]
  split
  · rename_i h'; cases h.symm.trans h'; rfl
  · rename_i h'; cases h.symm.trans h'

/-- A compound literal is a new object with the assignments of `plan`. -/
theorem eval_literal (Γ : Ctx) (ρ : Scope) (m : Mem) (n) (is : Items) :
    eval Γ ρ m (.CAST n (.COMPOUND_INIT is)) = (do
      guard Γ.temps
      let t ← typeOf Γ.env ρ (.CAST n (.COMPOUND_INIT is))
      let ss ← plan ρ Γ.env true t {} (.COMPOUND_INIT is)
      let (m, b) := Mem.alloc m 0 (Ctypes.sizeof Γ.env t)
      let (_, m, X) ← assignAll Γ ρ b ss m
      return (.place b POfs.zero, m, CSemantics.Objects.Temp.mark b :: CSemantics.Objects.settle X)) := by
  rw [eval]
  simp only [evalParts_eq, bind]
  congr; funext _; congr; funext t
  split
  · rename_i h; rw [h]; rfl
  · rename_i h; rw [h]; rfl

end LCC.Cparser.ElabProof.Objects
