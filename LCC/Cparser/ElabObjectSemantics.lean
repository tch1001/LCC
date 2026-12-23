/-
  Source semantics of expressions and initializers over objects in memory,
  on the parser's Cabs tree. Names are resolved in the scope of the
  expression, and types are computed from the declarations.

  The memory, the loads and stores and the log of accesses are those of
  `CSemantics.Objects`. The rules for each form of expression are written
  here again, for the source.
-/
import LCC.Cparser.ElabObjectTypes
import LCC.Cparser.ObjectRun

namespace LCC.Cparser.ElabProof.Objects

open Scalars (machineType literal number character isComparison)
open CSemantics.Objects (Item Out Log Oracle Names apart settle effects pointer after)

/-- The layout of structures, for the shared rules of loads and stores. -/
def shared (ce : Ctypes.composite_env) : Names := { env := ce }

/-- What an activation knows. `slots` has its local objects by position. -/
structure Ctx where
  env : Ctypes.composite_env
  symbol : Symbol → Option Block
  literal : C.constant → Option Block
  call : Oracle
  slots : List (Nat × Block)

def Ctx.object (Γ : Ctx) : Ref → Option Block
  | .slot i => Γ.slots.lookup i
  | .symbol s => Γ.symbol s

/-- The value after an evaluation of an expression of type `t`. -/
def load (ce : Ctypes.composite_env) (t : Option Ty) (r : Option (Out Item)) :
    Option (Out Val) := do
  let (i, m, X) ← r
  let (v, Y) ← CSemantics.Objects.fetch (shared ce) (← t) m i
  return (v, m, X ++ Y)

/-- The bytes of a string literal. -/
def text (cs : List char_code) : C.constant :=
  .CStr (String.ofList (cs.map fun c => Char.ofNat (c % 256)))

/-- The null pointer that a constant zero becomes. -/
def nullPointer (m : Mem) : Option (Out Val) := do
  return (← Cop.sem_cast (number .IInt 0) int pointerToVoid m, m, [])

/-- The value and type of an operand, unless it is a null pointer constant. -/
def operand (null : Bool) (m : Mem) (r : Option (Out Val)) : Option (Out Val) :=
  if null then nullPointer m else r

def operandType (null : Bool) (t : Ty) : Ty := if null then pointerToVoid else t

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
  | .UNARY op a =>
      match op with
      | .MEMOF => do
          -- `*f` for a function is the function.
          if (typeOf Γ.env ρ a).any isFunction then eval Γ ρ m a else
            let (v, m, X) ← load Γ.env (typeOf Γ.env ρ a) (eval Γ ρ m a)
            return (← pointer v, m, X)
      | .ADDROF => do
          let (.place b o, m, X) ← eval Γ ρ m a | none
          return (.value (.Vptr b o), m, X)
      | op =>
          match Scalars.unary op with
          | .value u => do
              let (v, m, X) ← load Γ.env (typeOf Γ.env ρ a) (eval Γ ρ m a)
              return (.value (← Cop.sem_unary_operation u v (← typeOf Γ.env ρ a) m), m, X)
          | .plus => do
              let (v, m, X) ← load Γ.env (typeOf Γ.env ρ a) (eval Γ ρ m a)
              return (.value v, m, X)
          | .step d first => do
              let (.place b o, m, X) ← eval Γ ρ m a | none
              let t ← typeOf Γ.env ρ a
              let (old, Y) ← CSemantics.Objects.fetch (shared Γ.env) t m (.place b o)
              let new ← CSemantics.Objects.stepped (shared Γ.env) d old t m
              let (m, Z) ← CSemantics.Objects.assign (shared Γ.env) t b o new m
              guard (apart (effects X) Z)
              return (.value (if first then new else old), m, X ++ Y ++ Z)
          | .none => none
  | .BINARY op a b => do
      let s ← typeOf Γ.env ρ a
      let t ← typeOf Γ.env ρ b
      match Scalars.binary op with
      | .value u => do
          let left := isComparison u && isPointer t && isZero a
          let right := isComparison u && isPointer s && isZero b
          let (v, m, X) ← operand left m (load Γ.env (some s) (eval Γ ρ m a))
          let (w, m, Y) ← operand right m (load Γ.env (some t) (eval Γ ρ m b))
          guard (apart X Y)
          let r ← Cop.sem_binary_operation Γ.env u v (operandType left s) w (operandType right t) m
          return (.value r, m, X ++ Y)
      | .comma => do
          let (_, m, X) ← load Γ.env (some s) (eval Γ ρ m a)
          let (w, m, Y) ← load Γ.env (some t) (eval Γ ρ m b)
          return (.value w, m, settle X ++ Y)
      | .both => do
          let (v, m, X) ← load Γ.env (some s) (eval Γ ρ m a)
          if ← Cop.bool_val v s m then
            let (w, m, Y) ← load Γ.env (some t) (eval Γ ρ m b)
            return (.value (Val.of_bool (← Cop.bool_val w t m)), m, settle X ++ Y)
          else return (.value (Val.of_bool false), m, settle X)
      | .either => do
          let (v, m, X) ← load Γ.env (some s) (eval Γ ρ m a)
          if ← Cop.bool_val v s m then return (.value (Val.of_bool true), m, settle X)
          else
            let (w, m, Y) ← load Γ.env (some t) (eval Γ ρ m b)
            return (.value (Val.of_bool (← Cop.bool_val w t m)), m, settle X ++ Y)
      | .assign => do
          let (.place p o, m, X) ← eval Γ ρ m a | none
          let (v, m, Y) ← load Γ.env (some t) (eval Γ ρ m b)
          guard (apart X Y)
          let w ← Cop.sem_cast v t s m
          let (m, Z) ← CSemantics.Objects.assign (shared Γ.env) s p o w m
          guard (apart (effects (X ++ Y)) Z)
          return (.value w, m, X ++ Y ++ Z)
      | .update u => do
          let (.place p o, m, X) ← eval Γ ρ m a | none
          let (v, m, Y) ← load Γ.env (some t) (eval Γ ρ m b)
          let (old, R) ← CSemantics.Objects.fetch (shared Γ.env) s m (.place p o)
          guard (apart (X ++ R) Y)
          let r ← Cop.sem_binary_operation Γ.env u old s v t m
          let w ← Cop.sem_cast r (← ok (Ctyping.type_binop u s t)) s m
          let (m, Z) ← CSemantics.Objects.assign (shared Γ.env) s p o w m
          guard (apart (effects (X ++ Y)) Z)
          return (.value w, m, X ++ R ++ Y ++ Z)
  | .INDEX a b => do
      let s ← typeOf Γ.env ρ a
      let t ← typeOf Γ.env ρ b
      let (v, m, X) ← load Γ.env (some s) (eval Γ ρ m a)
      let (w, m, Y) ← load Γ.env (some t) (eval Γ ρ m b)
      guard (apart X Y)
      let r ← Cop.sem_binary_operation Γ.env .Oadd v s w t m
      return (← pointer r, m, X ++ Y)
  | .MEMBEROF a f => do
      let (.place b o, m, X) ← eval Γ ρ m a | none
      return (← CSemantics.Objects.member (shared Γ.env) f (← typeOf Γ.env ρ a) b o, m, X)
  | .MEMBEROFPTR a f => do
      let (.Vptr b o, m, X) ← load Γ.env (typeOf Γ.env ρ a) (eval Γ ρ m a) | none
      let .Tpointer t _ ← decay <$> typeOf Γ.env ρ a | none
      return (← CSemantics.Objects.member (shared Γ.env) f t b o, m, X)
  | .QUESTION c a b => do
      let s ← typeOf Γ.env ρ a
      let t ← typeOf Γ.env ρ b
      let r ← branchType s t a b
      let (v, m, X) ← load Γ.env (typeOf Γ.env ρ c) (eval Γ ρ m c)
      if ← Cop.bool_val v (← typeOf Γ.env ρ c) m then
        let null := isPointer t && isZero a
        let (w, m, Y) ← operand null m (load Γ.env (some s) (eval Γ ρ m a))
        return (.value (← Cop.sem_cast w (operandType null s) r m), m, settle X ++ Y)
      else
        let null := isPointer s && isZero b
        let (w, m, Y) ← operand null m (load Γ.env (some t) (eval Γ ρ m b))
        return (.value (← Cop.sem_cast w (operandType null t) r m), m, settle X ++ Y)
  | .CAST n (.SINGLE_INIT a) => do
      let (v, m, X) ← load Γ.env (typeOf Γ.env ρ a) (eval Γ ρ m a)
      return (.value (← Cop.sem_cast v (← typeOf Γ.env ρ a) (← typeName ρ n) m), m, X)
  | .CALL f as => do
      let (.Vptr b o, m, X) ← load Γ.env (typeOf Γ.env ρ f) (eval Γ ρ m f) | none
      guard (o == POfs.zero)
      let .fun_case_f ts r cc := Cop.classify_fun (← typeOf Γ.env ρ f) | none
      let (vs, m, Y) ← evalArgs Γ ρ m as ts
      guard (apart X Y)
      let (v, m, Z) ← Γ.call b (.Tfunction ts r cc) vs m
      return (.value v, m, settle (X ++ Y) ++ Z)
  | _ => none
termination_by e => sizeOf e
decreasing_by all_goals (simp_wf <;> omega)

/-- Arguments are converted to the types of the parameters. -/
def evalArgs (Γ : Ctx) (ρ : Scope) (m : Mem) :
    List expression → List Ty → Option (Out (List Val))
  | [], [] => some ([], m, [])
  | a :: as, t :: ts => do
      let (v, m, X) ← load Γ.env (typeOf Γ.env ρ a) (eval Γ ρ m a)
      let w ← Cop.sem_cast v (← typeOf Γ.env ρ a) t m
      let (ws, m, Y) ← evalArgs Γ ρ m as ts
      guard (apart X Y)
      return (w :: ws, m, X ++ Y)
  | _, _ => none
termination_by es => sizeOf es
decreasing_by all_goals (simp_wf <;> omega)
end

/-- The value of an expression. -/
def value (Γ : Ctx) (ρ : Scope) (m : Mem) (e : expression) : Option (Out Val) :=
  load Γ.env (typeOf Γ.env ρ e) (eval Γ ρ m e)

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

/-- The value for a part, with its type. -/
def Source.value (Γ : Ctx) (ρ : Scope) (m : Mem) : Source → Option (Ty × Out Val)
  | .expr e => do return (← typeOf Γ.env ρ e, ← Objects.value Γ ρ m e)
  | .number n => some (int, Scalars.number .IInt n, m, [])
  | .null => do return (pointerToVoid, ← nullPointer m)

/-- Each part is assigned by a full expression. -/
def assignAll (Γ : Ctx) (ρ : Scope) (b : Block) : List Step → Mem → Option (Out Unit)
  | [], m => some ((), m, [])
  | s :: ss, m => do
      let (t, v, m, X) ← s.source.value Γ ρ m
      let w ← Cop.sem_cast v t s.type m
      let (m, Y) ← CSemantics.Objects.assign (shared Γ.env) s.type b s.offset w m
      guard (apart (effects X) Y)
      after (X ++ Y) (assignAll Γ ρ b ss m)

end LCC.Cparser.ElabProof.Objects
