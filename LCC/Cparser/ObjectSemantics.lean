/-
  Typed semantics for units with objects in memory: globals, pointers,
  arrays, members of structures and unions, function pointers and void
  functions, over the integer types. Values, casts, operators and memory
  are those of CompCert (`Cop`, `Mem`).

  * An expression gives a value, the memory after its side effects and a
    log of its accesses. Operands whose order C leaves open must have logs
    without a conflict. So every order has the same result.
  * Reading an indeterminate value, an access without permission, an
    undefined operation and a fall off the end of a function with a result
    have no value.
  * All local objects of a function get their block on entry, in textual
    order. A block of the source starts and ends their lifetimes. For a
    tree without blocks the rules are those of Csem: allocate, bind the
    parameters, run, free.

  The budget is spent as in ScalarSemantics.
-/
import LCC.Cparser.ObjectMemory
import LCC.Cparser.ObjectTypes
import LCC.Cfrontend.Cop

namespace LCC.Cparser.CSemantics.Objects
open Ctypes (access_mode type_is_volatile)
open Scalars (Target select holds holdsList kindType literal)

/-! ## Accesses -/

/-- A pending write is a side effect that no sequence point has completed. -/
inductive Touch where
  | read | write | pending
  deriving DecidableEq, Repr

/-- An access to the bytes from `lo` to `hi` of a block. -/
structure Access where
  touch : Touch
  block : Block
  lo : Int
  hi : Int
  deriving DecidableEq, Repr

abbrev Log := List Access

def Access.clash (a b : Access) : Bool :=
  a.block == b.block && decide (a.lo < b.hi) && decide (b.lo < a.hi) &&
    (a.touch != .read || b.touch != .read)

/-- No access of one log conflicts with one of the other. -/
def apart (X Y : Log) : Bool := X.all fun a => Y.all fun b => !a.clash b

/-- The effect of a sequence point. -/
def settle (X : Log) : Log :=
  X.map fun a => match a.touch with | .pending => { a with touch := .write } | _ => a

def effects (X : Log) : Log := X.filter (·.touch == .pending)

/-- The accesses to the first blocks of the memory. -/
def before (n : Block) (X : Log) : Log := X.filter fun a => decide (Pos.lt a.block n)

/-! ## Loads and stores -/

/-- What an expression denotes: an object or function, or a value. -/
inductive Item where
  | place (b : Block) (o : Ptrofs)
  | value (v : Val)

/-- A result, the memory after it and the accesses made for it. -/
abbrev Out (α : Type) := α × Mem × Log

/-- Where the global names and the string literals of a unit live. -/
structure Layout where
  symbol : Nat → Option Block
  literal : C.constant → Option Block

/-- A call of the function in a block, at the type of the caller. -/
abbrev Oracle := Block → Ctypes.type → List Val → Mem → Option (Out Val)

/-- Everything an activation knows. `slots` has its local objects. -/
structure Ctx where
  names : Names
  layout : Layout
  call : Oracle
  slots : List (Nat × Block)

def span (k : Touch) (b : Block) (o : Ptrofs) (n : Int) : Log :=
  [⟨k, b, POfs.unsigned o, POfs.unsigned o + n⟩]

/-- The value in an object. An array or function gives its address, and so
    does a structure, whose bytes are read by the assignment. -/
def fetch (N : Names) (t : Ctypes.type) (m : Mem) : Item → Option (Val × Log)
  | .value v => some (v, [])
  | .place b o =>
      match access_mode t with
      | .By_value chunk => do
          guard (!type_is_volatile t)
          let v ← Mem.loadv chunk m (.Vptr b o)
          guard (v != .Vundef)
          return (v, span .read b o (size_chunk chunk))
      | .By_reference => some (.Vptr b o, [])
      | .By_copy => some (.Vptr b o, span .read b o (N.size t))
      | .By_nothing => none

/-- Structures may only overlap completely. -/
def separate (b : Block) (o : Ptrofs) (c : Block) (q : Ptrofs) (n : Int) : Bool :=
  c != b || POfs.unsigned q == POfs.unsigned o ||
    decide (POfs.unsigned q + n ≤ POfs.unsigned o) || decide (POfs.unsigned o + n ≤ POfs.unsigned q)

/-- Store a value of type `t`, for a structure the bytes at its address. -/
def assign (N : Names) (t : Ctypes.type) (b : Block) (o : Ptrofs) (v : Val) (m : Mem) :
    Option (Mem × Log) :=
  match access_mode t with
  | .By_value chunk => do
      guard (!type_is_volatile t)
      return (← Mem.storev chunk m (.Vptr b o) v, span .pending b o (size_chunk chunk))
  | .By_copy =>
      match v with
      | .Vptr c q => do
          let a := Ctypes.alignof_blockcopy N.env t
          guard (decide (a ∣ POfs.unsigned q) && decide (a ∣ POfs.unsigned o) &&
            separate b o c q (N.size t))
          let bytes ← Mem.loadbytes m c (POfs.unsigned q) (N.size t)
          return (← Mem.storebytes m b (POfs.unsigned o) bytes, span .pending b o (N.size t))
      | _ => none
  | _ => none

/-- The value after an evaluation at type `t`. -/
def rvalue (N : Names) (t : C.typ) (r : Option (Out Item)) : Option (Out Val) := do
  let (i, m, X) ← r
  let (v, Y) ← fetch N (← N.type t) m i
  return (v, m, X ++ Y)

def pointer : Val → Option Item
  | .Vptr b o => some (.place b o)
  | _ => none

/-- The member of the object at an address of a structure or union type. -/
def member (N : Names) (f : String) (t : Ctypes.type) (b : Block) (o : Ptrofs) : Option Item :=
  let at' (r : Res (Int × Ctypes.bitfield)) : Option Item := match r with
    | .ok (d, .Full) => some (.place b (POfs.add o (POfs.repr d)))
    | _ => none
  match t with
  | .Tstruct s _ => do at' (Ctypes.field_offset N.env (atom f) (← PTree.get s N.env).co_members)
  | .Tunion s _ => do at' (Ctypes.union_field_offset N.env (atom f) (← PTree.get s N.env).co_members)
  | _ => none

/-- One more or one less, converted back to the type of the object. -/
def stepped (N : Names) (d : Cop.incr_or_decr) (v : Val) (t : Ctypes.type) (m : Mem) : Option Val := do
  Cop.sem_cast (← Cop.sem_incrdecr N.env d v t m) (Cop.incrdecr_type t) t m

/-! ## Expressions -/

mutual
/-- The meaning of an expression. The left operand goes first where C
    leaves the order open. -/
def eval (Γ : Ctx) (m : Mem) : C.exp → Option (Out Item)
  | .mk (.EConst c) _ =>
      match c with
      | .CInt n k _ => some (.value (literal k n), m, [])
      | .CEnum _ n => some (.value (literal .IInt n), m, [])
      | .CFloat .. => none
      | c => do return (.place (← Γ.layout.literal c) POfs.zero, m, [])
  | .mk (.ESizeof t) _ => do
      return (.value (Vptrofs (POfs.repr (Γ.names.size (← Γ.names.type t)))), m, [])
  | .mk (.EAlignof t) _ => do
      return (.value (Vptrofs (POfs.repr (Ctypes.alignof Γ.names.env (← Γ.names.type t)))), m, [])
  | .mk (.EVar id) _ => do
      let b ← (Γ.slots.lookup id.stamp).or (Γ.layout.symbol id.stamp)
      return (.place b POfs.zero, m, [])
  | .mk (.EUnop op e) _ =>
      match op with
      | .Oderef => do
          let (v, m, X) ← rvalue Γ.names e.etyp (eval Γ m e)
          return (← pointer v, m, X)
      | .Oaddrof => do
          let (.place b o, m, X) ← eval Γ m e | none
          return (.value (.Vptr b o), m, X)
      | .Odot f => do
          let (.place b o, m, X) ← eval Γ m e | none
          return (← member Γ.names f (← Γ.names.type e.etyp) b o, m, X)
      | .Oarrow f => do
          let (.Vptr b o, m, X) ← rvalue Γ.names e.etyp (eval Γ m e) | none
          let .Tpointer t _ ← Γ.names.type e.etyp | none
          return (← member Γ.names f t b o, m, X)
      | op =>
          match Scalars.unary op with
          | .value u => do
              let (v, m, X) ← rvalue Γ.names e.etyp (eval Γ m e)
              return (.value (← Cop.sem_unary_operation u v (← Γ.names.type e.etyp) m), m, X)
          | .same => do
              let (v, m, X) ← rvalue Γ.names e.etyp (eval Γ m e)
              return (.value v, m, X)
          | .step d first => do
              let (.place b o, m, X) ← eval Γ m e | none
              let t ← Γ.names.type e.etyp
              let (old, Y) ← fetch Γ.names t m (.place b o)
              let new ← stepped Γ.names d old t m
              let (m, Z) ← assign Γ.names t b o new m
              guard (apart (effects X) Z)
              return (.value (if first then new else old), m, X ++ Y ++ Z)
          | .none => none
  | .mk (.EBinop op a b tyop) _ =>
      match op with
      | .Oindex => do
          let (v, m, X) ← rvalue Γ.names a.etyp (eval Γ m a)
          let (w, m, Y) ← rvalue Γ.names b.etyp (eval Γ m b)
          guard (apart X Y)
          let r ← Cop.sem_binary_operation Γ.names.env .Oadd v (← Γ.names.type a.etyp) w
            (← Γ.names.type b.etyp) m
          return (← pointer r, m, X ++ Y)
      | op =>
          match Scalars.binary op with
          | .value u => do
              let (v, m, X) ← rvalue Γ.names a.etyp (eval Γ m a)
              let (w, m, Y) ← rvalue Γ.names b.etyp (eval Γ m b)
              guard (apart X Y)
              let r ← Cop.sem_binary_operation Γ.names.env u v (← Γ.names.type a.etyp) w
                (← Γ.names.type b.etyp) m
              return (.value r, m, X ++ Y)
          | .comma => do
              let (_, m, X) ← rvalue Γ.names a.etyp (eval Γ m a)
              let (w, m, Y) ← rvalue Γ.names b.etyp (eval Γ m b)
              return (.value w, m, settle X ++ Y)
          | .both => do
              let (v, m, X) ← rvalue Γ.names a.etyp (eval Γ m a)
              if ← Cop.bool_val v (← Γ.names.type a.etyp) m then
                let (w, m, Y) ← rvalue Γ.names b.etyp (eval Γ m b)
                return (.value (Val.of_bool (← Cop.bool_val w (← Γ.names.type b.etyp) m)), m,
                  settle X ++ Y)
              else return (.value (Val.of_bool false), m, settle X)
          | .either => do
              let (v, m, X) ← rvalue Γ.names a.etyp (eval Γ m a)
              if ← Cop.bool_val v (← Γ.names.type a.etyp) m then
                return (.value (Val.of_bool true), m, settle X)
              else
                let (w, m, Y) ← rvalue Γ.names b.etyp (eval Γ m b)
                return (.value (Val.of_bool (← Cop.bool_val w (← Γ.names.type b.etyp) m)), m,
                  settle X ++ Y)
          | .assign => do
              let (.place p o, m, X) ← eval Γ m a | none
              let (v, m, Y) ← rvalue Γ.names b.etyp (eval Γ m b)
              guard (apart X Y)
              let t ← Γ.names.type a.etyp
              let w ← Cop.sem_cast v (← Γ.names.type b.etyp) t m
              let (m, Z) ← assign Γ.names t p o w m
              guard (apart (effects (X ++ Y)) Z)
              return (.value w, m, X ++ Y ++ Z)
          | .update u => do
              let (.place p o, m, X) ← eval Γ m a | none
              let (v, m, Y) ← rvalue Γ.names b.etyp (eval Γ m b)
              let t ← Γ.names.type a.etyp
              let (old, R) ← fetch Γ.names t m (.place p o)
              guard (apart (X ++ R) Y)
              let r ← Cop.sem_binary_operation Γ.names.env u old t v (← Γ.names.type b.etyp) m
              let w ← Cop.sem_cast r (← Γ.names.type tyop) t m
              let (m, Z) ← assign Γ.names t p o w m
              guard (apart (effects (X ++ Y)) Z)
              return (.value w, m, X ++ R ++ Y ++ Z)
          | .none => none
  | .mk (.EConditional c a b) ty => do
      let (v, m, X) ← rvalue Γ.names c.etyp (eval Γ m c)
      if ← Cop.bool_val v (← Γ.names.type c.etyp) m then
        let (w, m, Y) ← rvalue Γ.names a.etyp (eval Γ m a)
        return (.value (← Cop.sem_cast w (← Γ.names.type a.etyp) (← Γ.names.type ty) m), m,
          settle X ++ Y)
      else
        let (w, m, Y) ← rvalue Γ.names b.etyp (eval Γ m b)
        return (.value (← Cop.sem_cast w (← Γ.names.type b.etyp) (← Γ.names.type ty) m), m,
          settle X ++ Y)
  | .mk (.ECast t e) _ => do
      let (v, m, X) ← rvalue Γ.names e.etyp (eval Γ m e)
      return (.value (← Cop.sem_cast v (← Γ.names.type e.etyp) (← Γ.names.type t) m), m, X)
  | .mk (.ECall f args) _ => do
      let (.Vptr b o, m, X) ← rvalue Γ.names f.etyp (eval Γ m f) | none
      guard (o == POfs.zero)
      let .fun_case_f ts r cc := Cop.classify_fun (← Γ.names.type f.etyp) | none
      let (vs, m, Y) ← evalArgs Γ m args ts
      guard (apart X Y)
      let (v, m, Z) ← Γ.call b (.Tfunction ts r cc) vs m
      return (.value v, m, settle (X ++ Y) ++ Z)
  | .mk (.ECompound ..) _ => none

/-- Arguments are converted to the types of the parameters. -/
def evalArgs (Γ : Ctx) (m : Mem) : List C.exp → List Ctypes.type → Option (Out (List Val))
  | [], [] => some ([], m, [])
  | a :: as, t :: ts => do
      let (v, m, X) ← rvalue Γ.names a.etyp (eval Γ m a)
      let w ← Cop.sem_cast v (← Γ.names.type a.etyp) t m
      let (ws, m, Y) ← evalArgs Γ m as ts
      guard (apart X Y)
      return (w :: ws, m, X ++ Y)
  | _, _ => none
end

/-- The value of an expression. -/
def value (Γ : Ctx) (m : Mem) (e : C.exp) : Option (Out Val) := rvalue Γ.names e.etyp (eval Γ m e)

def test (Γ : Ctx) (m : Mem) (e : C.exp) : Option (Out Bool) := do
  let (v, m, X) ← value Γ m e
  return (← Cop.bool_val v (← Γ.names.type e.etyp) m, m, X)

end LCC.Cparser.CSemantics.Objects
