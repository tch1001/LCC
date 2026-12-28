/-
  Typed semantics for units with objects in memory: globals, pointers,
  arrays, members of structures and unions, function pointers and void
  functions, over the arithmetic types. Values, casts, operators and memory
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
import LCC.Common.Events

namespace LCC.Cparser.CSemantics.Objects
open Ctypes (intsize signedness)
open Ctypes (access_mode type_is_volatile)
open Scalars (Target select holds holdsList kindType literal)

/-! ## Accesses -/

/-- A pending write is a side effect that no sequence point has completed.
    An update adds a number to the integer in its bytes, and nothing else
    depends on what was there. -/
inductive Touch where
  | read | write | pending | update
  deriving DecidableEq, Repr

/-- An access to the bytes from `lo` to `hi` of a block, or an event of an external function. -/
inductive Access where
  | bytes (touch : Touch) (block : Block) (lo hi : Int)
  | event (e : Event)
  deriving DecidableEq, Repr

abbrev Log := List Access

/-- C does not fix the order of two events either. Two updates of the same
    integer give the same sum in both orders. -/
def Access.clash : Access → Access → Bool
  | .bytes k b lo hi, .bytes k' b' lo' hi' =>
      b == b' && decide (lo < hi') && decide (lo' < hi) && (k != .read || k' != .read) &&
        !(k == .update && k' == .update && lo == lo' && hi == hi')
  | .event _, .event _ => true
  | _, _ => false

/-- No access of one log conflicts with one of the other. -/
def apart (X Y : Log) : Bool := X.all fun a => Y.all fun b => !a.clash b

/-- The effect of a sequence point. -/
def settle (X : Log) : Log := X.map fun
  | .bytes .pending b lo hi => .bytes .write b lo hi
  | a => a

def effects (X : Log) : Log := X.filter fun
  | .bytes .pending _ _ _ => true
  | _ => false

/-- The read of an object and the pending write to it at the end of a log
    become one update. This is the log of `x++` when nothing uses its value. -/
def fuse (X : Log) : Log :=
  match X.reverse with
  | .bytes .pending b lo hi :: .bytes .read b' lo' hi' :: Y =>
      if b = b' ∧ lo = lo' ∧ hi = hi' then (.bytes .update b lo hi :: Y).reverse else X
  | _ => X

/-- A log without updates. -/
def plain (X : Log) : Bool := X.all fun
  | .bytes .update _ _ _ => false
  | _ => true

/-- The events, and the accesses to the first blocks of the memory. -/
def before (n : Block) (X : Log) : Log := X.filter fun
  | .bytes _ b _ _ => decide (Pos.lt b n)
  | .event _ => true

/-- The events in the order of evaluation. -/
def events (X : Log) : Trace := X.filterMap fun
  | .event e => some e
  | .bytes .. => none

/-! ## Loads and stores -/

/-- What an expression denotes: an object or function, a bit-field, or a
    value. A bit-field has a carrier of size `sz` at an address, and there
    `width` bits from `pos` on, as in `Ctypes.bitfield`. -/
inductive Item where
  | place (b : Block) (o : Ptrofs)
  | bits (b : Block) (o : Ptrofs) (sz : intsize) (sg : signedness) (pos width : Int)
  | value (v : Val)

/-- A result, the memory after it and the accesses made for it. -/
abbrev Out (α : Type) := α × Mem × Log

/-- Where the global names and the string literals of a unit live. -/
structure Layout where
  symbol : Nat → Option Block
  literal : C.constant → Option Block

/-- A call of the function in a block, at the type of the caller. -/
abbrev Oracle := Block → Ctypes.type → List Val → Mem → Option (Out Val)

def span (k : Touch) (b : Block) (o : Ptrofs) (n : Int) : Log :=
  [.bytes k b (POfs.unsigned o) (POfs.unsigned o + n)]

/-- The type of a bit-field: a narrow one is signed, because `int` has its
    values. As in `Ctypes.type_member`. -/
def memberType (sz : intsize) (sg : signedness) (width : Int) : Ctypes.type :=
  .Tint sz (if width < Ctypes.bitsize_intsize sz then .Signed else sg) Ctypes.noattr

/-- The bits lie in the carrier. -/
def fits (sz : intsize) (pos width : Int) : Bool :=
  decide (0 ≤ pos) && decide (0 < width) && decide (width ≤ Ctypes.bitsize_intsize sz) &&
    decide (pos + width ≤ Cop.bitsize_carrier sz)

/-- The accesses of a type to a carrier. -/
def carrierSpan (k : Touch) (b : Block) (o : Ptrofs) (sz : intsize) : Log :=
  span k b o (size_chunk (Cop.chunk_for_carrier sz))

/-- The bits of the carrier `n` from `pos` on become those of `p`, as in
    `Cop.store_bitfield`. -/
def insertBits (pos width : Int) (n p : Int32) : Int32 :=
  let mask := I32.shl (I32.repr ((2 : Int) ^ width.toNat - 1)) (I32.repr pos)
  I32.or (I32.shl (I32.zero_ext width.toNat p) (I32.repr pos)) (I32.and n (I32.not mask))

/-- The contents of a carrier. -/
def carrier (m : Mem) (b : Block) (o : Ptrofs) (sz : intsize) : Option Int32 :=
  match Mem.loadv (Cop.chunk_for_carrier sz) m (.Vptr b o) with
  | some (.Vint c) => some c
  | _ => none

/-- The value in an object. An array or function gives its address, and so
    does a structure, whose bytes are read by the assignment. -/
def fetch (K : Composites) (t : Ctypes.type) (m : Mem) : Item → Option (Val × Log)
  | .value v => some (v, [])
  | .bits b o sz sg pos width => do
      guard (decide (t = memberType sz sg width) && fits sz pos width)
      return (.Vint (Cop.bitfield_extract sz sg pos width (← carrier m b o sz)),
        carrierSpan .read b o sz)
  | .place b o =>
      match access_mode t with
      | .By_value chunk => do
          guard (!type_is_volatile t)
          let v ← Mem.loadv chunk m (.Vptr b o)
          guard (v != .Vundef)
          return (v, span .read b o (size_chunk chunk))
      | .By_reference => some (.Vptr b o, [])
      | .By_copy => some (.Vptr b o, span .read b o (K.size t))
      | .By_nothing => none

/-- Structures may only overlap completely. -/
def separate (b : Block) (o : Ptrofs) (c : Block) (q : Ptrofs) (n : Int) : Bool :=
  c != b || POfs.unsigned q == POfs.unsigned o ||
    decide (POfs.unsigned q + n ≤ POfs.unsigned o) || decide (POfs.unsigned o + n ≤ POfs.unsigned q)

/-- Store a value of type `t`, for a structure the bytes at its address. -/
def assign (K : Composites) (t : Ctypes.type) (b : Block) (o : Ptrofs) (v : Val) (m : Mem) :
    Option (Out Unit) :=
  match access_mode t with
  | .By_value chunk => do
      guard (!type_is_volatile t)
      return ((), ← Mem.storev chunk m (.Vptr b o) v, span .pending b o (size_chunk chunk))
  | .By_copy =>
      match v with
      | .Vptr c q => do
          let a := Ctypes.alignof_blockcopy K.env t
          guard (decide (a ∣ POfs.unsigned q) && decide (a ∣ POfs.unsigned o) &&
            separate b o c q (K.size t))
          let bytes ← Mem.loadbytes m c (POfs.unsigned q) (K.size t)
          return ((), ← Mem.storebytes m b (POfs.unsigned o) bytes,
            span .read c q (K.size t) ++ span .pending b o (K.size t))
      | _ => none
  | _ => none

/-- The type to which an assignment to an item converts. The assignments that
    come from initializers have the declared type of a bit-field in the tree. -/
def Item.type (t : Ctypes.type) : Item → Ctypes.type
  | .bits _ _ sz sg _ width => memberType sz sg width
  | _ => t

/-- Store into an object or bit-field. The result is the value of the
    assignment. A bit-field takes the low bits, and its carrier must have been
    written before, as in CompCert C. -/
def store (K : Composites) (t : Ctypes.type) (i : Item) (v : Val) (m : Mem) : Option (Out Val) :=
  match i with
  | .place b o => do
      let (_, m, Z) ← assign K t b o v m
      return (v, m, Z)
  | .bits b o sz sg pos width =>
      match v with
      | .Vint n => do
          guard (fits sz pos width)
          let c := insertBits (Cop.first_bit sz pos width) width (← carrier m b o sz) n
          return (.Vint (Cop.bitfield_normalize sz sg width n),
            ← Mem.storev (Cop.chunk_for_carrier sz) m (.Vptr b o) (.Vint c),
            carrierSpan .read b o sz ++ carrierSpan .pending b o sz)
      | _ => none
  | .value _ => none

/-- The bytes before the start of a block from `malloc`. Only `free` writes there. -/
abbrev margin : Int := size_chunk Mptr

/-- The use of a value of type `t`. After the end of its object C gives a
    pointer no value, and comparisons have none, so the use conflicts with
    `free`. The bytes of a structure are read anyway. -/
def look (t : Ctypes.type) (v : Val) : Option Log :=
  match access_mode t with
  | .By_copy | .By_nothing => some []
  | _ => match v with
    | .Vundef => none
    | .Vptr b _ => some [.bytes .read b (-margin) 0]
    | _ => some []

/-- The value in the object of an operand of type `t`. -/
def load (K : Composites) (t : Ctypes.type) (r : Option (Out Item)) : Option (Out Val) := do
  let (i, m, X) ← r
  let (v, Y) ← fetch K t m i
  return (v, m, X ++ Y)

/-- A value of type `t` for an operator. -/
def use (t : Ctypes.type) (o : Out Val) : Option (Out Val) :=
  (look t o.1).map fun Z => (o.1, o.2.1, o.2.2 ++ Z)

/-- The value of an operand of type `t`. -/
def rvalue (K : Composites) (t : Ctypes.type) (r : Option (Out Item)) : Option (Out Val) :=
  (load K t r).bind (use t)

/-! ## Operators

The operands come with their types, which C fixes without evaluation. An
operand that is evaluated later is a function of the memory. -/

def pointer : Val → Option Item
  | .Vptr b o => some (.place b o)
  | _ => none

/-- The member of the object at an address of a structure or union type. -/
def member (K : Composites) (f : String) (t : Ctypes.type) (b : Block) (o : Ptrofs) : Option Item :=
  let at' (r : Res (Int × Ctypes.bitfield)) : Option Item := match r with
    | .ok (d, .Full) => some (.place b (POfs.add o (POfs.repr d)))
    | .ok (d, .Bits sz sg pos width) => some (.bits b (POfs.add o (POfs.repr d)) sz sg pos width)
    | _ => none
  match t with
  | .Tstruct s _ => do at' (Ctypes.field_offset K.env (K.atom f) (← PTree.get s K.env).co_members)
  | .Tunion s _ => do
      at' (Ctypes.union_field_offset K.env (K.atom f) (← PTree.get s K.env).co_members)
  | _ => none

/-- Where the structure is whose member is taken. The value of a structure, as in
    `f().x`, is the address of its bytes. -/
def Item.base : Item → Option (Block × Ptrofs)
  | .place b o | .value (.Vptr b o) => some (b, o)
  | _ => none

/-- One more or one less, converted back to the type of the object. -/
def stepped (K : Composites) (d : Cop.incr_or_decr) (v : Val) (t : Ctypes.type) (m : Mem) :
    Option Val := do
  Cop.sem_cast (← Cop.sem_incrdecr K.env d v t m) (Cop.incrdecr_type t) t m

def evalUnary (K : Composites) (op : C.unary_operator) (t : Ctypes.type) (r : Option (Out Item)) :
    Option (Out Item) :=
  match op with
  | .Oderef => do
      -- An address is not used before the access to the object there.
      let (v, m, X) ← load K t r
      return (← pointer v, m, X)
  | .Oaddrof => do
      let (.place b o, m, X) ← r | none
      return (.value (.Vptr b o), m, X)
  | .Odot f => do
      let (i, m, X) ← r
      let (b, o) ← i.base
      return (← member K f t b o, m, X)
  | .Oarrow f => do
      let (.Vptr b o, m, X) ← load K t r | none
      let .Tpointer t _ := Ctypes.typeconv t | none
      return (← member K f t b o, m, X)
  | op =>
      match Scalars.unary op with
      | .value u => do
          let (v, m, X) ← rvalue K t r
          return (.value (← Cop.sem_unary_operation u v t m), m, X)
      | .same => do
          -- The operand has an arithmetic type. The value is not used here, as in a comma.
          let (v, m, X) ← load K t r
          return (.value v, m, X)
      | .step d first => do
          let (i, m, X) ← r
          let (old, Y) ← fetch K t m i
          let new ← stepped K d old t m
          let (new, m, Z) ← store K t i new m
          guard (apart (effects X) Z)
          return (.value (if first then new else old), m, X ++ Y ++ Z)
      | .none => none

/-- The truth value of the second operand of a logical operator. -/
def evalSecond (K : Composites) (t : Ctypes.type) (X : Log) (r : Option (Out Item)) :
    Option (Out Item) := do
  let (w, m, Y) ← rvalue K t r
  return (.value (Val.of_bool (← Cop.bool_val w t m)), m, settle X ++ Y)

/-- `u` is the type in which a compound assignment computes. -/
def evalBinary (K : Composites) (op : C.binary_operator) (s t : Ctypes.type)
    (u : Option Ctypes.type) (l : Option (Out Item)) (r : Mem → Option (Out Item)) :
    Option (Out Item) :=
  match op with
  | .Oindex => do
      let (v, m, X) ← load K s l
      let (w, m, Y) ← rvalue K t (r m)
      guard (apart X Y)
      return (← pointer (← Cop.sem_binary_operation K.env .Oadd v s w t m), m, X ++ Y)
  | op =>
      match Scalars.binary op with
      | .value o => do
          let (v, m, X) ← rvalue K s l
          let (w, m, Y) ← rvalue K t (r m)
          guard (apart X Y)
          return (.value (← Cop.sem_binary_operation K.env o v s w t m), m, X ++ Y)
      | .comma => do
          -- The first value is dropped, the second one is used outside.
          let (_, m, X) ← load K s l
          let (w, m, Y) ← load K t (r m)
          return (.value w, m, settle X ++ Y)
      | .both => do
          let (v, m, X) ← rvalue K s l
          if ← Cop.bool_val v s m then evalSecond K t X (r m)
          else return (.value (Val.of_bool false), m, settle X)
      | .either => do
          let (v, m, X) ← rvalue K s l
          if ← Cop.bool_val v s m then return (.value (Val.of_bool true), m, settle X)
          else evalSecond K t X (r m)
      | .assign => do
          let (i, m, X) ← l
          let (v, m, Y) ← rvalue K t (r m)
          guard (apart X Y)
          let w ← Cop.sem_cast v t (i.type s) m
          let (w, m, Z) ← store K s i w m
          guard (apart (effects (X ++ Y)) Z)
          return (.value w, m, X ++ Y ++ Z)
      | .update q => do
          let (i, m, X) ← l
          let (v, m, Y) ← rvalue K t (r m)
          let (old, R) ← fetch K s m i
          guard (apart (X ++ R) Y)
          let w ← Cop.sem_cast (← Cop.sem_binary_operation K.env q old s v t m) (← u) s m
          let (w, m, Z) ← store K s i w m
          guard (apart (effects (X ++ Y)) Z)
          return (.value w, m, X ++ R ++ Y ++ Z)
      | .none => none

def isBool : Ctypes.type → Bool
  | .Tint .IBool _ _ => true
  | _ => false

/-- An operand of type `s` that is converted to `t`. Only a conversion to
    `_Bool` uses the value. -/
def operand (K : Composites) (s t : Ctypes.type) (r : Option (Out Item)) : Option (Out Val) :=
  if isBool t then rvalue K s r else load K s r

/-- The value of an operand of type `s`, converted to `t`. -/
def converted (K : Composites) (s t : Ctypes.type) (r : Option (Out Item)) : Option (Out Val) := do
  let (v, m, X) ← operand K s t r
  return (← Cop.sem_cast v s t m, m, X)

/-- `c ? a : b` of type `u`, with a condition of type `q`. -/
def evalConditional (K : Composites) (q s t u : Ctypes.type) (c : Option (Out Item))
    (a b : Mem → Option (Out Item)) : Option (Out Item) := do
  let (v, m, X) ← rvalue K q c
  let (w, m, Y) ← if ← Cop.bool_val v q m then converted K s u (a m) else converted K t u (b m)
  return (.value w, m, settle X ++ Y)

/-- The arguments are a function of the types of the parameters. -/
def evalCall (K : Composites) (φ : Oracle) (t : Ctypes.type) (f : Option (Out Item))
    (args : Mem → List Ctypes.type → Option (Out (List Val))) : Option (Out Item) := do
  let (.Vptr b o, m, X) ← load K t f | none
  guard (o == POfs.zero)
  let .fun_case_f ts r cc := Cop.classify_fun t | none
  let (vs, m, Y) ← args m ts
  guard (apart X Y)
  let (v, m, Z) ← φ b (.Tfunction ts r cc) vs m
  return (.value v, m, settle (X ++ Y) ++ Z)

/-- One more argument in front of others. -/
def evalMore (r : Option (Out Val)) (rs : Mem → Option (Out (List Val))) :
    Option (Out (List Val)) := do
  let (w, m, X) ← r
  let (ws, m, Y) ← rs m
  guard (apart X Y)
  return (w :: ws, m, X ++ Y)

/-! ## Expressions -/

/-- The number that a string of digits stands for. -/
def digits (base : Nat) (s : String) : Nat :=
  s.toList.foldl (fun n c => n * base + (if c.isDigit then c.toNat - 48 else c.toLower.toNat - 87)) 0

/-- A floating-point constant, rounded to nearest. An overflow is infinite,
    as the constant `1e10000` for `HUGE_VAL` in glibc's headers.
    The exponent of a hexadecimal constant is a power of 2. -/
def real (f : C.float_cst) (k : C.fkind) : Option Val :=
  let base := if f.hex then 16 else 10
  let m := digits base (f.intPart ++ f.fracPart)
  let e : Int := match f.exp.toList with
    | '-' :: cs => -(digits 10 (.ofList cs) : Int)
    | '+' :: cs => digits 10 (.ofList cs)
    | cs => digits 10 (.ofList cs)
  let e := e - (if f.hex then 4 else 1) * f.fracPart.length
  let b := Pos.ofNat (if f.hex then 2 else 10)
  match k with
  | .FFloat => do
      let x := if m = 0 then Float.to_single Float.zero else Float32'.from_parsed b (Pos.ofNat2 m) e
      return .Vsingle x
  | .FDouble => do
      let x := if m = 0 then Float.zero else Float.from_parsed b (Pos.ofNat2 m) e
      return .Vfloat x
  | _ => none

/-- Everything an activation knows. `slots` has the blocks of its local
    objects with their sizes. -/
structure Ctx where
  names : Names
  layout : Layout
  call : Oracle
  slots : List (Nat × Block × Int)

/-- The type of an expression as the machine sees it. -/
def Ctx.type (Γ : Ctx) (e : C.exp) : Option Ctypes.type := Γ.names.type e.etyp

def Ctx.find (Γ : Ctx) (i : Nat) : Option Block :=
  match Γ.slots.lookup i with
  | some (b, _) => some b
  | none => Γ.layout.symbol i

/-- The types for arguments after the parameters. A function with variable
    arguments gets them promoted, the others have none. -/
def Ctx.further (Γ : Ctx) (t : Ctypes.type) (args : List C.exp) : Option (List Ctypes.type) :=
  match Cop.classify_fun t with
  | .fun_case_f ts _ cc =>
      if cc.cc_vararg.isSome then
        (args.drop ts.length).mapM fun e => (Γ.type e).map Ctypes.default_argument_conversion
      else some []
  | .fun_default => some []

mutual
/-- The meaning of an expression. The left operand goes first where C
    leaves the order open. -/
def eval (Γ : Ctx) (m : Mem) : C.exp → Option (Out Item)
  | .mk (.EConst c) _ =>
      match c with
      | .CInt n k _ => some (.value (literal k n), m, [])
      | .CEnum _ n => some (.value (literal .IInt n), m, [])
      | .CFloat f k => do return (.value (← real f k), m, [])
      | c => do return (.place (← Γ.layout.literal c) POfs.zero, m, [])
  | .mk (.ESizeof t) _ => do
      return (.value (Vptrofs (POfs.repr (Γ.names.size (← Γ.names.type t)))), m, [])
  | .mk (.EAlignof t) _ => do
      return (.value (Vptrofs (POfs.repr (Ctypes.alignof Γ.names.env (← Γ.names.type t)))), m, [])
  | .mk (.EVar id) _ => do return (.place (← Γ.find id.stamp) POfs.zero, m, [])
  | .mk (.EUnop op e) _ => do evalUnary Γ.names.toComposites op (← Γ.type e) (eval Γ m e)
  | .mk (.EBinop op a b u) _ => do
      evalBinary Γ.names.toComposites op (← Γ.type a) (← Γ.type b) (Γ.names.type u) (eval Γ m a)
        fun m => eval Γ m b
  | .mk (.EConditional c a b) u => do
      evalConditional Γ.names.toComposites (← Γ.type c) (← Γ.type a) (← Γ.type b)
        (← Γ.names.type u) (eval Γ m c) (fun m => eval Γ m a) fun m => eval Γ m b
  | .mk (.ECast t e) _ => do
      let (v, m, X) ← converted Γ.names.toComposites (← Γ.type e) (← Γ.names.type t) (eval Γ m e)
      return (.value v, m, X)
  | .mk (.ECall f args) _ => do
      let t ← Γ.type f
      let us ← Γ.further t args
      evalCall Γ.names.toComposites Γ.call t (eval Γ m f) fun m ts => evalArgs Γ m args (ts ++ us)
  | .mk (.ECompound ..) _ => none

/-- Arguments are converted to the types of the parameters. -/
def evalArgs (Γ : Ctx) (m : Mem) : List C.exp → List Ctypes.type → Option (Out (List Val))
  | [], [] => some ([], m, [])
  | a :: as, t :: ts => do
      evalMore (converted Γ.names.toComposites (← Γ.type a) t (eval Γ m a))
        fun m => evalArgs Γ m as ts
  | _, _ => none
end

/-- The value of an expression. -/
def value (Γ : Ctx) (m : Mem) (e : C.exp) : Option (Out Val) := do
  load Γ.names.toComposites (← Γ.type e) (eval Γ m e)

/-- The types whose `++` and `--` add a number modulo the size of the object:
    `int` and `long`, signed or not. -/
def additive : Ctypes.type → Bool
  | .Tint .I32 _ a | .Tlong _ a => !a.attr_volatile
  | _ => false

/-- An expression that only counts when its value is not used: `x++`, `x--`,
    `++x` or `--x` on a variable of an additive type. -/
def counts (N : Names) : C.exp → Bool
  | .mk (.EUnop op (.mk (.EVar _) t)) _ =>
      (match Scalars.unary op with
        | .step _ _ => true
        | _ => false) &&
      (match N.type t with
        | some t => additive t
        | none => false)
  | _ => false

/-- The range of the first entry of a log can be read in `m` and has the bytes of an integer.
    Eight fragments of a `Vlong` load as that `long`, so a range that holds an integer need not
    have the bytes of one. -/
def solid (m : Mem) : Log → Bool
  | .bytes _ b lo hi :: _ =>
      match Mem.loadbytes m b lo (hi - lo) with
      | some vs => (proj_bytes vs).isSome
      | none => false
  | _ => false

/-- An expression statement. Its value is not used, so a counting expression
    leaves an update in the log, if its variable had the bytes of an integer
    before. Otherwise the log keeps the read and the write. -/
def discard (Γ : Ctx) (m : Mem) (e : C.exp) : Option (Out Val) := do
  let (v, m₁, X) ← value Γ m e
  return (v, m₁, if counts Γ.names e && solid m X then fuse X else X)

theorem discard_value {Γ : Ctx} {e : C.exp} (h : counts Γ.names e = false) (m : Mem) :
    discard Γ m e = value Γ m e := by
  simp only [discard, h, Bool.false_and, Bool.false_eq_true, if_false]
  cases value Γ m e <;> rfl

/-- The value of an expression converted to a type. -/
def valueAt (Γ : Ctx) (t : Ctypes.type) (m : Mem) (e : C.exp) : Option (Out Val) := do
  converted Γ.names.toComposites (← Γ.type e) t (eval Γ m e)

/-- The truth value of an expression. -/
def test (Γ : Ctx) (m : Mem) (e : C.exp) : Option (Out Bool) := do
  let t ← Γ.type e
  let (v, m, X) ← rvalue Γ.names.toComposites t (eval Γ m e)
  return (← Cop.bool_val v t m, m, X)

end LCC.Cparser.CSemantics.Objects
