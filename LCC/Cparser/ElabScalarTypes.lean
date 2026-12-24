/-
  Integer types in the Cabs semantics: the meaning of specifiers and
  literals, the conversions of ISO C, and operators on typed values. The
  rules are written from the standard and do not use Elab. Arithmetic on
  values is that of CompCert's Cop.
-/
import LCC.Cparser.Cabs
import LCC.Cparser.Machine
import LCC.Cfrontend.Cop

namespace LCC.Cparser.ElabProof.Scalars

abbrev Kind := C.ikind

/-! ## Types -/

/-- Whether an object of the type has 64 bits. Only long depends on the
    machine. -/
def wide : Kind → Bool
  | .ILong | .IULong => Machine.config.sizeof_long == 8
  | .ILongLong | .IULongLong => true
  | _ => false

def bits : Kind → Nat
  | .IBool | .IChar | .ISChar | .IUChar => 8
  | .IShort | .IUShort => 16
  | .IInt | .IUInt => 32
  | k => if wide k then 64 else 32

def signed : Kind → Bool
  | .IChar => Machine.config.char_signed
  | .ISChar | .IShort | .IInt | .ILong | .ILongLong => true
  | _ => false

def rank : Kind → Nat
  | .IBool => 0
  | .IChar | .ISChar | .IUChar => 1
  | .IShort | .IUShort => 2
  | .IInt | .IUInt => 3
  | .ILong | .IULong => 4
  | .ILongLong | .IULongLong => 5

def unsignedOf : Kind → Kind
  | .IChar | .ISChar => .IUChar
  | .IShort => .IUShort
  | .IInt => .IUInt
  | .ILong => .IULong
  | .ILongLong => .IULongLong
  | k => k

/-- The integer promotions. Every type of smaller rank fits in int. -/
def promote (k : Kind) : Kind := if rank k < rank .IInt then .IInt else k

/-- The usual arithmetic conversions, for integer types. -/
def usual (a b : Kind) : Kind :=
  let a := promote a
  let b := promote b
  if signed a == signed b then (if rank b ≤ rank a then a else b)
  else
    let (s, u) := if signed a then (a, b) else (b, a)
    if rank s ≤ rank u then u
    else if bits u < bits s then s
    else unsignedOf s

/-- The representation of a type in CompCert C. -/
def machineType (k : Kind) : Ctypes.type :=
  let sign := if signed k then Ctypes.signedness.Signed else .Unsigned
  match k with
  | .IBool => .Tint .IBool .Unsigned Ctypes.noattr
  | .IChar | .ISChar | .IUChar => .Tint .I8 sign Ctypes.noattr
  | .IShort | .IUShort => .Tint .I16 sign Ctypes.noattr
  | .IInt | .IUInt => .Tint .I32 sign Ctypes.noattr
  | .ILong | .IULong | .ILongLong | .IULongLong =>
      if wide k then .Tlong sign Ctypes.noattr else .Tint .I32 sign Ctypes.noattr

/-- The words of a specifier, counted. Their order is free in C. -/
structure Words where
  bool : Nat := 0
  char : Nat := 0
  short : Nat := 0
  int : Nat := 0
  long : Nat := 0
  signed : Nat := 0
  unsigned : Nat := 0
  deriving DecidableEq

def Words.add (w : Words) : spec_elem → Option Words
  | .SpecType .T_Bool => some {w with bool := w.bool + 1}
  | .SpecType .Tchar => some {w with char := w.char + 1}
  | .SpecType .Tshort => some {w with short := w.short + 1}
  | .SpecType .Tint => some {w with int := w.int + 1}
  | .SpecType .Tlong => some {w with long := w.long + 1}
  | .SpecType .Tsigned => some {w with signed := w.signed + 1}
  | .SpecType .Tunsigned => some {w with unsigned := w.unsigned + 1}
  | _ => none

/-- The combinations that the standard lists. -/
def Words.kind : Words → Option Kind
  | ⟨1, 0, 0, 0, 0, 0, 0⟩ => some .IBool
  | ⟨0, 1, 0, 0, 0, 0, 0⟩ => some .IChar
  | ⟨0, 1, 0, 0, 0, 1, 0⟩ => some .ISChar
  | ⟨0, 1, 0, 0, 0, 0, 1⟩ => some .IUChar
  | ⟨0, 0, 1, 0, 0, 0, 0⟩ | ⟨0, 0, 1, 1, 0, 0, 0⟩
  | ⟨0, 0, 1, 0, 0, 1, 0⟩ | ⟨0, 0, 1, 1, 0, 1, 0⟩ => some .IShort
  | ⟨0, 0, 1, 0, 0, 0, 1⟩ | ⟨0, 0, 1, 1, 0, 0, 1⟩ => some .IUShort
  | ⟨0, 0, 0, 1, 0, 0, 0⟩ | ⟨0, 0, 0, 0, 0, 1, 0⟩ | ⟨0, 0, 0, 1, 0, 1, 0⟩ => some .IInt
  | ⟨0, 0, 0, 0, 0, 0, 1⟩ | ⟨0, 0, 0, 1, 0, 0, 1⟩ => some .IUInt
  | ⟨0, 0, 0, 0, 1, 0, 0⟩ | ⟨0, 0, 0, 1, 1, 0, 0⟩
  | ⟨0, 0, 0, 0, 1, 1, 0⟩ | ⟨0, 0, 0, 1, 1, 1, 0⟩ => some .ILong
  | ⟨0, 0, 0, 0, 1, 0, 1⟩ | ⟨0, 0, 0, 1, 1, 0, 1⟩ => some .IULong
  | ⟨0, 0, 0, 0, 2, 0, 0⟩ | ⟨0, 0, 0, 1, 2, 0, 0⟩
  | ⟨0, 0, 0, 0, 2, 1, 0⟩ | ⟨0, 0, 0, 1, 2, 1, 0⟩ => some .ILongLong
  | ⟨0, 0, 0, 0, 2, 0, 1⟩ | ⟨0, 0, 0, 1, 2, 0, 1⟩ => some .IULongLong
  | _ => none

/-- Qualifiers, storage classes and types that are not integers give none. -/
def specified (ss : List spec_elem) : Option Kind := do (← ss.foldlM Words.add {}).kind

/-! ## Literals -/

def digit (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (10 + c.toNat - 'a'.toNat)
  else if 'A' ≤ c && c ≤ 'F' then some (10 + c.toNat - 'A'.toNat)
  else none

/-- The value of the leading digits and the characters after them. -/
def digits (base acc : Nat) : List Char → Nat × List Char
  | [] => (acc, [])
  | c :: cs =>
      match digit c with
      | some d => if d < base then digits base (acc * base + d) cs else (acc, c :: cs)
      | none => (acc, c :: cs)

/-- Whether a suffix has a u, and how many times l occurs. -/
def suffix : List Char → Option (Bool × Nat)
  | [] => some (false, 0)
  | ['u'] | ['U'] => some (true, 0)
  | ['l'] | ['L'] => some (false, 1)
  | ['l', 'l'] | ['L', 'L'] => some (false, 2)
  | ['u', 'l'] | ['u', 'L'] | ['U', 'l'] | ['U', 'L']
  | ['l', 'u'] | ['L', 'u'] | ['l', 'U'] | ['L', 'U'] => some (true, 1)
  | ['u', 'l', 'l'] | ['u', 'L', 'L'] | ['U', 'l', 'l'] | ['U', 'L', 'L']
  | ['l', 'l', 'u'] | ['L', 'L', 'u'] | ['l', 'l', 'U'] | ['L', 'L', 'U'] => some (true, 2)
  | _ => none

/-- The types a literal can have, in the order in which they are tried. A
    decimal literal has an unsigned type only if its suffix says so. -/
def candidates (decimal unsigned : Bool) (longs : Nat) : List Kind :=
  let sizes : List (Kind × Kind) :=
    [(.IInt, .IUInt), (.ILong, .IULong), (.ILongLong, .IULongLong)]
  (sizes.drop longs).flatMap fun (s, u) =>
    if unsigned then [u] else if decimal then [s] else [s, u]

def fits (n : Nat) (k : Kind) : Bool := n < 2 ^ (if signed k then bits k - 1 else bits k)

/-- The value and type of an integer literal, from its spelling. -/
def literal (s : String) : Option (Nat × Kind) := do
  let (base, cs) := match s.toList with
    | '0' :: 'x' :: rest | '0' :: 'X' :: rest => (16, rest)
    | '0' :: rest => (8, '0' :: rest)
    | rest => (10, rest)
  let (n, rest) := digits base 0 cs
  guard (rest.length < cs.length)
  let (u, longs) ← suffix rest
  let k ← (candidates (base == 10) u longs).find? (fits n)
  return (n, k)

/-- An unprefixed constant of one character has the value of a char and
    type int. -/
def character (c : Nat) : Option Int :=
  if c < 256 then
    some (if signed .IChar && 128 ≤ c then Int.ofNat c - 256 else Int.ofNat c)
  else none

/-! ## Values -/

/-- A value with the type of the expression that it comes from. -/
structure Value where
  kind : Kind
  val : Val

/-- The representation of a number at a type of at least 32 bits. -/
def number (k : Kind) (n : Int) : Val :=
  if wide k then .Vlong (I64.repr n) else .Vint (I32.repr n)

def ofBool (b : Bool) : Value := ⟨.IInt, Val.of_bool b⟩

def Value.convert (a : Value) (k : Kind) : Option Value := do
  return ⟨k, ← Cop.sem_cast a.val (machineType a.kind) (machineType k) Mem.empty⟩

def Value.truth (a : Value) : Option Bool :=
  Cop.bool_val a.val (machineType a.kind) Mem.empty

/-- Negation and complement have the promoted type, `!` has type int. -/
def Value.unary (op : Cop.unary_operation) (a : Value) : Option Value := do
  let v ← Cop.sem_unary_operation op a.val (machineType a.kind) Mem.empty
  return ⟨if op = .Onotbool then .IInt else promote a.kind, v⟩

def isShift : Cop.binary_operation → Bool
  | .Oshl | .Oshr => true
  | _ => false

def isComparison : Cop.binary_operation → Bool
  | .Oeq | .One | .Olt | .Ogt | .Ole | .Oge => true
  | _ => false

/-- The type of a result. A shift promotes its operands separately and
    has the type of the left one. -/
def binaryKind (op : Cop.binary_operation) (a b : Kind) : Kind :=
  if isComparison op then .IInt else if isShift op then promote a else usual a b

def Value.binary (op : Cop.binary_operation) (a b : Value) : Option Value := do
  let v ← Cop.sem_binary_operation (PTree.empty _) op a.val (machineType a.kind)
    b.val (machineType b.kind) Mem.empty
  return ⟨binaryKind op a.kind b.kind, v⟩

/-- `x + 1` or `x - 1` at the promoted type, converted to the type of x. -/
def Value.step (d : Cop.incr_or_decr) (a : Value) : Option Value := do
  let one : Value := ⟨.IInt, .Vint I32.one⟩
  (← a.binary (match d with | .Incr => .Oadd | .Decr => .Osub) one).convert a.kind

end LCC.Cparser.ElabProof.Scalars
