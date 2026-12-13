/-
  LCC — Lean C Compiler
  Little-endian scalar argument marshalling for the IA32 cdecl stack.
  This layer concerns machine words, not abstract memory blocks.
-/
import LCC.X86_32.Conventions

namespace LCC.X86_32

/-- Concrete register/stack scalar values. Pointer-sized machine words use
    `int`; this is not a conversion from the 64-bit core's Vptr. -/
inductive Scalar where
  | int (x : Int32)
  | long (x : Int64)
  | single (x : Float32')
  | double (x : Float)
  deriving Repr

def Scalar.typ : Scalar → Typ
  | .int _ => .Tint
  | .long _ => .Tlong
  | .single _ => .Tsingle
  | .double _ => .Tfloat

def Scalar.val : Scalar → Val
  | .int x => .Vint x
  | .long x => .Vlong x
  | .single x => .Vsingle x
  | .double x => .Vfloat x

/-- The low word has the smaller address. -/
def Scalar.encode : Scalar → List Int32
  | .int x => [x]
  | .long x => [I64.loword x, I64.hiword x]
  | .single x => [Float32'.to_bits x]
  | .double x => [I64.loword (Float.to_bits x), I64.hiword (Float.to_bits x)]

def decode : Typ → List Int32 → Option (Scalar × List Int32)
  | .Tint, x :: xs => some (.int x, xs)
  | .Tlong, lo :: hi :: xs => some (.long (I64.ofwords hi lo), xs)
  | .Tsingle, x :: xs => some (.single (Float32'.of_bits x), xs)
  | .Tfloat, lo :: hi :: xs => some (.double (Float.of_bits (I64.ofwords hi lo)), xs)
  | _, _ => none

theorem decode_encode (v : Scalar) (xs : List Int32) :
    decode v.typ (v.encode ++ xs) = some (v, xs) := by
  cases v <;> simp [Scalar.typ, Scalar.encode, decode, I64.ofwords_recompose,
    Float.of_to_bits, Float32'.of_to_bits]

theorem encode_length (v : Scalar) :
    (v.encode.length : Int) = slot_typesize v.typ := by
  cases v <;> rfl

def pack (vs : List Scalar) := vs.flatMap Scalar.encode

def unpack : List Typ → List Int32 → Option (List Scalar × List Int32)
  | [], xs => some ([], xs)
  | t :: ts, xs => do
      let (v, xs') ← decode t xs
      let (vs, rest) ← unpack ts xs'
      return (v :: vs, rest)

/-- Argument stacks round-trip, including the exact tail beyond this
    signature, the order of split words and the bit patterns of NaNs. -/
theorem unpack_pack (vs : List Scalar) (tail : List Int32) :
    unpack (vs.map Scalar.typ) (pack vs ++ tail) = some (vs, tail) := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    change unpack (v.typ :: vs.map Scalar.typ) ((v.encode ++ pack vs) ++ tail) = _
    rw [List.append_assoc, unpack, decode_encode]
    simp [ih]

theorem pack_length (vs : List Scalar) :
    ((pack vs).length : Int) = words (vs.map Scalar.typ) := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    change ((v.encode ++ pack vs).length : Int) = _
    simp [words, encode_length, ih]

/-- The word buffer has exactly the size demanded by the real convention,
    and is decoded using the types obtained from the generated locations. -/
theorem stack_call (s : Signature) (vs : List Scalar) (tail : List Int32)
    (h : vs.map Scalar.typ = proj_sig_args s) :
    ((pack vs).length : Int) = size_arguments s ∧
    unpack ((loc_arguments s).map (typ_rpair Loc.type)) (pack vs ++ tail) =
      some (vs, tail) := by
  rw [size_exact, pack_length, loc_arguments, arguments_typed, ← h, unpack_pack]
  exact ⟨rfl, rfl⟩

end LCC.X86_32
