/-
  LCC — Lean C Compiler
  Packed integer initializers: byte-level correspondence and agreement with
  the verified semantics of the byte-swap builtins.
-/
import LCC.Cparser.PackedStructs
import LCC.Common.Builtins0

namespace LCC.Cparser.PackedStructs
open Cutil Ceval

private theorem byte_value (x : Int) :
    ((BitVec.ofInt 8 x).toNat : Int) = x % 256 := by
  rw [BitVec.toNat_ofInt, show ((2 ^ 8 : Nat) : Int) = 256 by decide]
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))

private theorem bytes_snoc (n : Nat) (x : Int) :
    bytes_of_int (n + 1) x =
    bytes_of_int n x ++ [BitVec.ofInt 8 (x / 256 ^ n)] := by
  induction n generalizing x with
  | zero => simp [bytes_of_int]
  | succ n ih =>
    rw [bytes_of_int, ih, Int.ediv_ediv_of_nonneg (by decide : (0 : Int) ≤ 256),
      ← Int.pow_succ', bytes_of_int, List.cons_append]

private theorem fold_bytes (n : Nat) (x : Int) :
    (List.range n).foldl (fun acc i => acc * 256 + extractByte x i) 0 =
    int_of_bytes (bytes_of_int n (unsigned64 x)).reverse := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, ih, bytes_snoc, List.reverse_append]
    simp only [List.reverse_singleton, List.singleton_append, List.foldl_cons, List.foldl_nil,
      extractByte, int_of_bytes, byte_value, Int.add_comm]

private theorem unsigned_mod (x : Int) : unsigned64 x = x % 2 ^ 64 := by
  unfold unsigned64 signed64
  dsimp only
  change _ = x % 18446744073709551616
  split <;> split <;> omega

private theorem signed_mod (x : Int) : signed64 x % 2 ^ 64 = x % 2 ^ 64 := by
  unfold signed64
  dsimp only
  change _ % 18446744073709551616 = x % 18446744073709551616
  split <;> omega

private theorem lowBits (n : Nat) (hn : n ≤ 8) {x y : Int}
    (h : x % 2 ^ 64 = y % 2 ^ 64) : bytes_of_int n x = bytes_of_int n y := by
  have hd : (2 : Int) ^ (n * 8) ∣ 2 ^ 64 := by
    refine ⟨2 ^ (64 - n * 8), ?_⟩
    rw [← Int.pow_add, Nat.add_sub_of_le (by omega)]
  apply bytes_of_int_mod
  rw [← Int.emod_emod_of_dvd x hd, h, Int.emod_emod_of_dvd y hd]

/-- Re-encoding the value represented by an arbitrary list of bytes is
    exact, including leading zero bytes. -/
theorem bytes_recompose (bs : List Byte) :
    bytes_of_int bs.length (int_of_bytes bs) = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have hb : (b.toNat : Int) < 256 := by
      have := b.isLt
      omega
    simp only [List.length_cons, int_of_bytes, bytes_of_int]
    have hdiv : ((b.toNat : Int) + int_of_bytes bs * 256) / 256 = int_of_bytes bs := by
      omega
    rw [hdiv, ih]
    congr 1
    apply BitVec.eq_of_toNat_eq
    have := byte_value ((b.toNat : Int) + int_of_bytes bs * 256)
    omega

/-- Actual PackedStructs constant folding reverses precisely the stored
    bytes, even when its signed 64-bit normalization changes the integer. -/
theorem byteswapInt_encoding (n : Nat) (x : Int) (hn : n ≤ 8) :
    encode_int n (byteswapInt n x) = (encode_int n x).reverse := by
  have hu : bytes_of_int n (unsigned64 x) = bytes_of_int n x := by
    apply lowBits _ hn
    rw [unsigned_mod, Int.emod_emod]
  have hs : bytes_of_int n (byteswapInt n x) = (bytes_of_int n x).reverse := by
    rw [byteswapInt, fold_bytes, hu, lowBits _ hn (signed_mod _)]
    have := bytes_recompose (bytes_of_int n x).reverse
    rwa [List.length_reverse, length_bytes_of_int] at this
  unfold encode_int rev_if_be
  rw [hs]
  cases Archi.big_endian <;> rfl

theorem byteswapInt_involution (n : Nat) (x : Int) (hn : n ≤ 8) :
    encode_int n (byteswapInt n (byteswapInt n x)) = encode_int n x := by
  rw [byteswapInt_encoding _ _ hn, byteswapInt_encoding _ _ hn, List.reverse_reverse]

private theorem encode_repr16 (x : Int) :
    encode_int 2 (I32.unsigned (I32.repr x)) = encode_int 2 x := by
  unfold encode_int
  congr 1
  apply bytes_of_int_mod
  rw [I32.unsigned_repr_eq, Int.emod_emod_of_dvd x
    (by decide : (2 : Int) ^ (2 * 8) ∣ I32.modulus)]

private theorem encode_repr32 (x : Int) :
    encode_int 4 (I32.unsigned (I32.repr x)) = encode_int 4 x := by
  unfold encode_int
  congr 1
  apply bytes_of_int_mod
  rw [I32.unsigned_repr_eq]
  exact Int.emod_emod _ _

private theorem encode_repr64 (x : Int) :
    encode_int 8 (I64.unsigned (I64.repr x)) = encode_int 8 x := by
  unfold encode_int
  congr 1
  apply bytes_of_int_mod
  rw [I64.unsigned_repr_eq]
  exact Int.emod_emod _ _

/-- Applying the actual built-in read operation to a packed 16-bit
    initializer recovers the original low 16 bits. -/
theorem swapped_read16 (x : Int) :
    standard_builtin_sem .BI_i16_bswap [.Vint (I32.repr (byteswapInt 2 x))] =
      some (.Vint (I32.zero_ext 16 (I32.repr x))) := by
  change some (Val.Vint (I32.repr (decode_int
    (encode_int 2 (I32.unsigned (I32.repr (byteswapInt 2 x)))).reverse))) = _
  rw [encode_repr16, byteswapInt_encoding _ _ (by decide), List.reverse_reverse,
    ← encode_repr16 x, decode_encode_int_2]

theorem swapped_read32 (x : Int) :
    standard_builtin_sem .BI_i32_bswap [.Vint (I32.repr (byteswapInt 4 x))] =
      some (.Vint (I32.repr x)) := by
  change some (Val.Vint (I32.repr (decode_int
    (encode_int 4 (I32.unsigned (I32.repr (byteswapInt 4 x)))).reverse))) = _
  rw [encode_repr32, byteswapInt_encoding _ _ (by decide), List.reverse_reverse,
    ← encode_repr32 x, decode_encode_int_4]

theorem swapped_read64 (x : Int) :
    standard_builtin_sem .BI_i64_bswap [.Vlong (I64.repr (byteswapInt 8 x))] =
      some (.Vlong (I64.repr x)) := by
  change some (Val.Vlong (I64.repr (decode_int
    (encode_int 8 (I64.unsigned (I64.repr (byteswapInt 8 x)))).reverse))) = _
  rw [encode_repr64, byteswapInt_encoding _ _ (by decide), List.reverse_reverse,
    ← encode_repr64 x, decode_encode_int_8]


/-- Read a packed integer as the generated unsigned builtin does. A single
    byte needs no conversion. Larger representations use their corresponding
    standard builtin. -/
def readPacked (n : Nat) (x : Int) : Option Val :=
  match n with
  | 1 => some (.Vint (I32.zero_ext 8 (I32.repr x)))
  | 2 => standard_builtin_sem .BI_i16_bswap [.Vint (I32.repr x)]
  | 4 => standard_builtin_sem .BI_i32_bswap [.Vint (I32.repr x)]
  | 8 => standard_builtin_sem .BI_i64_bswap [.Vlong (I64.repr x)]
  | _ => none

def unsignedValue (n : Nat) (x : Int) : Option Val :=
  match n with
  | 1 => some (.Vint (I32.zero_ext 8 (I32.repr x)))
  | 2 => some (.Vint (I32.zero_ext 16 (I32.repr x)))
  | 4 => some (.Vint (I32.repr x))
  | 8 => some (.Vlong (I64.repr x))
  | _ => none

theorem swapped_read8 (x : Int) :
    I32.zero_ext 8 (I32.repr (byteswapInt 1 x)) = I32.zero_ext 8 (I32.repr x) := by
  have he (y : Int) : encode_int 1 (I32.unsigned (I32.repr y)) = encode_int 1 y := by
    apply encode_int_8_mod
    rw [I32.unsigned_repr_eq, Int.emod_emod_of_dvd _ (by decide : (2 : Int)^8 ∣ I32.modulus)]
  rw [← decode_encode_int_1, ← decode_encode_int_1, he, he, byteswapInt_encoding _ _ (by decide)]
  rfl

theorem swapped_read (ik : C.ikind) (x : Int) :
    readPacked (sizeof_ikind ik) (byteswapInt (sizeof_ikind ik) x) =
    unsignedValue (sizeof_ikind ik) x := by
  cases ik <;> first
    | exact swapped_read16 x
    | exact swapped_read32 x
    | exact swapped_read64 x
    | exact congrArg (fun i => some (Val.Vint i)) (swapped_read8 x)

/-- For any marked field of a top-level struct initializer folded to an
    integer by Ceval, the production rewrite emits a literal with reversed
    bytes. Reading those bits with the standard builtin recovers the
    original unsigned representation. Other fields and their order need
    not be specified by the caller. -/
theorem transfDecl_swapped_member
    (set : SwapSet) (loc : C.location) (env : Env.t) (sto : C.storage)
    (id tag : C.ident) (ty : C.typ) (fields : List (C.field × C.init))
    (f : C.field) (e : C.exp) (n : Int) (ik : C.ikind) (text : String)
    (hm : (f, .Init_single e) ∈ fields)
    (hs : isSwapped set tag f.fld_name = true)
    (hc : constant_expr env f.fld_typ e = some (.CInt n ik text)) :
    ∃ fields' lit,
      (transfDecl set loc env ⟨sto, id, ty, some (.Init_struct tag fields)⟩).init =
        some (.Init_struct tag fields') ∧
      (f, .Init_single ⟨.EConst (.CInt lit ik ""), e.etyp⟩) ∈ fields' ∧
      encode_int (sizeof_ikind ik) lit = (encode_int (sizeof_ikind ik) n).reverse ∧
      readPacked (sizeof_ikind ik) lit = unsignedValue (sizeof_ikind ik) n := by
  obtain ⟨fuel, hf⟩ : ∃ fuel, init_budget (.Init_struct tag fields) = fuel + 2 := by
    unfold init_budget budget_of_nodes
    exact ⟨8 * init_nodes (.Init_struct tag fields) + 1022, by omega⟩
  simp only [transfDecl, C.decl.init, transfInit, hf]
  rw [transfInitFuel]
  refine ⟨_, byteswapInt (sizeof_ikind ik) n, rfl, ?_,
    byteswapInt_encoding _ _ (by cases ik <;> decide), swapped_read _ _⟩
  apply List.mem_map.mpr
  exact ⟨(f, .Init_single e), hm, by simp [hs, transfInitFuel, hc]⟩

end LCC.Cparser.PackedStructs
