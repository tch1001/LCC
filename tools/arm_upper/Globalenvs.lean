/-- `Genv.shift_symbol_address_32`. -/
theorem shift_symbol_address_32 (ge : T F V) (id : Ident) (ofs : Ptrofs)
    (n : Int32) (_hptr : Archi.ptr64 = false) :
    symbol_address ge id (POfs.add ofs (POfs.of_int n)) =
      Val.add (symbol_address ge id ofs) (.Vint n) := by
  cases h : find_symbol ge id <;> simp [symbol_address, Val.add, h, POfs.of_int_eq]

/-- `Genv.shift_symbol_address_64` (vacuous here). -/
theorem shift_symbol_address_64 (ge : T F V) (id : Ident) (ofs : Ptrofs)
    (n : Int64) (hptr : Archi.ptr64 = true) :
    symbol_address ge id (POfs.add ofs (POfs.of_int64 n)) =
      Val.addl (symbol_address ge id ofs) (.Vlong n) :=
  nomatch hptr

/-- Decoding `size_chunk_nat chunk` zero bytes yields the chunk's zero value,
    in either byte order. -/
private theorem decode_val_zero_bytes (chunk : MemoryChunk) :
    decode_val chunk (List.replicate (size_chunk_nat chunk) (.Byte 0#8)) =
      (match chunk with
       | .Mbool | .Mint8unsigned | .Mint8signed | .Mint16unsigned
       | .Mint16signed | .Mint32 => Vzero
       | .Mint64 => .Vlong 0#64
       | .Mfloat32 => .Vsingle Float32'.zero
       | .Mfloat64 => .Vfloat Float.zero
       | .Many32 | .Many64 => Vundef) := by
  have hb : ∀ n, proj_bytes (List.replicate n (.Byte 0#8)) = some (List.replicate n 0#8) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simp only [List.replicate_succ, proj_bytes, ih]
  have hd : ∀ n, decode_int (List.replicate n 0#8) = 0 := by
    have h0 : ∀ n, int_of_bytes (List.replicate n 0#8) = 0 := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => rw [List.replicate_succ, int_of_bytes, ih]; rfl
    intro n
    unfold decode_int rev_if_be
    split
    · rw [List.reverse_replicate, h0]
    · exact h0 n
  unfold decode_val
  rw [hb]
  cases chunk <;> simp only [hd] <;> rfl
