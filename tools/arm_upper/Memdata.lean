theorem size_chunk_Mptr : size_chunk Mptr = 4 := rfl

theorem align_chunk_Mptr : align_chunk Mptr = 4 := rfl

private theorem encode_int64 (i : Int64) :
    encode_int 8 (I64.unsigned i) =
      encode_int 4 (I32.unsigned (if Archi.big_endian then I64.hiword i else I64.loword i)) ++
      encode_int 4 (I32.unsigned (if Archi.big_endian then I64.loword i else I64.hiword i)) := by
  unfold encode_int rev_if_be
  rw [bytes_of_int64]
  cases Archi.big_endian <;> simp

private theorem int_of_four_bytes (bs : List Byte) (h : bs.length = 4) :
    I32.unsigned (I32.repr (int_of_bytes bs)) = int_of_bytes bs := by
  have hb := int_of_bytes_range bs
  rw [h, show (2 : Int) ^ (4 * 8) = I32.modulus by decide] at hb
  rw [I32.unsigned_repr_eq, Int.emod_eq_of_lt hb.1 hb.2]

private theorem decode_halves (lo hi : List Byte) (hl : lo.length = 4) (hh : hi.length = 4) :
    I64.repr (int_of_bytes (lo ++ hi)) =
      I64.ofwords (I32.repr (int_of_bytes hi)) (I32.repr (int_of_bytes lo)) := by
  rw [int_of_bytes_append, hl, I64.ofwords_add, int_of_four_bytes lo hl,
    int_of_four_bytes hi hh, Int.add_comm]

private theorem decode_int64 (a b : List Byte) (ha : a.length = 4) (hb : b.length = 4) :
    I64.repr (decode_int (a ++ b)) =
      I64.ofwords (I32.repr (decode_int (if Archi.big_endian then a else b)))
        (I32.repr (decode_int (if Archi.big_endian then b else a))) := by
  unfold decode_int rev_if_be
  cases Archi.big_endian
  · exact decode_halves a b ha hb
  · simp only [↓reduceIte, List.reverse_append]
    exact decode_halves _ _ (by simp [hb]) (by simp [ha])

/-- `Memdata.decode_val_int64`. The relation is `lessdef` because a wide read
    of a fragment is undefined although a narrow one can recover it. -/
theorem decode_val_int64 (l1 l2 : List Memval)
    (h1 : l1.length = 4) (h2 : l2.length = 4) (_h : Archi.ptr64 = false) :
    Val.lessdef
      (decode_val Mint64 (l1 ++ l2))
      (Val.longofwords
        (decode_val Mint32 (if Archi.big_endian then l1 else l2))
        (decode_val Mint32 (if Archi.big_endian then l2 else l1))) := by
  cases hpa : proj_bytes l1 with
  | none =>
    simp only [decode_val, proj_bytes_append, hpa, Archi.ptr64, Bool.false_eq_true, ↓reduceIte]
    exact .lessdef_undef _
  | some x =>
    cases hpb : proj_bytes l2 with
    | none =>
      simp only [decode_val, proj_bytes_append, hpa, hpb, Archi.ptr64, Bool.false_eq_true,
        ↓reduceIte]
      exact .lessdef_undef _
    | some y =>
      have he := decode_int64 x y ((length_proj_bytes _ _ hpa).trans h1)
        ((length_proj_bytes _ _ hpb).trans h2)
      cases he' : Archi.big_endian <;>
        simp only [he', Bool.false_eq_true, ↓reduceIte, decode_val, proj_bytes_append,
          hpa, hpb, Val.longofwords] at he ⊢ <;>
        rw [he] <;> exact .lessdef_refl _

/-- `Memdata.encode_val_int64`. -/
theorem encode_val_int64 (v : Val) (_h : Archi.ptr64 = false) :
    encode_val Mint64 v =
      encode_val Mint32 (if Archi.big_endian then Val.hiword v
                         else Val.loword v) ++
      encode_val Mint32 (if Archi.big_endian then Val.loword v
                         else Val.hiword v) := by
  cases v with
  | Vlong i =>
    have he := encode_int64 i
    cases hb : Archi.big_endian <;>
      simp only [hb, Bool.false_eq_true, ↓reduceIte, Val.hiword, Val.loword, encode_val] at he ⊢ <;>
      simp [inj_bytes, he]
  | _ => cases Archi.big_endian <;> rfl
