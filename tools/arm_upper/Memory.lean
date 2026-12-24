private theorem aligned_halves {ofs : Int} (ha : align_chunk .Mint64 ∣ ofs) :
    align_chunk .Mint32 ∣ ofs ∧ align_chunk .Mint32 ∣ (ofs + 4) := by
  have h : (4 : Int) ∣ ofs := Int.dvd_trans ⟨2, rfl⟩ ha
  exact ⟨h, Int.dvd_add h (Int.dvd_refl 4)⟩

/-- An eight-byte access does not wrap around the address space. -/
private theorem add_four {o : Ptrofs} (h : I32.unsigned o + 8 ≤ I32.modulus) :
    I32.unsigned (I32.add o (I32.repr 4)) = I32.unsigned o + 4 := by
  simp only [I32.add, I32.unsigned, I32.repr, I32.modulus] at *
  rw [BitVec.toNat_add, show (BitVec.ofInt 32 4).toNat = 4 from rfl, Nat.mod_eq_of_lt (by omega)]
  omega

/-- Memory.v `Mem.load_int64_split`. -/
theorem load_int64_split (m : Mem) (b : Block) (ofs : Int) (v : Val)
    (h : load .Mint64 m b ofs = some v) (hp : Archi.ptr64 = false) :
    ∃ v1 v2,
      load .Mint32 m b ofs = some (if Archi.big_endian then v1 else v2) ∧
      load .Mint32 m b (ofs + 4) = some (if Archi.big_endian then v2 else v1) ∧
      Val.lessdef v (Val.longofwords v1 v2) := by
  obtain ⟨ha1, ha2⟩ := aligned_halves (load_valid_access m .Mint64 b ofs v h).2
  obtain ⟨bytes, hb, rfl⟩ := load_loadbytes .Mint64 m b ofs v h
  obtain ⟨l1, l2, h1, h2, rfl⟩ := loadbytes_split m b ofs 4 4 _ hb (by decide) (by decide)
  have h3 := decode_val_int64 l1 l2 (loadbytes_length _ _ _ _ _ h1)
    (loadbytes_length _ _ _ _ _ h2) hp
  have e1 := loadbytes_load .Mint32 m b ofs l1 h1 ha1
  have e2 := loadbytes_load .Mint32 m b (ofs + 4) l2 h2 ha2
  refine ⟨_, _, ?_, ?_, h3⟩ <;> cases Archi.big_endian <;> assumption

/-- Memory.v `Mem.loadv_int64_split`. -/
theorem loadv_int64_split (m : Mem) (a v : Val)
    (h : loadv .Mint64 m a = some v) (hp : Archi.ptr64 = false) :
    ∃ v1 v2,
      loadv .Mint32 m a = some (if Archi.big_endian then v1 else v2) ∧
      loadv .Mint32 m (Val.add a (Vint (I32.repr 4))) =
        some (if Archi.big_endian then v2 else v1) ∧
      Val.lessdef v (Val.longofwords v1 v2) := by
  cases a with
  | Vptr b o =>
    have hle : I32.unsigned o + 8 ≤ I32.modulus := by
      by_cases hle : I32.unsigned o + 8 ≤ I32.modulus
      · exact hle
      · simp [loadv, size_chunk, hle] at h
    obtain ⟨v1, v2, h1, h2, h3⟩ := load_int64_split m b _ v (loadv_load _ b o v m h) hp
    refine ⟨v1, v2, ?_, ?_, h3⟩
    · simp only [loadv, size_chunk, POfs.unsigned]
      rw [if_pos (by omega)]
      exact h1
    · simp only [Val.add, loadv, size_chunk, POfs.unsigned, add_four hle]
      rw [if_pos (by omega)]
      exact h2
  | _ => exact nomatch h

/-- Memory.v `Mem.store_int64_split`. -/
theorem store_int64_split (m : Mem) (b : Block) (ofs : Int) (v : Val)
    (m' : Mem) (h : store .Mint64 m b ofs v = some m')
    (hp : Archi.ptr64 = false) :
    ∃ m1,
      store .Mint32 m b ofs (if Archi.big_endian then Val.hiword v
                             else Val.loword v) = some m1 ∧
      store .Mint32 m1 b (ofs + 4) (if Archi.big_endian then Val.loword v
                                    else Val.hiword v) = some m' := by
  obtain ⟨ha1, ha2⟩ := aligned_halves (store_valid_access_3 .Mint64 m b ofs v m' h).2
  have hs := store_storebytes m b ofs .Mint64 v m' h
  rw [encode_val_int64 v hp] at hs
  obtain ⟨m1, h1, h2⟩ := storebytes_split m b ofs _ _ m' hs
  rw [encode_val_length] at h2
  exact ⟨m1, storebytes_store m b ofs .Mint32 _ m1 h1 ha1,
    storebytes_store m1 b (ofs + 4) .Mint32 _ m' h2 ha2⟩

/-- Memory.v `Mem.storev_int64_split`. -/
theorem storev_int64_split (m : Mem) (a v : Val) (m' : Mem)
    (h : storev .Mint64 m a v = some m') (hp : Archi.ptr64 = false) :
    ∃ m1,
      storev .Mint32 m a (if Archi.big_endian then Val.hiword v
                          else Val.loword v) = some m1 ∧
      storev .Mint32 m1 (Val.add a (Vint (I32.repr 4)))
        (if Archi.big_endian then Val.loword v
         else Val.hiword v) = some m' := by
  cases a with
  | Vptr b o =>
    have hle : I32.unsigned o + 8 ≤ I32.modulus := by
      by_cases hle : I32.unsigned o + 8 ≤ I32.modulus
      · exact hle
      · simp [storev, size_chunk, hle] at h
    obtain ⟨m1, h1, h2⟩ := store_int64_split m b _ v m' (storev_store _ b o v m m' h) hp
    refine ⟨m1, ?_, ?_⟩
    · simp only [storev, size_chunk, POfs.unsigned]
      rw [if_pos (by omega)]
      exact h1
    · simp only [Val.add, storev, size_chunk, POfs.unsigned, add_four hle]
      rw [if_pos (by omega)]
      exact h2
  | _ => exact nomatch h
