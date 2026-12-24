/- Loads and stores of the assembly semantics, on flat memory. -/
import LCC.AArch64.Machine.Layout

namespace LCC.AArch64.Machine
open Asm

variable {A : Place} {zones : Zones} {m m' : Mem} {mem : Memory} {v addr : Val} {w wa : BitVec 64}
    {chunk : MemoryChunk}

theorem ofInt_natCast (n : Nat) : BitVec.ofInt 64 (n : Int) = BitVec.ofNat 64 n := BitVec.ofInt_natCast 64 n

theorem ofInt_unsigned (o : Ptrofs) : BitVec.ofInt 64 (POfs.unsigned o) = o := by
  simp only [POfs.unsigned, I64.unsigned, ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem ofInt_add_ofNat (o : Int) (k : Nat) : BitVec.ofInt 64 (o + k) = BitVec.ofInt 64 o + BitVec.ofNat 64 k := by
  rw [BitVec.ofInt_add, ofInt_natCast]

/-! ## Loads -/

theorem MemRel.bytes (rel : MemRel A m mem) {b : Block} {a : Address} (ha : A b = some a) (n : Nat) (o : Int) (pos : 0 ≤ o)
    (hp : Mem.range_perm m b o (o + n) .Cur .Readable) :
    Bytes A (Mem.getN n o (PMap.get b m.mem_contents)) mem (a + BitVec.ofInt 64 o) := by
  induction n generalizing o with
  | zero => trivial
  | succ n ih =>
    refine ⟨rel b o a pos ha (hp o (by omega)), ?_⟩
    have := ih (o + 1) (by omega) (fun x hx => hp x (by omega))
    rwa [show BitVec.ofInt 64 (o + 1) = BitVec.ofInt 64 o + 1 from ofInt_add_ofNat o 1, ← BitVec.add_assoc] at this

/-- Register contents after loading bytes that make the number `r`. -/
def loaded : MemoryChunk → Nat → BitVec 64
  | .Mint8signed, r => ((BitVec.ofNat 8 r).signExtend 32).setWidth 64
  | .Mint16signed, r => ((BitVec.ofNat 16 r).signExtend 32).setWidth 64
  | _, r => BitVec.ofNat 64 r

theorem setWidth_ofNat' {a b r : Nat} (h : a ≤ b) : (BitVec.ofNat b r).setWidth a = BitVec.ofNat a r := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  exact Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 h)

theorem repr_natCast (r : Nat) : I32.repr (r : Int) = BitVec.ofNat 32 r := BitVec.ofInt_natCast 32 r

theorem zero_ext_natCast {k r : Nat} (hk : k ≤ 32) (h : r < 2 ^ k) :
    I32.zero_ext k (I32.repr (r : Int)) = BitVec.ofNat 32 r := by
  rw [I32.zero_ext, repr_natCast, setWidth_ofNat' hk]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem check_value_eq {n : Nat} {q : Quantity} {l : List Memval} (h : check_value n v q l = true) :
    l = inj_value_rec n v q := by
  induction n generalizing l with
  | zero => cases l <;> first | rfl | simp [check_value] at h
  | succ n ih =>
    match l, h with
    | .Fragment v' q' i :: l, h =>
      simp only [check_value, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, h⟩ := h
      rw [ih h]; rfl
    | [], h => simp [check_value] at h
    | .Undef :: _, h => simp [check_value] at h
    | .Byte _ :: _, h => simp [check_value] at h

theorem proj_value_cases (q : Quantity) (l : List Memval) :
    proj_value q l = .Vundef ∨ l = inj_value q (proj_value q l) := by
  unfold proj_value
  split
  · split
    · rename_i h
      exact .inr (check_value_eq h)
    · exact .inl rfl
  · exact .inl rfl

theorem decode_bytes {l : List Memval} {a : Address} (h : Bytes A l mem a)
    (hl : l.length = size_chunk_nat chunk) :
    Rep A (decode_val chunk l) (loaded chunk (readBytes mem a (size_chunk_nat chunk))) := by
  have lt := readBytes_lt mem a (size_chunk_nat chunk)
  unfold decode_val
  cases hb : proj_bytes l with
  | some bl =>
    have e : decode_int bl = readBytes mem a (size_chunk_nat chunk) := by rw [← hl]; exact h.integer hb
    dsimp only
    rw [e]
    generalize readBytes mem a (size_chunk_nat chunk) = r at lt ⊢
    cases chunk
    case Mbool =>
      simp only
      rcases Val.norm_bool_cases (Vint (I32.zero_ext 8 (I32.repr (r : Int)))) with e | e | e
      · rw [e]; trivial
      all_goals
        have e' : Val.norm_bool (Vint (I32.zero_ext 8 (I32.repr (r : Int)))) = Vint (I32.zero_ext 8 (I32.repr (r : Int))) := by
          unfold Val.norm_bool at e ⊢
          split at e <;> first | contradiction | (rename_i h; rw [if_pos h])
        rw [e', zero_ext_natCast (k := 8) (by decide) lt]
        exact setWidth_ofNat' (by decide)
    case Mint8unsigned =>
      simp only [zero_ext_natCast (k := 8) (by decide) lt]
      exact setWidth_ofNat' (by decide)
    case Mint16unsigned =>
      simp only [zero_ext_natCast (k := 16) (by decide) lt]
      exact setWidth_ofNat' (by decide)
    case Mint8signed =>
      simp only [Rep, loaded, low_low, I32.sign_ext, repr_natCast, setWidth_ofNat' (show 8 ≤ 32 by decide)]
    case Mint16signed =>
      simp only [Rep, loaded, low_low, I32.sign_ext, repr_natCast, setWidth_ofNat' (show 16 ≤ 32 by decide)]
    case Mint32 =>
      simp only [Rep, loaded, repr_natCast, setWidth_ofNat' (show 32 ≤ 64 by decide)]
    case Mint64 => exact (ofInt_natCast r).symm
    case Mfloat32 =>
      simp only [Rep, loaded, repr_natCast, setWidth_ofNat' (show 32 ≤ 64 by decide), Float32'.to_of_bits]
    case Mfloat64 =>
      simp only [Rep, loaded, I64.repr, ofInt_natCast, Float.to_of_bits]
    case Many32 => trivial
    case Many64 => trivial
  | none =>
    cases chunk <;> first | exact trivial | skip
    case Mint64 | Many64 =>
      have r : Rep A (proj_value .Q64 l) (BitVec.ofNat 64 (readBytes mem a 8)) := by
        rcases proj_value_cases .Q64 l with e | e
        · rw [e]; trivial
        · exact Bytes.whole (q := .Q64) (by rw [← e]; exact h)
      simp only [if_true]
      generalize proj_value .Q64 l = v at r
      cases v <;> first | exact r | trivial
    case Many32 =>
      rcases proj_value_cases .Q32 l with e | e
      · simp only [e]; trivial
      · have r := Bytes.whole (q := .Q32) (a := a) (by rw [← e]; exact h) 4 (by decide)
        change Rep A _ (BitVec.ofNat 64 (readBytes mem a 4))
        generalize readBytes mem a 4 = n at r
        generalize proj_value .Q32 l = v at r
        cases v with
        | Vint i => exact r.1 i rfl
        | Vsingle f => exact r.2 f rfl
        | _ => exact trivial

/-- A load from related memory gives a register that stands for the value. -/
theorem MemRel.load (rel : MemRel A m mem) (h : Mem.loadv chunk m addr = some v) (ha : Rep A addr wa) :
    Rep A v (loaded chunk (readBytes mem wa (size_chunk_nat chunk))) := by
  cases addr <;> try contradiction
  rename_i b o
  obtain ⟨a, ha, rfl⟩ := ha
  have h : Mem.load chunk m b (POfs.unsigned o) = some v := by
    simp only [Mem.loadv] at h; split at h
    · exact h
    · contradiction
  have e := Mem.load_result _ _ _ _ _ h
  subst e
  refine decode_bytes ?_ (Mem.getN_length ..)
  have := rel.bytes ha (size_chunk_nat chunk) (POfs.unsigned o) (Int.natCast_nonneg _) (by
    have := (Mem.load_valid_access _ _ _ _ _ h).1
    rwa [size_chunk_conv] at this)
  rwa [ofInt_unsigned] at this

/-! ## Stores -/

theorem byte_zero (w : BitVec 64) : byte 0 w = w.setWidth 8 := by simp [byte]

theorem byte_succ (k : Nat) (w : BitVec 64) : byte (k + 1) w = byte k (w >>> 8) := by
  rw [byte, byte, ← BitVec.shiftRight_add, show 8 + 8 * k = 8 * (k + 1) by omega]

theorem writeBytes_get (mem : Memory) (a : Address) (n : Nat) (w : BitVec 64) (k : Nat) (hk : k < n) (hn : n ≤ 8) :
    writeBytes mem a n w (a + BitVec.ofNat 64 k) = byte k w := by
  induction n generalizing mem a w k with
  | zero => omega
  | succ n ih =>
    rw [writeBytes]
    cases k with
    | zero =>
      rw [writeBytes_other, BitVec.add_zero, byte_zero]
      · exact if_pos rfl
      · intro k hk e
        rw [← add_succ] at e
        have := congrArg BitVec.toNat e
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this
        omega
    | succ k => rw [add_succ, ih _ _ _ _ (by omega) (by omega), byte_succ]

theorem bytes_of_int_get (n : Nat) (x : Int) (k : Nat) (h : k < (bytes_of_int n x).length) :
    (bytes_of_int n x)[k] = BitVec.ofInt 8 (x / 256 ^ k) := by
  induction n generalizing x k with
  | zero => simp [bytes_of_int] at h
  | succ n ih =>
    cases k with
    | zero => simp [bytes_of_int]
    | succ k =>
      simp only [bytes_of_int, List.getElem_cons_succ]
      rw [ih, Int.ediv_ediv_of_nonneg (by decide), Int.pow_succ, Int.mul_comm]

theorem encoded_byte (w c : BitVec 64) (k n : Nat) (hn : 8 * k + 8 ≤ n) (h : ∀ i < n, w.getLsbD i = c.getLsbD i) :
    byte k w = BitVec.ofInt 8 ((c.toNat : Int) / 256 ^ k) := by
  have e : (2 : Nat) ^ (8 * k) = 256 ^ k := Nat.pow_mul 2 8 k
  rw [show ((c.toNat : Int) / 256 ^ k) = ((c.toNat / 2 ^ (8 * k) : Nat) : Int) by
    rw [e, Int.natCast_ediv, Int.natCast_pow]; rfl, BitVec.ofInt_natCast]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [byte_getLsbD, h _ (by omega), BitVec.getLsbD_ofNat, Nat.testBit_div_two_pow]
  simp only [BitVec.getLsbD, Nat.add_comm]

theorem encode_int_get {n : Nat} {x : Int} {k : Nat} (h : k < (inj_bytes (encode_int n x)).length) :
    (inj_bytes (encode_int n x))[k] = .Byte (BitVec.ofInt 8 (x / 256 ^ k)) := by
  simp only [inj_bytes, List.getElem_map, encode_int, rev_if_be, show LCC.Archi.big_endian = false from rfl,
    Bool.false_eq_true, if_false, bytes_of_int_get]

/-- The bytes that a store writes, one by one. -/
theorem Rep.encode (h : Rep A v w) (k : Nat) (hk : k < (encode_val chunk v).length) :
    RepByte A (encode_val chunk v)[k] (byte k w) := by
  have fragment : ∀ q (hk : k < (inj_value q v).length), RepByte A (inj_value q v)[k] (byte k w) := by
    intro q hk
    have := hk
    rw [length_inj_value] at this
    unfold inj_value
    rw [inj_value_rec_get]
    exact ⟨w, h, by congr 1; omega⟩
  have word : ∀ c : BitVec 32, w.setWidth 32 = c → ∀ n ≤ 4, ∀ hk : k < (inj_bytes (encode_int n (I32.unsigned c))).length,
      RepByte A (inj_bytes (encode_int n (I32.unsigned c)))[k] (byte k w) := by
    intro c hc n hn hk
    have := hk
    simp only [inj_bytes, List.length_map, encode_int_length] at this
    rw [encode_int_get]
    change byte k w = _
    rw [encoded_byte w (c.setWidth 64) k 32 (by omega)]
    · rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans c.isLt (by decide : 2 ^ 32 < 2 ^ 64))]
      rfl
    · intro i hi
      rw [← hc]
      simp only [BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and, show i < 64 by omega]
  have double : ∀ c : BitVec 64, w = c → ∀ hk : k < (inj_bytes (encode_int 8 (I64.unsigned c))).length,
      RepByte A (inj_bytes (encode_int 8 (I64.unsigned c)))[k] (byte k w) := by
    rintro _ rfl hk
    have := hk
    simp only [inj_bytes, List.length_map, encode_int_length] at this
    rw [encode_int_get]
    exact encoded_byte w w k 64 (by omega) fun _ _ => rfl
  have none : ∀ n (hk : k < (List.replicate n Memval.Undef).length), RepByte A (List.replicate n Memval.Undef)[k] (byte k w) := by
    intro n hk
    rw [List.getElem_replicate]
    trivial
  cases v <;> cases chunk <;>
    first
    | exact none _ hk
    | exact word _ h _ (by decide) hk
    | exact double _ h hk
    | exact fragment _ hk

/-- Locations with the same address are the same. -/
theorem Layout.same (lay : Layout A zones m) {b b' : Block} {o o' : Int} {a a' : Address}
    (ha : A b = some a) (ha' : A b' = some a') (pos : 0 ≤ o) (pos' : 0 ≤ o')
    (h : Mem.perm m b o .Cur .Nonempty) (h' : Mem.perm m b' o' .Cur .Nonempty)
    (e : a + BitVec.ofInt 64 o = a' + BitVec.ofInt 64 o') : b = b' ∧ o = o' := by
  obtain ⟨_, e₁, -, hi⟩ := lay.placed _ _ (by omega) h
  obtain ⟨_, e₂, -, hi'⟩ := lay.placed _ _ (by omega) h'
  cases ha.symm.trans e₁
  cases ha'.symm.trans e₂
  have e := congrArg BitVec.toNat e
  simp only [BitVec.toNat_add, BitVec.toNat_ofInt] at e
  have e : (a.toNat : Int) + o = a'.toNat + o' := by omega
  by_cases hb : b = b'
  · subst hb
    cases ha.symm.trans ha'
    exact ⟨rfl, by omega⟩
  · exact absurd e (lay.apart _ _ _ _ _ _ hb pos pos' h h' ha ha')

theorem setN_get (l : List Memval) (o : Int) (c : ZMap.t Memval) (k : Nat) (h : k < l.length) :
    ZMap.get (o + k) (Mem.setN l o c) = l[k] := by
  induction l generalizing o c k with
  | nil => simp at h
  | cons a l ih =>
    rw [Mem.setN]
    cases k with
    | zero =>
      rw [Mem.setN_outside _ _ _ _ (by omega)]
      simpa using ZMap.gss _ _ _
    | succ k =>
      rw [show o + ((k + 1 : Nat) : Int) = o + 1 + k by omega, ih _ _ _ (by simpa using h)]
      rfl

theorem cell_store {b : Block} {o : Int} (h : Mem.store chunk m b o v = some m') (b' : Block) (o' : Int) :
    (∃ k, ∃ hk : k < (encode_val chunk v).length, b' = b ∧ o' = o + k ∧ cell m' b' o' = (encode_val chunk v)[k]) ∨
    ((b' ≠ b ∨ ∀ k < (encode_val chunk v).length, o' ≠ o + k) ∧ cell m' b' o' = cell m b' o') := by
  unfold cell
  rw [Mem.store_mem_contents _ _ _ _ _ _ h]
  by_cases hb : b' = b
  · subst hb
    rw [PMap.gss]
    by_cases ho : o ≤ o' ∧ o' < o + (encode_val chunk v).length
    · left
      obtain ⟨k, rfl⟩ : ∃ k : Nat, o' = o + k := ⟨(o' - o).toNat, by omega⟩
      exact ⟨k, by omega, rfl, rfl, setN_get _ _ _ _ (by omega)⟩
    · right
      exact ⟨.inr fun k hk => by omega, Mem.setN_outside _ _ _ _ (by omega)⟩
  · right
    rw [PMap.gso _ _ _ _ hb]
    exact ⟨.inl hb, rfl⟩

/-- The bytes of a load are readable. -/
theorem Layout.loadable (lay : Layout A zones m) (h : Mem.loadv chunk m addr = some v) (ha : Rep A addr wa) (k : Nat)
    (hk : k < size_chunk_nat chunk) : zones.readable (wa + BitVec.ofNat 64 k) := by
  cases addr <;> try contradiction
  rename_i b o
  obtain ⟨a, ha, rfl⟩ := ha
  have h : Mem.load chunk m b (POfs.unsigned o) = some v := by
    simp only [Mem.loadv] at h; split at h
    · exact h
    · contradiction
  have valid := (Mem.load_valid_access _ _ _ _ _ h).1
  rw [size_chunk_conv] at valid
  rw [BitVec.add_assoc, ← ofInt_unsigned o, ← ofInt_add_ofNat]
  exact lay.readable _ _ _ (Int.add_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))
    (Mem.perm_implies _ _ _ _ _ _ (valid _ (by omega)) (by constructor)) ha

/-- The bytes of a store are writable. -/
theorem Layout.storable (lay : Layout A zones m) (h : Mem.storev chunk m addr v = some m') (ha : Rep A addr wa) (k : Nat)
    (hk : k < size_chunk_nat chunk) : zones.writable (wa + BitVec.ofNat 64 k) := by
  cases addr <;> try contradiction
  rename_i b o
  obtain ⟨a, ha, rfl⟩ := ha
  have h : Mem.store chunk m b (POfs.unsigned o) v = some m' := by
    simp only [Mem.storev] at h; split at h
    · exact h
    · contradiction
  have valid := (Mem.store_valid_access_3 _ _ _ _ _ _ h).1
  rw [size_chunk_conv] at valid
  rw [BitVec.add_assoc, ← ofInt_unsigned o, ← ofInt_add_ofNat]
  exact lay.writable _ _ _ (Int.add_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)) (valid _ (by omega)) ha

theorem MemRel.store (rel : MemRel A m mem) (lay : Layout A zones m) (h : Mem.storev chunk m addr v = some m')
    (ha : Rep A addr wa) (hv : Rep A v w) :
    MemRel A m' (writeBytes mem wa (size_chunk_nat chunk) w) ∧ Layout A zones m' := by
  cases addr <;> try contradiction
  rename_i b o
  obtain ⟨a, ha, rfl⟩ := ha
  have h : Mem.store chunk m b (POfs.unsigned o) v = some m' := by
    simp only [Mem.storev] at h; split at h
    · exact h
    · contradiction
  have acc := Mem.store_access _ _ _ _ _ _ h
  have perm : ∀ b o k p, Mem.perm m' b o k p ↔ Mem.perm m b o k p := by
    intro b o k p; unfold Mem.perm; rw [acc]
  have valid := (Mem.store_valid_access_3 _ _ _ _ _ _ h).1
  rw [size_chunk_conv] at valid
  have small : size_chunk_nat chunk ≤ 8 := by cases chunk <;> decide
  have at' : ∀ k : Nat, a + o + BitVec.ofNat 64 k = a + BitVec.ofInt 64 (POfs.unsigned o + k) := by
    intro k; rw [ofInt_add_ofNat, ofInt_unsigned, BitVec.add_assoc]
  refine ⟨?_, ?_⟩
  · intro b' o' a' pos' ha' hp
    rw [perm] at hp
    rcases cell_store h b' o' with ⟨k, hk, rfl, rfl, e⟩ | ⟨out, e⟩
    · cases ha.symm.trans ha'
      rw [e, ← at', writeBytes_get _ _ _ _ _ (by rwa [encode_val_length] at hk) small]
      exact hv.encode k hk
    · rw [e, writeBytes_other]
      · exact rel _ _ _ pos' ha' hp
      · intro k hk eq
        rw [at'] at eq
        obtain ⟨rfl, rfl⟩ := lay.same ha' ha pos' (Int.add_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)) (Mem.perm_implies _ _ _ _ _ _ hp (by constructor))
          (Mem.perm_implies _ _ _ _ _ _ (valid (POfs.unsigned o + k) (by omega)) (by constructor)) eq
        rcases out with out | out
        · exact out rfl
        · exact out k (by rwa [encode_val_length]) rfl
  · constructor
    · intro b o pos hp; exact lay.placed b o pos (by rwa [perm] at hp)
    · intro b b' o o' a a' ne pos pos' hp hp'; exact lay.apart b b' o o' a a' ne pos pos' (by rwa [perm] at hp) (by rwa [perm] at hp')
    · intro b o a pos hp; exact lay.readable b o a pos (by rwa [perm] at hp)
    · intro b o a pos hp; exact lay.writable b o a pos (by rwa [perm] at hp)

end LCC.AArch64.Machine
