/- Loads and stores of the expanded Asm memory model, restricted to the
   stack block and to separately placed data, act on corresponding bytes
   of flat memory. Positions in the stack are measured by their distance
   below the caller's return slot. -/
import LCC.X86.Binary.Calls.Value

namespace LCC.Binary.Calls

open LCC.AsmexpandProof (stackSize)

def cell (m : Mem) (b : LCC.Block) (o : Int) : Memval := ZMap.get o (PMap.get b m.mem_contents)

theorem getN_get {n k : Nat} {p : Int} {c : ZMap.t Memval} (h : k < n) :
    (Mem.getN n p c)[k]? = some (ZMap.get (p+k) c) := by
  induction n generalizing p k with
  | zero => omega
  | succ n ih =>
    cases k with
    | zero => simp [Mem.getN]
    | succ k =>
      rw [Mem.getN, List.getElem?_cons_succ, ih (by omega)]
      congr 2
      omega

theorem setN_get {xs : List Memval} {k : Nat} {p : Int} {c : ZMap.t Memval} (h : k < xs.length) :
    ZMap.get (p+k) (Mem.setN xs p c) = xs[k] := by
  have := getN_get (p := p) (c := Mem.setN xs p c) h
  rw [Mem.getN_setN_same, List.getElem?_eq_getElem h] at this
  exact (Option.some.inj this).symm

theorem loadv_inv {ch m b o v} (h : Mem.loadv ch m (.Vptr b o) = some v) :
    Mem.valid_access m ch b (POfs.unsigned o) .Readable ∧
    v = decode_val ch (Mem.getN (size_chunk_nat ch) (POfs.unsigned o)
      (PMap.get b m.mem_contents)) := by
  unfold Mem.loadv Mem.load at h
  dsimp only at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  next ha => exact ⟨ha,(Option.some.inj h).symm⟩

theorem storev_inv {ch m b o v m'} (h : Mem.storev ch m (.Vptr b o) v = some m') :
    Mem.valid_access m ch b (POfs.unsigned o) .Writable ∧
    (∀ (k : Nat) c, (encode_val ch v)[k]? = some c → cell m' b (POfs.unsigned o + k) = c) ∧
    (∀ b' o', b' ≠ b ∨ o' < POfs.unsigned o ∨ POfs.unsigned o + size_chunk ch ≤ o' →
      cell m' b' o' = cell m b' o') ∧
    m'.mem_access = m.mem_access := by
  have hs := Mem.storev_store _ _ _ _ _ _ h
  have hc := Mem.store_mem_contents _ _ _ _ _ _ hs
  refine ⟨Mem.store_valid_access_3 _ _ _ _ _ _ hs,?_,?_,Mem.store_access _ _ _ _ _ _ hs⟩
  · intro k c hk
    obtain ⟨hl,he⟩ := List.getElem?_eq_some_iff.mp hk
    unfold cell
    rw [hc, PMap.gss, setN_get hl, he]
  · intro b' o' ho
    unfold cell
    rw [hc]
    by_cases hb : b' = b
    · subst b'
      rw [PMap.gss]
      apply Mem.setN_outside
      have := encode_val_length ch v
      have := size_chunk_conv ch
      rcases ho with ho | ho | ho
      · exact (ho rfl).elim
      · exact .inl ho
      · right; omega
    · rw [PMap.gso _ _ _ _ hb]

/-- Accesses to the stack block stay inside its allocation. -/
def Bounded (m : Mem) (b : LCC.Block) : Prop :=
  ∀ o k p, Mem.perm m b o k p → 0 ≤ o ∧ o < stackSize

theorem Bounded.access {m b ch o p} (h : Bounded m b) (ha : Mem.valid_access m ch b o p) :
    0 ≤ o ∧ o + size_chunk ch ≤ stackSize := by
  have hp := size_chunk_pos ch
  have h1 := h _ _ _ (ha.1 o (by omega))
  have h2 := h _ _ _ (ha.1 (o + size_chunk ch - 1) (by omega))
  omega

/-! ## Stack coordinates -/

/-- The Asm offset at a distance of k bytes below the outer return slot. -/
def ofs (k : Int) : Ptrofs := BitVec.ofInt 64 (outer - k)

theorem outer_eq : outer = 8388600 := rfl

theorem ofs_unsigned {k : Int} (h : k ≤ outer) (lo : -8 ≤ k) : POfs.unsigned (ofs k) = outer - k := by
  have := outer_eq
  exact I64.unsigned_repr _ (by omega) (by change _ ≤ (18446744073709551615 : Int); omega)

theorem ofs_add (k d : Int) : POfs.add (ofs k) (BitVec.ofInt 64 d) = ofs (k-d) := by
  change BitVec.ofInt 64 _ + BitVec.ofInt 64 _ = BitVec.ofInt 64 _
  rw [← BitVec.ofInt_add]
  congr 1
  omega

theorem ofs_sub (k d : Int) : POfs.sub (ofs k) (BitVec.ofInt 64 d) = ofs (k+d) := by
  change BitVec.ofInt 64 _ - BitVec.ofInt 64 _ = BitVec.ofInt 64 _
  rw [BitVec.sub_eq_add_neg, ← BitVec.ofInt_neg, ← BitVec.ofInt_add]
  congr 1
  omega

theorem slot_ofs (w : World) (k : Int) : w.slot (ofs k) = BitVec.ofInt 64 (w.top - k) := by
  unfold World.slot ofs
  rw [BitVec.sub_eq_add_neg, ← BitVec.ofInt_neg, ← BitVec.ofInt_natCast, ← BitVec.ofInt_add,
    ← BitVec.ofInt_add]
  congr 1
  omega

theorem word_toNat {x : Int} (lo : 0 ≤ x) (hi : x < 2^64) :
    (BitVec.ofInt 64 x).toNat = x.toNat := by
  rw [BitVec.toNat_ofInt]
  congr 1
  exact Int.emod_eq_of_lt lo hi

/-- A successful access at a coordinate cannot lie below the block. -/
theorem Bounded.coordinate {m b ch p} {k : Int} (h : Bounded m b)
    (ha : Mem.valid_access m ch b (POfs.unsigned (ofs k)) p) (hi : k < 2^63) (lo : -8 ≤ k) :
    k ≤ outer ∧ size_chunk ch - 8 ≤ k := by
  have hb := h.access ha
  have hs := size_chunk_pos ch
  have hm : stackSize = 8388608 := rfl
  by_cases hk : k ≤ outer
  · rw [ofs_unsigned hk lo] at hb
    have := outer_eq
    exact ⟨hk,by omega⟩
  · exfalso
    have he : POfs.unsigned (ofs k) = outer - k + 2^64 := by
      change ((BitVec.ofInt 64 (outer-k)).toNat : Int) = _
      rw [BitVec.toNat_ofInt, Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))]
      have := outer_eq
      change (outer - k) % 18446744073709551616 = outer - k + 18446744073709551616
      omega
    rw [he] at hb
    have := outer_eq
    omega

/-! ## Corresponding memories -/

/-- The machine address of a data byte. The outer return slot and bytes
    beyond the backed depth have none. -/
def World.addr (w : World) (b : LCC.Block) (o : Int) : Option Nat :=
  if b = w.stk then
    if outer - w.depth ≤ o ∧ o < outer then some (w.top + o - outer).toNat else none
  else w.data b o

/-- Requirements on the layout alone. -/
structure World.Fits (w : World) : Prop where
  room : w.depth ≤ w.top
  limit : (w.depth : Int) ≤ outer
  high : w.top + 8 < 2^64
  apart : ∀ b o p, w.data b o = some p → p < w.top - w.depth ∨ w.top + 8 ≤ p
  single : ∀ b o b' o' p, w.data b o = some p → w.data b' o' = some p → b = b' ∧ o = o'

theorem World.Fits.injective {w : World} (h : w.Fits) {b o b' o' p}
    (h1 : w.addr b o = some p) (h2 : w.addr b' o' = some p) : b = b' ∧ o = o' := by
  have hr := h.room
  unfold World.addr at h1 h2
  split at h1 <;> split at h2
  · split at h1 <;> try contradiction
    split at h2 <;> try contradiction
    injection h1 with h1; injection h2 with h2
    refine ⟨by simp [*],by omega⟩
  · split at h1 <;> try contradiction
    injection h1 with h1
    have := h.apart _ _ _ h2
    omega
  · split at h2 <;> try contradiction
    injection h2 with h2
    have := h.apart _ _ _ h1
    omega
  · exact h.single _ _ _ _ _ h1 h2

structure MemRel (w : World) (m : Mem) (mm : Machine.Mem) : Prop where
  cells : ∀ b o p, w.addr b o = some p → MRel w (cell m b o) (mm p)
  fresh : ∀ o, o < outer - w.depth → cell m w.stk o = .Undef

/-- Any load whose bytes all have an address. -/
theorem MemRel.load {w m mm} (h : MemRel w m mm) {ch n b o v} {p : Nat}
    (hs : Stored ch n) (hl : Mem.loadv ch m (.Vptr b o) = some v)
    (hp : ∀ i < n, w.addr b (POfs.unsigned o + i) = some (p+i)) :
    Rel w v (if n = 4 then (BitVec.ofNat 32 (read mm p 4)).setWidth 64
      else BitVec.ofNat 64 (read mm p 8)) := by
  obtain ⟨_,rfl⟩ := loadv_inv hl
  rw [hs.size]
  have hc : Cells w (Mem.getN n (POfs.unsigned o) (PMap.get b m.mem_contents)) mm p := by
    intro k c hk
    have hl := (List.getElem?_eq_some_iff.mp hk).1
    rw [Mem.getN_length] at hl
    rw [getN_get hl] at hk
    cases hk
    exact h.cells _ _ _ (hp k hl)
  have len := Mem.getN_length (PMap.get b m.mem_contents) n (POfs.unsigned o)
  rcases hs with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact load32 len hc
  · exact load64 (.inl rfl) len hc
  · exact load64 (.inr rfl) len hc

/-- Any store whose bytes all have an address. -/
theorem MemRel.store {w m mm} (h : MemRel w m mm) (hw : w.Fits) {ch n b o v m'} {p : Nat} {x : Word}
    (hs : Stored ch n) (hv : Rel w v x) (hst : Mem.storev ch m (.Vptr b o) v = some m')
    (hp : ∀ i < n, w.addr b (POfs.unsigned o + i) = some (p+i)) :
    MemRel w m' (write mm p (digits n x.toNat)) := by
  obtain ⟨_,new,old,_⟩ := storev_inv hst
  have hz := hs.chunk
  have len : (encode_val ch v).length = n := by rw [encode_val_length, hs.size]
  constructor
  · intro b' o' p' ha
    by_cases hin : b' = b ∧ POfs.unsigned o ≤ o' ∧ o' < POfs.unsigned o + n
    · obtain ⟨rfl,lo,hi⟩ := hin
      obtain ⟨k,rfl⟩ : ∃ k : Nat, o' = POfs.unsigned o + k := ⟨(o' - POfs.unsigned o).toNat,by omega⟩
      have hk : k < n := by omega
      rw [hp k hk] at ha
      cases ha
      have hc := List.getElem?_eq_getElem (l := encode_val ch v) (i := k) (by omega)
      rw [new k _ hc, write_get (by simpa using hk)]
      have := encoded hs hv k _ hc
      rwa [← Option.some.inj ((List.getElem?_eq_getElem (by simpa using hk)).symm.trans
        (digits_get (x := x.toNat) hk))] at this
    · have out : b' ≠ b ∨ o' < POfs.unsigned o ∨ POfs.unsigned o + size_chunk ch ≤ o' := by
        by_cases hb : b' = b
        · right
          rw [hz]
          rcases Int.lt_or_le o' (POfs.unsigned o) with lo | lo
          · exact .inl lo
          rcases Int.lt_or_le o' (POfs.unsigned o + n) with hi | hi
          · exact (hin ⟨hb,lo,hi⟩).elim
          · exact .inr hi
        · exact .inl hb
      rw [old b' o' out]
      rw [write_other]
      · exact h.cells _ _ _ ha
      · rw [digits_length]
        by_cases hq : p' < p ∨ p + n ≤ p'
        · exact hq
        · exfalso
          have hk : p' - p < n := by omega
          have := hp (p'-p) hk
          rw [show p + (p'-p) = p' by omega] at this
          obtain ⟨rfl,rfl⟩ := hw.injective ha this
          exact hin ⟨rfl,by omega,by omega⟩
  · intro o' ho
    by_cases hin : w.stk = b ∧ POfs.unsigned o ≤ o' ∧ o' < POfs.unsigned o + n
    · exfalso
      obtain ⟨rfl,lo,hi⟩ := hin
      have := hp (o' - POfs.unsigned o).toNat (by omega)
      rw [show POfs.unsigned o + ((o' - POfs.unsigned o).toNat : Nat) = o' by omega] at this
      unfold World.addr at this
      rw [if_pos rfl, if_neg (by omega)] at this
      contradiction
    · have out : w.stk ≠ b ∨ o' < POfs.unsigned o ∨ POfs.unsigned o + size_chunk ch ≤ o' := by
        by_cases hb : w.stk = b
        · right
          rw [hz]
          rcases Int.lt_or_le o' (POfs.unsigned o) with lo | lo
          · exact .inl lo
          rcases Int.lt_or_le o' (POfs.unsigned o + n) with hi | hi
          · exact (hin ⟨hb,lo,hi⟩).elim
          · exact .inr hi
        · exact .inl hb
      rw [old _ _ out]
      exact h.fresh o' ho

/-! ## Stack accesses by coordinate -/

private theorem stack_addr {w : World} {n : Nat} {k : Int} (hw : w.Fits)
    (hd : k ≤ w.depth) (hn : n ≤ k) :
    ∀ i < n, w.addr w.stk (POfs.unsigned (ofs k) + i) = some ((w.top - k).toNat + i) := by
  intro i hi
  have := hw.limit
  have := hw.room
  rw [ofs_unsigned (by omega) (by omega)]
  unfold World.addr
  rw [if_pos rfl, if_pos (by omega)]
  congr 1
  omega

/-- Loading below the outer return slot. Bytes beyond the backed depth
    were never written, so the value is undefined there. -/
theorem MemRel.stack_load {w m mm} (h : MemRel w m mm) (hw : w.Fits) (hb : Bounded m w.stk)
    {ch n v} {k : Int} (hs : Stored ch n) (hk : k < 2^63) (hn : n ≤ k)
    (hl : Mem.loadv ch m (.Vptr w.stk (ofs k)) = some v) :
    Rel w v (if n = 4 then (BitVec.ofNat 32 (read mm (BitVec.ofInt 64 (w.top-k)).toNat 4)).setWidth 64
      else BitVec.ofNat 64 (read mm (BitVec.ofInt 64 (w.top-k)).toNat 8)) := by
  have ha := (loadv_inv hl).1
  have hc := hb.coordinate ha hk (by omega)
  have := hw.high
  have := hw.room
  by_cases hd : k ≤ w.depth
  · rw [word_toNat (by omega) (by omega)]
    exact h.load hs hl (stack_addr hw hd hn)
  · have hv := (loadv_inv hl).2
    have hz : Mem.getN (size_chunk_nat ch) (POfs.unsigned (ofs k)) (PMap.get w.stk m.mem_contents) =
        .Undef :: Mem.getN (n-1) (POfs.unsigned (ofs k) + 1) (PMap.get w.stk m.mem_contents) := by
      have hf := h.fresh (outer - k) (by omega)
      unfold cell at hf
      rw [hs.size, ofs_unsigned hc.1 (by omega)]
      rcases hs with ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> (rw [← hf]; rfl)
    rw [hz, decode_val_undef] at hv
    subst hv
    trivial

theorem MemRel.stack_store {w m mm} (h : MemRel w m mm) (hw : w.Fits)
    {ch n v m'} {k : Int} {x : Word} (hs : Stored ch n) (hn : n ≤ k) (hd : k ≤ w.depth)
    (hv : Rel w v x) (hst : Mem.storev ch m (.Vptr w.stk (ofs k)) v = some m') :
    MemRel w m' (write mm (BitVec.ofInt 64 (w.top-k)).toNat (digits n x.toNat)) := by
  have := hw.high
  have := hw.room
  rw [word_toNat (by omega) (by omega)]
  exact h.store hw hs hv hst (stack_addr hw hd hn)

end LCC.Binary.Calls
