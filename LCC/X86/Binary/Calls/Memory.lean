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

/-- m' is m with the cells cs at offset o of block b. -/
structure Put (m : Mem) (b : LCC.Block) (o : Int) (cs : List Memval) (m' : Mem) : Prop where
  new : ∀ (k : Nat) c, cs[k]? = some c → cell m' b (o+k) = c
  old : ∀ b' o', b' ≠ b ∨ o' < o ∨ o + cs.length ≤ o' → cell m' b' o' = cell m b' o'
  access : m'.mem_access = m.mem_access
  allowed : ∀ x, o ≤ x → x < o + cs.length → Mem.perm m b x .Cur .Writable
  next : m'.nextblock = m.nextblock

theorem encode_length {ch v} : ((encode_val ch v).length : Int) = size_chunk ch := by
  have := encode_val_length ch v
  have := size_chunk_conv ch
  omega

theorem storev_put {ch m b o v m'} (h : Mem.storev ch m (.Vptr b o) v = some m') :
    Put m b (POfs.unsigned o) (encode_val ch v) m' := by
  obtain ⟨ha,new,old,hacc⟩ := storev_inv h
  exact ⟨new,by rw [encode_length]; exact old,hacc,by rw [encode_length]; exact fun x lo hi => ha.1 x ⟨lo,hi⟩,
    Mem.nextblock_store _ _ _ _ _ _ (Mem.storev_store _ _ _ _ _ _ h)⟩

theorem storebytes_put {m b o cs m'} (h : Mem.storebytes m b o cs = some m') : Put m b o cs m' := by
  have hc := Mem.storebytes_mem_contents _ _ _ _ _ h
  refine ⟨?_,?_,Mem.storebytes_access _ _ _ _ _ h,fun x lo hi => Mem.storebytes_range_perm _ _ _ _ _ h x ⟨lo,hi⟩,
    Mem.nextblock_storebytes _ _ _ _ _ h⟩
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
      exact ho.resolve_left (fun h => h rfl)
    · rw [PMap.gso _ _ _ _ hb]

theorem Put.perm {m b o cs m'} (h : Put m b o cs m') {b' x k q} : Mem.perm m' b' x k q ↔ Mem.perm m b' x k q := by
  unfold Mem.perm
  rw [h.access]

/-- Loads elsewhere have the same result. -/
theorem Put.load {m b o cs m'} (h : Put m b o cs m') {ch b' o' u}
    (hd : b' ≠ b ∨ POfs.unsigned o' + size_chunk ch ≤ o ∨ o + cs.length ≤ POfs.unsigned o')
    (hl : Mem.loadv ch m (.Vptr b' o') = some u) : Mem.loadv ch m' (.Vptr b' o') = some u := by
  obtain ⟨ha,hv⟩ := loadv_inv hl
  have ha' : Mem.valid_access m' ch b' (POfs.unsigned o') .Readable := ⟨fun x hx => h.perm.mpr (ha.1 x hx),ha.2⟩
  have hsize := size_chunk_conv ch
  have hg : Mem.getN (size_chunk_nat ch) (POfs.unsigned o') (PMap.get b' m'.mem_contents) =
      Mem.getN (size_chunk_nat ch) (POfs.unsigned o') (PMap.get b' m.mem_contents) := by
    apply List.ext_getElem?
    intro k
    by_cases hk : k < size_chunk_nat ch
    · rw [getN_get hk, getN_get hk]
      exact congrArg some (h.old b' _ (hd.imp_right (by omega)))
    · rw [List.getElem?_eq_none (by rw [Mem.getN_length]; omega), List.getElem?_eq_none (by rw [Mem.getN_length]; omega)]
  unfold Mem.loadv at hl ⊢
  dsimp only at hl ⊢
  unfold Mem.load
  split at hl <;> try contradiction
  next hb =>
  rw [if_pos hb, if_pos ha', hg, ← hv]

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

theorem World.data_some {w : World} {b o p} (h : w.data b o = some p) :
    ∃ a n, w.place b = some (a,n) ∧ 0 ≤ o ∧ o < n ∧ p = a + o.toNat := by
  unfold World.data at h
  split at h
  · next a n hp =>
    split at h
    · next ho => exact ⟨a,n,hp,ho.1,ho.2,(Option.some.inj h).symm⟩
    · exact nomatch h
  · exact nomatch h

/-- Requirements on the layout alone. -/
structure World.Fits (w : World) : Prop where
  room : w.depth < w.top
  limit : (w.depth : Int) ≤ outer
  high : w.top + 8 < 2^64
  own : w.place w.stk = none
  foreign : w.code w.stk = none
  range : ∀ b a n, w.place b = some (a,n) → 0 < a ∧ a + n < 2^64
  /-- Data is apart from the stack and from the caller's return slot. -/
  apart : ∀ b a n, w.place b = some (a,n) → a + n ≤ w.top - w.depth ∨ w.top + 8 ≤ a
  solid : w.joined w.stk = false
  /-- Functions are at different addresses, which are not null, and not in
      data. -/
  ground : ∀ b a, w.code b = some a → 0 < a ∧ a + 2 ≤ 2^64
  different : ∀ b b' a a', w.code b = some a → w.code b' = some a' → b ≠ b' → a ≠ a'
  clear : ∀ b a b' a' n, w.code b = some a → w.place b' = some (a',n) → a < a' ∨ a' + n ≤ a

/-- A byte in use. A data block has an address before its lifetime and keeps
    it afterwards, but nothing is known about the contents then. -/
def Live (w : World) (m : Mem) (b : LCC.Block) (o : Int) : Prop := b ≠ w.stk → Mem.perm m b o .Cur .Nonempty

/-- Bytes in use of different data blocks have different addresses. -/
def Single (w : World) (m : Mem) : Prop :=
  ∀ b b' a n a' n' o o', w.place b = some (a,n) → w.place b' = some (a',n') → b ≠ b' →
    w.joined b = false ∨ w.joined b' = false → 0 ≤ o → 0 ≤ o' → Mem.perm m b o .Cur .Nonempty →
    Mem.perm m b' o' .Cur .Nonempty → (a : Int) + o ≠ a' + o'

theorem World.Fits.injective {w : World} (h : w.Fits) {m : Mem} (single : Single w m) {b o b' o' p}
    (h1 : w.addr b o = some p) (h2 : w.addr b' o' = some p) (hj : w.joined b' = false) (live : Live w m b o)
    (live' : Live w m b' o') : b = b' ∧ o = o' := by
  have hr := h.room
  unfold World.addr at h1 h2
  split at h1 <;> rename_i hs <;> split at h2 <;> rename_i hs'
  · split at h1 <;> try contradiction
    split at h2 <;> try contradiction
    injection h1 with h1; injection h2 with h2
    refine ⟨by simp [*],by omega⟩
  · split at h1 <;> try contradiction
    injection h1 with h1
    obtain ⟨a,n,hp,_,_,he⟩ := World.data_some h2
    have := h.apart _ _ _ hp
    omega
  · split at h2 <;> try contradiction
    injection h2 with h2
    obtain ⟨a,n,hp,_,_,he⟩ := World.data_some h1
    have := h.apart _ _ _ hp
    omega
  · obtain ⟨a,n,hp,_,_,he⟩ := World.data_some h1
    obtain ⟨a',n',hp',_,_,he'⟩ := World.data_some h2
    by_cases hb : b = b'
    · subst hb
      rw [hp] at hp'
      cases hp'
      exact ⟨rfl,by omega⟩
    · have := single _ _ _ _ _ _ _ _ hp hp' hb (.inr hj) (by omega) (by omega) (live hs) (live' hs')
      omega

structure MemRel (w : World) (m : Mem) (mm : Machine.Mem) : Prop where
  cells : ∀ b o p, w.addr b o = some p → Live w m b o → MRel w (cell m b o) (mm p)
  fresh : ∀ o, o < outer - w.depth → cell m w.stk o = .Undef

/-- Any load whose bytes all have an address. -/
theorem MemRel.load {w m mm} (h : MemRel w m mm) {ch b o v} {p : Nat}
    (hc : Chunk ch) (hl : Mem.loadv ch m (.Vptr b o) = some v)
    (hp : ∀ i < width ch, w.addr b (POfs.unsigned o + i) = some (p+i)) : Rel w v (got ch mm p) := by
  obtain ⟨ha,rfl⟩ := loadv_inv hl
  rw [hc.size]
  refine load_value hc (Mem.getN_length ..) ?_
  intro k c hk
  have hl := (List.getElem?_eq_some_iff.mp hk).1
  rw [Mem.getN_length] at hl
  rw [getN_get hl] at hk
  cases hk
  have := hc.chunk
  exact h.cells _ _ _ (hp k hl) fun _ => Mem.perm_implies _ _ _ _ _ _ (ha.1 _ (by omega)) (.perm_any_N _)

/-- The bytes ys stand for the cells cs. -/
def Matched (R : Memval → Nat → Prop) (cs : List Memval) (ys : Bytes) : Prop :=
  cs.length = ys.length ∧ ∀ (k : Nat) c y, cs[k]? = some c → ys[k]? = some y → R c y

theorem encoded_cells {w ch v x} (hc : Chunk ch) (hv : Rel w v x) :
    Matched (MRel w) (encode_val ch v) (digits (width ch) x.toNat) := by
  refine ⟨by rw [encode_val_length, digits_length, hc.size],fun k c y h h' => ?_⟩
  have hk := (List.getElem?_eq_some_iff.mp h').1
  rw [digits_length] at hk
  rw [digits_get hk] at h'
  cases h'
  exact encoded hc hv k c h

theorem clean_encoded {w ch v x} (hc : Chunk ch) (hr : Rel w v x) (h : small ch = true ∨ Clean w v x) :
    Matched (CleanCell w) (encode_val ch v) (digits (width ch) x.toNat) := by
  refine ⟨(encoded_cells hc hr).1,fun k c y hk h' => ?_⟩
  have hl := (List.getElem?_eq_some_iff.mp h').1
  rw [digits_length] at hl
  rw [digits_get hl] at h'
  cases h'
  exact clean_cells hc hr h hk

/-- Each cell with an address was either stored now, with its byte, or it
    has not changed on either side. -/
theorem Put.cases {w : World} {m mm} (hw : w.Fits) (single : Single w m) {b o cs m'} (hj : w.joined b = false) {p : Nat} {ys : Bytes}
    (h : Put m b o cs m') (len : cs.length = ys.length)
    (hp : ∀ i < cs.length, w.addr b (o + i) = some (p+i)) {b' o' p'} (ha : w.addr b' o' = some p')
    (live : Live w m b' o') :
    (∃ k : Nat, cs[k]? = some (cell m' b' o') ∧ ys[k]? = some (write mm p ys p')) ∨
    (cell m' b' o' = cell m b' o' ∧ write mm p ys p' = mm p') := by
  by_cases hin : b' = b ∧ o ≤ o' ∧ o' < o + cs.length
  · obtain ⟨rfl,lo,hi⟩ := hin
    obtain ⟨k,rfl⟩ : ∃ k : Nat, o' = o + k := ⟨(o' - o).toNat,by omega⟩
    have hk : k < cs.length := by omega
    rw [hp k hk] at ha
    cases ha
    have hc := List.getElem?_eq_getElem hk
    refine .inl ⟨k,by rw [h.new k _ hc]; exact hc,?_⟩
    rw [write_get (by omega)]
    exact List.getElem?_eq_getElem (by omega)
  · refine .inr ⟨h.old b' o' ?_,write_other ?_⟩
    · by_cases hb : b' = b
      · right
        rcases Int.lt_or_le o' o with lo | lo
        · exact .inl lo
        rcases Int.lt_or_le o' (o + cs.length) with hi | hi
        · exact (hin ⟨hb,lo,hi⟩).elim
        · exact .inr hi
      · exact .inl hb
    · rw [← len]
      by_cases hq : p' < p ∨ p + cs.length ≤ p'
      · exact hq
      · exfalso
        have hk : p' - p < cs.length := by omega
        have := hp (p'-p) hk
        rw [show p + (p'-p) = p' by omega] at this
        obtain ⟨rfl,rfl⟩ := hw.injective single ha this hj live fun _ =>
          Mem.perm_implies _ _ _ _ _ _ (h.allowed _ (by omega) (by omega)) (.perm_any_N _)
        exact hin ⟨rfl,by omega,by omega⟩

/-- Any store whose bytes all have an address. -/
theorem MemRel.put {w m mm} (h : MemRel w m mm) (hw : w.Fits) (single : Single w m) {b o cs m'} (hj : w.joined b = false) {p : Nat} {ys : Bytes}
    (hst : Put m b o cs m') (hv : Matched (MRel w) cs ys)
    (hp : ∀ i < cs.length, w.addr b (o + i) = some (p+i)) : MemRel w m' (write mm p ys) := by
  constructor
  · intro b' o' p' ha live
    have live : Live w m b' o' := fun hb => hst.perm.mp (live hb)
    rcases hst.cases (mm := mm) hw single hj hv.1 hp ha live with ⟨k,hk,hy⟩ | ⟨hk,hy⟩
    · exact hv.2 k _ _ hk hy
    · rw [hk, hy]
      exact h.cells _ _ _ ha live
  · intro o' ho
    by_cases hin : w.stk = b ∧ o ≤ o' ∧ o' < o + cs.length
    · exfalso
      obtain ⟨rfl,lo,hi⟩ := hin
      have := hp (o' - o).toNat (by omega)
      rw [show o + ((o' - o).toNat : Nat) = o' by omega] at this
      unfold World.addr at this
      rw [if_pos rfl, if_neg (by omega)] at this
      contradiction
    · have out : w.stk ≠ b ∨ o' < o ∨ o + cs.length ≤ o' := by
        by_cases hb : w.stk = b
        · right
          rcases Int.lt_or_le o' o with lo | lo
          · exact .inl lo
          rcases Int.lt_or_le o' (o + cs.length) with hi | hi
          · exact (hin ⟨hb,lo,hi⟩).elim
          · exact .inr hi
        · exact .inl hb
      rw [hst.old _ _ out]
      exact h.fresh o' ho

theorem MemRel.store {w m mm} (h : MemRel w m mm) (hw : w.Fits) (single : Single w m) {ch b o v m'} (hj : w.joined b = false) {p : Nat} {x : Word}
    (hc : Chunk ch) (hv : Rel w v x) (hst : Mem.storev ch m (.Vptr b o) v = some m')
    (hp : ∀ i < width ch, w.addr b (POfs.unsigned o + i) = some (p+i)) :
    MemRel w m' (write mm p (digits (width ch) x.toNat)) :=
  h.put hw single hj (storev_put hst) (encoded_cells hc hv) (by rw [encode_val_length, hc.size]; exact hp)

/-! ## Stack accesses by coordinate -/

theorem stack_addr {w : World} {n : Nat} {k : Int} (hw : w.Fits)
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
    {ch v} {k : Int} (hc : Chunk ch) (hk : k < 2^63) (hn : width ch ≤ k)
    (hl : Mem.loadv ch m (.Vptr w.stk (ofs k)) = some v) :
    Rel w v (got ch mm (BitVec.ofInt 64 (w.top-k)).toNat) := by
  have ha := (loadv_inv hl).1
  have hc' := hb.coordinate ha hk (by omega)
  have := hw.high
  have := hw.room
  by_cases hd : k ≤ w.depth
  · rw [word_toNat (by omega) (by omega)]
    exact h.load hc hl (stack_addr hw hd hn)
  · have hv := (loadv_inv hl).2
    have hp := hc.width.1
    have hz : Mem.getN (size_chunk_nat ch) (POfs.unsigned (ofs k)) (PMap.get w.stk m.mem_contents) =
        .Undef :: Mem.getN (width ch - 1) (POfs.unsigned (ofs k) + 1) (PMap.get w.stk m.mem_contents) := by
      have hf := h.fresh (outer - k) (by omega)
      unfold cell at hf
      rw [hc.size, ofs_unsigned hc'.1 (by omega)]
      obtain ⟨n,hn⟩ : ∃ n, width ch = n+1 := ⟨width ch - 1,by omega⟩
      rw [hn, Mem.getN, hf, Nat.add_sub_cancel]
    rw [hz, decode_val_undef] at hv
    subst hv
    trivial

theorem MemRel.stack_store {w m mm} (h : MemRel w m mm) (hw : w.Fits) (single : Single w m)
    {ch v m'} {k : Int} {x : Word} (hc : Chunk ch) (hn : width ch ≤ k) (hd : k ≤ w.depth)
    (hv : Rel w v x) (hst : Mem.storev ch m (.Vptr w.stk (ofs k)) v = some m') :
    MemRel w m' (write mm (BitVec.ofInt 64 (w.top-k)).toNat (digits (width ch) x.toNat)) := by
  have := hw.high
  have := hw.room
  rw [word_toNat (by omega) (by omega)]
  exact h.store hw single hw.solid hc hv hst (stack_addr hw hd hn)

/-! ## Data blocks -/

/-- A cell of the header with the size of a block. -/
def HeaderCell (n : Nat) (o : Int) (c : Memval) : Prop :=
  -8 ≤ o ∧ (encode_val Mptr (.Vlong (BitVec.ofNat 64 n)))[(o+8).toNat]? = some c

/-- Accesses to data blocks stay inside them, and no cell in use there holds the
    address of the stack or a return address. Code is not data. A block may have a
    header at negative offsets, which no instruction reaches: it has the size. -/
structure Data (w : World) (m : Mem) (mm : Machine.Mem) : Prop where
  bounded : ∀ b a n, w.place b = some (a,n) → ∀ o k p, Mem.perm m b o k p → o < n
  clean : ∀ b a n, w.place b = some (a,n) → ∀ i : Nat, Mem.perm m b i .Cur .Nonempty → CleanCell w (cell m b i) (mm (a+i))
  single : Single w m
  inert : ∀ b, (w.code b).isSome = true → ∀ o k p, Mem.perm m b o k p → o = 0 ∧ p = .Nonempty
  rest : w.full = true → ∀ b, w.place b = none → b ≠ w.stk → ∀ o k p, Mem.perm m b o k p → p = .Nonempty
  frozen : ∀ b, w.joined b = true → ∀ o k, ¬ Mem.perm m b o k .Writable
  header : ∀ b a n, w.place b = some (a,n) → ∀ o, o < 0 → Mem.perm m b o .Cur .Nonempty → HeaderCell n o (cell m b o)
  /-- Blocks made after that of the stack are data. -/
  made : ∀ b, Pos.lt w.stk b → Pos.lt b m.nextblock → (w.place b).isSome = true

/-- Constants are never written. -/
theorem Data.alone {w m mm} (h : Data w m mm) {ch b o} (ha : Mem.valid_access m ch b o .Writable) :
    w.joined b = false := by
  cases hj : w.joined b with
  | false => rfl
  | true =>
    have := size_chunk_pos ch
    exact (h.frozen b hj _ _ (ha.1 o (by omega))).elim
theorem Data.readable {w m mm} (h : Data w m mm) {ch b o} (ha : Mem.valid_access m ch b o .Readable) :
    (w.code b).isSome ≠ true := by
  intro hb
  have := size_chunk_pos ch
  exact nomatch (h.inert b hb _ _ _ (ha.1 o (by omega))).2

/-- Where permitted bytes of a data block are in machine memory. -/
theorem Data.span {w m mm} (h : Data w m mm) (hw : w.Fits) {b o x p} {l : Nat} (pos : 0 < l)
    (hp : (w.place b).isSome = true) (hr : Rel w (.Vptr b o) x)
    (ha : ∀ i : Nat, i < l → Mem.perm m b (POfs.unsigned o + i) .Cur p) :
    ∃ a n, w.place b = some (a,n) ∧ a ≤ x.toNat ∧ x.toNat + l ≤ a + n ∧
      x.toNat = a + (POfs.unsigned o).toNat ∧ b ≠ w.stk ∧
      ∀ i < l, w.addr b (POfs.unsigned o + i) = some (x.toNat+i) := by
  obtain ⟨⟨a,n⟩,hp⟩ := Option.isSome_iff_exists.mp hp
  have hb : b ≠ w.stk := by
    intro e
    rw [e, hw.own] at hp
    exact nomatch hp
  have hx : x = BitVec.ofNat 64 a + o := by
    refine hr _ ?_
    unfold World.origin
    rw [if_neg hb, hp]
    rfl
  have lo := h.bounded _ _ _ hp _ _ _ (ha 0 pos)
  have hi := h.bounded _ _ _ hp _ _ _ (ha (l-1) (by omega))
  have hu : POfs.unsigned o = (o.toNat : Int) := rfl
  have range := hw.range _ _ _ hp
  have ht : x.toNat = a + (POfs.unsigned o).toNat := by
    rw [hx, BitVec.toNat_add, BitVec.toNat_ofNat, hu, Int.toNat_natCast]
    rw [Nat.mod_eq_of_lt (a := a) (by omega)]
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨a,n,hp,by omega,by omega,ht,hb,?_⟩
  intro i hi
  unfold World.addr World.data
  rw [if_neg hb, hp]
  dsimp only
  rw [if_pos (by omega)]
  congr 1
  omega

/-- Where a permitted access to a data block is in machine memory. -/
theorem Data.address {w m mm} (h : Data w m mm) (hw : w.Fits) {ch b o x p} (hc : Chunk ch)
    (hp : (w.place b).isSome = true) (hr : Rel w (.Vptr b o) x)
    (ha : Mem.valid_access m ch b (POfs.unsigned o) p) :
    ∃ a n, w.place b = some (a,n) ∧ a ≤ x.toNat ∧ x.toNat + width ch ≤ a + n ∧
      x.toNat = a + (POfs.unsigned o).toNat ∧ b ≠ w.stk ∧
      ∀ i < width ch, w.addr b (POfs.unsigned o + i) = some (x.toNat+i) := by
  have := hc.width
  have := hc.chunk
  exact h.span hw (by omega) hp hr fun i hi => ha.1 _ (by omega)

/-- A known address with an access is in a variable. -/
theorem Data.placed {w m mm} (h : Data w m mm) {ch b o p} (hk : Known w (.Vptr b o))
    (ha : Mem.valid_access m ch b (POfs.unsigned o) p) (hp : perm_order p .Readable) :
    (w.place b).isSome = true := by
  rcases hk with hk | hk
  · exact hk
  · refine (h.readable (ch := ch) ⟨fun x hx => ?_,ha.2⟩ hk).elim
    exact Mem.perm_implies _ _ _ _ _ _ (ha.1 x hx) hp

theorem Data.load {w m mm} (h : Data w m mm) (hw : w.Fits) {ch b o x v}
    (hc : Chunk ch) (hp : (w.place b).isSome = true) (hr : Rel w (.Vptr b o) x)
    (hl : Mem.loadv ch m (.Vptr b o) = some v) : Clean w v (got ch mm x.toNat) := by
  have ha := (loadv_inv hl).1
  obtain ⟨a,n,hp,_,_,hx,_,_⟩ := h.address hw hc hp hr ha
  rw [(loadv_inv hl).2]
  refine clean_value hc (by rw [Mem.getN_length, hc.size]) ?_
  intro k c hk
  have hlen := (List.getElem?_eq_some_iff.mp hk).1
  rw [Mem.getN_length, hc.size] at hlen
  rw [getN_get (by rw [hc.size]; exact hlen)] at hk
  cases hk
  have hz := hc.chunk
  have hu : 0 ≤ POfs.unsigned o := Int.natCast_nonneg _
  have he : (((POfs.unsigned o).toNat + k : Nat) : Int) = POfs.unsigned o + k := by omega
  have := h.clean _ _ _ hp ((POfs.unsigned o).toNat + k) (by
    rw [he]
    exact Mem.perm_implies _ _ _ _ _ _ (ha.1 _ (by omega)) (.perm_any_N _))
  rw [show (((POfs.unsigned o).toNat + k : Nat) : Int) = POfs.unsigned o + k by omega, ← Nat.add_assoc, ← hx] at this
  exact this

/-- Any store keeps the invariant if the cells written in data are clean. -/
theorem Data.put {w m mm} (h : Data w m mm) (hw : w.Fits) {b o cs m'} (hj : w.joined b = false) {p : Nat} {ys : Bytes}
    (hst : Put m b o cs m') (len : cs.length = ys.length)
    (hp : ∀ i < cs.length, w.addr b (o + i) = some (p+i))
    (hv : Matched (CleanCell w) cs ys ∨ w.place b = none) : Data w m' (write mm p ys) := by
  refine ⟨fun b' a n hp' o' k q hq => h.bounded _ _ _ hp' o' k q (hst.perm.mp hq),?_,
    fun b b' a n a' n' o o' h1 h2 h3 h4 h5 h6 h7 h8 =>
      h.single b b' a n a' n' o o' h1 h2 h3 h4 h5 h6 (hst.perm.mp h7) (hst.perm.mp h8),
    fun b hb o k q hq => h.inert b hb o k q (hst.perm.mp hq),fun hf b hp hb o k q hq => h.rest hf b hp hb o k q (hst.perm.mp hq),
    fun b hb o k hq => h.frozen b hb o k (hst.perm.mp hq),fun b' a n hp' o' lo hq => ?_,
    fun b hb hn => h.made b hb (hst.next ▸ hn)⟩
  rotate_left
  · rw [hst.old]
    · exact h.header _ _ _ hp' o' lo (hst.perm.mp hq)
    · by_cases hb : b' = b
      · subst hb
        right
        rcases cs with _ | ⟨c,cs⟩
        · simp only [List.length_nil]
          omega
        · left
          have := hp 0 (Nat.zero_lt_succ _)
          unfold World.addr at this
          rw [if_neg fun e => by rw [e, hw.own] at hp'; exact nomatch hp'] at this
          obtain ⟨_,_,_,h0,_⟩ := World.data_some this
          omega
      · exact .inl hb
  intro b' a n hp' i live
  have live := hst.perm.mp live
  have hi : i < n := by have := h.bounded _ _ _ hp' _ _ _ live; omega
  have hb : b' ≠ w.stk := by
    intro e
    rw [e, hw.own] at hp'
    exact nomatch hp'
  have ha : w.addr b' (i : Int) = some (a+i) := by
    unfold World.addr World.data
    rw [if_neg hb, hp']
    dsimp only
    rw [if_pos (by omega), Int.toNat_natCast]
  rcases hv with hv | hv
  · rcases hst.cases (mm := mm) hw h.single hj len hp ha fun _ => live with ⟨k,hk,hy⟩ | ⟨hk,hy⟩
    · exact hv.2 k _ _ hk hy
    · rw [hk, hy]; exact h.clean _ _ _ hp' i live
  · have hne : b' ≠ b := by
      intro e
      rw [e, hv] at hp'
      exact nomatch hp'
    rw [hst.old _ _ (.inl hne), write_other]
    · exact h.clean _ _ _ hp' i live
    · rw [← len]
      by_cases hq : a + i < p ∨ p + cs.length ≤ a + i
      · exact hq
      · exfalso
        have := hp (a+i-p) (by omega)
        rw [show p + (a+i-p) = a+i by omega] at this
        exact hne (hw.injective h.single ha this hj (fun _ => live) fun _ =>
          Mem.perm_implies _ _ _ _ _ _ (hst.allowed _ (by omega) (by omega)) (.perm_any_N _)).1

theorem Data.store {w m mm} (h : Data w m mm) (hw : w.Fits) {ch b o v m'} (hj : w.joined b = false) {p : Nat} {x : Word} (hc : Chunk ch)
    (hst : Mem.storev ch m (.Vptr b o) v = some m') (hr : Rel w v x)
    (hp : ∀ i < width ch, w.addr b (POfs.unsigned o + i) = some (p+i))
    (hv : small ch = true ∨ Clean w v x ∨ w.place b = none) :
    Data w m' (write mm p (digits (width ch) x.toNat)) :=
  h.put hw hj (storev_put hst) (encoded_cells hc hr).1 (by rw [encode_val_length, hc.size]; exact hp)
    ((or_assoc.mpr hv).imp_left (clean_encoded hc hr))

/-- A store to data changes neither the stack block nor its addresses. -/
theorem Data.write {w m mm} (h : Data w m mm) (hw : w.Fits) (hm : MemRel w m mm) {ch b o x v y m'}
    (hc : Chunk ch) (hp : (w.place b).isSome = true) (hr : Rel w (.Vptr b o) x) (hv : Rel w v y)
    (hs : small ch = true ∨ Clean w v y) (hst : Mem.storev ch m (.Vptr b o) v = some m') :
    MemRel w m' (write mm x.toNat (digits (width ch) y.toNat)) ∧
      Data w m' (write mm x.toNat (digits (width ch) y.toNat)) ∧ b ≠ w.stk ∧
      ∃ a n, w.place b = some (a,n) ∧ a ≤ x.toNat ∧ x.toNat + width ch ≤ a + n := by
  obtain ⟨a,n,hp',h1,h2,_,hb,he⟩ := h.address hw hc hp hr (storev_inv hst).1
  have hj := h.alone (storev_inv hst).1
  exact ⟨hm.store hw h.single hj hc hv hst he,h.store hw hj hc hst hv he (hs.imp_right .inl),hb,a,n,hp',h1,h2⟩

/-! ## Comparing addresses -/

/-- Values which the machine compares as Asm does. An address has to be in
    a variable or in the backed stack, or be the caller's return slot. -/
def Spot (w : World) : Val → Prop
  | .Vptr b o => (w.place b).isSome = true ∨
      b = w.stk ∧ outer - w.depth ≤ POfs.unsigned o ∧ POfs.unsigned o ≤ outer
  | _ => True

/-- Machine address of offset zero. -/
def World.base (w : World) (b : LCC.Block) : Int :=
  if b = w.stk then w.top - outer else
    match w.place b with
    | some (a,_) => a
    | none => 0

theorem Spot.cases {w b o} (hw : w.Fits) (h : Spot w (.Vptr b o)) :
    (b ≠ w.stk ∧ ∃ a n, w.place b = some (a,n) ∧ w.base b = a) ∨
      (b = w.stk ∧ w.base b = w.top - outer ∧ outer - w.depth ≤ POfs.unsigned o ∧ POfs.unsigned o ≤ outer) := by
  rcases h with h | ⟨rfl,h⟩
  · obtain ⟨⟨a,n⟩,h⟩ := Option.isSome_iff_exists.mp h
    have hb : b ≠ w.stk := by
      intro e
      rw [e, hw.own] at h
      exact nomatch h
    exact .inl ⟨hb,a,n,h,by rw [World.base, if_neg hb, h]⟩
  · exact .inr ⟨rfl,if_pos rfl,h⟩

/-- The machine address of a compared pointer. -/
theorem Spot.word {w b o x} (hw : w.Fits) (h : Spot w (.Vptr b o)) (hr : Rel w (.Vptr b o) x) :
    x = BitVec.ofInt 64 (w.base b + POfs.unsigned o) := by
  have hu : BitVec.ofInt 64 (POfs.unsigned o) = o := by
    change BitVec.ofInt 64 ((o.toNat : Nat) : Int) = o
    rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [BitVec.ofInt_add, hu]
  rcases h.cases hw with ⟨hb,a,n,hp,he⟩ | ⟨rfl,he,_⟩
  · refine (hr (BitVec.ofNat 64 a) ?_).trans ?_
    · unfold World.origin
      rw [if_neg hb, hp]
      rfl
    · rw [he, BitVec.ofInt_natCast]
  · rw [he, Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, ← BitVec.sub_eq_add_neg, BitVec.ofInt_natCast]
    exact Rel.stack.mp hr

theorem Spot.inside {w m mm b o} (hw : w.Fits) (hd : Data w m mm) (h : Spot w (.Vptr b o))
    (hv : Mem.weak_valid_pointer m b (POfs.unsigned o) = true) :
    0 < w.base b + POfs.unsigned o ∧ w.base b + POfs.unsigned o < 2^64 := by
  rcases h.cases hw with ⟨hb,a,n,hp,he⟩ | ⟨rfl,he,lo,hi⟩
  · have := hw.range _ _ _ hp
    have : 0 ≤ POfs.unsigned o ∧ POfs.unsigned o ≤ n := by
      refine ⟨Int.natCast_nonneg _,?_⟩
      rcases (Mem.weak_valid_pointer_spec _ _ _).mp hv with h | h
      · have := hd.bounded _ _ _ hp _ _ _ ((Mem.valid_pointer_nonempty_perm _ _ _).mp h)
        omega
      · have := hd.bounded _ _ _ hp _ _ _ ((Mem.valid_pointer_nonempty_perm _ _ _).mp h)
        omega
    rw [he]
    omega
  · have := hw.room
    have := hw.high
    rw [he]
    omega

/-- Two addresses which differ if they are in different blocks. -/
def Unjoined (w : World) : Val → Val → Prop
  | .Vptr b _, .Vptr b' _ => b = b' ∨ w.joined b = false ∨ w.joined b' = false
  | _, _ => True

theorem Spot.apart {w m mm b o b' o'} (hw : w.Fits) (hd : Data w m mm) (h : Spot w (.Vptr b o))
    (h' : Spot w (.Vptr b' o')) (hb : b ≠ b') (hj : w.joined b = false ∨ w.joined b' = false) (hv : Mem.valid_pointer m b (POfs.unsigned o) = true)
    (hv' : Mem.valid_pointer m b' (POfs.unsigned o') = true) :
    w.base b + POfs.unsigned o ≠ w.base b' + POfs.unsigned o' := by
  have hv := (Mem.valid_pointer_nonempty_perm _ _ _).mp hv
  have hv' := (Mem.valid_pointer_nonempty_perm _ _ _).mp hv'
  have := hw.room
  rcases h.cases hw with ⟨_,a,n,hp,he⟩ | ⟨rfl,he,lo,hi⟩ <;>
    rcases h'.cases hw with ⟨_,a',n',hp',he'⟩ | ⟨e,he',lo',hi'⟩ <;> (try exact (hb e.symm).elim) <;> rw [he, he']
  · exact hd.single _ _ _ _ _ _ _ _ hp hp' hb hj (Int.natCast_nonneg _) (Int.natCast_nonneg _) hv hv'
  · have := hd.bounded _ _ _ hp _ _ _ hv
    have := hw.apart _ _ _ hp
    have : 0 ≤ POfs.unsigned o := Int.natCast_nonneg _
    omega
  · have := hd.bounded _ _ _ hp' _ _ _ hv'
    have := hw.apart _ _ _ hp'
    have : 0 ≤ POfs.unsigned o' := Int.natCast_nonneg _
    omega

/-- What the comparison of two values needs to know about the addresses in
    them: x is the machine word of v, seen from the start of each block. -/
structure Addressed (base : LCC.Block → Int) (m : Mem) (v : Val) (x : Word) : Prop where
  word : ∀ b o, v = .Vptr b o → x = BitVec.ofInt 64 (base b + POfs.unsigned o)
  inside : ∀ b o, v = .Vptr b o → Mem.weak_valid_pointer m b (POfs.unsigned o) = true →
    0 < base b + POfs.unsigned o ∧ base b + POfs.unsigned o < 2^64

theorem Spot.addressed {w m mm v x} (hw : w.Fits) (hd : Data w m mm) (h : Spot w v) (hr : Rel w v x) : Addressed w.base m v x :=
  ⟨fun _ _ e => by subst e; exact h.word hw hr,fun _ _ e hv => by subst e; exact h.inside hw hd hv⟩

/-- Machine address of the start of a variable or function. -/
def World.start (w : World) (b : LCC.Block) : Int :=
  match w.wide.place b with
  | some (a,_) => a
  | none => 0

theorem Known.cases {w b o} (h : Known w (.Vptr b o)) :
    (∃ a n, w.place b = some (a,n) ∧ w.start b = a) ∨ ∃ a, w.place b = none ∧ w.code b = some a ∧ w.start b = a := by
  unfold World.start
  cases hp : w.place b with
  | some x => exact .inl ⟨x.1,x.2,rfl,by rw [show w.wide.place b = (w.place b).or _ from rfl, hp]; rfl⟩
  | none =>
    rcases h with h | h
    · rw [hp] at h; exact nomatch h
    · obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp h
      exact .inr ⟨a,rfl,ha,by rw [show w.wide.place b = (w.place b).or ((w.code b).map _) from rfl, hp, ha]; rfl⟩

theorem Known.data {w b o} (hw : w.Fits) (h : Known w (.Vptr b o)) : b ≠ w.stk := by
  rintro rfl
  rcases h with h | h
  · rw [hw.own] at h; exact nomatch h
  · rw [hw.foreign] at h; exact nomatch h

/-- A clean address is that of a variable, a block or a function. -/
theorem Clean.addressed {w m mm v x} (hw : w.Fits) (hd : Data w m mm) (h : Clean w v x) : Addressed w.start m v x := by
  refine ⟨fun b o e => ?_,fun b o e hv => ?_⟩ <;> subst e
  · have hb := Known.data hw h.1
    have hu : BitVec.ofInt 64 (POfs.unsigned o) = o := by
      change BitVec.ofInt 64 ((o.toNat : Nat) : Int) = o
      rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [BitVec.ofInt_add, hu]
    have origin : w.wide.origin b = some (BitVec.ofInt 64 (w.start b)) := by
      unfold World.origin World.start
      rw [if_neg (show ¬ b = w.wide.stk from hb)]
      rcases Known.cases h.1 with ⟨a,n,hp,_⟩ | ⟨a,hp,hc,_⟩
      · rw [show w.wide.place b = (w.place b).or _ from rfl, hp]
        exact congrArg some (BitVec.ofInt_natCast ..).symm
      · rw [show w.wide.place b = (w.place b).or ((w.code b).map _) from rfl, hp, hc]
        exact congrArg some (BitVec.ofInt_natCast ..).symm
    exact h.2 _ origin
  · rcases Known.cases h.1 with ⟨a,n,hp,he⟩ | ⟨a,_,hc,he⟩
    · have hb := Known.data hw h.1
      have := Spot.inside (o := o) hw hd (.inl (by rw [hp]; rfl)) hv
      rwa [show w.base b = a from by rw [World.base, if_neg hb, hp], ← he] at this
    · have := hw.ground _ _ hc
      have := hd.inert b (by rw [hc]; rfl)
      have : 0 ≤ POfs.unsigned o ∧ POfs.unsigned o ≤ 1 := by
        refine ⟨Int.natCast_nonneg _,?_⟩
        rcases (Mem.weak_valid_pointer_spec _ _ _).mp hv with h | h
        · have := (this _ _ _ ((Mem.valid_pointer_nonempty_perm _ _ _).mp h)).1
          omega
        · have := (this _ _ _ ((Mem.valid_pointer_nonempty_perm _ _ _).mp h)).1
          omega
      rw [he]
      omega

theorem Known.apart {w m mm b o b' o'} (hw : w.Fits) (hd : Data w m mm) (h : Known w (.Vptr b o))
    (h' : Known w (.Vptr b' o')) (hb : b ≠ b') (hj : w.joined b = false ∨ w.joined b' = false)
    (hv : Mem.valid_pointer m b (POfs.unsigned o) = true) (hv' : Mem.valid_pointer m b' (POfs.unsigned o') = true) :
    w.start b + POfs.unsigned o ≠ w.start b' + POfs.unsigned o' := by
  have hv := (Mem.valid_pointer_nonempty_perm _ _ _).mp hv
  have hv' := (Mem.valid_pointer_nonempty_perm _ _ _).mp hv'
  have lo : 0 ≤ POfs.unsigned o := Int.natCast_nonneg _
  have lo' : 0 ≤ POfs.unsigned o' := Int.natCast_nonneg _
  have code : ∀ {b a o}, w.code b = some a → Mem.perm m b o .Cur .Nonempty → o = 0 := fun hc hp =>
    (hd.inert _ (by rw [hc]; rfl) _ _ _ hp).1
  rcases h.cases with ⟨a,n,hp,he⟩ | ⟨a,_,hc,he⟩ <;> rcases h'.cases with ⟨a',n',hp',he'⟩ | ⟨a',_,hc',he'⟩ <;> rw [he, he']
  · exact hd.single _ _ _ _ _ _ _ _ hp hp' hb hj lo lo' hv hv'
  · have := hd.bounded _ _ _ hp _ _ _ hv
    have := hw.clear _ _ _ _ _ hc' hp
    have := code hc' hv'
    omega
  · have := hd.bounded _ _ _ hp' _ _ _ hv'
    have := hw.clear _ _ _ _ _ hc hp'
    have := code hc hv
    omega
  · have := hw.different _ _ _ _ hc hc' hb
    have := code hc hv
    have := code hc' hv'
    omega

end LCC.Binary.Calls
