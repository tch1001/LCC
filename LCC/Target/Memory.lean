/-
  Target-indexed accesses on the actual CompCert Mem state. Allocation,
  permissions, freeing and byte-level mutation retain their original semantics.
  The target determines alignment, serialization and pointer bounds.
-/
import LCC.Target.Split
import LCC.Target.Layout
import LCC.Common.Memory

namespace LCC.Target

structure Memory (t : Target) where
  raw : Mem

namespace Memory

open MemoryChunk
variable {t : Target}

def empty (t : Target) : Memory t := ⟨Mem.empty⟩

def alloc (m : Memory t) (lo hi : Int) : Memory t × Block :=
  let (m', b) := Mem.alloc m.raw lo hi
  (⟨m'⟩, b)

def free (m : Memory t) (b : Block) (lo hi : Int) : Option (Memory t) :=
  (Mem.free m.raw b lo hi).map mk

def drop_perm (m : Memory t) (b : Block) (lo hi : Int) (p : Permission) :
    Option (Memory t) := (Mem.drop_perm m.raw b lo hi p).map mk

def valid_access (m : Memory t) (c : MemoryChunk) (b : Block) (ofs : Int)
    (p : Permission) : Prop :=
  t.align_chunk c ∣ ofs ∧ Mem.range_perm m.raw b ofs (ofs + size_chunk c) .Cur p

def load (m : Memory t) (c : MemoryChunk) (b : Block) (ofs : Int) : Option (Value t) :=
  if t.align_chunk c ∣ ofs then
    (Mem.loadbytes m.raw b ofs (size_chunk c)).map (t.decode_val c)
  else none

def store (m : Memory t) (c : MemoryChunk) (b : Block) (ofs : Int) (v : Value t) :
    Option (Memory t) :=
  if t.align_chunk c ∣ ofs then
    (Mem.storebytes m.raw b ofs (t.encode_val c v)).map mk
  else none

def loadv (m : Memory t) (c : MemoryChunk) (addr : Value t) : Option (Value t) :=
  match addr with
  | .ptr b d =>
    if (d.toNat : Int) + size_chunk c ≤ 2 ^ t.pointerBits then m.load c b d.toNat else none
  | _ => none

def storev (m : Memory t) (c : MemoryChunk) (addr v : Value t) : Option (Memory t) :=
  match addr with
  | .ptr b d =>
    if (d.toNat : Int) + size_chunk c ≤ 2 ^ t.pointerBits then m.store c b d.toNat v else none
  | _ => none

theorem load_iff {m : Memory t} {c : MemoryChunk} {b : Block} {ofs : Int} {v : Value t} :
    m.load c b ofs = some v ↔ t.align_chunk c ∣ ofs ∧
      ∃ bs, Mem.loadbytes m.raw b ofs (size_chunk c) = some bs ∧ t.decode_val c bs = v := by
  by_cases h : t.align_chunk c ∣ ofs <;> simp [load, h, Option.map_eq_some_iff]

theorem store_iff {m m' : Memory t} {c : MemoryChunk} {b : Block} {ofs : Int} {v : Value t} :
    m.store c b ofs v = some m' ↔ t.align_chunk c ∣ ofs ∧
      Mem.storebytes m.raw b ofs (t.encode_val c v) = some m'.raw := by
  cases m'
  by_cases h : t.align_chunk c ∣ ofs <;> simp [store, h, Option.map_eq_some_iff]

theorem can_load (m : Memory t) (c : MemoryChunk) (b : Block) (ofs : Int) :
    (∃ v, m.load c b ofs = some v) ↔ m.valid_access c b ofs .Readable := by
  constructor
  · rintro ⟨v, h⟩
    obtain ⟨ha, _, hb, _⟩ := load_iff.mp h
    exact ⟨ha, Mem.loadbytes_range_perm _ _ _ _ _ hb⟩
  · rintro ⟨ha, hr⟩
    obtain ⟨bs, hb⟩ := Mem.range_perm_loadbytes _ _ _ _ hr
    exact ⟨_, load_iff.mpr ⟨ha, bs, hb, rfl⟩⟩

theorem can_store (m : Memory t) (c : MemoryChunk) (b : Block) (ofs : Int) (v : Value t) :
    (∃ m', m.store c b ofs v = some m') ↔ m.valid_access c b ofs .Writable := by
  have sz : ((t.encode_val c v).length : Int) = size_chunk c := by
    rw [encode_val_length, ← size_chunk_conv]
  constructor
  · rintro ⟨m', h⟩
    obtain ⟨ha, hb⟩ := store_iff.mp h
    refine ⟨ha, ?_⟩
    rw [← sz]
    exact Mem.storebytes_range_perm _ _ _ _ _ hb
  · rintro ⟨ha, hr⟩
    rw [← sz] at hr
    obtain ⟨m', hb⟩ := Mem.range_perm_storebytes _ _ _ _ hr
    exact ⟨⟨m'⟩, store_iff.mpr ⟨ha, hb⟩⟩

theorem load_store_same {m m' : Memory t} {c : MemoryChunk} {b : Block}
    {ofs : Int} {v : Value t} (h : m.store c b ofs v = some m') :
    m'.load c b ofs = some (t.load_result c v) := by
  obtain ⟨ha, hb⟩ := store_iff.mp h
  have hl := Mem.loadbytes_storebytes_same _ _ _ _ _ hb
  rw [encode_val_length, ← size_chunk_conv] at hl
  exact load_iff.mpr ⟨ha, _, hl, t.decode_encode_val c v⟩

theorem load_store_other {m m' : Memory t} {c : MemoryChunk} {b : Block}
    {ofs : Int} {v : Value t} (h : m.store c b ofs v = some m')
    (d : MemoryChunk) (b' : Block) (ofs' : Int)
    (hd : b' ≠ b ∨ ofs' + size_chunk d ≤ ofs ∨ ofs + size_chunk c ≤ ofs') :
    m'.load d b' ofs' = m.load d b' ofs' := by
  have hb := (store_iff.mp h).2
  have hl := Mem.loadbytes_storebytes_other _ _ _ _ _ hb b' ofs' (size_chunk d)
    (Int.le_of_lt (size_chunk_pos d)) (by rw [encode_val_length, ← size_chunk_conv]; exact hd)
  simp only [load, hl]

theorem loadv_storev_same {m m' : Memory t} {c : MemoryChunk} {a v : Value t}
    (h : m.storev c a v = some m') : m'.loadv c a = some (t.load_result c v) := by
  cases a <;> simp only [loadv, storev] at h ⊢ <;> try contradiction
  split at h <;> rename_i hc
  · rw [if_pos hc]
    exact load_store_same h
  · contradiction

theorem load_built (m : Memory built) (c : MemoryChunk) (b : Block) (ofs : Int) :
    (m.load c b ofs).map Value.toVal = Mem.load c m.raw b ofs := by
  have ha : built.align_chunk = LCC.align_chunk := built_ast.2.2.2.2
  unfold load Mem.load Mem.valid_access Mem.loadbytes
  rw [ha]
  by_cases h : LCC.align_chunk c ∣ ofs <;>
    by_cases hr : Mem.range_perm m.raw b ofs (ofs + size_chunk c) .Cur .Readable <;>
    simp [h, hr, decode_val_built, size_chunk_nat]

theorem store_built (m : Memory built) (c : MemoryChunk) (b : Block) (ofs : Int) (v : Value built) :
    (m.store c b ofs v).map raw = Mem.store c m.raw b ofs v.toVal := by
  have ha : built.align_chunk = LCC.align_chunk := built_ast.2.2.2.2
  have sz : ((LCC.encode_val c v.toVal).length : Int) = size_chunk c := by
    rw [LCC.encode_val_length, ← size_chunk_conv]
  unfold store Mem.store Mem.valid_access Mem.storebytes
  rw [ha, encode_val_built, sz]
  by_cases h : LCC.align_chunk c ∣ ofs <;>
    by_cases hr : Mem.range_perm m.raw b ofs (ofs + size_chunk c) .Cur .Writable <;>
    simp [h, hr]

theorem loadv_built (m : Memory built) (c : MemoryChunk) (a : Value built) :
    (m.loadv c a).map Value.toVal = Mem.loadv c m.raw a.toVal := by
  cases a with
  | ptr b d =>
    have he : d.setWidth 64 = d := BitVec.setWidth_eq d
    simp only [loadv, Value.toVal, he, Mem.loadv]
    change _ = if (d.toNat : Int) + size_chunk c ≤ 2 ^ built.pointerBits then
      Mem.load c m.raw b d.toNat else none
    split <;> first | apply load_built | rfl
  | _ => rfl

theorem storev_built (m : Memory built) (c : MemoryChunk) (a v : Value built) :
    (m.storev c a v).map raw = Mem.storev c m.raw a.toVal v.toVal := by
  cases a with
  | ptr b d =>
    have he : d.setWidth 64 = d := BitVec.setWidth_eq d
    simp only [storev, Value.toVal, he, Mem.storev]
    change _ = if (d.toNat : Int) + size_chunk c ≤ 2 ^ built.pointerBits then
      Mem.store c m.raw b d.toNat v.toVal else none
    split <;> first | apply store_built | rfl
  | _ => rfl

private theorem aligned_halves {ofs : Int} (ha : t.align_chunk Mint64 ∣ ofs) :
    t.align_chunk Mint32 ∣ ofs ∧ t.align_chunk Mint32 ∣ (ofs + 4) := by
  have hd : (4 : Int) ∣ t.align_chunk Mint64 := by
    cases t <;> first | exact ⟨2, rfl⟩ | exact ⟨1, rfl⟩
  have h := Int.dvd_trans hd ha
  exact ⟨h, Int.dvd_add h (Int.dvd_refl 4)⟩

theorem store_int64_split {m m' : Memory t} {b : Block} {ofs : Int} {v : Value t}
    (h : m.store Mint64 b ofs v = some m') (hp : t.ptr64 = false) :
    ∃ m1,
      m.store Mint32 b ofs (if t.big_endian then v.hiword else v.loword) = some m1 ∧
      m1.store Mint32 b (ofs + 4) (if t.big_endian then v.loword else v.hiword) = some m' := by
  obtain ⟨ha, hs⟩ := store_iff.mp h
  obtain ⟨ha1, ha2⟩ := aligned_halves ha
  rw [encode_val_int64 t v hp] at hs
  obtain ⟨m1, h1, h2⟩ := Mem.storebytes_split _ _ _ _ _ _ hs
  rw [encode_val_length] at h2
  exact ⟨⟨m1⟩, store_iff.mpr ⟨ha1, h1⟩, store_iff.mpr ⟨ha2, h2⟩⟩

theorem load_int64_split {m : Memory t} {b : Block} {ofs : Int} {v : Value t}
    (h : m.load Mint64 b ofs = some v) (hp : t.ptr64 = false) :
    ∃ hi lo : Value t,
      m.load Mint32 b ofs = some (if t.big_endian then hi else lo) ∧
      m.load Mint32 b (ofs + 4) = some (if t.big_endian then lo else hi) ∧
      Val.lessdef v.toVal (hi.longofwords lo).toVal := by
  obtain ⟨ha, bs, hb, rfl⟩ := load_iff.mp h
  obtain ⟨ha1, ha2⟩ := aligned_halves ha
  obtain ⟨a, b', h1, h2, rfl⟩ := Mem.loadbytes_split _ _ _ 4 4 _ hb (by decide) (by decide)
  have h3 := t.decode_val_int64 a b' (Mem.loadbytes_length _ _ _ _ _ h1)
    (Mem.loadbytes_length _ _ _ _ _ h2) hp
  cases he : t.big_endian <;> simp only [he, Bool.false_eq_true, ↓reduceIte] at h3 ⊢
  · exact ⟨_, _, load_iff.mpr ⟨ha1, a, h1, rfl⟩, load_iff.mpr ⟨ha2, b', h2, rfl⟩, h3⟩
  · exact ⟨_, _, load_iff.mpr ⟨ha1, a, h1, rfl⟩, load_iff.mpr ⟨ha2, b', h2, rfl⟩, h3⟩

/-- The guard of a successful eight-byte pointer access rules out
    wraparound when advancing to the upper address. -/
private theorem add_four {d : t.Ptrofs}
    (h : (d.toNat : Int) + 8 ≤ 2 ^ t.pointerBits) :
    ((d + (4 : t.Ptrofs)).toNat : Int) = (d.toNat : Int) + 4 := by
  have hb : d.toNat + 8 ≤ 2 ^ t.pointerBits := by exact_mod_cast h
  have hf : (4 : t.Ptrofs).toNat = 4 := by
    change (BitVec.ofNat t.pointerBits 4).toNat = 4
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_add, hf, Nat.mod_eq_of_lt (by omega)]
  omega

theorem loadv_int64_split {m : Memory t} {addr v : Value t}
    (h : m.loadv Mint64 addr = some v) (hp : t.ptr64 = false) :
    ∃ hi lo : Value t,
      m.loadv Mint32 addr = some (if t.big_endian then hi else lo) ∧
      m.loadv Mint32 (addr.offset_ptr 4) = some (if t.big_endian then lo else hi) ∧
      Val.lessdef v.toVal (hi.longofwords lo).toVal := by
  cases addr <;> simp only [loadv, size_chunk] at h <;> try contradiction
  split at h <;> rename_i hc
  · obtain ⟨hi, lo, h1, h2, h3⟩ := load_int64_split h hp
    refine ⟨hi, lo, ?_, ?_, h3⟩
    · simp only [loadv, size_chunk]
      rw [if_pos (by omega)]
      exact h1
    · simp only [Value.offset_ptr, loadv, size_chunk, add_four hc]
      rw [if_pos (by omega)]
      exact h2
  · contradiction

theorem storev_int64_split {m m' : Memory t} {addr v : Value t}
    (h : m.storev Mint64 addr v = some m') (hp : t.ptr64 = false) :
    ∃ m1,
      m.storev Mint32 addr (if t.big_endian then v.hiword else v.loword) = some m1 ∧
      m1.storev Mint32 (addr.offset_ptr 4) (if t.big_endian then v.loword else v.hiword) =
        some m' := by
  cases addr <;> simp only [storev, size_chunk] at h <;> try contradiction
  split at h <;> rename_i hc
  · obtain ⟨m1, h1, h2⟩ := store_int64_split h hp
    refine ⟨m1, ?_, ?_⟩
    · simp only [storev, size_chunk]
      rw [if_pos (by omega)]
      exact h1
    · simp only [Value.offset_ptr, storev, size_chunk, add_four hc]
      rw [if_pos (by omega)]
      exact h2
  · contradiction

end Memory
end LCC.Target
