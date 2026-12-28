/-
  Updates in bytes. The locality theorems speak of the integer that a range
  holds when it is loaded (`Mem.Holds`). Here are the same facts for the bytes
  of the range: what a stored integer looks like, the memory with one integer
  moved, and a run from that memory.

  `Holds` includes that the range has the bytes of an integer (eight
  fragments of a `Vlong` would load as that `long` too; `discard` leaves an
  update in the log only when the bytes are there, see `solid`).
-/
import LCC.Cparser.ObjectCount

namespace LCC.Mem

/-- Equal integers stay equal when the same amount is added. -/
theorem num_add {c : MemoryChunk} {x y : Int} (h : num c x = num c y) (d : Int) : num c (x + d) = num c (y + d) := by
  cases c <;>
    simp only [num, I32.repr, I64.repr, Val.Vint.injEq, Val.Vlong.injEq, BitVec.ofInt_add] at h ⊢ <;> rw [h]

theorem range_size (lo : Int) (c : MemoryChunk) : (lo + size_chunk c - lo).toNat = size_chunk_nat c := by
  rw [show lo + size_chunk c - lo = size_chunk c by omega]; rfl

section
variable {m m' : Mem} {b : Block} {lo hi x y z : Int}

/-- The bytes of a stored integer. -/
theorem Stored.bytes (h : Stored m b lo hi y) :
    getN (hi - lo).toNat lo (PMap.get b m.mem_contents) = inj_bytes (encode_int (hi - lo).toNat y) := by
  obtain ⟨c, hc, rfl, -, hg⟩ := h
  rw [range_size, hg, num_bytes hc]

/-- A range that holds an integer has the bytes of one. -/
theorem Holds.bytes (h : Holds m b lo hi x) :
    ∃ bs, proj_bytes (getN (hi - lo).toNat lo (PMap.get b m.mem_contents)) = some bs := by
  obtain ⟨c, -, rfl, -, hb⟩ := h
  rwa [range_size]

/-- The bytes of the range before a count are those of an integer. -/
theorem Counted.before (h : Counted m m' b lo hi) :
    ∃ bs, proj_bytes (getN (hi - lo).toNat lo (PMap.get b m.mem_contents)) = some bs :=
  let ⟨_, _, _, _, hx, _⟩ := h
  hx.bytes

/-- The range holds the integer that its bytes are. -/
theorem Holds.concrete (h : Holds m b lo hi x) {bs : List Byte}
    (hb : proj_bytes (getN (hi - lo).toNat lo (PMap.get b m.mem_contents)) = some bs) :
    Holds m b lo hi (decode_int bs) := by
  obtain ⟨c, hc, rfl, hl, hb'⟩ := h
  rw [range_size] at hb
  refine ⟨c, hc, rfl, ?_, hb'⟩
  rw [hl, load_result _ _ _ _ _ hl]
  rcases hc with rfl | rfl <;> simp only [decode_val, hb, num, I32.repr, I64.repr]

/-- Two integers that the range holds are the same integer of its size. -/
theorem Holds.num_eq (h : Holds m b lo hi x) (k : Holds m b lo hi y) :
    ∃ c, (c = .Mint32 ∨ c = .Mint64) ∧ hi = lo + size_chunk c ∧ num c x = num c y := by
  obtain ⟨c, hc, rfl, hl, -⟩ := h
  obtain ⟨c', hc', hs, hl', -⟩ := k
  have : c' = c := Cparser.CSemantics.Objects.chunk_unique hc' hc (by omega)
  subst this
  exact ⟨c', hc, rfl, Option.some.inj (hl.symm.trans hl')⟩

/-- They have the same bytes, also after the same amount is added. -/
theorem Holds.add (h : Holds m b lo hi x) (k : Holds m b lo hi y) (d : Int) :
    encode_int (hi - lo).toNat (x + d) = encode_int (hi - lo).toNat (y + d) := by
  obtain ⟨c, hc, rfl, e⟩ := h.num_eq k
  have := congrArg (encode_val c) (num_add e d)
  rw [num_bytes hc, num_bytes hc] at this
  rw [range_size]
  exact inj_bytes_inj this

theorem Holds.same (h : Holds m b lo hi x) (k : Holds m b lo hi y) :
    encode_int (hi - lo).toNat x = encode_int (hi - lo).toNat y := by
  have := h.add k 0
  rwa [Int.add_zero, Int.add_zero] at this

/-- The bytes of an integer, in a range that holds one in a memory with the same permissions. -/
theorem Holds.put (h : Holds m b lo hi x)
    (ha : ∀ o, lo ≤ o → o < hi → PMap.get b m'.mem_access o = PMap.get b m.mem_access o)
    (hb : getN (hi - lo).toNat lo (PMap.get b m'.mem_contents) = inj_bytes (encode_int (hi - lo).toNat y)) :
    Stored m' b lo hi y := by
  obtain ⟨c, hc, rfl, hl, -⟩ := h
  rw [range_size, ← num_bytes hc] at hb
  refine ⟨c, hc, rfl, ?_, hb⟩
  have hv := load_valid_access _ _ _ _ _ hl
  have hv' : valid_access m' c b lo .Readable := ⟨fun o hr => by
    have := hv.1 o hr
    unfold perm at this ⊢
    rw [ha o hr.1 hr.2]; exact this, hv.2⟩
  unfold load
  rw [if_pos hv', hb]
  congr 1
  rcases hc with rfl | rfl
  · exact decode_encode_val_general (num .Mint32 y) .Mint32 .Mint32
  · exact decode_encode_val_general (num .Mint64 y) .Mint64 .Mint64

/-- After a count the range has the bytes of an integer: any integer plus some amount. -/
theorem Counted.adds (h : Counted m m' b lo hi) (z : Int) :
    ∃ d, Stored m' b lo hi (z + d) ∧
      getN (hi - lo).toNat lo (PMap.get b m'.mem_contents) = inj_bytes (encode_int (hi - lo).toNat (z + d)) :=
  let ⟨_, _, _, y, _, hy⟩ := h
  ⟨y - z, by rw [show z + (y - z) = y by omega]; exact ⟨hy, hy.bytes⟩⟩

end

/-- The memory with one integer moved: the bytes of the range are those of the integer plus `d`,
    and everything else is the same. -/
theorem Near.one {m m' : Mem} {b : Block} {lo hi x d : Int} (hx : Holds m b lo hi x) (h0 : 0 ≤ lo)
    (hn : m'.nextblock = m.nextblock) (ha : ∀ c, PMap.get c m'.mem_access = PMap.get c m.mem_access)
    (ho : ∀ c o, ¬ (c = b ∧ lo ≤ o ∧ o < hi) →
      ZMap.get o (PMap.get c m'.mem_contents) = ZMap.get o (PMap.get c m.mem_contents))
    (hb : getN (hi - lo).toNat lo (PMap.get b m'.mem_contents) =
      inj_bytes (encode_int (hi - lo).toNat (x + d))) :
    Near (fun _ _ => True) (fun b' lo' hi' d' => b' = b ∧ lo' = lo ∧ hi' = hi ∧ d' = d) m m' where
  next := hn
  byte c o _ := by rw [ha]
  block c _ := ha c
  contents c o _ _ hw := ho c o fun ⟨hc, h₁, h₂⟩ => hw ⟨lo, hi, d, ⟨hc, rfl, rfl, rfl⟩, h₁, h₂⟩
  moved := by
    rintro c l u e ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨h0, fun o _ _ => by rw [ha], x, hx, (hx.put (fun o _ _ => by rw [ha]) hb).holds⟩

/-- The bytes of a moved integer after both runs have stored it. -/
theorem Near.bytes {F : Block → Int → Prop} {P : Block → Int → Int → Int → Prop} {m m' : Mem} {b : Block}
    {lo hi d y z : Int} (h : Near F P m m') (hP : P b lo hi d) (hs : Stored m b lo hi y)
    (hs' : Stored m' b lo hi z) :
    getN (hi - lo).toNat lo (PMap.get b m'.mem_contents) = inj_bytes (encode_int (hi - lo).toNat (y + d)) := by
  obtain ⟨-, -, x, hx, hx'⟩ := h.moved b lo hi d hP
  rw [hs'.bytes, hs'.holds.same hx', hx.add hs.holds d]

end LCC.Mem

namespace LCC.Cparser.CSemantics.Objects
open Mem (Near Holds Stored Counted valid_block getN)

/-- A run whose log only updates a range, from a memory in which the integer of that range is moved
    by `d`: the same result and log. The memory after it has the same blocks and permissions, the
    same contents outside of the range where there is a permission, and in the range the integer
    that the first run leaves, moved by `d`. The bytes of the range are those of an integer before
    the first run (`hb`); after the runs they always are. -/
theorem After.shifted {α : Type} {calm : Calm} {c : Mem → Option (Out α)} (hc : Local c calm) {m m₁ : Mem}
    {a : α} {L : Log} (h : c m = some (a, m₁, L)) {b : Block} {lo hi : Int}
    (hu : .bytes .update b lo hi ∈ L) (hf : Free L b lo hi) (hv : valid_block m b) (hlt : lo < hi)
    {bs : List Byte} (hb : proj_bytes (getN (hi - lo).toNat lo (PMap.get b m.mem_contents)) = some bs)
    {m' : Mem} {d : Int} (hn : m'.nextblock = m.nextblock)
    (ha : ∀ c, PMap.get c m'.mem_access = PMap.get c m.mem_access)
    (ho : ∀ c o, ¬ (c = b ∧ lo ≤ o ∧ o < hi) →
      ZMap.get o (PMap.get c m'.mem_contents) = ZMap.get o (PMap.get c m.mem_contents))
    (hb' : getN (hi - lo).toNat lo (PMap.get b m'.mem_contents) =
      inj_bytes (encode_int (hi - lo).toNat (decode_int bs + d))) :
    ∃ m₁' e, c m' = some (a, m₁', L) ∧ m₁'.nextblock = m₁.nextblock ∧
      (∀ c, PMap.get c m₁'.mem_access = PMap.get c m₁.mem_access) ∧
      (∀ c o, Mem.perm m₁ c o .Max .Nonempty → ¬ (c = b ∧ lo ≤ o ∧ o < hi) →
        ZMap.get o (PMap.get c m₁'.mem_contents) = ZMap.get o (PMap.get c m₁.mem_contents)) ∧
      getN (hi - lo).toNat lo (PMap.get b m₁.mem_contents) =
        inj_bytes (encode_int (hi - lo).toNat (decode_int bs + e)) ∧
      getN (hi - lo).toNat lo (PMap.get b m₁'.mem_contents) =
        inj_bytes (encode_int (hi - lo).toNat (decode_int bs + e + d)) := by
  obtain ⟨h0, -, x, y, hx, hy⟩ := After.updated hc h hu hf hv hlt
  have near := Near.one (hx.concrete hb) h0 hn ha ho hb'
  obtain ⟨m₁', h', n₁⟩ := After.near hc h near (fun _ _ _ => trivial)
    (by rintro c l u e ⟨rfl, rfl, rfl, rfl⟩; exact hf)
  have hv' : valid_block m' b := by unfold valid_block; rw [hn]; exact hv
  obtain ⟨-, -, x', y', -, hy'⟩ := After.updated hc h' hu hf hv' hlt
  refine ⟨m₁', y - decode_int bs, h', n₁.next, fun c => n₁.block c trivial, fun c o hp hw =>
    n₁.contents c o hp trivial fun ⟨l, u, e, ⟨hcb, hl, hu, _⟩, h₁, h₂⟩ => hw ⟨hcb, hl ▸ h₁, hu ▸ h₂⟩, ?_, ?_⟩
  · rw [show decode_int bs + (y - decode_int bs) = y by omega]; exact hy.bytes
  · rw [show decode_int bs + (y - decode_int bs) + d = y + d by omega]
    exact n₁.bytes ⟨rfl, rfl, rfl, rfl⟩ hy hy'

/-- The same for a family of ranges: `P b lo hi d` says that the integer of `[lo, hi)` in block `b`
    is moved by `d` in `m'`. The log only updates the ranges of `P`, or does not touch them. The
    run from `m'` has the same result and log; the memories after the runs have the same blocks
    and permissions and the same contents outside of the ranges, and a range that the log updates
    has the bytes of an integer `y` after the first run and of `y + d` after the second. -/
theorem After.shiftedAll {α : Type} {calm : Calm} {c : Mem → Option (Out α)} (hc : Local c calm) {m m₁ : Mem}
    {a : α} {L : Log} (h : c m = some (a, m₁, L)) {P : Block → Int → Int → Int → Prop}
    (hP : ∀ b lo hi d, P b lo hi d → Free L b lo hi)
    {m' : Mem} (hn : m'.nextblock = m.nextblock)
    (ha : ∀ c, PMap.get c m'.mem_access = PMap.get c m.mem_access)
    (ho : ∀ c o, ¬ Mem.Within P c o →
      ZMap.get o (PMap.get c m'.mem_contents) = ZMap.get o (PMap.get c m.mem_contents))
    (hb : ∀ b lo hi d, P b lo hi d → 0 ≤ lo ∧ ∃ x, Holds m b lo hi x ∧
      getN (hi - lo).toNat lo (PMap.get b m'.mem_contents) =
        inj_bytes (encode_int (hi - lo).toNat (x + d))) :
    ∃ m₁', c m' = some (a, m₁', L) ∧ m₁'.nextblock = m₁.nextblock ∧
      (∀ c, PMap.get c m₁'.mem_access = PMap.get c m₁.mem_access) ∧
      (∀ c o, Mem.perm m₁ c o .Max .Nonempty → ¬ Mem.Within P c o →
        ZMap.get o (PMap.get c m₁'.mem_contents) = ZMap.get o (PMap.get c m₁.mem_contents)) ∧
      ∀ b lo hi d, P b lo hi d → .bytes .update b lo hi ∈ L → valid_block m b → lo < hi →
        ∃ y, getN (hi - lo).toNat lo (PMap.get b m₁.mem_contents) =
            inj_bytes (encode_int (hi - lo).toNat y) ∧
          getN (hi - lo).toNat lo (PMap.get b m₁'.mem_contents) =
            inj_bytes (encode_int (hi - lo).toNat (y + d)) := by
  have near : Near (fun _ _ => True) P m m' :=
    { next := hn
      byte := fun c o _ => by rw [ha]
      block := fun c _ => ha c
      contents := fun c o _ _ hw => ho c o hw
      moved := fun b lo hi d hp => by
        obtain ⟨h0, x, hx, hbx⟩ := hb b lo hi d hp
        exact ⟨h0, fun o _ _ => by rw [ha], x, hx, (hx.put (fun o _ _ => by rw [ha]) hbx).holds⟩ }
  obtain ⟨m₁', h', n₁⟩ := After.near hc h near (fun _ _ _ => trivial) hP
  refine ⟨m₁', h', n₁.next, fun c => n₁.block c trivial, fun c o hp hw => n₁.contents c o hp trivial hw, ?_⟩
  intro b lo hi d hp hu hv hlt
  obtain ⟨-, -, x, y, hx, hy⟩ := After.updated hc h hu (hP _ _ _ _ hp) hv hlt
  have hv' : valid_block m' b := by unfold valid_block; rw [hn]; exact hv
  obtain ⟨-, -, x', y', -, hy'⟩ := After.updated hc h' hu (hP _ _ _ _ hp) hv' hlt
  exact ⟨y, hy.bytes, n₁.bytes hp hy hy'⟩

/-- `After.shiftedAll` for ranges that the log updates in blocks of `m`, with the bytes of the
    first memory named: where the range has the bytes `bs` before the first run, the other memory
    has those of `decode_int bs + d`, and after the runs the two memories have those of
    `decode_int bs + e` and `decode_int bs + e + d` for some `e`. -/
theorem After.reruns {α : Type} {calm : Calm} {c : Mem → Option (Out α)} (hc : Local c calm) {m m₁ : Mem}
    {a : α} {L : Log} (h : c m = some (a, m₁, L)) {P : Block → Int → Int → Int → Prop}
    (hP : ∀ b lo hi d, P b lo hi d →
      .bytes .update b lo hi ∈ L ∧ Free L b lo hi ∧ valid_block m b ∧ lo < hi)
    {m' : Mem} (hn : m'.nextblock = m.nextblock)
    (ha : ∀ c, PMap.get c m'.mem_access = PMap.get c m.mem_access)
    (ho : ∀ c o, ¬ Mem.Within P c o →
      ZMap.get o (PMap.get c m'.mem_contents) = ZMap.get o (PMap.get c m.mem_contents))
    (hb : ∀ b lo hi d bs, P b lo hi d →
      proj_bytes (getN (hi - lo).toNat lo (PMap.get b m.mem_contents)) = some bs →
      getN (hi - lo).toNat lo (PMap.get b m'.mem_contents) =
        inj_bytes (encode_int (hi - lo).toNat (decode_int bs + d))) :
    ∃ m₁', c m' = some (a, m₁', L) ∧ m₁'.nextblock = m₁.nextblock ∧
      (∀ c, PMap.get c m₁'.mem_access = PMap.get c m₁.mem_access) ∧
      (∀ c o, Mem.perm m₁ c o .Max .Nonempty → ¬ Mem.Within P c o →
        ZMap.get o (PMap.get c m₁'.mem_contents) = ZMap.get o (PMap.get c m₁.mem_contents)) ∧
      ∀ b lo hi d bs, P b lo hi d →
        proj_bytes (getN (hi - lo).toNat lo (PMap.get b m.mem_contents)) = some bs →
        ∃ e, getN (hi - lo).toNat lo (PMap.get b m₁.mem_contents) =
            inj_bytes (encode_int (hi - lo).toNat (decode_int bs + e)) ∧
          getN (hi - lo).toNat lo (PMap.get b m₁'.mem_contents) =
            inj_bytes (encode_int (hi - lo).toNat (decode_int bs + e + d)) := by
  obtain ⟨m₁', h', hn', ha', ho', hb'⟩ :=
    After.shiftedAll hc h (fun b lo hi d hp => (hP b lo hi d hp).2.1) hn ha ho
      (fun b lo hi d hp => by
        obtain ⟨hu, hf, hv, hlt⟩ := hP b lo hi d hp
        obtain ⟨h0, -, x, y, hx, -⟩ := After.updated hc h hu hf hv hlt
        obtain ⟨bs, hbs⟩ := hx.bytes
        exact ⟨h0, decode_int bs, hx.concrete hbs, hb b lo hi d bs hp hbs⟩)
  refine ⟨m₁', h', hn', ha', ho', fun b lo hi d bs hp _ => ?_⟩
  obtain ⟨hu, -, hv, hlt⟩ := hP b lo hi d hp
  obtain ⟨y, hy, hy'⟩ := hb' b lo hi d hp hu hv hlt
  refine ⟨y - decode_int bs, ?_, ?_⟩
  · rw [show decode_int bs + (y - decode_int bs) = y by omega]; exact hy
  · rw [show decode_int bs + (y - decode_int bs) + d = y + d by omega]; exact hy'

end LCC.Cparser.CSemantics.Objects
