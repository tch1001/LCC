/-
  Execution of the four SysV va_arg helpers in runtime/x86_64/vararg.S.
  Loads and stores use LCC memory, not a precomputed argument stream.
-/
import LCC.Runtime.VarargLayout

namespace LCC.Runtime.X86.Vararg

/-- Block-relative addresses allow the va_list, register save area and
    caller overflow area to occupy distinct blocks or one physical stack. -/
structure Address where
  b : Block
  off : Int

def Address.ptr (a : Address) (i : Int) : Val := .Vptr a.b (POfs.repr (a.off + i))

def Address.fits (a : Address) (size : Int) : Prop :=
  0 ≤ a.off ∧ a.off + size ≤ I64.modulus

def Address.outside (a : Address) (size : Int) (b : Block) (i : Int) : Prop :=
  b ≠ a.b ∨ i < a.off ∨ a.off + size ≤ i

def plus (addr : Val) (i : Int) : Val := Val.addl addr (.Vlong (I64.repr i))

theorem Address.plus_ptr (a : Address) (i j : Int) :
    plus (a.ptr i) j = a.ptr (i+j) := by
  change Val.Vptr _ (POfs.add _ (POfs.of_int64 _)) = _
  rw [POfs.of_int64_eq, Address.ptr, ← Int.add_assoc, POfs.repr_add (a.off + i) j]
  rfl

theorem Address.load {a : Address} {size : Int} (h : a.fits size)
    (m : Mem) (c : MemoryChunk) (i : Int) (hlo : 0 ≤ i) (hhi : i + size_chunk c ≤ size) :
    Mem.loadv c m (a.ptr i) = Mem.load c m a.b (a.off + i) := by
  have hs := size_chunk_pos c
  unfold Address.fits I64.modulus at h
  simp only [Address.ptr, Mem.loadv, POfs.unsigned, POfs.repr]
  rw [I64.unsigned_repr _ (by omega) (by unfold I64.max_unsigned; omega)]
  rw [if_pos (by unfold I64.modulus; omega)]

theorem Address.store {a : Address} {size : Int} (h : a.fits size)
    (m : Mem) (c : MemoryChunk) (i : Int) (v : Val) (hlo : 0 ≤ i)
    (hhi : i + size_chunk c ≤ size) :
    Mem.storev c m (a.ptr i) v = Mem.store c m a.b (a.off + i) v := by
  have hs := size_chunk_pos c
  unfold Address.fits I64.modulus at h
  simp only [Address.ptr, Mem.storev, POfs.unsigned, POfs.repr]
  rw [I64.unsigned_repr _ (by omega) (by unfold I64.max_unsigned; omega)]
  rw [if_pos (by unfold I64.modulus; omega)]

inductive Kind where
  | int32 | int64 | float64 | composite
  deriving DecidableEq

/-- The composite entry tail-jumps to the int64 routine. It fetches a
    pointer, not an aggregate passed in the platform's native struct ABI. -/
def Kind.ty : Kind → Typ
  | .int32 => .Tint
  | .float64 => .Tfloat
  | .int64 | .composite => .Tlong

def Kind.chunk (k : Kind) : MemoryChunk := chunk_of_type k.ty

/-- The overflow path of va_int32 really issues a qword read. Require the
    full slot readable, but keep only the low 32 bits observable in EAX.
    This also permits uninitialized padding in the upper half of the slot. -/
def loadOverflow (k : Kind) (m : Mem) (ptr : Val) : Option Val := do
  if k == .int32 then
    let _ ← Mem.loadv .Mint64 m ptr
    Mem.loadv .Mint32 m ptr
  else Mem.loadv k.chunk m ptr

/-- MOVL, CMPL/JAE, pointer and argument loads, ADDL/ADDQ and writeback.
    Only the selected field is read or updated on a given path. -/
def fetch (k : Kind) (ap : Val) (m : Mem) : Option (Val × Mem) := do
  let fp := floating k.ty
  let field := plus ap (if fp then 4 else 0)
  let .Vint edx ← Mem.loadv .Mint32 m field | none
  if I32.ltu edx (I32.repr (if fp then 176 else 48)) then
    let rsi ← Mem.loadv .Mint64 m (plus ap 16)
    let v ← Mem.loadv k.chunk m (plus rsi (I32.unsigned edx))
    let edx := I32.add edx (I32.repr (if fp then 16 else 8))
    let m' ← Mem.storev .Mint32 m field (.Vint edx)
    return (v,m')
  else
    let rsi ← Mem.loadv .Mint64 m (plus ap 8)
    let v ← loadOverflow k m rsi
    let m' ← Mem.storev .Mint64 m (plus ap 8) (plus rsi 8)
    return (v,m')

structure Areas where
  ap : Address
  save : Address
  stack : Address

def Writable (a : Address) (m : Mem) : Prop :=
  Mem.valid_access m .Mint32 a.b (a.off + 0) .Writable ∧
  Mem.valid_access m .Mint32 a.b (a.off + 4) .Writable ∧
  Mem.valid_access m .Mint64 a.b (a.off + 8) .Writable

/-- Memory represents the four SysV fields of va_list and grants writes
    to the three fields modified by va_arg. -/
structure Cursor (a : Areas) (p : Position) (m : Mem) : Prop where
  fit : a.ap.fits 24
  write : Writable a.ap m
  gp : Mem.load .Mint32 m a.ap.b (a.ap.off + 0) = some (.Vint (gpOffset p))
  fp : Mem.load .Mint32 m a.ap.b (a.ap.off + 4) = some (.Vint (fpOffset p))
  overflow : Mem.load .Mint64 m a.ap.b (a.ap.off + 8) = some (a.stack.ptr (p.words * 4))
  save : Mem.load .Mint64 m a.ap.b (a.ap.off + 16) = some (a.save.ptr 0)

/-- Source of the next argument, specified by backend register availability
    rather than the two offset tests in fetch. -/
def Argument (a : Areas) (p : Position) (k : Kind) (m : Mem) (v : Val) : Prop :=
  match p.reg k.ty with
  | some _ => Mem.loadv k.chunk m
      (a.save.ptr (if floating k.ty then 48 + p.fp * 16 else p.gp * 8)) = some v
  | none => Mem.loadv k.chunk m (a.stack.ptr (p.words * 4)) = some v ∧
      (k = .int32 → ∃ w, Mem.loadv .Mint64 m (a.stack.ptr (p.words * 4)) = some w)

private theorem Writable.after {a : Address} {m m' : Mem} {c : MemoryChunk}
    {b : Block} {o : Int} {v : Val} (h : Writable a m) (hs : Mem.store c m b o v = some m') :
    Writable a m' :=
  ⟨Mem.store_valid_access_1 _ _ _ _ _ _ hs _ _ _ _ h.1,
   Mem.store_valid_access_1 _ _ _ _ _ _ hs _ _ _ _ h.2.1,
   Mem.store_valid_access_1 _ _ _ _ _ _ hs _ _ _ _ h.2.2⟩

variable {a : Areas} {p : Position} {m m' : Mem}

/-- One helper store is sufficient for the new cursor and preserves all
    memory outside the 24-byte object. -/
def Updated (a : Areas) (p : Position) (m m' : Mem) : Prop :=
  Cursor a p m' ∧ Mem.unchanged_on (a.ap.outside 24) m m'

private theorem update_gp (h : Cursor a p m)
    (hs : Mem.store .Mint32 m a.ap.b (a.ap.off + 0)
        (.Vint (I32.add (gpOffset p) (I32.repr 8))) = some m') :
    Updated a { p with gp := p.gp + 1 } m m' := by
  have other := Mem.load_store_other _ _ _ _ _ _ hs
  refine ⟨⟨h.fit,h.write.after hs,?_,?_,?_,?_⟩,Mem.store_unchanged_on _ hs ?_⟩
  · have eq : gpOffset { p with gp := p.gp + 1 } = I32.add (gpOffset p) (I32.repr 8) := by
      simp only [gpOffset, Int.add_mul, Int.one_mul, I32.repr, I32.add, BitVec.ofInt_add]
    rw [eq]
    exact Mem.load_store_same _ _ _ _ _ _ hs
  · rw [other _ _ _ (by right; simp only [size_chunk]; omega)]
    exact h.fp
  · rw [other _ _ _ (by right; simp only [size_chunk]; omega)]
    exact h.overflow
  · rw [other _ _ _ (by right; simp only [size_chunk]; omega)]
    exact h.save
  · intro i hlo hhi
    simp only [size_chunk] at hhi
    simp [Address.outside]
    omega

private theorem update_fp (h : Cursor a p m)
    (hs : Mem.store .Mint32 m a.ap.b (a.ap.off + 4)
        (.Vint (I32.add (fpOffset p) (I32.repr 16))) = some m') :
    Updated a { p with fp := p.fp + 1 } m m' := by
  have other := Mem.load_store_other _ _ _ _ _ _ hs
  refine ⟨⟨h.fit,h.write.after hs,?_,?_,?_,?_⟩,Mem.store_unchanged_on _ hs ?_⟩
  · rw [other _ _ _ (by right; simp only [size_chunk]; omega)]
    exact h.gp
  · have eq : fpOffset { p with fp := p.fp + 1 } = I32.add (fpOffset p) (I32.repr 16) := by
      simp only [fpOffset, Int.add_mul, Int.one_mul, ← Int.add_assoc, I32.repr, I32.add, BitVec.ofInt_add]
    rw [eq]
    exact Mem.load_store_same _ _ _ _ _ _ hs
  · rw [other _ _ _ (by right; simp only [size_chunk]; omega)]
    exact h.overflow
  · rw [other _ _ _ (by right; simp only [size_chunk]; omega)]
    exact h.save
  · intro i hlo hhi
    simp only [size_chunk] at hhi
    simp [Address.outside]
    omega

private theorem update_overflow (h : Cursor a p m)
    (hs : Mem.store .Mint64 m a.ap.b (a.ap.off + 8)
        (a.stack.ptr (p.words * 4 + 8)) = some m') :
    Updated a { p with words := p.words + 2 } m m' := by
  have other := Mem.load_store_other _ _ _ _ _ _ hs
  refine ⟨⟨h.fit,h.write.after hs,?_,?_,?_,?_⟩,Mem.store_unchanged_on _ hs ?_⟩
  · rw [other _ _ _ (by right; simp only [size_chunk]; omega)]
    exact h.gp
  · rw [other _ _ _ (by right; simp only [size_chunk]; omega)]
    exact h.fp
  · simp only [show (p.words + 2) * 4 = p.words * 4 + 8 by omega]
    exact Mem.load_store_same _ _ _ _ _ _ hs
  · rw [other _ _ _ (by right; simp only [size_chunk]; omega)]
    exact h.save
  · intro i hlo hhi
    simp only [size_chunk] at hhi
    simp [Address.outside]
    omega

private theorem gp_value (hp : p.Valid) : I32.unsigned (gpOffset p) = p.gp * 8 := by
  unfold Position.Valid at hp
  exact I32.unsigned_repr _ (by omega) (by unfold I32.max_unsigned; omega)

private theorem fp_value (hp : p.Valid) : I32.unsigned (fpOffset p) = 48 + p.fp * 16 := by
  unfold Position.Valid at hp
  exact I32.unsigned_repr _ (by omega) (by unfold I32.max_unsigned; omega)

private theorem gp_test (hp : p.Valid) :
    I32.ltu (gpOffset p) (I32.repr 48) = true ↔ p.gp < 6 := by
  have h := gp_value hp
  unfold I32.unsigned at h
  simp only [I32.ltu, BitVec.ult_eq_decide, decide_eq_true_eq,
    show (I32.repr 48).toNat = 48 by decide]
  omega

private theorem fp_test (hp : p.Valid) :
    I32.ltu (fpOffset p) (I32.repr 176) = true ↔ p.fp < 8 := by
  have h := fp_value hp
  unfold I32.unsigned at h
  simp only [I32.ltu, BitVec.ult_eq_decide, decide_eq_true_eq,
    show (I32.repr 176).toNat = 176 by decide]
  omega

private theorem fetch_reg_path {k : Kind} {ap save v : Val} {d : Int32} {fp : Bool}
    (hf : floating k.ty = fp)
    (hidx : Mem.loadv .Mint32 m (plus ap (if fp then 4 else 0)) = some (.Vint d))
    (htest : I32.ltu d (I32.repr (if fp then 176 else 48)) = true)
    (hbase : Mem.loadv .Mint64 m (plus ap 16) = some save)
    (hv : Mem.loadv k.chunk m (plus save (I32.unsigned d)) = some v)
    (hw : Mem.storev .Mint32 m (plus ap (if fp then 4 else 0))
      (.Vint (I32.add d (I32.repr (if fp then 16 else 8)))) = some m') :
    fetch k ap m = some (v,m') := by
  simp only [fetch, hf, hidx, Option.bind_eq_bind, Option.bind_some, htest, if_true,
    hbase, hv, hw, Option.pure_def]

private theorem fetch_stack_path {k : Kind} {ap stack v : Val} {d : Int32} {fp : Bool}
    (hf : floating k.ty = fp)
    (hidx : Mem.loadv .Mint32 m (plus ap (if fp then 4 else 0)) = some (.Vint d))
    (htest : I32.ltu d (I32.repr (if fp then 176 else 48)) ≠ true)
    (hbase : Mem.loadv .Mint64 m (plus ap 8) = some stack)
    (hv : loadOverflow k m stack = some v)
    (hw : Mem.storev .Mint64 m (plus ap 8) (plus stack 8) = some m') :
    fetch k ap m = some (v,m') := by
  simp only [fetch, hf, hidx, Option.bind_eq_bind, Option.bind_some,
    if_neg htest, hbase, hv, hw, Option.pure_def]

private theorem overflow_load (k : Kind) (m : Mem) (ptr v : Val)
    (h : Mem.loadv k.chunk m ptr = some v)
    (hw : k = .int32 → ∃ w, Mem.loadv .Mint64 m ptr = some w) :
    loadOverflow k m ptr = some v := by
  cases k
  · obtain ⟨w,hq⟩ := hw rfl
    simp [loadOverflow, hq]
    exact h
  all_goals simpa [loadOverflow] using h

private theorem spill_ok (h : Cursor a p m) {k : Kind} {v : Val}
    (ha : Argument a p k m v) (hn : (p.reg k.ty).isSome ≠ true) {d : Int32} {fp : Bool}
    (hf : floating k.ty = fp)
    (hidx : Mem.loadv .Mint32 m (plus (a.ap.ptr 0) (if fp then 4 else 0)) = some (.Vint d))
    (htest : I32.ltu d (I32.repr (if fp then 176 else 48)) ≠ true) :
    ∃ m', fetch k (a.ap.ptr 0) m = some (v,m') ∧
      Updated a { p with words := p.words + 2 } m m' := by
  have hnone : p.reg k.ty = none := by simpa using hn
  simp only [Argument, hnone] at ha
  obtain ⟨m',hs⟩ := Mem.valid_access_store _ _ _ _ (a.stack.ptr (p.words * 4 + 8)) h.write.2.2
  refine ⟨m',fetch_stack_path hf hidx htest ?_ (overflow_load _ _ _ _ ha.1 ha.2) ?_,
    update_overflow h hs⟩
  · rw [Address.plus_ptr, Int.zero_add, Address.load h.fit _ _ _ (by decide) (by decide)]
    exact h.overflow
  · rw [Address.plus_ptr, Address.plus_ptr, Int.zero_add,
        Address.store h.fit _ _ _ _ (by decide) (by decide)]
    exact hs

/-- All four entry points produce the next backend argument, advance
    exactly one class or the overflow pointer, preserve the rest of va_list,
    and leave every byte outside the va_list unchanged. -/
theorem fetch_correct (hp : p.Valid) (h : Cursor a p m) (k : Kind) (v : Val)
    (ha : Argument a p k m v) :
    ∃ m', fetch k (a.ap.ptr 0) m = some (v,m') ∧ Updated a (p.advance k.ty) m m' := by
  have sv : Mem.loadv .Mint64 m (plus (a.ap.ptr 0) 16) = some (a.save.ptr 0) := by
    rw [Address.plus_ptr, Int.zero_add, Address.load h.fit _ _ _ (by decide) (by decide)]
    exact h.save
  cases hf : floating k.ty
  · have gp : Mem.loadv .Mint32 m (plus (a.ap.ptr 0) 0) = some (.Vint (gpOffset p)) := by
      rw [Address.plus_ptr, Int.zero_add, Address.load h.fit _ _ _ (by decide) (by decide)]
      exact h.gp
    simp only [Position.advance, hf, Bool.false_eq_true, if_false]
    split
    · rename_i hgp
      obtain ⟨r,hr⟩ := Option.isSome_iff_exists.mp ((gp_available hp).mpr hgp)
      simp only [Argument, Position.reg, hf, Bool.false_eq_true, if_false, hr] at ha
      obtain ⟨m',hs⟩ := Mem.valid_access_store _ _ _ _
        (.Vint (I32.add (gpOffset p) (I32.repr 8))) h.write.1
      refine ⟨m',fetch_reg_path hf gp ((gp_test hp).mpr hgp) sv ?_ ?_,update_gp h hs⟩
      · rw [Address.plus_ptr, Int.zero_add, gp_value hp]
        exact ha
      · simp only [Bool.false_eq_true, if_false, Address.plus_ptr, Int.zero_add,
          Address.store h.fit m .Mint32 0 _ (by decide) (by decide), hs]
    · rename_i hgp
      exact spill_ok h ha (by simp [Position.reg, hf, gp_available hp, hgp]) hf gp
        (fun htest => hgp ((gp_test hp).mp htest))
  · have fp : Mem.loadv .Mint32 m (plus (a.ap.ptr 0) 4) = some (.Vint (fpOffset p)) := by
      rw [Address.plus_ptr, Int.zero_add, Address.load h.fit _ _ _ (by decide) (by decide)]
      exact h.fp
    simp only [Position.advance, hf, if_true]
    split
    · rename_i hfp
      obtain ⟨r,hr⟩ := Option.isSome_iff_exists.mp ((fp_available hp).mpr hfp)
      simp only [Argument, Position.reg, hf, if_true, hr] at ha
      obtain ⟨m',hs⟩ := Mem.valid_access_store _ _ _ _
        (.Vint (I32.add (fpOffset p) (I32.repr 16))) h.write.2.1
      refine ⟨m',fetch_reg_path hf fp ((fp_test hp).mpr hfp) sv ?_ ?_,update_fp h hs⟩
      · rw [Address.plus_ptr, Int.zero_add, fp_value hp]
        exact ha
      · simp only [if_true, Address.plus_ptr, Int.zero_add,
          Address.store h.fit m .Mint32 4 _ (by decide) (by decide), hs]
    · rename_i hfp
      exact spill_ok h ha (by simp [Position.reg, hf, fp_available hp, hfp]) hf fp
        (fun htest => hfp ((fp_test hp).mp htest))

end LCC.Runtime.X86.Vararg
