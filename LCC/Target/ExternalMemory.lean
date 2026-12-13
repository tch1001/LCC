/-
  Target-dependent implementations of the standard malloc, free and memcpy
  external calls. Machine-sized arguments are checked before use.
-/
import LCC.Target.Globalenvs
import LCC.Common.Events

namespace LCC.Target.ExternalMemory

def sizeArg (t : Target) : Val → Option Int
  | Vint n => if t.ptr64 then none else some (I32.unsigned n)
  | Vlong n => if t.ptr64 then some (I64.unsigned n) else none
  | _ => none

theorem sizeArg_built (v : Val) (n : Int) :
    sizeArg built v = some n ↔
      ∃ d : LCC.Ptrofs, v = Vptrofs d ∧ n = POfs.unsigned d := by
  cases v <;> simp [sizeArg, built, ptr64, Vptrofs, Archi.ptr64,
    POfs.to_int64_eq, POfs.unsigned, eq_comm]

theorem sizeArg_nonneg {t : Target} {v : Val} {n : Int} (h : sizeArg t v = some n) :
    0 ≤ n := by
  cases v <;> cases ht : t.ptr64 <;> simp [sizeArg, ht] at h <;> subst n
  · exact (I32.unsigned_range _).1
  · exact (I64.unsigned_range _).1

def malloc (t : Target) (m : Mem) (v : Val) : Option (Val × Mem) := do
  let n ← sizeArg t v
  let start := -(size_chunk t.Mptr)
  let (m',b) := Mem.alloc m start n
  let m'' ← t.initWrite m' b start t.Mptr (Value.ofVal t v)
  some (Vptr b POfs.zero, m'')

abbrev Fits (t : Target) (d : LCC.Ptrofs) : Prop :=
  (d.setWidth t.pointerBits).setWidth 64 = d

theorem fits_built (d : LCC.Ptrofs) : Fits built d := by
  simp [Fits, built, pointerBits, ptr64]

theorem fits_zero (t : Target) : Fits t POfs.zero := by
  cases t <;> rfl

def null (t : Target) : Val := if t.ptr64 then Vlong I64.zero else Vint I32.zero

def release (t : Target) (m : Mem) : Val → Option Mem
  | Vptr b d =>
    if Fits t d then do
      let lo := POfs.unsigned d
      let start := lo - size_chunk t.Mptr
      let size ← (Memory.load (t := t) ⟨m⟩ t.Mptr b start).map Value.toVal
      let n ← sizeArg t size
      Mem.free m b start (lo + n)
    else none
  | v => if v = null t then some m else none

abbrev CopyOk (n al : Int) (bd bs : Block) (d s : LCC.Ptrofs) : Prop :=
  (al = 1 ∨ al = 2 ∨ al = 4 ∨ al = 8) ∧ 0 ≤ n ∧ al ∣ n ∧
  (0 < n → al ∣ POfs.unsigned s) ∧ (0 < n → al ∣ POfs.unsigned d) ∧
  (bs ≠ bd ∨ POfs.unsigned s = POfs.unsigned d ∨
    POfs.unsigned s + n ≤ POfs.unsigned d ∨ POfs.unsigned d + n ≤ POfs.unsigned s)

def copy (t : Target) (n al : Int) (m : Mem) (bd : Block) (d : LCC.Ptrofs)
    (bs : Block) (s : LCC.Ptrofs) : Option Mem :=
  if Fits t d ∧ Fits t s ∧ CopyOk n al bd bs d s then do
    let bytes ← Mem.loadbytes m bs (POfs.unsigned s) n
    Mem.storebytes m bd (POfs.unsigned d) bytes
  else none

theorem malloc_built (ge : Senv.T) (m : Mem) (v r : Val) (m' : Mem) :
    malloc built m v = some (r, m') ↔ ExtcallMallocSem ge [v] m E0 r m' := by
  simp only [malloc, Option.bind_eq_bind, Option.bind_eq_some_iff,
    initWrite_built, Value.toVal_ofVal_built, built_ast.2.1, sizeArg_built]
  constructor
  · rintro ⟨_, ⟨sz, rfl, rfl⟩, m'', hs, he⟩
    cases he
    exact .intro sz m _ _ _ rfl hs
  · intro h
    cases h with
    | intro sz m m₁ b m₂ ha hs =>
      refine ⟨_, ⟨sz, rfl, rfl⟩, m', ?_⟩
      rw [ha]
      exact ⟨hs, rfl⟩

theorem release_built (ge : Senv.T) (m : Mem) (v : Val) (m' : Mem) :
    release built m v = some m' ↔ ExtcallFreeSem ge [v] m E0 Vundef m' := by
  constructor
  · intro h
    cases v with
    | Vptr b d =>
      simp only [release, if_pos (fits_built d), Memory.load_built, built_ast.2.1,
        Option.bind_eq_bind, Option.bind_eq_some_iff, sizeArg_built] at h
      obtain ⟨_, hl, _, ⟨sz, rfl, rfl⟩, hf⟩ := h
      exact .ptr _ _ sz _ _ hl hf
    | Vlong z =>
      simp [release, null, built, ptr64] at h
      obtain ⟨rfl, rfl⟩ := h
      exact .null _
    | _ => simp [release, null, built, ptr64] at h
  · intro h
    cases h with
    | null => simp [release, Vnullptr, Archi.ptr64, null, built, ptr64]
    | ptr b d sz m m' hl hf =>
      simp only [release, if_pos (fits_built d), Memory.load_built, built_ast.2.1,
        Option.bind_eq_bind, Option.bind_eq_some_iff, sizeArg_built]
      exact ⟨_, hl, _, ⟨sz, rfl, rfl⟩, hf⟩

theorem copy_built (ge : Senv.T) (n al : Int) (m m' : Mem)
    (bd : Block) (d : LCC.Ptrofs) (bs : Block) (s : LCC.Ptrofs) :
    copy built n al m bd d bs s = some m' ↔
      ExtcallMemcpySem n al ge [Vptr bd d, Vptr bs s] m E0 Vundef m' := by
  unfold copy
  constructor
  · intro h
    split at h
    · rename_i ok
      obtain ⟨_, _, hal, hn, hdiv, hs, hd, hsep⟩ := ok
      obtain ⟨bytes, hl, hw⟩ := Option.bind_eq_some_iff.mp h
      exact .intro _ _ _ _ _ bytes _ hal hn hdiv hs hd hsep hl hw
    · contradiction
  · intro h
    cases h with
    | intro _ _ _ _ _ bytes _ hal hn hdiv hs hd hsep hl hw =>
      rw [if_pos ⟨fits_built _, fits_built _, hal, hn, hdiv, hs, hd, hsep⟩]
      exact Option.bind_eq_some_iff.mpr ⟨bytes, hl, hw⟩

theorem sizeArg_load_result {t : Target} {v : Val} {n : Int}
    (h : sizeArg t v = some n) : (t.load_result t.Mptr (Value.ofVal t v)).toVal = v := by
  cases v <;> cases ht : t.ptr64 <;> simp [sizeArg, ht] at h <;>
    simp [Mptr, ht, Value.ofVal, load_result, Value.toVal, Val.load_result]

/-- Every successful allocation records the exact size in the negative
    header and grants ownership of the header and payload. -/
theorem malloc_spec {t : Target} {m m' : Mem} {v r : Val}
    (h : malloc t m v = some (r, m')) :
    ∃ b n, sizeArg t v = some n ∧ r = Vptr b POfs.zero ∧
      (Memory.load (t := t) ⟨m'⟩ t.Mptr b (-(size_chunk t.Mptr))).map Value.toVal = some v ∧
      Mem.range_perm m' b (-(size_chunk t.Mptr)) n .Cur .Freeable := by
  simp only [malloc, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨n, hn, m₂, hm, he⟩ := h
  cases he
  cases ha : Mem.alloc m (-(size_chunk t.Mptr)) n with
  | mk m₁ b =>
    rw [ha] at hm
    obtain ⟨⟨m₂⟩, hw, rfl⟩ := Option.map_eq_some_iff.mp hm
    refine ⟨b, n, hn, rfl, ?_, ?_⟩
    · rw [Memory.load_store_same hw]
      exact congrArg some (sizeArg_load_result hn)
    · intro o ho
      exact Mem.perm_storebytes_1 _ _ _ _ _ (Memory.store_iff.mp hw).2 _ _ _ _
        (Mem.perm_alloc_2 _ _ _ _ _ ha o .Cur ho)

/-- Releasing a fresh allocation always succeeds, including a zero-size
    allocation. No permission on any byte of the header or payload remains. -/
theorem malloc_release {t : Target} {m m' : Mem} {v r : Val}
    (h : malloc t m v = some (r, m')) :
    ∃ b n m'', sizeArg t v = some n ∧ r = Vptr b POfs.zero ∧ release t m' r = some m'' ∧
      ∀ o k p, -(size_chunk t.Mptr) ≤ o ∧ o < n → ¬Mem.perm m'' b o k p := by
  obtain ⟨b, n, hn, rfl, hl, hp⟩ := malloc_spec h
  have hf : Mem.free m' b (-(size_chunk t.Mptr)) n =
      some (Mem.unchecked_free m' b (-(size_chunk t.Mptr)) n) := by
    unfold Mem.free
    rw [if_pos hp]
  refine ⟨b, n, _, hn, rfl, ?_, Mem.perm_free_2 _ _ _ _ _ hf⟩
  simp only [release, if_pos (fits_zero t), show POfs.unsigned POfs.zero = 0 from rfl,
    Int.zero_sub, hl, Option.bind_eq_bind]
  simp [hn, hf]

theorem copy_contents {t : Target} {n al : Int} {m m' : Mem}
    {bd bs : Block} {d s : LCC.Ptrofs}
    (h : copy t n al m bd d bs s = some m') :
    Mem.loadbytes m' bd (POfs.unsigned d) n = Mem.loadbytes m bs (POfs.unsigned s) n := by
  unfold copy at h
  split at h
  · rename_i ok
    obtain ⟨bytes, hl, hw⟩ := Option.bind_eq_some_iff.mp h
    have hb := Mem.loadbytes_storebytes_same _ _ _ _ _ hw
    have hlen := Mem.loadbytes_length _ _ _ _ _ hl
    have hn := ok.2.2.2.1
    rw [show (bytes.length : Int) = n from by omega] at hb
    exact hb.trans hl.symm
  · contradiction

/-- The abstract allocator can allocate every machine-sized request.
    No heap capacity model is assumed by CompCert's Mem.alloc. -/
theorem malloc_exists {t : Target} {v : Val} {n : Int}
    (m : Mem) (h : sizeArg t v = some n) :
    ∃ b m', malloc t m v = some (Vptr b POfs.zero, m') := by
  have hn := sizeArg_nonneg h
  cases ha : Mem.alloc m (-(size_chunk t.Mptr)) n with
  | mk m₁ b =>
    have hv : Memory.valid_access (t := t) ⟨m₁⟩ t.Mptr b (-(size_chunk t.Mptr))
        .Writable := by
      refine ⟨Int.dvd_neg.mpr (t.align_chunk_size t.Mptr).2, ?_⟩
      intro o ho
      exact Mem.perm_implies _ _ _ _ _ _ (Mem.perm_alloc_2 _ _ _ _ _ ha o .Cur
        (by omega)) (.perm_F_any _)
    obtain ⟨m₂, hw⟩ := (Memory.can_store _ _ _ _ (Value.ofVal t v)).mpr hv
    exact ⟨b, m₂.raw, by simp [malloc, h, ha, initWrite, hw]⟩

end LCC.Target.ExternalMemory
