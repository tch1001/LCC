/-
  Locality of the semantics of objects in memory. A computation with the
  log `X` keeps the old blocks outside of the writes in `X` (`Frame`), and it
  gives the same result in every memory that agrees on the reads in `X`
  (`Agree`). So computations whose logs do not conflict can change places.

  This file has the two relations and the operators.
-/
import LCC.Cparser.ObjectRun

namespace LCC.Mem

open Cparser.CSemantics.Objects (margin)

/-- A block that is not allocated has no permissions. -/
theorem noaccess {m : Mem} {b : Block} (h : ¬ valid_block m b) : PMap.get b m.mem_access = fun _ _ => none := by
  funext o k; exact m.nextblock_noaccess b o k h

/-- Two memories with the same number of blocks that agree on the bytes in `F`: they have the same
    permissions there, and the same contents where there is a permission. If `F` has the header of a
    block (before its start), then the whole block has the same permissions. -/
structure Agree (F : Block → Int → Prop) (m m' : Mem) : Prop where
  next : m'.nextblock = m.nextblock
  byte : ∀ b o, F b o → PMap.get b m'.mem_access o = PMap.get b m.mem_access o
  block : ∀ b, F b (-margin) → PMap.get b m'.mem_access = PMap.get b m.mem_access
  contents : ∀ b o, perm m b o .Max .Nonempty → F b o →
    ZMap.get o (PMap.get b m'.mem_contents) = ZMap.get o (PMap.get b m.mem_contents)

namespace Agree
variable {F G : Block → Int → Prop} {m m' : Mem}

theorem refl (F : Block → Int → Prop) (m : Mem) : Agree F m m :=
  ⟨rfl, fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ => rfl⟩

theorem perm_iff (h : Agree F m m') {b : Block} {o : Int} (hF : F b o) {k : PermKind} {p : Permission} :
    perm m' b o k p ↔ perm m b o k p := by unfold perm; rw [h.byte b o hF]

theorem symm (h : Agree F m m') : Agree F m' m :=
  ⟨h.next.symm, fun b o hf => (h.byte b o hf).symm, fun b hf => (h.block b hf).symm, fun b o hv hf =>
    (h.contents b o ((h.perm_iff hf).mp hv) hf).symm⟩

theorem valid_iff (h : Agree F m m') {b : Block} : valid_block m' b ↔ valid_block m b := by
  unfold valid_block; rw [h.next]

/-- Only the allocated blocks matter. -/
theorem mono (h : Agree F m m') (hs : ∀ b o, valid_block m b → G b o → F b o) : Agree G m m' where
  next := h.next
  byte b o hg := by
    by_cases hv : valid_block m b
    · exact h.byte b o (hs b o hv hg)
    · rw [noaccess hv, noaccess (mt h.valid_iff.mp hv)]
  block b hg := by
    by_cases hv : valid_block m b
    · exact h.block b (hs b _ hv hg)
    · rw [noaccess hv, noaccess (mt h.valid_iff.mp hv)]
  contents b o hv hg := h.contents b o hv (hs b o (perm_valid_block _ _ _ _ _ hv) hg)

theorem range_iff (h : Agree F m m') {b : Block} {lo hi : Int} (hF : ∀ i, lo ≤ i → i < hi → F b i)
    {k : PermKind} {p : Permission} : range_perm m' b lo hi k p ↔ range_perm m b lo hi k p :=
  forall_congr' fun i => ⟨fun g h' => (h.perm_iff (hF i h'.1 h'.2)).mp (g h'),
    fun g h' => (h.perm_iff (hF i h'.1 h'.2)).mpr (g h')⟩

theorem getN (h : Agree F m m') {b : Block} {n : Nat} {o : Int} {k : PermKind} {p : Permission}
    (hv : range_perm m b o (o + n) k p) (hF : ∀ i, o ≤ i → i < o + n → F b i) :
    Mem.getN n o (PMap.get b m'.mem_contents) = Mem.getN n o (PMap.get b m.mem_contents) :=
  getN_exten _ _ n o fun i hi => h.contents b i (perm_max _ _ _ _ _ (perm_implies _ _ _ _ _ _ (hv i hi) (.perm_any_N _)))
    (hF i hi.1 hi.2)

theorem load (h : Agree F m m') {c : MemoryChunk} {b : Block} {o : Int}
    (hF : ∀ i, o ≤ i → i < o + size_chunk c → F b i) : Mem.load c m' b o = Mem.load c m b o := by
  unfold Mem.load
  have ha : valid_access m' c b o .Readable ↔ valid_access m c b o .Readable :=
    and_congr_left' (h.range_iff hF)
  by_cases hv : valid_access m c b o .Readable
  · rw [if_pos hv, if_pos (ha.mpr hv), h.getN
      (by rw [← size_chunk_conv]; exact hv.1) (fun i h₁ h₂ => hF i h₁ (by rw [size_chunk_conv]; exact h₂))]
  · rw [if_neg hv, if_neg (mt ha.mp hv)]

theorem loadv (h : Agree F m m') {c : MemoryChunk} {b : Block} {o : Ptrofs}
    (hF : ∀ i, POfs.unsigned o ≤ i → i < POfs.unsigned o + size_chunk c → F b i) :
    Mem.loadv c m' (.Vptr b o) = Mem.loadv c m (.Vptr b o) := by
  unfold Mem.loadv; dsimp only; rw [h.load hF]

theorem loadbytes (h : Agree F m m') {b : Block} {o n : Int}
    (hF : ∀ i, o ≤ i → i < o + n → F b i) : Mem.loadbytes m' b o n = Mem.loadbytes m b o n := by
  unfold Mem.loadbytes
  by_cases hr : range_perm m b o (o + n) .Cur .Readable
  · rw [if_pos hr, if_pos ((h.range_iff hF).mpr hr)]
    by_cases hn : 0 < n
    · rw [h.getN (by rwa [show ((n.toNat : Nat) : Int) = n by omega]) (fun i h₁ h₂ => hF i h₁ (by omega))]
    · have : n.toNat = 0 := by omega
      rw [this]; rfl
  · rw [if_neg hr, if_neg (mt (h.range_iff hF).mp hr)]

end Agree
/-- `m'` is `m` with the bytes `vs` at an address. -/
structure Put (b : Block) (o : Int) (vs : List Memval) (m m' : Mem) : Prop where
  next : m'.nextblock = m.nextblock
  access : m'.mem_access = m.mem_access
  contents : m'.mem_contents = PMap.set b (setN vs o (PMap.get b m.mem_contents)) m.mem_contents

theorem store_put {c : MemoryChunk} {m m' : Mem} {b : Block} {o : Int} {v : Val}
    (h : store c m b o v = some m') : Put b o (encode_val c v) m m' := by
  unfold store at h
  split at h
  · cases h; exact ⟨rfl, rfl, rfl⟩
  · contradiction

theorem storebytes_put {m m' : Mem} {b : Block} {o : Int} {vs : List Memval}
    (h : storebytes m b o vs = some m') : Put b o vs m m' := by
  unfold storebytes at h
  split at h
  · cases h; exact ⟨rfl, rfl, rfl⟩
  · contradiction

/-- The blocks below `n` have changed at most in the bytes in `W`, and none
    is gone. -/
structure Frame (n : Block) (W : Block → Int → Prop) (m m' : Mem) : Prop where
  next : Pos.le m.nextblock m'.nextblock
  access : ∀ b, Pos.lt b n → PMap.get b m'.mem_access = PMap.get b m.mem_access
  contents : ∀ b o, Pos.lt b n → ¬ W b o →
    ZMap.get o (PMap.get b m'.mem_contents) = ZMap.get o (PMap.get b m.mem_contents)

namespace Frame
variable {n : Block} {V W : Block → Int → Prop} {m m₁ m₂ : Mem}

theorem refl : Frame n W m m := ⟨Pos.le_refl _, fun _ _ => rfl, fun _ _ _ _ => rfl⟩

theorem trans (h : Frame n V m m₁) (k : Frame n W m₁ m₂) :
    Frame n (fun b o => V b o ∨ W b o) m m₂ :=
  ⟨Pos.le_trans h.next k.next, fun b hb => (k.access b hb).trans (h.access b hb),
    fun b o hb hn => (k.contents b o hb fun hw => hn (.inr hw)).trans
      (h.contents b o hb fun hv => hn (.inl hv))⟩

theorem mono (h : Frame n V m m₁) (hs : ∀ b o, Pos.lt b n → V b o → W b o) : Frame n W m m₁ :=
  ⟨h.next, h.access, fun b o hb hn => h.contents b o hb fun hv => hn (hs b o hb hv)⟩

end Frame

/-- What a computation with `free` leaves of the blocks before `n`. A block whose header (at `h`)
    is not in `W` keeps its permissions, and so does every byte outside of `W`. -/
structure Rest (h : Int) (n : Block) (W : Block → Int → Prop) (m m' : Mem) : Prop where
  next : Pos.le m.nextblock m'.nextblock
  block : ∀ b, Pos.lt b n → ¬ W b h → PMap.get b m'.mem_access = PMap.get b m.mem_access
  byte : ∀ b o, Pos.lt b n → ¬ W b o → PMap.get b m'.mem_access o = PMap.get b m.mem_access o
  less : ∀ b o k p, Pos.lt b n → perm m' b o k p → perm m b o k p
  contents : ∀ b o, Pos.lt b n → ¬ W b o →
    ZMap.get o (PMap.get b m'.mem_contents) = ZMap.get o (PMap.get b m.mem_contents)

namespace Rest
variable {h : Int} {n : Block} {V W : Block → Int → Prop} {m m₁ m₂ : Mem}

theorem refl : Rest h n W m m :=
  ⟨Pos.le_refl _, fun _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ _ h => h, fun _ _ _ _ => rfl⟩

theorem trans (a : Rest h n V m m₁) (c : Rest h n W m₁ m₂) : Rest h n (fun b o => V b o ∨ W b o) m m₂ where
  next := Pos.le_trans a.next c.next
  block b hb hn := (c.block b hb fun hw => hn (.inr hw)).trans (a.block b hb fun hv => hn (.inl hv))
  byte b o hb hn := (c.byte b o hb fun hw => hn (.inr hw)).trans (a.byte b o hb fun hv => hn (.inl hv))
  less b o k p hb hp := a.less b o k p hb (c.less b o k p hb hp)
  contents b o hb hn :=
    (c.contents b o hb fun hw => hn (.inr hw)).trans (a.contents b o hb fun hv => hn (.inl hv))

theorem mono (a : Rest h n V m m₁) (hs : ∀ b o, Pos.lt b n → V b o → W b o) : Rest h n W m m₁ :=
  ⟨a.next, fun b hb hn => a.block b hb fun hv => hn (hs b h hb hv),
    fun b o hb hn => a.byte b o hb fun hv => hn (hs b o hb hv), a.less,
    fun b o hb hn => a.contents b o hb fun hv => hn (hs b o hb hv)⟩

end Rest

/-- The bytes that a computation does not write are as before. For a block that it does not free, this
    includes all permissions. -/
theorem Rest.agree {F W : Block → Int → Prop} {m m' : Mem} (r : Rest (-margin) m.nextblock W m m')
    (hn : m'.nextblock = m.nextblock) (hF : ∀ b o, F b o → ¬ W b o) : Agree F m m' where
  next := hn
  byte b o h := by
    by_cases hv : valid_block m b
    · exact r.byte b o hv (hF b o h)
    · rw [noaccess hv, noaccess (by unfold valid_block at *; rwa [hn])]
  block b h := by
    by_cases hv : valid_block m b
    · exact r.block b hv (hF b _ h)
    · rw [noaccess hv, noaccess (by unfold valid_block at *; rwa [hn])]
  contents b o hp h := r.contents b o (perm_valid_block _ _ _ _ _ hp) (hF b o h)

theorem Frame.rest {h : Int} {n : Block} {W : Block → Int → Prop} {m m' : Mem} (f : Frame n W m m') :
    Rest h n W m m' :=
  ⟨f.next, fun b hb _ => f.access b hb, fun b o hb _ => by rw [f.access b hb],
    fun b o k p hb hp => by unfold perm at *; rwa [← f.access b hb], f.contents⟩

/-- The old blocks have the same permissions. -/
def Same (m m' : Mem) : Prop := ∀ b, valid_block m b → PMap.get b m'.mem_access = PMap.get b m.mem_access

theorem Same.of_access {m m' : Mem} (h : m'.mem_access = m.mem_access) : Same m m' := fun _ _ => by rw [h]

theorem Rest.frame {h : Int} {n : Block} {W : Block → Int → Prop} {m m' : Mem} (r : Rest h n W m m')
    (hs : Same m m') (hn : Pos.le n m.nextblock) : Frame n W m m' :=
  ⟨r.next, fun b hb => hs b (Pos.lt_le_trans hb hn), r.contents⟩

/-- The blocks that are new in `m'` have no permissions. -/
def Dead (m m' : Mem) : Prop := ∀ b, ¬ valid_block m b → PMap.get b m'.mem_access = fun _ _ => none

theorem Dead.refl (m : Mem) : Dead m m := fun b h => by
  funext o k; exact m.nextblock_noaccess b o k h

theorem Dead.of_access {m m' : Mem} (h : m'.mem_access = m.mem_access) : Dead m m' := fun b hb => by
  rw [h]; exact Dead.refl m b hb

theorem Dead.trans' {m m₁ m₂ : Mem} (h : Dead m m₁) (k : Dead m₁ m₂) (f : Same m₁ m₂) : Dead m m₂ := fun b hb => by
  by_cases hv : valid_block m₁ b
  · rw [f b hv]; exact h b hb
  · exact k b hv

theorem Dead.trans_rest {h : Int} {W : Block → Int → Prop} {m m₁ m₂ : Mem} (d : Dead m m₁) (k : Dead m₁ m₂)
    (r : Rest h m₁.nextblock W m₁ m₂) : Dead m m₂ := fun b hb => by
  by_cases hv : valid_block m₁ b
  · funext o k
    cases hp : PMap.get b m₂.mem_access o k with
    | none => rfl
    | some p =>
      have := r.less b o k p hv (by unfold perm; rw [hp]; exact .perm_refl p)
      unfold perm at this; rw [d b hb] at this; exact this.elim
  · exact k b hv

theorem Dead.trans {W : Block → Int → Prop} {m m₁ m₂ : Mem} (h : Dead m m₁) (k : Dead m₁ m₂)
    (f : Frame m₁.nextblock W m₁ m₂) : Dead m m₂ := h.trans' k f.access

theorem Same.trans {m m₁ m₂ : Mem} (h : Same m m₁) (k : Same m₁ m₂) (hn : Pos.le m.nextblock m₁.nextblock) :
    Same m m₂ := fun b hb => (k b (Pos.lt_le_trans hb hn)).trans (h b hb)

theorem Dead.perm {m m' : Mem} (h : Dead m m') {b : Block} (hb : ¬ valid_block m b) {o : Int}
    {k : PermKind} {p : Permission} : ¬ perm m' b o k p := by
  unfold Mem.perm; rw [h b hb]; exact id

namespace Put
variable {n b : Block} {o : Int} {vs : List Memval} {F W : Block → Int → Prop} {m m' m₁ m₁' : Mem}

theorem get (h : Put b o vs m m₁) (c : Block) (i : Int) :
    ZMap.get i (PMap.get c m₁.mem_contents) =
      if c = b then ZMap.get i (setN vs o (PMap.get b m.mem_contents))
      else ZMap.get i (PMap.get c m.mem_contents) := by
  rw [h.contents, PMap.gsspec]; split <;> rfl

theorem frame (h : Put b o vs m m₁) (hW : ∀ i, o ≤ i → i < o + vs.length → W b i) :
    Frame n W m m₁ where
  next := by rw [h.next]; exact Pos.le_refl _
  access c _ := by rw [h.access]
  contents c i _ hn := by
    rw [h.get]
    split
    · rename_i he; subst he
      refine setN_outside vs _ o i ?_
      by_cases h₁ : i < o
      · exact .inl h₁
      · exact .inr (Int.not_lt.mp fun h₂ => hn (hW i (Int.not_lt.mp h₁) h₂))
    · rfl

theorem inside {vs : List Memval} {o i : Int} {c c' : ZMap.t Memval}
    (h₁ : o ≤ i) (h₂ : i < o + vs.length) :
    ZMap.get i (setN vs o c) = ZMap.get i (setN vs o c') := by
  induction vs generalizing o c c' with
  | nil => simp at h₂; omega
  | cons v vs ih =>
    simp only [setN]
    by_cases he : i = o
    · subst he
      rw [setN_outside vs _ (i + 1) i (.inl (by omega)),
        setN_outside vs _ (i + 1) i (.inl (by omega)), ZMap.gss, ZMap.gss]
    · exact ih (by omega) (by simp at h₂; omega)

/-- The same write keeps two memories in agreement. -/
theorem same (h : Put b o vs m m₁) (h' : Put b o vs m' m₁') (hs : Agree F m m') : Agree F m₁ m₁' where
  next := by rw [h.next, h'.next, hs.next]
  byte c i hc := by rw [h.access, h'.access, hs.byte c i hc]
  block c hc := by rw [h.access, h'.access, hs.block c hc]
  contents c i hc hF := by
    have hc : perm m c i .Max .Nonempty := by unfold perm at *; rwa [← h.access]
    rw [h.get, h'.get]
    split
    · rename_i he; subst he
      by_cases hr : o ≤ i ∧ i < o + vs.length
      · exact inside hr.1 hr.2
      · have ho : i < o ∨ i ≥ o + vs.length := by omega
        rw [setN_outside vs _ o i ho, setN_outside vs _ o i ho]
        exact hs.contents c i hc hF
    · exact hs.contents c i hc hF

end Put

namespace Agree
variable {F : Block → Int → Prop} {m m' m₁ : Mem}

theorem store (hs : Agree F m m') {c : MemoryChunk} {b : Block} {o : Int} {v : Val}
    (h : Mem.store c m b o v = some m₁) (hF : ∀ i, o ≤ i → i < o + size_chunk c → F b i) :
    ∃ m₁', Mem.store c m' b o v = some m₁' ∧ Agree F m₁ m₁' := by
  have h₀ := h
  unfold Mem.store at h
  split at h
  · rename_i ha
    have h' : Mem.store c m' b o v = some _ := if_pos ⟨(hs.range_iff hF).mpr ha.1, ha.2⟩
    exact ⟨_, h', (store_put h₀).same (store_put h') hs⟩
  · contradiction

theorem storebytes (hs : Agree F m m') {b : Block} {o : Int} {vs : List Memval}
    (h : Mem.storebytes m b o vs = some m₁) (hF : ∀ i, o ≤ i → i < o + vs.length → F b i) :
    ∃ m₁', Mem.storebytes m' b o vs = some m₁' ∧ Agree F m₁ m₁' := by
  have h₀ := h
  unfold Mem.storebytes at h
  split at h
  · rename_i ha
    have h' : Mem.storebytes m' b o vs = some _ := if_pos ((hs.range_iff hF).mpr ha)
    exact ⟨_, h', (storebytes_put h₀).same (storebytes_put h') hs⟩
  · contradiction

end Agree

/-! ## Integers that have moved

Two calls may count in the same variable. Then one of them runs in a memory where the variable
has another value than in the evaluation that the semantics follows. -/

/-- The value of an `int` or a `long`. -/
def num : MemoryChunk → Int → Val
  | .Mint32, x => .Vint (I32.repr x)
  | _, x => .Vlong (I64.repr x)

/-- The range `[lo, hi)` of a block can be read as an `int` or a `long`, has the value `x`, and has
    the bytes of an integer (fragments of a `Vlong` would load as well). -/
def Holds (m : Mem) (b : Block) (lo hi x : Int) : Prop :=
  ∃ c, (c = .Mint32 ∨ c = .Mint64) ∧ hi = lo + size_chunk c ∧ load c m b lo = some (num c x) ∧
    ∃ bs, proj_bytes (getN (size_chunk_nat c) lo (PMap.get b m.mem_contents)) = some bs

/-- The range holds `x`, in the bytes that a store of `x` leaves. -/
def Stored (m : Mem) (b : Block) (lo hi x : Int) : Prop :=
  ∃ c, (c = .Mint32 ∨ c = .Mint64) ∧ hi = lo + size_chunk c ∧ load c m b lo = some (num c x) ∧
    getN (size_chunk_nat c) lo (PMap.get b m.mem_contents) = encode_val c (num c x)

/-- The range has the same permissions and contents in both memories. -/
def Still (m m' : Mem) (b : Block) (lo hi : Int) : Prop :=
  ∀ o, lo ≤ o → o < hi → PMap.get b m'.mem_access o = PMap.get b m.mem_access o ∧
    ZMap.get o (PMap.get b m'.mem_contents) = ZMap.get o (PMap.get b m.mem_contents)

section
variable {m m' m₁ : Mem} {b : Block} {lo hi x : Int}

theorem inj_bytes_inj {a b : List Byte} (h : inj_bytes a = inj_bytes b) : a = b :=
  Option.some.inj (by rw [← proj_inj_bytes a, ← proj_inj_bytes b, h])

/-- The bytes of an `int` or a `long`. -/
theorem num_bytes {c : MemoryChunk} (hc : c = .Mint32 ∨ c = .Mint64) (x : Int) :
    encode_val c (num c x) = inj_bytes (encode_int (size_chunk_nat c) x) := by
  rcases hc with rfl | rfl
  · show inj_bytes (encode_int 4 (I32.unsigned (I32.repr x))) = inj_bytes (encode_int 4 x)
    unfold encode_int
    rw [bytes_of_int_mod 4 _ x (by rw [I32.unsigned_repr_eq]; exact Int.emod_emod_of_dvd _ (Int.dvd_refl _))]
  · show inj_bytes (encode_int 8 (I64.unsigned (I64.repr x))) = inj_bytes (encode_int 8 x)
    unfold encode_int
    rw [bytes_of_int_mod 8 _ x (by rw [I64.unsigned_repr_eq]; exact Int.emod_emod_of_dvd _ (Int.dvd_refl _))]

theorem Stored.holds (h : Stored m b lo hi x) : Holds m b lo hi x :=
  let ⟨c, hc, hs, hl, hg⟩ := h
  ⟨c, hc, hs, hl, _, by rw [hg, num_bytes hc]; exact proj_inj_bytes _⟩

theorem Holds.valid (h : Holds m b lo hi x) : valid_block m b := by
  obtain ⟨c, -, -, hl, -⟩ := h
  have ha := load_valid_access _ _ _ _ _ hl
  exact perm_valid_block _ _ lo _ _ (ha.1 lo ⟨Int.le_refl _, by have := size_chunk_pos c; omega⟩)

/-- Another number for the same value. -/
theorem Holds.of_num (h : Holds m b lo hi x) {c : MemoryChunk} {y : Int} (hc : c = .Mint32 ∨ c = .Mint64)
    (hs : hi = lo + size_chunk c) (hl : load c m b lo = some (num c y)) : Holds m b lo hi y := by
  obtain ⟨c', hc', hs', -, hb⟩ := h
  have : c' = c := by
    have e : size_chunk c' = size_chunk c := by omega
    rcases hc with rfl | rfl <;> rcases hc' with rfl | rfl <;> first | rfl | exact absurd e (by decide)
  subst this
  exact ⟨c', hc, hs, hl, hb⟩

theorem Holds.lt (h : Holds m b lo hi x) : lo < hi := by
  obtain ⟨c, -, rfl, -, -⟩ := h
  have := size_chunk_pos c
  omega

theorem Still.refl (m : Mem) (b : Block) (lo hi : Int) : Still m m b lo hi := fun _ _ _ => ⟨rfl, rfl⟩

theorem Still.symm (h : Still m m' b lo hi) : Still m' m b lo hi := fun o h₁ h₂ =>
  ⟨(h o h₁ h₂).1.symm, (h o h₁ h₂).2.symm⟩

theorem Still.trans (h : Still m m' b lo hi) (k : Still m' m₁ b lo hi) : Still m m₁ b lo hi := fun o h₁ h₂ =>
  ⟨(k o h₁ h₂).1.trans (h o h₁ h₂).1, (k o h₁ h₂).2.trans (h o h₁ h₂).2⟩

theorem Still.load (h : Still m m' b lo hi) (c : MemoryChunk) (hc : hi = lo + size_chunk c) :
    load c m' b lo = load c m b lo := by
  subst hc
  unfold Mem.load
  have ha : valid_access m' c b lo .Readable ↔ valid_access m c b lo .Readable :=
    and_congr_left' (forall_congr' fun o => forall_congr' fun hr => by
      unfold perm; rw [(h o hr.1 hr.2).1])
  have hg : getN (size_chunk_nat c) lo (PMap.get b m'.mem_contents) =
      getN (size_chunk_nat c) lo (PMap.get b m.mem_contents) :=
    getN_exten _ _ _ _ fun i hi => (h i hi.1 (by rw [size_chunk_conv]; exact hi.2)).2
  by_cases hv : valid_access m c b lo .Readable
  · rw [if_pos hv, if_pos (ha.mpr hv), hg]
  · rw [if_neg hv, if_neg (mt ha.mp hv)]

theorem Still.holds (h : Still m m' b lo hi) (k : Holds m b lo hi x) : Holds m' b lo hi x := by
  obtain ⟨c, hc, hs, hl, bs, hb⟩ := k
  refine ⟨c, hc, hs, (h.load c hs).trans hl, bs, ?_⟩
  rw [← hb]
  exact congrArg proj_bytes (getN_exten _ _ _ _ fun i hi => (h i hi.1 (by rw [hs, size_chunk_conv]; exact hi.2)).2)

theorem Still.stored (h : Still m m' b lo hi) (k : Stored m b lo hi x) : Stored m' b lo hi x := by
  obtain ⟨c, hc, hs, hl, hg⟩ := k
  refine ⟨c, hc, hs, (h.load c hs).trans hl, ?_⟩
  rw [← hg]
  exact getN_exten _ _ _ _ fun i hi => (h i hi.1 (by rw [hs, size_chunk_conv]; exact hi.2)).2

/-- The range is an integer before, and a stored integer with the same permissions after. -/
def Counted (m m' : Mem) (b : Block) (lo hi : Int) : Prop :=
  0 ≤ lo ∧ (∀ o, lo ≤ o → o < hi → PMap.get b m'.mem_access o = PMap.get b m.mem_access o) ∧
    ∃ x y, Holds m b lo hi x ∧ Stored m' b lo hi y

theorem Counted.trans (h : Counted m m' b lo hi) (k : Counted m' m₁ b lo hi) : Counted m m₁ b lo hi :=
  let ⟨h₀, hp, x, _, hx, _⟩ := h
  let ⟨_, kp, _, y, _, ky⟩ := k
  ⟨h₀, fun o h₁ h₂ => (kp o h₁ h₂).trans (hp o h₁ h₂), x, y, hx, ky⟩

theorem Counted.still (h : Counted m m' b lo hi) (k : Still m' m₁ b lo hi) : Counted m m₁ b lo hi :=
  let ⟨h₀, hp, x, y, hx, hy⟩ := h
  ⟨h₀, fun o h₁ h₂ => (k o h₁ h₂).1.trans (hp o h₁ h₂), x, y, hx, k.stored hy⟩

theorem Still.counted (k : Still m m' b lo hi) (h : Counted m' m₁ b lo hi) : Counted m m₁ b lo hi :=
  let ⟨h₀, hp, x, y, hx, hy⟩ := h
  ⟨h₀, fun o h₁ h₂ => (hp o h₁ h₂).trans (k o h₁ h₂).1, x, y, k.symm.holds hx, hy⟩

/-- The amount by which the integer has moved. -/
theorem Counted.amount (h : Counted m m' b lo hi) :
    ∃ x d, Holds m b lo hi x ∧ Holds m' b lo hi (x + d) ∧ Stored m' b lo hi (x + d) :=
  let ⟨_, _, x, y, hx, hy⟩ := h
  ⟨x, y - x, hx, by rw [show x + (y - x) = y by omega]; exact hy.holds, by
    rw [show x + (y - x) = y by omega]; exact hy⟩

/-- The range is an `int` or a `long`. -/
theorem Holds.size (h : Holds m b lo hi x) : hi - lo = 4 ∨ hi - lo = 8 := by
  obtain ⟨c, hc | hc, rfl, -, -⟩ := h <;> subst hc
  · exact .inl (by change lo + 4 - lo = 4; omega)
  · exact .inr (by change lo + 8 - lo = 8; omega)

theorem Frame.still {n : Block} {W : Block → Int → Prop} (f : Frame n W m m') (hb : Pos.lt b n)
    (hW : ∀ o, lo ≤ o → o < hi → ¬ W b o) : Still m m' b lo hi := fun o h₁ h₂ =>
  ⟨by rw [f.access b hb], f.contents b o hb (hW o h₁ h₂)⟩

theorem Rest.still {h : Int} {n : Block} {W : Block → Int → Prop} (r : Rest h n W m m') (hb : Pos.lt b n)
    (hW : ∀ o, lo ≤ o → o < hi → ¬ W b o) : Still m m' b lo hi := fun o h₁ h₂ =>
  ⟨r.byte b o hb (hW o h₁ h₂), r.contents b o hb (hW o h₁ h₂)⟩

end

/-- A byte in a range of `P`. -/
def Within (P : Block → Int → Int → Int → Prop) (b : Block) (o : Int) : Prop :=
  ∃ lo hi d, P b lo hi d ∧ lo ≤ o ∧ o < hi

/-- As `Agree F m m'`, but the contents may differ in the ranges of `P`: `P b lo hi d` says that the
    integer in `[lo, hi)` of block `b` is greater by `d` in `m'`. -/
structure Near (F : Block → Int → Prop) (P : Block → Int → Int → Int → Prop) (m m' : Mem) : Prop where
  next : m'.nextblock = m.nextblock
  byte : ∀ b o, F b o → PMap.get b m'.mem_access o = PMap.get b m.mem_access o
  block : ∀ b, F b (-margin) → PMap.get b m'.mem_access = PMap.get b m.mem_access
  contents : ∀ b o, perm m b o .Max .Nonempty → F b o → ¬ Within P b o →
    ZMap.get o (PMap.get b m'.mem_contents) = ZMap.get o (PMap.get b m.mem_contents)
  moved : ∀ b lo hi d, P b lo hi d → 0 ≤ lo ∧
    (∀ o, lo ≤ o → o < hi → PMap.get b m'.mem_access o = PMap.get b m.mem_access o) ∧
    ∃ x, Holds m b lo hi x ∧ Holds m' b lo hi (x + d)

namespace Near
variable {F G : Block → Int → Prop} {P : Block → Int → Int → Int → Prop} {m m' m₁ m₁' : Mem}

/-- Outside of the ranges the memories agree. -/
theorem agree (h : Near F P m m') : Agree (fun b o => F b o ∧ ¬ Within P b o) m m' :=
  ⟨h.next, fun b o hf => h.byte b o hf.1, fun b hf => h.block b hf.1,
    fun b o hp hf => h.contents b o hp hf.1 hf.2⟩

/-- Without ranges this is agreement. -/
theorem to_agree (h : Near F (fun _ _ _ _ => False) m m') : Agree F m m' :=
  ⟨h.next, h.byte, h.block, fun b o hp hf => h.contents b o hp hf fun ⟨_, _, _, h, _⟩ => h⟩

theorem valid_iff (h : Near F P m m') {b : Block} : valid_block m' b ↔ valid_block m b := by
  unfold valid_block; rw [h.next]

theorem mono (h : Near F P m m') (hs : ∀ b o, valid_block m b → G b o → F b o) : Near G P m m' where
  next := h.next
  byte b o hg := by
    by_cases hv : valid_block m b
    · exact h.byte b o (hs b o hv hg)
    · rw [noaccess hv, noaccess (mt h.valid_iff.mp hv)]
  block b hg := by
    by_cases hv : valid_block m b
    · exact h.block b (hs b _ hv hg)
    · rw [noaccess hv, noaccess (mt h.valid_iff.mp hv)]
  contents b o hv hg hw := h.contents b o hv (hs b o (perm_valid_block _ _ _ _ _ hv) hg) hw
  moved := h.moved

/-- A step that writes nothing in the ranges, and that keeps the agreement elsewhere. -/
theorem rest (h : Near F P m m') {W : Block → Int → Prop} {n : Block}
    (g : Agree (fun b o => F b o ∧ ¬ Within P b o) m₁ m₁')
    (r : Rest (-margin) n W m m₁) (r' : Rest (-margin) n W m' m₁')
    (hn : ∀ b lo hi d, P b lo hi d → Pos.lt b n) (hW : ∀ b o, Within P b o → ¬ W b o) : Near F P m₁ m₁' := by
  have kept : ∀ b lo hi d, P b lo hi d → Still m m₁ b lo hi ∧ Still m' m₁' b lo hi := fun b lo hi d hP =>
    ⟨r.still (hn b lo hi d hP) fun o h₁ h₂ => hW b o ⟨lo, hi, d, hP, h₁, h₂⟩,
      r'.still (hn b lo hi d hP) fun o h₁ h₂ => hW b o ⟨lo, hi, d, hP, h₁, h₂⟩⟩
  refine ⟨g.next, fun b o hF => ?_, fun b hF => g.block b ⟨hF, ?_⟩, fun b o hp hF hw => g.contents b o hp ⟨hF, hw⟩,
    fun b lo hi d hP => ?_⟩
  · by_cases hw : Within P b o
    · obtain ⟨lo, hi, d, hP, h₁, h₂⟩ := hw
      obtain ⟨k, k'⟩ := kept b lo hi d hP
      rw [(k' o h₁ h₂).1, (k o h₁ h₂).1]
      exact (h.moved b lo hi d hP).2.1 o h₁ h₂
    · exact g.byte b o ⟨hF, hw⟩
  · rintro ⟨lo, hi, d, hP, h₁, h₂⟩
    have h₀ := (h.moved b lo hi d hP).1
    have : (0 : Int) < margin := size_chunk_pos _
    omega
  · obtain ⟨k, k'⟩ := kept b lo hi d hP
    obtain ⟨h₀, hp, x, hx, hx'⟩ := h.moved b lo hi d hP
    exact ⟨h₀, fun o h₁ h₂ => by rw [(k' o h₁ h₂).1, (k o h₁ h₂).1]; exact hp o h₁ h₂, x, k.holds hx, k'.holds hx'⟩

end Near

theorem Agree.near {F : Block → Int → Prop} {m m' : Mem} (h : Agree F m m') :
    Near F (fun _ _ _ _ => False) m m' :=
  ⟨h.next, h.byte, h.block, fun b o hp hf _ => h.contents b o hp hf, fun _ _ _ _ h => h.elim⟩

end LCC.Mem

namespace LCC.Cparser.CSemantics.Objects
open Mem (Agree Frame Rest Same valid_pointer valid_block Near Within Holds Stored Still Counted)

/-! ## Operators see only the permissions

Most of them do not even look at these (`cast_free`, `stepped_free`, `binary_seen`). -/

section
variable {m m' : Mem} (h : valid_pointer m' = valid_pointer m)
include h

theorem weak_same : Mem.weak_valid_pointer m' = Mem.weak_valid_pointer m := by
  funext b o; unfold Mem.weak_valid_pointer; rw [h]

theorem cast_same (v : Val) (s t : Ctypes.type) : Cop.sem_cast v s t m' = Cop.sem_cast v s t m := by
  unfold Cop.sem_cast; rw [weak_same h]

theorem bool_same (v : Val) (t : Ctypes.type) : Cop.bool_val v t m' = Cop.bool_val v t m := by
  unfold Cop.bool_val; rw [weak_same h]

theorem unary_same (op : Cop.unary_operation) (v : Val) (t : Ctypes.type) :
    Cop.sem_unary_operation op v t m' = Cop.sem_unary_operation op v t m := by
  cases op <;> simp only [Cop.sem_unary_operation, Cop.sem_notbool, bool_same h]

theorem binary_same (ce : Ctypes.composite_env) (op : Cop.binary_operation) (v : Val)
    (s : Ctypes.type) (w : Val) (t : Ctypes.type) :
    Cop.sem_binary_operation ce op v s w t m' = Cop.sem_binary_operation ce op v s w t m := by
  cases op <;> simp only [Cop.sem_binary_operation, Cop.sem_add, Cop.sem_sub, Cop.sem_mul,
    Cop.sem_div, Cop.sem_mod, Cop.sem_and, Cop.sem_or, Cop.sem_xor, Cop.sem_cmp, Cop.cmp_ptr,
    Cop.sem_binarith, cast_same h, h]

theorem incrdecr_same (ce : Ctypes.composite_env) (d : Cop.incr_or_decr) (v : Val)
    (t : Ctypes.type) : Cop.sem_incrdecr ce d v t m' = Cop.sem_incrdecr ce d v t m := by
  cases d <;> simp only [Cop.sem_incrdecr, Cop.sem_add, Cop.sem_sub, Cop.sem_binarith, cast_same h]

theorem stepped_same (K : Composites) (d : Cop.incr_or_decr) (v : Val) (t : Ctypes.type) :
    stepped K d v t m' = stepped K d v t m := by
  simp only [stepped, incrdecr_same h, cast_same h]

end

theorem pointer_seen {b : Block} {m m' : Mem} (h : PMap.get b m'.mem_access = PMap.get b m.mem_access) (o : Int) :
    valid_pointer m' b o = valid_pointer m b o :=
  decide_eq_decide.mpr (by unfold Mem.perm; rw [h])

theorem weak_seen {b : Block} {m m' : Mem} (h : PMap.get b m'.mem_access = PMap.get b m.mem_access) (o : Int) :
    Mem.weak_valid_pointer m' b o = Mem.weak_valid_pointer m b o := by
  unfold Mem.weak_valid_pointer; rw [pointer_seen h, pointer_seen h]

/-- Only a conversion to `_Bool` depends on the memory. -/
theorem cast_free {s t : Ctypes.type} (h : isBool t = false) (v : Val) (m m' : Mem) :
    Cop.sem_cast v s t m' = Cop.sem_cast v s t m := by
  have : Cop.classify_cast s t ≠ .cast_case_i2bool ∧ Cop.classify_cast s t ≠ .cast_case_l2bool := by
    unfold Cop.classify_cast
    split <;> (try split) <;> (try split) <;> simp_all [isBool]
  unfold Cop.sem_cast
  split <;> first | rfl | (rename_i h; exact absurd h this.1) | (rename_i h; exact absurd h this.2)

/-- A pointer becomes a truth value only if it is valid. -/
theorem cast_seen {v : Val} {m m' : Mem}
    (h : ∀ b o, v = .Vptr b o → PMap.get b m'.mem_access = PMap.get b m.mem_access) (s t : Ctypes.type) :
    Cop.sem_cast v s t m' = Cop.sem_cast v s t m := by
  cases v with
  | Vptr b o => unfold Cop.sem_cast; dsimp only; rw [weak_seen (h b o rfl)]
  | _ => rfl

theorem bool_seen {v : Val} {m m' : Mem}
    (h : ∀ b o, v = .Vptr b o → PMap.get b m'.mem_access = PMap.get b m.mem_access) (t : Ctypes.type) :
    Cop.bool_val v t m' = Cop.bool_val v t m := by
  cases v with
  | Vptr b o => unfold Cop.bool_val; dsimp only; rw [weak_seen (h b o rfl)]
  | _ => rfl

theorem binarith_free (i : Ctypes.signedness → Int32 → Int32 → Option Val)
    (l : Ctypes.signedness → Int64 → Int64 → Option Val) (f : Float → Float → Option Val)
    (g : Float32' → Float32' → Option Val) (v : Val) (s : Ctypes.type) (w : Val) (t : Ctypes.type) (m m' : Mem) :
    Cop.sem_binarith i l f g v s w t m' = Cop.sem_binarith i l f g v s w t m := by
  have hb : isBool (Cop.binarith_type (Cop.classify_binarith s t)) = false := by
    cases Cop.classify_binarith s t <;> rfl
  simp only [Cop.sem_binarith, cast_free hb _ m m']

theorem add_free (ce : Ctypes.composite_env) (v : Val) (s : Ctypes.type) (w : Val) (t : Ctypes.type) (m m' : Mem) :
    Cop.sem_add ce v s w t m' = Cop.sem_add ce v s w t m := by
  simp only [Cop.sem_add, binarith_free _ _ _ _ v s w t m m']

theorem sub_free (ce : Ctypes.composite_env) (v : Val) (s : Ctypes.type) (w : Val) (t : Ctypes.type) (m m' : Mem) :
    Cop.sem_sub ce v s w t m' = Cop.sem_sub ce v s w t m := by
  simp only [Cop.sem_sub, binarith_free _ _ _ _ v s w t m m']

/-- One more or one less: the result is converted from an integer type if the object is a `_Bool`,
    so no pointer is tested. -/
theorem stepped_free {K : Composites} (d : Cop.incr_or_decr) (v : Val) (t : Ctypes.type) (m m' : Mem) :
    stepped K d v t m' = stepped K d v t m := by
  have h : Cop.sem_incrdecr K.env d v t m' = Cop.sem_incrdecr K.env d v t m := by
    cases d <;> simp only [Cop.sem_incrdecr, add_free _ _ _ _ _ m m', sub_free _ _ _ _ _ m m']
  unfold stepped
  rw [h]
  congr 1; funext w
  cases hb : isBool t with
  | false => exact cast_free hb ..
  | true =>
    unfold isBool at hb
    split at hb
    · cases w <;> rfl
    · cases hb

/-- A comparison only looks at the blocks of its operands. -/
theorem cmp_ptr_seen {v w : Val} {m m' : Mem}
    (hv : ∀ b o, v = .Vptr b o → PMap.get b m'.mem_access = PMap.get b m.mem_access)
    (hw : ∀ b o, w = .Vptr b o → PMap.get b m'.mem_access = PMap.get b m.mem_access) (c : Comparison) :
    Cop.cmp_ptr m' c v w = Cop.cmp_ptr m c v w := by
  unfold Cop.cmp_ptr Val.cmplu_bool Val.cmpu_bool Val.weak_valid_ptr
  cases v <;> cases w <;> first
    | rfl
    | simp only [pointer_seen (hv _ _ rfl), pointer_seen (hw _ _ rfl)]
    | simp only [pointer_seen (hv _ _ rfl)]
    | simp only [pointer_seen (hw _ _ rfl)]

/-! ## The bytes of a log -/

/-- The bytes that a log has read. -/
def Reads (X : Log) (b : Block) (o : Int) : Prop :=
  ∃ lo hi, .bytes .read b lo hi ∈ X ∧ lo ≤ o ∧ o < hi

/-- The bytes that a log has written. -/
def Writes (X : Log) (b : Block) (o : Int) : Prop :=
  ∃ k lo hi, k ≠ .read ∧ .bytes k b lo hi ∈ X ∧ lo ≤ o ∧ o < hi

theorem Reads.nil {b : Block} {o : Int} : ¬ Reads [] b o := by
  rintro ⟨_, _, h, _⟩; cases h

theorem Writes.nil {b : Block} {o : Int} : ¬ Writes [] b o := by
  rintro ⟨_, _, _, _, h, _⟩; cases h

theorem Reads.append {X Y : Log} {b : Block} {o : Int} :
    Reads (X ++ Y) b o ↔ Reads X b o ∨ Reads Y b o := by
  simp only [Reads, List.mem_append, or_and_right, exists_or]

theorem Writes.append {X Y : Log} {b : Block} {o : Int} :
    Writes (X ++ Y) b o ↔ Writes X b o ∨ Writes Y b o := by
  simp only [Writes, List.mem_append, or_and_right, and_or_left, exists_or]

theorem mem_settle {X : Log} {k : Touch} {b : Block} {lo hi : Int} :
    .bytes k b lo hi ∈ settle X ↔ (k ≠ .pending ∧ .bytes k b lo hi ∈ X) ∨
      (k = .write ∧ .bytes .pending b lo hi ∈ X) := by
  simp only [Objects.settle, List.mem_map]
  constructor
  · rintro ⟨a, ha, he⟩
    split at he
    · cases he; exact .inr ⟨rfl, ha⟩
    · subst he
      rename_i hk
      exact .inl ⟨fun h => by subst h; exact hk _ _ _ rfl, ha⟩
  · rintro (⟨hk, ha⟩ | ⟨rfl, ha⟩)
    · refine ⟨_, ha, ?_⟩
      cases k <;> first | rfl | exact absurd rfl hk
    · exact ⟨_, ha, rfl⟩

theorem Reads.settle {X : Log} {b : Block} {o : Int} : Reads (settle X) b o ↔ Reads X b o := by
  simp [Reads, mem_settle]

theorem Writes.settle {X : Log} {b : Block} {o : Int} : Writes (settle X) b o ↔ Writes X b o := by
  simp only [Writes, mem_settle]
  constructor
  · rintro ⟨k, lo, hi, hk, ⟨_, h⟩ | ⟨_, h⟩, hr⟩
    · exact ⟨k, lo, hi, hk, h, hr⟩
    · exact ⟨.pending, lo, hi, by decide, h, hr⟩
  · rintro ⟨k, lo, hi, hk, h, hr⟩
    by_cases hp : k = .pending
    · subst hp; exact ⟨.write, lo, hi, by decide, .inr ⟨rfl, h⟩, hr⟩
    · exact ⟨k, lo, hi, hk, .inl ⟨hp, h⟩, hr⟩

theorem Reads.before {n : Block} {X : Log} {b : Block} {o : Int} :
    Reads (before n X) b o ↔ Reads X b o ∧ Pos.lt b n := by
  simp only [Reads, Objects.before, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨lo, hi, ⟨h, hn⟩, hr⟩; exact ⟨⟨lo, hi, h, hr⟩, hn⟩
  · rintro ⟨⟨lo, hi, h, hr⟩, hn⟩; exact ⟨lo, hi, ⟨h, hn⟩, hr⟩

theorem Writes.before {n : Block} {X : Log} {b : Block} {o : Int} :
    Writes (before n X) b o ↔ Writes X b o ∧ Pos.lt b n := by
  simp only [Writes, Objects.before, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨k, lo, hi, hk, ⟨h, hn⟩, hr⟩; exact ⟨⟨k, lo, hi, hk, h, hr⟩, hn⟩
  · rintro ⟨⟨k, lo, hi, hk, h, hr⟩, hn⟩; exact ⟨k, lo, hi, hk, ⟨h, hn⟩, hr⟩

theorem Reads.span {b c : Block} {o : Ptrofs} {n i : Int} :
    Reads (span .read b o n) c i ↔ b = c ∧ POfs.unsigned o ≤ i ∧ i < POfs.unsigned o + n := by
  simp only [Reads, Objects.span, List.mem_singleton, Access.bytes.injEq, true_and]
  constructor
  · rintro ⟨_, _, ⟨rfl, rfl, rfl⟩, h⟩; exact ⟨rfl, h⟩
  · rintro ⟨rfl, h⟩; exact ⟨_, _, ⟨rfl, rfl, rfl⟩, h⟩

theorem Writes.span {b c : Block} {o : Ptrofs} {n i : Int} :
    Writes (span .pending b o n) c i ↔ b = c ∧ POfs.unsigned o ≤ i ∧ i < POfs.unsigned o + n := by
  simp only [Writes, Objects.span, List.mem_singleton, Access.bytes.injEq]
  constructor
  · rintro ⟨_, _, _, _, ⟨rfl, rfl, rfl, rfl⟩, h⟩; exact ⟨rfl, h⟩
  · rintro ⟨rfl, h⟩; exact ⟨.pending, _, _, by decide, ⟨rfl, rfl, rfl, rfl⟩, h⟩

theorem Writes.of_read {b c : Block} {o : Ptrofs} {n i : Int} : ¬ Writes (Objects.span .read b o n) c i := by
  simp only [Writes, Objects.span, List.mem_singleton, Access.bytes.injEq]
  rintro ⟨_, _, _, hk, ⟨rfl, _⟩, _⟩; exact hk rfl

theorem Reads.of_pending {b c : Block} {o : Ptrofs} {n i : Int} : ¬ Reads (Objects.span .pending b o n) c i := by
  simp [Reads, Objects.span]

/-! ## Updates -/

theorem plain_append (X Y : Log) : plain (X ++ Y) = (plain X && plain Y) := List.all_append

@[simp] theorem plain_nil : plain [] = true := rfl

theorem plain_span {k : Touch} (b : Block) (o : Ptrofs) (n : Int) (hk : k ≠ .update) : plain (span k b o n) = true := by
  cases k <;> first | rfl | exact absurd rfl hk

theorem plain_mem {X : Log} (h : plain X) {k : Touch} {b : Block} {lo hi : Int} (ha : .bytes k b lo hi ∈ X) :
    k ≠ .update := by
  rintro rfl
  exact absurd (List.all_eq_true.mp h _ ha) (by simp)

theorem plain_settle (X : Log) : plain (settle X) = plain X := by
  simp only [plain, Objects.settle, List.all_map]
  congr 1; funext a
  cases a with
  | event => rfl
  | bytes k => cases k <;> rfl

theorem plain_before (n : Block) {X : Log} (h : plain X) : plain (before n X) = true :=
  List.all_eq_true.mpr fun a ha => List.all_eq_true.mp h a (List.mem_filter.mp ha).1

/-- What `fuse` does to a log. -/
theorem fuse_cases (X : Log) : fuse X = X ∨ ∃ Y b lo hi,
    X = Y ++ [.bytes .read b lo hi, .bytes .pending b lo hi] ∧ fuse X = Y ++ [.bytes .update b lo hi] := by
  unfold fuse
  split
  · rename_i b lo hi b' lo' hi' Y h
    split
    · rename_i he
      obtain ⟨rfl, rfl, rfl⟩ := he
      refine .inr ⟨Y.reverse, b, lo, hi, ?_, by simp⟩
      have := congrArg List.reverse h
      simpa using this
    · exact .inl rfl
  · exact .inl rfl

theorem Writes.fuse {X : Log} {b : Block} {o : Int} : Writes (fuse X) b o ↔ Writes X b o := by
  rcases fuse_cases X with h | ⟨Y, c, lo, hi, hX, h⟩
  · rw [h]
  · rw [h, hX]
    simp only [Writes.append]
    refine or_congr .rfl ⟨?_, ?_⟩
    · rintro ⟨k, lo', hi', hk, hm, hr⟩
      simp only [List.mem_singleton, Access.bytes.injEq] at hm
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hm
      exact ⟨.pending, lo', hi', by decide, by simp, hr⟩
    · rintro ⟨k, lo', hi', hk, hm, hr⟩
      simp only [List.mem_cons, Access.bytes.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, _⟩ | ⟨rfl, rfl, rfl, rfl⟩
      · exact absurd rfl hk
      · exact ⟨.update, lo', hi', by decide, by simp, hr⟩

/-- The read of an update is in its write. -/
theorem Reads.fuse {X : Log} {b : Block} {o : Int} :
    (Reads (fuse X) b o → Reads X b o) ∧ (Reads X b o → Reads (fuse X) b o ∨ Writes (fuse X) b o) := by
  rcases fuse_cases X with h | ⟨Y, c, lo, hi, hX, h⟩
  · rw [h]; exact ⟨id, .inl⟩
  · rw [h, hX]
    simp only [Reads.append, Writes.append]
    constructor
    · rintro (h | ⟨lo', hi', hm, _⟩)
      · exact .inl h
      · simp at hm
    · rintro (h | ⟨lo', hi', hm, hr⟩)
      · exact .inl (.inl h)
      · simp only [List.mem_cons, Access.bytes.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨_, rfl, rfl, rfl⟩ | ⟨h, _⟩
        · exact .inr (.inr ⟨.update, lo', hi', by decide, by simp, hr⟩)
        · cases h

theorem events_fuse (X : Log) : events (fuse X) = events X := by
  rcases fuse_cases X with h | ⟨Y, c, lo, hi, hX, h⟩
  · rw [h]
  · rw [h, hX]; simp [Objects.events, List.filterMap_append]

/-- Logs without a conflict: neither side writes what the other one touches.
    Both may update the same integer, which a log without updates does not do. -/
theorem apart_bytes {X Y : Log} (h : apart X Y) {b : Block} {o : Int} :
    (Writes X b o → ¬ Reads Y b o ∧ (plain X ∨ plain Y → ¬ Writes Y b o)) ∧ (Reads X b o → ¬ Writes Y b o) := by
  have key : ∀ {k k' lo hi lo' hi'}, .bytes k b lo hi ∈ X → .bytes k' b lo' hi' ∈ Y →
      lo ≤ o ∧ o < hi → lo' ≤ o ∧ o < hi' → (k = .read ∧ k' = .read) ∨ (k = .update ∧ k' = .update) := by
    intro k k' lo hi lo' hi' hx hy h₁ h₂
    have := List.all_eq_true.mp (List.all_eq_true.mp h _ hx) _ hy
    have h₃ : decide (lo < hi') = true := decide_eq_true (by omega)
    have h₄ : decide (lo' < hi) = true := decide_eq_true (by omega)
    simp only [Access.clash, beq_self_eq_true, Bool.true_and, h₃, h₄] at this
    cases k <;> cases k' <;> first | exact .inl ⟨rfl, rfl⟩ | exact .inr ⟨rfl, rfl⟩ | (simp at this)
  constructor
  · rintro ⟨k, lo, hi, hk, hx, hr⟩
    refine ⟨fun ⟨_, _, hy, hs⟩ => ?_, fun hp ⟨k', _, _, hk', hy, hs⟩ => ?_⟩
    · rcases key hx hy hr hs with h | h
      · exact hk h.1
      · cases h.2
    · rcases key hx hy hr hs with h | h
      · exact hk h.1
      · exact hp.elim (fun hp => plain_mem hp hx h.1) fun hp => plain_mem hp hy h.2
  · rintro ⟨lo, hi, hx, hr⟩ ⟨k, _, _, hk, hy, hs⟩
    rcases key hx hy hr hs with h | h
    · exact hk h.2
    · cases h.1

/-- No access of the log is in conflict with an update of the range. -/
def Free (X : Log) (b : Block) (lo hi : Int) : Prop := ∀ a ∈ X, a.clash (.bytes .update b lo hi) = false

theorem free_iff {X : Log} {b : Block} {lo hi : Int} :
    Free X b lo hi ↔ apart X [.bytes .update b lo hi] = true := by
  simp [Free, apart]

theorem Free.nil {b : Block} {lo hi : Int} : Free [] b lo hi := fun _ h => nomatch h

theorem Free.append {X Y : Log} {b : Block} {lo hi : Int} :
    Free (X ++ Y) b lo hi ↔ Free X b lo hi ∧ Free Y b lo hi := by
  simp only [Free, List.mem_append]
  exact ⟨fun h => ⟨fun a ha => h a (.inl ha), fun a ha => h a (.inr ha)⟩, fun h a ha => ha.elim (h.1 a) (h.2 a)⟩

theorem Free.settle {X : Log} {b : Block} {lo hi : Int} : Free (settle X) b lo hi ↔ Free X b lo hi := by
  simp only [Free, Objects.settle, List.mem_map]
  constructor
  · intro h a ha
    have := h _ ⟨a, ha, rfl⟩
    rcases a with ⟨k, c, l, u⟩ | e
    · cases k <;> exact this
    · exact this
  · rintro h _ ⟨a, ha, rfl⟩
    have := h a ha
    rcases a with ⟨k, c, l, u⟩ | e
    · cases k <;> exact this
    · exact this

theorem Free.before {n : Block} {X : Log} {b : Block} {lo hi : Int} (hb : Pos.lt b n) :
    Free (before n X) b lo hi ↔ Free X b lo hi := by
  simp only [Free, Objects.before, List.mem_filter]
  refine ⟨fun h a ha => ?_, fun h a ha => h a ha.1⟩
  rcases a with ⟨k, c, l, u⟩ | e
  · by_cases hc : c = b
    · subst hc
      exact h _ ⟨ha, decide_eq_true hb⟩
    · simp [Access.clash, hc]
  · rfl

theorem free_one {k : Touch} {c b : Block} {l u lo hi : Int} :
    Free [.bytes k c l u] b lo hi ↔
      (c = b → l < hi → lo < u → k = .update ∧ l = lo ∧ u = hi) := by
  simp only [Free, List.mem_singleton, forall_eq, Access.clash]
  cases k <;> simp <;> omega

theorem Free.span {k : Touch} {c : Block} {o : Ptrofs} {n : Int} {b : Block} {lo hi : Int} :
    Free (span k c o n) b lo hi ↔
      (c = b → POfs.unsigned o < hi → lo < POfs.unsigned o + n →
        k = .update ∧ POfs.unsigned o = lo ∧ POfs.unsigned o + n = hi) := free_one

/-- An update of the range clashes with every other access to one of its bytes. -/
theorem Free.entry {X : Log} {b : Block} {lo hi : Int} (h : Free X b lo hi) {k : Touch} {l u o : Int}
    (ha : .bytes k b l u ∈ X) (h₁ : lo ≤ o) (h₂ : o < hi) (h₃ : l ≤ o) (h₄ : o < u) :
    k = .update ∧ l = lo ∧ u = hi :=
  free_one.mp (fun a ha' => by cases List.mem_singleton.mp ha'; exact h _ ha) rfl (by omega) (by omega)

theorem Free.reads {X : Log} {b : Block} {lo hi : Int} (h : Free X b lo hi) {o : Int} (h₁ : lo ≤ o) (h₂ : o < hi) :
    ¬ Reads X b o := fun ⟨_, _, ha, h₃, h₄⟩ => nomatch (h.entry ha h₁ h₂ h₃ h₄).1

theorem Free.writes {X : Log} {b : Block} {lo hi : Int} (h : Free X b lo hi) (hp : plain X = true) {o : Int}
    (h₁ : lo ≤ o) (h₂ : o < hi) : ¬ Writes X b o := fun ⟨_, _, _, _, ha, h₃, h₄⟩ =>
  plain_mem hp ha (h.entry ha h₁ h₂ h₃ h₄).1

theorem Access.clash_comm (a b : Access) : a.clash b = b.clash a := by
  rcases a with ⟨k, c, l, u⟩ | e <;> rcases b with ⟨k', c', l', u'⟩ | e'
  · have e₁ : (c' == c) = (c == c') := BEq.comm
    have e₂ : (l' == l) = (l == l') := BEq.comm
    have e₃ : (u' == u) = (u == u') := BEq.comm
    simp only [Access.clash, e₁, e₂, e₃]
    generalize (c == c') = p₁
    generalize decide (l < u') = p₂
    generalize decide (l' < u) = p₃
    generalize (k != .read) = p₄
    generalize (k' != .read) = p₅
    generalize (k == .update) = p₆
    generalize (k' == .update) = p₇
    generalize (l == l') = p₈
    generalize (u == u') = p₉
    cases p₁ <;> cases p₂ <;> cases p₃ <;> cases p₄ <;> cases p₅ <;> cases p₆ <;> cases p₇ <;> cases p₈ <;>
      cases p₉ <;> rfl
  all_goals rfl

/-- Two logs without a conflict: an update in one of them is free of the other. -/
theorem apart_free {X Y : Log} (h : apart X Y) {b : Block} {lo hi : Int} :
    (.bytes .update b lo hi ∈ Y → Free X b lo hi) ∧ (.bytes .update b lo hi ∈ X → Free Y b lo hi) := by
  refine ⟨fun hy a ha => ?_, fun hx a ha => ?_⟩
  · simpa using List.all_eq_true.mp (List.all_eq_true.mp h a ha) _ hy
  · rw [Access.clash_comm]
    simpa using List.all_eq_true.mp (List.all_eq_true.mp h _ hx) a ha

/-- Two logs without a conflict. A byte that one of them writes, and not as an update, is not touched
    by the other one. A byte in an update of one of them is not read by the other one, and written
    there only by an update of the same range. -/
theorem apart_writes {X Y : Log} (h : apart X Y) {k : Touch} {b : Block} {lo hi o : Int}
    (hx : .bytes k b lo hi ∈ X) (hk : k ≠ .read) (h₁ : lo ≤ o) (h₂ : o < hi) :
    ¬ Reads Y b o ∧ ∀ k' l u, k' ≠ .read → .bytes k' b l u ∈ Y → l ≤ o → o < u →
      k = .update ∧ k' = .update ∧ l = lo ∧ u = hi := by
  have key : ∀ {k' l u}, .bytes k' b l u ∈ Y → l ≤ o → o < u →
      (k = .update ∧ k' = .update ∧ l = lo ∧ u = hi) := by
    intro k' l u hy h₃ h₄
    have := List.all_eq_true.mp (List.all_eq_true.mp h _ hx) _ hy
    have h₅ : decide (lo < u) = true := decide_eq_true (by omega)
    have h₆ : decide (l < hi) = true := decide_eq_true (by omega)
    simp only [Access.clash, beq_self_eq_true, Bool.true_and, h₅, h₆] at this
    cases k <;> cases k' <;> simp at this hk ⊢ <;> exact ⟨this.1.symm, this.2.symm⟩
  exact ⟨fun ⟨l, u, hy, h₃, h₄⟩ => (nomatch (key hy h₃ h₄).2.1), fun k' l u _ hy h₃ h₄ => key hy h₃ h₄⟩

/-! ## Local computations -/

/-- What a computation does with permissions: old blocks have the `same` ones, new blocks are
    `dead` at the end. This is so for all functions but `malloc` and `free`. -/
structure Calm where
  same : Bool := true
  dead : Bool := true

/-- `c` continues a computation with the log `X`. Its own log includes `X`. It changes old blocks
    only where it writes, and it does the same in every memory that agrees on the bytes in its log.
    That memory may have other permissions elsewhere, for example after a `free`.
    With `calm.same` it changes no permissions of old blocks, otherwise `free` writes to the header
    of a block. With `calm.dead` its new blocks are dead at the end, otherwise some may be from `malloc`.

    Three more clauses are about updates (round 3). An update of a range is free of the log if no
    other access of the log touches the range. Earlier accesses stay in the log. In a memory where
    integers in such ranges are moved (`Near`), the computation gives the same result and leaves them
    moved by the same amounts. And a range that the log leaves free is either an integer before and
    a stored integer after the run, or it is kept and the computation has written none of its bytes. -/
def After {α : Type} (X : Log) (c : Mem → Option (Out α)) (calm : Calm := {}) : Prop :=
  ∀ m a m₁ L, c m = some (a, m₁, L) →
    (∀ b o, Reads X b o → Reads L b o) ∧ (∀ b o, Writes X b o → Writes L b o) ∧
    (∀ n, Pos.le n m.nextblock → Rest (-margin) n (Writes L) m m₁) ∧
    (calm.same = true → Same m m₁) ∧ (calm.dead = true → Mem.Dead m m₁) ∧
    (∀ F m', Agree F m m' → (∀ b o, Reads L b o ∨ Writes L b o → F b o) →
      ∃ m₁', c m' = some (a, m₁', L) ∧ Agree F m₁ m₁') ∧
    (∀ b lo hi, Free L b lo hi → Free X b lo hi) ∧
    (∀ F P m', Near F P m m' → (∀ b o, Reads L b o ∨ Writes L b o → F b o) →
      (∀ b lo hi d, P b lo hi d → Free L b lo hi) → ∃ m₁', c m' = some (a, m₁', L) ∧ Near F P m₁ m₁') ∧
    ∀ b lo hi, valid_block m b → Free L b lo hi →
      Counted m m₁ b lo hi ∨ (Still m m₁ b lo hi ∧ ∀ o, lo ≤ o → o < hi → Writes L b o → Writes X b o)

/-- A computation of its own. -/
abbrev Local {α : Type} (c : Mem → Option (Out α)) (calm : Calm := {}) : Prop := After [] c calm

variable {α β γ : Type} {X Y : Log} {calm : Calm}

theorem After.frame {c : Mem → Option (Out α)} (hc : After X c) {m m₁ : Mem} {a : α} {L : Log}
    (h : c m = some (a, m₁, L)) {n : Block} (hn : Pos.le n m.nextblock) : Frame n (Writes L) m m₁ :=
  let ⟨_, _, f, s, _⟩ := hc m a m₁ L h
  (f n hn).frame (s rfl) hn

theorem After.dead {c : Mem → Option (Out α)} (hc : After X c) {m m₁ : Mem} {a : α} {L : Log}
    (h : c m = some (a, m₁, L)) : Mem.Dead m m₁ := (hc m a m₁ L h).2.2.2.2.1 rfl

/-- The weaker property. -/
theorem After.weaken {c : Mem → Option (Out α)} (hc : After X c) : After X c calm := fun m a m₁ L h =>
  let ⟨r, w, f, s, d, e⟩ := hc m a m₁ L h
  ⟨r, w, f, fun _ => s rfl, fun _ => d rfl, e⟩

/-- New blocks are the same in both memories. -/
theorem After.fresh {c : Mem → Option (Out α)} (hc : Local c calm) {m m₁ : Mem} {a : α} {L : Log}
    (h : c m = some (a, m₁, L)) {F : Block → Int → Prop} {m' : Mem} (hs : Agree F m m')
    (hF : ∀ b o, Reads L b o ∨ Writes L b o → F b o) :
    ∃ m₁', c m' = some (a, m₁', L) ∧ Agree (fun b o => F b o ∨ ¬ valid_block m b) m₁ m₁' :=
  (hc m a m₁ L h).2.2.2.2.2.1 _ m' (hs.mono fun _ _ hv h => h.resolve_right fun h => h hv)
    fun b o h => .inl (hF b o h)

/-- A range that the log of a run only updates: it is an integer before the run and a stored
    integer after it, with the same permissions. -/
theorem After.updated {c : Mem → Option (Out α)} (hc : Local c calm) {m m₁ : Mem} {a : α} {L : Log}
    (h : c m = some (a, m₁, L)) {b : Block} {lo hi : Int} (hu : .bytes .update b lo hi ∈ L)
    (hf : Free L b lo hi) (hv : valid_block m b) (hlt : lo < hi) : Counted m m₁ b lo hi := by
  rcases (hc m a m₁ L h).2.2.2.2.2.2.2.2 b lo hi hv hf with c | ⟨-, q⟩
  · exact c
  · exact absurd (q lo (Int.le_refl _) hlt ⟨.update, lo, hi, by decide, hu, Int.le_refl _, hlt⟩) Writes.nil

/-- A memory where integers are moved in ranges that the log only updates, or does not touch: the
    same result, and the integers are moved by the same amounts at the end. -/
theorem After.near {c : Mem → Option (Out α)} (hc : After X c calm) {m m₁ : Mem} {a : α} {L : Log}
    (h : c m = some (a, m₁, L)) {F : Block → Int → Prop} {P : Block → Int → Int → Int → Prop} {m' : Mem}
    (hs : Near F P m m') (hF : ∀ b o, Reads L b o ∨ Writes L b o → F b o)
    (hP : ∀ b lo hi d, P b lo hi d → Free L b lo hi) : ∃ m₁', c m' = some (a, m₁', L) ∧ Near F P m₁ m₁' :=
  (hc m a m₁ L h).2.2.2.2.2.2.2.1 F P m' hs hF hP

theorem After.none : After X (fun _ => (Option.none : Option (Out α))) calm := fun _ _ _ _ h => nomatch h

/-- The end of a computation, where the log may be written in another form and have more reads. -/
theorem After.done {a : α} {L : Log} (hr : ∀ b o, Reads X b o → Reads L b o)
    (hw : ∀ b o, Writes L b o ↔ Writes X b o) (hf : ∀ b lo hi, Free L b lo hi → Free X b lo hi) :
    After X (fun m => some (a, m, L)) calm := by
  intro m a' m₁ L' h
  cases h
  exact ⟨hr, fun b o => (hw b o).mpr, fun _ _ => .refl, fun _ _ _ => rfl, fun _ => .refl m,
    fun F m' hs _ => ⟨m', rfl, hs⟩, hf, fun F P m' hs _ _ => ⟨m', rfl, hs⟩,
    fun b lo hi _ _ => .inr ⟨Still.refl _ _ _ _, fun o _ _ h => (hw b o).mp h⟩⟩

/-- A computation whose log has no updates: the clauses about updates follow from the others. -/
theorem After.of_plain {c : Mem → Option (Out α)}
    (h : ∀ m a m₁ L, c m = some (a, m₁, L) →
      (∀ b o, Reads [] b o → Reads L b o) ∧ (∀ b o, Writes [] b o → Writes L b o) ∧
      (∀ n, Pos.le n m.nextblock → Rest (-margin) n (Writes L) m m₁) ∧
      (calm.same = true → Same m m₁) ∧ (calm.dead = true → Mem.Dead m m₁) ∧
      ∀ F m', Agree F m m' → (∀ b o, Reads L b o ∨ Writes L b o → F b o) →
        ∃ m₁', c m' = some (a, m₁', L) ∧ Agree F m₁ m₁')
    (hp : ∀ m a m₁ L, c m = some (a, m₁, L) → plain L = true) : After [] c calm := by
  intro m a m₁ L e
  obtain ⟨r, w, f, p, d, s⟩ := h m a m₁ L e
  have hpl := hp m a m₁ L e
  refine ⟨r, w, f, p, d, s, fun _ _ _ _ => Free.nil, fun F P m' hn hF hP => ?_, fun b lo hi hv hfr => .inr ⟨?_, ?_⟩⟩
  · have hW : ∀ b o, Within P b o → ¬ Writes L b o := fun b o ⟨lo, hi, d, hP', h₁, h₂⟩ =>
      (hP b lo hi d hP').writes hpl h₁ h₂
    have hR : ∀ b o, Within P b o → ¬ Reads L b o := fun b o ⟨lo, hi, d, hP', h₁, h₂⟩ =>
      (hP b lo hi d hP').reads h₁ h₂
    obtain ⟨m₁', e', g⟩ := s _ m' hn.agree fun b o h => ⟨hF b o h, fun hw => h.elim (hR b o hw) (hW b o hw)⟩
    obtain ⟨-, -, f', -⟩ := h m' a m₁' L e'
    refine ⟨m₁', e', hn.rest g (f _ (Pos.le_refl _)) (f' _ (by rw [hn.next]; exact Pos.le_refl _))
      (fun b lo hi d hP' => ?_) hW⟩
    obtain ⟨-, -, x, hx, -⟩ := hn.moved b lo hi d hP'
    exact hx.valid
  · exact (f _ (Pos.le_refl _)).still hv fun o h₁ h₂ => hfr.writes hpl h₁ h₂
  · exact fun o h₁ h₂ hw => absurd hw (hfr.writes hpl h₁ h₂)

theorem After.congr {c c' : Mem → Option (Out α)} (h : After X c calm) (e : c = c') : After X c' calm := e ▸ h

theorem After.pure {a : α} : After X (fun m => some (a, m, X)) calm :=
  .done (fun _ _ => id) (fun _ _ => .rfl) fun _ _ _ => id

/-- Run `c`, then go on with a result of `c`. -/
theorem After.bindOf {c : Mem → Option (Out α)} (hc : Local c calm) {k : Out α → Option (Out β)}
    (hk : ∀ a Y, (∃ m m₁, c m = some (a, m₁, Y)) → After (X ++ Y) (fun m => k (a, m, Y)) calm) :
    After X (fun m => (c m).bind k) calm := by
  intro m b m₂ L h
  obtain ⟨⟨a, m₁, Y⟩, h₁, h₂⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨-, -, f₁, p₁, d₁, s₁, -, n₁, u₁⟩ := hc m a m₁ Y h₁
  obtain ⟨r₂, w₂, f₂, p₂, d₂, s₂, e₂, n₂, u₂⟩ := hk a Y ⟨m, m₁, h₁⟩ m₁ b m₂ L h₂
  have hY : ∀ b o, Writes Y b o → Writes L b o := fun b o h => w₂ b o (Writes.append.mpr (.inr h))
  have hn := (f₁ _ (Pos.le_refl _)).next
  have hfY : ∀ b lo hi, Free L b lo hi → Free Y b lo hi := fun b lo hi h => (Free.append.mp (e₂ b lo hi h)).2
  refine ⟨fun b o h => r₂ b o (Reads.append.mpr (.inl h)), fun b o h => w₂ b o (Writes.append.mpr (.inl h)),
    fun n hn => ?_, fun h => (p₁ h).trans (p₂ h) hn, fun h => (d₁ h).trans_rest (d₂ h) (f₂ _ (Pos.le_refl _)),
    fun F m' hs hF => ?_, fun b lo hi h => (Free.append.mp (e₂ b lo hi h)).1, fun F P m' hs hF hP => ?_,
    fun c lo hi hv hfr => ?_⟩
  · have hn₁ := Pos.le_trans hn (f₁ n hn).next
    exact ((f₁ n hn).trans (f₂ n hn₁)).mono fun b o _ h => h.elim (hY b o) id
  · obtain ⟨m₁', e₁, hs₁⟩ := s₁ F m' hs fun b o h =>
      hF b o (h.imp (fun h => r₂ b o (Reads.append.mpr (.inr h))) (hY b o))
    obtain ⟨m₂', e₂, hs₂⟩ := s₂ F m₁' hs₁ hF
    exact ⟨m₂', Option.bind_eq_some_iff.mpr ⟨_, e₁, e₂⟩, hs₂⟩
  · obtain ⟨m₁', e₁, hs₁⟩ := n₁ F P m' hs (fun b o h =>
      hF b o (h.imp (fun h => r₂ b o (Reads.append.mpr (.inr h))) (hY b o))) fun b lo hi d h =>
        hfY b lo hi (hP b lo hi d h)
    obtain ⟨m₂', e₂, hs₂⟩ := n₂ F P m₁' hs₁ hF hP
    exact ⟨m₂', Option.bind_eq_some_iff.mpr ⟨_, e₁, e₂⟩, hs₂⟩
  · have hv₁ : valid_block m₁ c := Pos.lt_le_trans hv hn
    rcases u₁ c lo hi hv (hfY c lo hi hfr) with c₁ | ⟨k₁, q₁⟩ <;>
      rcases u₂ c lo hi hv₁ hfr with c₂ | ⟨k₂, q₂⟩
    · exact .inl (c₁.trans c₂)
    · exact .inl (c₁.still k₂)
    · exact .inl (k₁.counted c₂)
    · exact .inr ⟨k₁.trans k₂, fun o h₁ h₂ hw => (Writes.append.mp (q₂ o h₁ h₂ hw)).elim id fun hy =>
        absurd (q₁ o h₁ h₂ hy) Writes.nil⟩

theorem After.bind {c : Mem → Option (Out α)} (hc : Local c calm) {k : Out α → Option (Out β)}
    (hk : ∀ a Y, After (X ++ Y) (fun m => k (a, m, Y)) calm) : After X (fun m => (c m).bind k) calm :=
  .bindOf hc fun a Y _ => hk a Y

/-- The blocks whose headers are in the log have the same permissions. -/
def Seen (X : Log) (m m' : Mem) : Prop :=
  ∀ b, Reads X b (-margin) → PMap.get b m'.mem_access = PMap.get b m.mem_access

/-- A step that only depends on the permissions of blocks that the log has. -/
theorem After.stepOf {f : Mem → Option α} (hf : ∀ m m', Seen X m m' → f m' = f m)
    {k : α → Mem → Option (Out β)} (hk : ∀ a, (∃ m, f m = some a) → After X (k a) calm) :
    After X (fun m => (f m).bind fun a => k a m) calm := by
  intro m b m₁ L h
  obtain ⟨a, h₁, h₂⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨r, w, fr, p, d, s, fe, n, u⟩ := hk a ⟨m, h₁⟩ m b m₁ L h₂
  refine ⟨r, w, fr, p, d, fun F m' hs hF => ?_, fe, fun F P m' hs hF hP => ?_, u⟩
  · obtain ⟨m₁', e, hs₁⟩ := s F m' hs hF
    exact ⟨m₁', Option.bind_eq_some_iff.mpr ⟨a, (hf m m' fun b h => hs.block b (hF b _ (.inl (r b _ h)))).trans h₁, e⟩, hs₁⟩
  · obtain ⟨m₁', e, hs₁⟩ := n F P m' hs hF hP
    exact ⟨m₁', Option.bind_eq_some_iff.mpr ⟨a, (hf m m' fun b h => hs.block b (hF b _ (.inl (r b _ h)))).trans h₁, e⟩, hs₁⟩

theorem After.step {f : Mem → Option α} (hf : ∀ m m', Seen X m m' → f m' = f m)
    {k : α → Mem → Option (Out β)} (hk : ∀ a, After X (k a) calm) :
    After X (fun m => (f m).bind fun a => k a m) calm := .stepOf hf fun a _ => hk a

/-- A step that does not depend on the memory. -/
theorem After.fixed {r : Option α} {k : α → Mem → Option (Out β)}
    (hk : ∀ a, r = some a → After X (k a) calm) : After X (fun m => r.bind fun a => k a m) calm := by
  cases r with
  | none => exact .none
  | some a => exact hk a rfl

theorem After.mono {c : Mem → Option (Out α)} (h : After X c calm) (hr : ∀ b o, Reads Y b o → Reads X b o)
    (hw : ∀ b o, Writes Y b o ↔ Writes X b o) (hf : ∀ b lo hi, Free X b lo hi → Free Y b lo hi) :
    After Y c calm := by
  intro m a m₁ L e
  obtain ⟨r, w, f, p, d, s, fe, n, u⟩ := h m a m₁ L e
  exact ⟨fun b o h => r b o (hr b o h), fun b o h => w b o ((hw b o).mp h), f, p, d, s,
    fun b lo hi h => hf b lo hi (fe b lo hi h), n, fun b lo hi hv hfr => (u b lo hi hv hfr).imp_right fun ⟨k, q⟩ =>
      ⟨k, fun o h₁ h₂ h => (hw b o).mpr (q o h₁ h₂ h)⟩⟩

/-! ## Loads and stores -/

variable {K : Composites}

theorem carrier_same {F : Block → Int → Prop} {m m' : Mem} (hs : Agree F m m') {b : Block} {o : Ptrofs}
    {sz : Ctypes.intsize} (hF : ∀ i, POfs.unsigned o ≤ i →
      i < POfs.unsigned o + size_chunk (Cop.chunk_for_carrier sz) → F b i) :
    carrier m' b o sz = carrier m b o sz := by
  unfold carrier; rw [hs.loadv hF]

/-- Read an object, then go on with a value that it can have. -/
theorem After.fetchOf {t : Ctypes.type} {i : Item} {k : Val × Log → Mem → Option (Out β)}
    (hk : ∀ v Y, (∃ m, fetch K t m i = some (v, Y)) → After (X ++ Y) (k (v, Y)) calm) :
    After X (fun m => (fetch K t m i).bind fun r => k r m) calm := by
  intro m b m₁ L h
  obtain ⟨⟨v, Y⟩, h₁, h₂⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨r, w, f, p, d, s, fe, n, u⟩ := hk v Y ⟨m, h₁⟩ m b m₁ L h₂
  have hY : ∀ b o, ¬ Writes Y b o ∧ (Reads Y b o → Reads L b o) := by
    refine fun b o => ⟨?_, fun h => r b o (Reads.append.mpr (.inr h))⟩
    unfold Objects.fetch at h₁
    split at h₁
    · cases h₁; exact Writes.nil
    · obtain ⟨_, _, h₁⟩ := Option.bind_eq_some_iff.mp h₁
      obtain ⟨_, _, h₁⟩ := Option.bind_eq_some_iff.mp h₁
      cases h₁; exact Writes.of_read
    · split at h₁
      · obtain ⟨_, _, h₁⟩ := Option.bind_eq_some_iff.mp h₁
        obtain ⟨_, _, h₁⟩ := Option.bind_eq_some_iff.mp h₁
        obtain ⟨_, _, h₁⟩ := Option.bind_eq_some_iff.mp h₁
        cases h₁; exact Writes.of_read
      · cases h₁; exact Writes.nil
      · cases h₁; exact Writes.of_read
      · contradiction
  have same : ∀ (G : Block → Int → Prop) m', Agree G m m' → (∀ b o, Reads L b o → G b o) →
      fetch K t m' i = some (v, Y) := by
    intro G m' hs hG
    rw [← h₁]
    unfold Objects.fetch at h₁ ⊢
    split at h₁
    · rfl
    · obtain ⟨_, hv, h₁⟩ := Option.bind_eq_some_iff.mp h₁
      obtain ⟨x, hx, h₁⟩ := Option.bind_eq_some_iff.mp h₁
      cases h₁
      rw [carrier_same hs fun i h₁ h₂ => hG _ i ((hY _ i).2 (Reads.span.mpr ⟨rfl, h₁, h₂⟩))]
    · split at h₁
      · obtain ⟨_, hv, h₁⟩ := Option.bind_eq_some_iff.mp h₁
        obtain ⟨x, hx, h₁⟩ := Option.bind_eq_some_iff.mp h₁
        obtain ⟨_, _, h₁⟩ := Option.bind_eq_some_iff.mp h₁
        cases h₁
        rw [hs.loadv fun i h₁ h₂ => hG _ i ((hY _ i).2 (Reads.span.mpr ⟨rfl, h₁, h₂⟩))]
      · rfl
      · rfl
      · contradiction
  refine ⟨fun b o h => r b o (Reads.append.mpr (.inl h)), fun b o h =>
    w b o (Writes.append.mpr (.inl h)), f, p, d, fun F m' hs hF => ?_,
    fun b lo hi h => (Free.append.mp (fe b lo hi h)).1, fun F P m' hs hF hP => ?_,
    fun b lo hi hv hfr => (u b lo hi hv hfr).imp_right fun ⟨k, q⟩ => ⟨k, fun o h₁ h₂ h =>
      (Writes.append.mp (q o h₁ h₂ h)).elim id fun h => absurd h (hY b o).1⟩⟩
  · obtain ⟨m₁', e, hs₁⟩ := s F m' hs hF
    exact ⟨m₁', Option.bind_eq_some_iff.mpr ⟨_, same F m' hs fun b o h => hF b o (.inl h), e⟩, hs₁⟩
  · obtain ⟨m₁', e, hs₁⟩ := n F P m' hs hF hP
    exact ⟨m₁', Option.bind_eq_some_iff.mpr ⟨_, same _ m' hs.agree fun b o h =>
      ⟨hF b o (.inl h), fun ⟨lo, hi, d, hP', h₁, h₂⟩ => (hP b lo hi d hP').reads h₁ h₂ h⟩, e⟩, hs₁⟩

theorem After.fetch {t : Ctypes.type} {i : Item} {k : Val × Log → Mem → Option (Out β)}
    (hk : ∀ v Y, After (X ++ Y) (k (v, Y)) calm) :
    After X (fun m => (fetch K t m i).bind fun r => k r m) calm := .fetchOf fun v Y _ => hk v Y

/-- The use of a value only reads. -/
theorem look_reads {t : Ctypes.type} {v : Val} {Z : Log} (h : look t v = some Z) :
    ∀ a ∈ Z, ∃ b, v = .Vptr b (match v with | .Vptr _ o => o | _ => POfs.zero) ∧ a = .bytes .read b (-margin) 0 := by
  unfold look at h
  split at h
  · cases h; exact nofun
  · cases h; exact nofun
  · split at h
    · contradiction
    · cases h; intro a ha; exact ⟨_, rfl, List.mem_singleton.mp ha⟩
    · cases h; exact nofun

theorem Writes.of_look {t : Ctypes.type} {v : Val} {Z : Log} (h : look t v = some Z) {b : Block} {o : Int} :
    ¬ Writes Z b o := by
  rintro ⟨k, _, _, hk, ha, _⟩
  obtain ⟨_, _, h⟩ := look_reads h _ ha
  cases h; exact hk rfl

theorem plain_look {t : Ctypes.type} {v : Val} {Z : Log} (h : look t v = some Z) : plain Z = true :=
  List.all_eq_true.mpr fun a ha => by
    obtain ⟨_, _, rfl⟩ := look_reads h a ha; rfl

theorem use_bind (t : Ctypes.type) (v : Val) (X : Log) (m : Mem) :
    use t (v, m, X) = (look t v).bind fun Z => some (v, m, X ++ Z) := Option.map_eq_bind ..

theorem load_value (t : Ctypes.type) (v : Val) (m : Mem) (X : Log) :
    load K t (some (.value v, m, X)) = some (v, m, X) := congrArg (fun X => some (v, m, X)) (List.append_nil X)

theorem rvalue_value (t : Ctypes.type) (v : Val) (m : Mem) (X : Log) :
    rvalue K t (some (.value v, m, X)) = (look t v).bind fun Z => some (v, m, X ++ Z) := by
  rw [rvalue, load_value, Option.bind_some, use_bind]

theorem load_iff {t : Ctypes.type} {r : Option (Out Item)} {v : Val} {m : Mem} {X : Log} :
    load K t r = some (v, m, X) ↔ ∃ i Y Z, r = some (i, m, Y) ∧ fetch K t m i = some (v, Z) ∧ X = Y ++ Z := by
  constructor
  · intro h
    obtain ⟨⟨i, _, Y⟩, h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨_, Z⟩, h₂, h⟩ := Option.bind_eq_some_iff.mp h
    cases h; exact ⟨i, Y, Z, h₁, h₂, rfl⟩
  · rintro ⟨i, Y, Z, rfl, h₂, rfl⟩
    simp only [load, Option.bind_eq_bind, Option.bind_some, h₂]; rfl

theorem rvalue_iff {t : Ctypes.type} {r : Option (Out Item)} {v : Val} {m : Mem} {X : Log} :
    rvalue K t r = some (v, m, X) ↔ ∃ Y Z, load K t r = some (v, m, Y) ∧ look t v = some Z ∧ X = Y ++ Z := by
  constructor
  · intro h
    obtain ⟨⟨_, _, Y⟩, h₁, h⟩ := Option.bind_eq_some_iff.mp h
    rw [use_bind] at h
    obtain ⟨Z, h₂, h⟩ := Option.bind_eq_some_iff.mp h
    cases h; exact ⟨Y, Z, h₁, h₂, rfl⟩
  · rintro ⟨Y, Z, h₁, h₂, rfl⟩
    exact Option.bind_eq_some_iff.mpr ⟨_, h₁, by rw [use_bind, h₂]; rfl⟩

/-- Structures and nothing are used without a look. -/
theorem use_copy {t : Ctypes.type} (h : Ctypes.access_mode t = .By_copy) (o : Out Val) : use t o = some o := by
  obtain ⟨v, m, X⟩ := o
  have : look t v = some [] := by unfold look; rw [h]
  rw [use_bind, this, Option.bind_some, List.append_nil]

theorem rvalue_copy {t : Ctypes.type} (h : Ctypes.access_mode t = .By_copy) (r : Option (Out Item)) :
    rvalue K t r = load K t r := by
  unfold rvalue
  cases load K t r with
  | none => rfl
  | some o => exact use_copy h o

theorem events_look {t : Ctypes.type} {v : Val} {Z : Log} (h : look t v = some Z) : events Z = [] :=
  List.filterMap_eq_nil_iff.mpr fun a ha => by
    obtain ⟨_, _, rfl⟩ := look_reads h a ha; rfl

theorem After.use {t : Ctypes.type} {v : Val} : After X (fun m => Objects.use t (v, m, X)) calm := by
  simp only [use_bind]
  exact After.fixed fun Z hZ => .done (fun _ _ h => Reads.append.mpr (.inl h)) (fun _ _ => by
    simp [Writes.append, Writes.of_look hZ]) fun _ _ _ h => (Free.append.mp h).1

theorem load_local {t : Ctypes.type} {r : Mem → Option (Out Item)} (h : Local r calm) :
    Local (fun m => load K t (r m)) calm :=
  After.bind h fun _ _ => After.fetch fun _ _ => .done (by simp [Reads.append]) (by simp [Writes.append])
    (by simp [Free.append])

theorem rvalue_local {t : Ctypes.type} {r : Mem → Option (Out Item)} (h : Local r calm) :
    Local (fun m => rvalue K t (r m)) calm :=
  After.bind (load_local h) fun _ _ => After.use

/-- The log `X` has the use of `v`. -/
def Looked (t : Ctypes.type) (v : Val) (X : Log) : Prop :=
  ∃ Z, look t v = some Z ∧ ∀ b o, Reads Z b o → Reads X b o

theorem Looked.left {t : Ctypes.type} {v : Val} (h : Looked t v X) (Y : Log) : Looked t v (X ++ Y) :=
  let ⟨Z, hZ, hr⟩ := h; ⟨Z, hZ, fun b o h => Reads.append.mpr (.inl (hr b o h))⟩

theorem Looked.right {t : Ctypes.type} {v : Val} (h : Looked t v Y) (X : Log) : Looked t v (X ++ Y) :=
  let ⟨Z, hZ, hr⟩ := h; ⟨Z, hZ, fun b o h => Reads.append.mpr (.inr (hr b o h))⟩

theorem rvalue_looked {t : Ctypes.type} {r : Option (Out Item)} {v : Val} {m : Mem}
    (h : rvalue K t r = some (v, m, X)) : Looked t v X := by
  obtain ⟨Y, Z, -, hZ, rfl⟩ := rvalue_iff.mp h
  exact ⟨Z, hZ, fun b o h => Reads.append.mpr (.inr h)⟩

/-- `void` and structures, for which no operator has a meaning. -/
theorem plain_type (t : Ctypes.type) : (Ctypes.access_mode t ≠ .By_copy ∧ Ctypes.access_mode t ≠ .By_nothing) ∨
    t = .Tvoid ∨ (∃ i a, t = .Tstruct i a) ∨ ∃ i a, t = .Tunion i a := by
  unfold Ctypes.access_mode; split <;> simp

theorem Looked.seen {t : Ctypes.type} {v : Val} (h : Looked t v X) {m m' : Mem} (hs : Seen X m m')
    (ht : Ctypes.access_mode t ≠ .By_copy ∧ Ctypes.access_mode t ≠ .By_nothing) :
    ∀ b o, v = .Vptr b o → PMap.get b m'.mem_access = PMap.get b m.mem_access := by
  rintro b o rfl
  obtain ⟨Z, hZ, hr⟩ := h
  unfold look at hZ
  split at hZ
  · exact absurd ‹_› ht.1
  · exact absurd ‹_› ht.2
  · cases hZ
    exact hs b (hr _ _ ⟨_, _, .head _, Int.le_refl _, by decide⟩)

theorem cast_looked {s t : Ctypes.type} {v : Val} (h : Looked s v X) {m m' : Mem} (hs : Seen X m m') :
    Cop.sem_cast v s t m' = Cop.sem_cast v s t m := by
  rcases plain_type s with hs' | rfl | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
  · exact cast_seen (h.seen hs hs') ..
  all_goals cases t with
    | Tfloat z => cases z <;> rfl
    | _ => rfl

theorem bool_looked {t : Ctypes.type} {v : Val} (h : Looked t v X) {m m' : Mem} (hs : Seen X m m') :
    Cop.bool_val v t m' = Cop.bool_val v t m := by
  rcases plain_type t with ht | rfl | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
  · exact bool_seen (h.seen hs ht) _
  all_goals rfl

theorem unary_looked {t : Ctypes.type} {v : Val} (h : Looked t v X) (op : Cop.unary_operation) {m m' : Mem}
    (hs : Seen X m m') : Cop.sem_unary_operation op v t m' = Cop.sem_unary_operation op v t m := by
  cases op <;> simp only [Cop.sem_unary_operation, Cop.sem_notbool, bool_looked h hs]

theorem cmp_looked {s t : Ctypes.type} {v w : Val} (hv : Looked s v X) (hw : Looked t w X) (c : Comparison)
    {m m' : Mem} (hs : Seen X m m') : Cop.sem_cmp c v s w t m' = Cop.sem_cmp c v s w t m := by
  have nothing : Cop.classify_cmp s t = .cmp_default → Cop.sem_cmp c v s w t m' = Cop.sem_cmp c v s w t m := by
    intro h; unfold Cop.sem_cmp; rw [h]; exact binarith_free ..
  rcases plain_type s with h₁ | rfl | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
  · rcases plain_type t with h₂ | rfl | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
    · have hv := hv.seen hs h₁
      have hw := hw.seen hs h₂
      have hn : ∀ {n : Ptrofs}, ∀ b o, Vptrofs n = .Vptr b o →
          PMap.get b m'.mem_access = PMap.get b m.mem_access := fun _ _ h => by cases h
      unfold Cop.sem_cmp
      split
      · exact cmp_ptr_seen hv hw c
      · split
        · exact cmp_ptr_seen hv hn c
        · rw [cmp_ptr_seen hv hw c]
        · rfl
      · split
        · exact cmp_ptr_seen hn hw c
        · rw [cmp_ptr_seen hv hw c]
        · rfl
      · split
        · exact cmp_ptr_seen hv hn c
        · rw [cmp_ptr_seen hv hw c]
        · rfl
      · split
        · exact cmp_ptr_seen hn hw c
        · rw [cmp_ptr_seen hv hw c]
        · rfl
      · exact binarith_free ..
    all_goals
      refine nothing ?_
      unfold Cop.classify_cmp
      split <;> first | rfl | (rename_i h; cases h)
  all_goals exact nothing rfl

theorem binary_looked {ce : Ctypes.composite_env} {op : Cop.binary_operation} {s t : Ctypes.type} {v w : Val}
    (hv : Looked s v X) (hw : Looked t w X) {m m' : Mem} (hs : Seen X m m') :
    Cop.sem_binary_operation ce op v s w t m' = Cop.sem_binary_operation ce op v s w t m := by
  cases op <;> simp only [Cop.sem_binary_operation, add_free _ _ _ _ _ m m', sub_free _ _ _ _ _ m m',
    Cop.sem_mul, Cop.sem_div, Cop.sem_mod, Cop.sem_and, Cop.sem_or, Cop.sem_xor,
    binarith_free _ _ _ _ _ _ _ _ m m', cmp_looked hv hw _ hs]

/-- The operators of compound assignments do not look at the memory. -/
theorem update_free {op : C.binary_operator} {q : Cop.binary_operation} (h : Scalars.binary op = .update q)
    (ce : Ctypes.composite_env) (v : Val) (s : Ctypes.type) (w : Val) (t : Ctypes.type) (m m' : Mem) :
    Cop.sem_binary_operation ce q v s w t m' = Cop.sem_binary_operation ce q v s w t m := by
  cases op <;> cases h <;> simp only [Cop.sem_binary_operation, add_free _ _ _ _ _ m m', sub_free _ _ _ _ _ m m',
    Cop.sem_mul, Cop.sem_div, Cop.sem_mod, Cop.sem_and, Cop.sem_or, Cop.sem_xor, binarith_free _ _ _ _ _ _ _ _ m m']

theorem binarith_plain {i : Ctypes.signedness → Int32 → Int32 → Option Val}
    {l : Ctypes.signedness → Int64 → Int64 → Option Val} {f : Float → Float → Option Val}
    {g : Float32' → Float32' → Option Val} {v : Val} {s : Ctypes.type} {w : Val} {t : Ctypes.type} {m : Mem}
    {b : Block} {o : Ptrofs} (hi : ∀ sg x y, i sg x y ≠ some (.Vptr b o)) (hl : ∀ sg x y, l sg x y ≠ some (.Vptr b o))
    (hf : ∀ x y, f x y ≠ some (.Vptr b o)) (hg : ∀ x y, g x y ≠ some (.Vptr b o)) :
    Cop.sem_binarith i l f g v s w t m ≠ some (.Vptr b o) := by
  intro h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · exact hi _ _ _ h
  · exact hl _ _ _ h
  · exact hf _ _ h
  · exact hg _ _ h
  · cases h

theorem pointer_type {t u : Ctypes.type} {a : Ctypes.attr} (h : Ctypes.typeconv t = .Tpointer u a) :
    Ctypes.access_mode t ≠ .By_copy ∧ Ctypes.access_mode t ≠ .By_nothing := by
  rcases plain_type t with ht | rfl | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
  · exact ht
  all_goals cases h

/-- If a compound assignment to an object without a pointer gives a pointer, then it has the block of
    the right operand. -/
theorem update_pointer {op : C.binary_operator} {q : Cop.binary_operation} (h : Scalars.binary op = .update q)
    {ce : Ctypes.composite_env} {v : Val} {s : Ctypes.type} {w : Val} {t : Ctypes.type} {m : Mem} {b : Block}
    {o : Ptrofs} (hv : ∀ b o, v ≠ .Vptr b o)
    (he : Cop.sem_binary_operation ce q v s w t m = some (.Vptr b o)) :
    (∃ p, w = .Vptr b p) ∧ Ctypes.access_mode t ≠ .By_copy ∧ Ctypes.access_mode t ≠ .By_nothing := by
  have shift : ∀ {i l}, Cop.sem_shift i l v s w t ≠ some (.Vptr b o) := by
    intro i l h
    unfold Cop.sem_shift at h
    split at h <;> (try split at h) <;> (try split at h) <;> cases h
  cases op <;> cases h <;> simp only [Cop.sem_binary_operation] at he
  all_goals first
    | exact absurd he shift
    | (refine absurd he (binarith_plain ?_ ?_ nofun nofun) <;>
        (intro sg x y h; cases sg <;> (dsimp only at h; split at h <;> cases h)))
    | exact absurd he (binarith_plain nofun nofun nofun nofun)
    | skip
  · unfold Cop.sem_add at he
    split at he
    · unfold Cop.sem_add_ptr_int at he
      split at he <;> (try split at he) <;> cases he
      exact absurd rfl (hv _ _)
    · unfold Cop.sem_add_ptr_long at he
      split at he <;> (try split at he) <;> cases he
      exact absurd rfl (hv _ _)
    · rename_i hc
      refine ⟨?_, by
        unfold Cop.classify_add at hc
        split at hc <;> first | (cases hc; done) | (rename_i h; exact pointer_type h)⟩
      unfold Cop.sem_add_ptr_int at he
      split at he <;> (try split at he) <;> cases he
      exact ⟨_, rfl⟩
    · rename_i hc
      refine ⟨?_, by
        unfold Cop.classify_add at hc
        split at hc <;> first | (cases hc; done) | (rename_i h; exact pointer_type h)⟩
      unfold Cop.sem_add_ptr_long at he
      split at he <;> (try split at he) <;> cases he
      exact ⟨_, rfl⟩
    · exact absurd he (binarith_plain nofun nofun nofun nofun)
  · unfold Cop.sem_sub at he
    split at he
    · split at he <;> (try split at he) <;> cases he
      exact absurd rfl (hv _ _)
    · split at he <;> (try split at he) <;> cases he
      exact absurd rfl (hv _ _)
    · split at he
      · split at he
        · dsimp only at he; split at he <;> cases he
        · cases he
      · cases he
    · exact absurd he (binarith_plain nofun nofun nofun nofun)

/-- A `_Bool` object has no pointer. -/
theorem fetch_bool {t : Ctypes.type} (ht : isBool t = true) {m : Mem} {i : Item} (hi : ∀ x, i ≠ .value x)
    {v : Val} {Y : Log} (h : fetch K t m i = some (v, Y)) : ∀ b o, v ≠ .Vptr b o := by
  rintro b o rfl
  cases i with
  | value x => exact hi x rfl
  | bits =>
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
  | place c q =>
    unfold isBool at ht
    split at ht
    · obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨_, hl, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      have hl := Mem.load_type _ _ _ _ _ (Mem.loadv_load _ _ _ _ _ hl)
      simp [Val.has_type, type_of_chunk, Archi.ptr64] at hl
    · cases ht

/-- A store changes contents only. -/
theorem assign_keeps {t : Ctypes.type} {b : Block} {o : Ptrofs} {v : Val} {m m₁ : Mem} {Z : Log}
    (h : assign K t b o v m = some ((), m₁, Z)) :
    m₁.nextblock = m.nextblock ∧ m₁.mem_access = m.mem_access := by
  unfold assign at h
  split at h
  · obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, hm, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    unfold Mem.storev at hm
    dsimp only at hm
    split at hm
    · exact ⟨(Mem.store_put hm).next, (Mem.store_put hm).access⟩
    · contradiction
  · split at h
    · obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨_, hm, h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      exact ⟨(Mem.storebytes_put hm).next, (Mem.storebytes_put hm).access⟩
    · contradiction
  · contradiction

theorem writes_span {b c : Block} {o : Ptrofs} {n i : Int} (h : b = c ∧ POfs.unsigned o ≤ i ∧
    i < POfs.unsigned o + n) : Writes (span .pending b o n) c i := Writes.span.mpr h

/-- An assignment logs no update. -/
theorem assign_plain {t : Ctypes.type} {b : Block} {o : Ptrofs} {v : Val} {m m₁ : Mem} {a : Unit} {L : Log}
    (h : assign K t b o v m = some (a, m₁, L)) : plain L = true := by
  unfold assign at h
  split at h
  · obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    rfl
  · split at h
    · obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      rfl
    · contradiction
  · contradiction

theorem assign_local {t : Ctypes.type} {b : Block} {o : Ptrofs} {v : Val} :
    Local (assign K t b o v) calm := by
  refine .of_plain ?_ fun _ _ _ _ => assign_plain
  intro m a m₁ L h
  have nil : ∀ {P : Prop} c i, (Reads [] c i → P) ∧ (Writes [] c i → P) := by
    intro P c i; constructor <;> (intro h; first | exact absurd h Reads.nil | exact absurd h Writes.nil)
  refine ⟨fun c i => (nil c i).1, fun c i => (nil c i).2, ?_⟩
  unfold assign at h ⊢
  split at h
  · rename_i chunk _
    obtain ⟨_, hv, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, hm, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    unfold Mem.storev at hm
    dsimp only at hm
    split at hm
    · rename_i hlt
      have hp := Mem.store_put hm
      have hl : ((encode_val chunk v).length : Int) = size_chunk chunk := by
        rw [encode_val_length, size_chunk_conv]
      refine ⟨fun n _ => Mem.Frame.rest <| hp.frame fun i h₁ h₂ => writes_span ⟨rfl, h₁, by rwa [hl] at h₂⟩,
        fun _ => .of_access hp.access, fun _ => .of_access hp.access, fun F m' hs hF => ?_⟩
      obtain ⟨m₁', hm', hs₁⟩ := hs.store hm fun i h₁ h₂ => hF _ i (.inr (writes_span ⟨rfl, h₁, h₂⟩))
      refine ⟨m₁', ?_, hs₁⟩
      rw [hv]
      simp only [Mem.storev, if_pos hlt, hm']
      rfl
    · contradiction
  · split at h
    · rename_i c q
      obtain ⟨_, hv, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨vs, hb, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨_, hm, h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      have hp := Mem.storebytes_put hm
      have hl := Mem.loadbytes_length _ _ _ _ _ hb
      refine ⟨fun n _ => Mem.Frame.rest <| hp.frame fun i h₁ h₂ => Writes.append.mpr (.inr (writes_span ⟨rfl, h₁,
        by omega⟩)), fun _ => .of_access hp.access, fun _ => .of_access hp.access, fun F m' hs hF => ?_⟩
      obtain ⟨m₁', hm', hs₁⟩ := hs.storebytes hm fun i h₁ h₂ =>
        hF _ i (.inr (Writes.append.mpr (.inr (writes_span ⟨rfl, h₁, by omega⟩))))
      have hb' : Mem.loadbytes m' c (POfs.unsigned q) (K.size t) = some vs := by
        rw [hs.loadbytes fun i h₁ h₂ => hF _ i (.inl (Reads.append.mpr (.inl (Reads.span.mpr ⟨rfl, h₁, h₂⟩))))]
        exact hb
      refine ⟨m₁', ?_, hs₁⟩
      dsimp only
      rw [hv, hb']
      simp only [Option.bind_eq_bind, Option.bind_some, hm']
      rfl
    · contradiction
  · contradiction

/-- The log of a finished computation, up to its order and settled effects. -/
macro "logs" : tactic => `(tactic| exact .done
  (by intro b o; first | exact id | (simp only [Reads.append, Reads.settle, List.nil_append]; grind))
  (by intro b o; constructor <;> first | exact id | (simp only [Writes.append, Writes.settle, List.nil_append]; grind))
  (by intro b lo hi; first | exact id | (simp only [Free.append, Free.settle, List.nil_append]; grind)))

/-- A store changes contents only. -/
theorem store_keeps {t : Ctypes.type} {i : Item} {v w : Val} {m m₁ : Mem} {Z : Log}
    (h : store K t i v m = some (w, m₁, Z)) :
    m₁.nextblock = m.nextblock ∧ m₁.mem_access = m.mem_access := by
  unfold store at h
  split at h
  · obtain ⟨⟨_, m₂, _⟩, hm, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    exact assign_keeps hm
  · split at h
    · obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨_, hm, h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      have hm := Mem.storev_store _ _ _ _ _ _ hm
      exact ⟨(Mem.store_put hm).next, (Mem.store_put hm).access⟩
    · contradiction
  · contradiction

theorem store_local {t : Ctypes.type} {i : Item} {v : Val} : Local (store K t i v) calm := by
  cases i with
  | value => exact .none
  | place b o => exact After.bind assign_local fun _ _ => by logs
  | bits b o sz sg pos width =>
    cases v with
    | Vint x =>
      refine .of_plain ?_ fun m a m₁ L h => ?_
      case refine_2 =>
        obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
        cases h
        rfl
      intro m a m₁ L h
      have nil : ∀ {P : Prop} c i, (Reads [] c i → P) ∧ (Writes [] c i → P) := by
        intro P c i
        constructor <;> (intro h; first | exact absurd h Reads.nil | exact absurd h Writes.nil)
      refine ⟨fun c i => (nil c i).1, fun c i => (nil c i).2, ?_⟩
      obtain ⟨_, hf, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨n, hn, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨_, hm, h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      have hle : POfs.unsigned o + size_chunk (Cop.chunk_for_carrier sz) ≤ I64.modulus := by
        unfold Mem.storev at hm
        dsimp only at hm
        split at hm
        · assumption
        · contradiction
      have hm := Mem.storev_store _ _ _ _ _ _ hm
      have hp := Mem.store_put hm
      generalize hc : Val.Vint (insertBits (Cop.first_bit sz pos width) width n x) = c at hm hp
      have hl : ((encode_val (Cop.chunk_for_carrier sz) c).length : Int) =
          size_chunk (Cop.chunk_for_carrier sz) := by
        rw [encode_val_length, size_chunk_conv]
      refine ⟨fun n _ => Mem.Frame.rest <| hp.frame fun i h₁ h₂ => Writes.append.mpr (.inr (writes_span ⟨rfl, h₁,
        by rwa [hl] at h₂⟩)), fun _ => .of_access hp.access, fun _ => .of_access hp.access, fun F m' hs hF => ?_⟩
      obtain ⟨m₁', hm', hs₁⟩ := hs.store hm fun i h₁ h₂ =>
        hF _ i (.inr (Writes.append.mpr (.inr (writes_span ⟨rfl, h₁, h₂⟩))))
      refine ⟨m₁', ?_, hs₁⟩
      · refine Option.bind_eq_some_iff.mpr ⟨_, hf, Option.bind_eq_some_iff.mpr ⟨n, ?_,
          Option.bind_eq_some_iff.mpr ⟨m₁', ?_, rfl⟩⟩⟩
        · rw [carrier_same hs fun i h₁ h₂ =>
            hF _ i (.inl (Reads.append.mpr (.inl (Reads.span.mpr ⟨rfl, h₁, h₂⟩))))]
          exact hn
        · simp only [hc, Mem.storev, if_pos hle, hm']
    | _ => exact .none

/-! ## Operators -/

/-- An operator goes on with a value whose use is in the log. -/
theorem After.operand {t : Ctypes.type} {r : Mem → Option (Out Item)} (h : Local r calm)
    {k : Out Val → Option (Out β)} (hk : ∀ v Y, Looked t v Y → After (X ++ Y) (fun m => k (v, m, Y)) calm) :
    After X (fun m => (rvalue K t (r m)).bind k) calm :=
  .bindOf (rvalue_local h) fun v Y ⟨_, _, h⟩ => hk v Y (rvalue_looked h)

theorem evalUnary_local {op : C.unary_operator} {t : Ctypes.type} {r : Mem → Option (Out Item)}
    (h : Local r calm) : Local (fun m => evalUnary K op t (r m)) calm := by
  unfold evalUnary
  split
  · exact After.bind (load_local h) fun _ _ => After.fixed fun _ _ => by logs
  · refine After.bind h fun i _ => ?_
    cases i with
    | place => logs
    | _ => exact .none
  · exact After.bind h fun i _ => After.fixed fun _ _ => After.fixed fun _ _ => by logs
  · refine After.bind (load_local h) fun v _ => ?_
    cases v with
    | Vptr b o =>
      dsimp only
      split
      · exact After.fixed fun _ _ => by logs
      · exact .none
    | _ => exact .none
  · split
    · exact After.operand h fun _ _ hv => After.step (fun _ _ hs => unary_looked (hv.right _) _ hs) fun _ => by logs
    · exact After.bind (load_local h) fun _ _ => by logs
    · refine After.bind h fun i _ => ?_
      refine After.fetch fun _ _ => After.step (fun _ _ _ => stepped_free ..) fun _ => ?_
      exact After.bind store_local fun _ _ => After.fixed fun _ _ => by logs
    · exact .none

theorem evalSecond_local {t : Ctypes.type} {r : Mem → Option (Out Item)} (h : Local r calm) :
    After X (fun m => evalSecond K t X (r m)) calm := by
  unfold evalSecond
  exact After.operand h fun _ _ hv => After.step (fun _ _ hs => bool_looked (hv.right _) hs) fun _ => by logs

theorem evalBinary_local {op : C.binary_operator} {s t : Ctypes.type} {u : Option Ctypes.type}
    {l r : Mem → Option (Out Item)} (h : Local l calm) (k : Local r calm) :
    Local (fun m => evalBinary K op s t u (l m) r) calm := by
  unfold evalBinary
  split
  · refine After.bind (load_local h) fun _ _ => After.bind (rvalue_local k) fun _ _ => ?_
    refine After.fixed fun _ _ => After.step (fun _ _ _ => add_free ..) fun _ => ?_
    exact After.fixed fun _ _ => by logs
  · split
    all_goals rename_i hop
    · refine After.operand h fun _ _ hv => After.operand k fun _ _ hw => ?_
      exact After.fixed fun _ _ => After.step (fun _ _ hs => binary_looked ((hv.right _).left _) (hw.right _) hs)
        fun _ => by logs
    · refine After.bind (load_local h) fun _ _ => After.bind (load_local k) fun _ _ => ?_
      logs
    · refine After.operand h fun _ _ hv => After.step (fun _ _ hs => bool_looked (hv.right _) hs) fun b => ?_
      cases b
      · logs
      · exact evalSecond_local k
    · refine After.operand h fun _ _ hv => After.step (fun _ _ hs => bool_looked (hv.right _) hs) fun b => ?_
      cases b
      · exact evalSecond_local k
      · logs
    · refine After.bind h fun i _ => ?_
      refine After.operand k fun _ _ hv => After.fixed fun _ _ => ?_
      refine After.step (fun _ _ hs => cast_looked (hv.right _) hs) fun _ => ?_
      exact After.bind store_local fun _ _ => After.fixed fun _ _ => by logs
    · refine After.bind h fun i _ => ?_
      refine After.operand k fun _ Y hv => After.fetchOf fun _ R hR => After.fixed fun _ _ => ?_
      refine After.stepOf (fun _ _ _ => update_free hop ..) fun w ⟨_, hw⟩ => After.fixed fun _ _ => ?_
      by_cases hi : ∃ x, i = .value x
      · obtain ⟨x, rfl⟩ := hi
        refine (After.none (X := _)).congr ?_
        funext m
        exact (Option.bind_eq_none_iff.mpr fun _ _ => rfl).symm
      · refine After.step (fun m m' hs => ?_) fun _ =>
          After.bind store_local fun _ _ => After.fixed fun _ _ => by logs
        cases hb : isBool s with
        | false => exact cast_free hb ..
        | true =>
          refine cast_seen (fun b o e => ?_) ..
          subst e
          obtain ⟨_, hR⟩ := hR
          obtain ⟨⟨p, rfl⟩, ht⟩ := update_pointer hop (fetch_bool hb (fun x hx => hi ⟨x, hx⟩) hR) hw
          exact ((hv.right _).left _).seen hs ht _ _ rfl
    · exact .none

theorem operand_local {s t : Ctypes.type} {r : Mem → Option (Out Item)} (h : Local r calm) :
    Local (fun m => operand K s t (r m)) calm := by
  unfold operand
  split
  · exact rvalue_local h
  · exact load_local h

theorem converted_local {s t : Ctypes.type} {r : Mem → Option (Out Item)} (h : Local r calm) :
    Local (fun m => converted K s t (r m)) calm := by
  unfold converted operand
  split
  · exact After.operand h fun _ _ hv => After.step (fun _ _ hs => cast_looked (hv.right _) hs) fun _ => by logs
  · rename_i ht
    exact After.bind (load_local h) fun _ _ =>
      After.step (fun _ _ _ => cast_free (by simpa using ht) ..) fun _ => by logs

theorem evalConditional_local {q s t u : Ctypes.type} {c a b : Mem → Option (Out Item)}
    (h : Local c calm) (ha : Local a calm) (hb : Local b calm) :
    Local (fun m => evalConditional K q s t u (c m) a b) calm := by
  unfold evalConditional
  refine After.operand h fun _ _ hv => After.step (fun _ _ hs => bool_looked (hv.right _) hs) fun b => ?_
  cases b
  · exact After.bind (converted_local hb) fun _ _ => by logs
  · exact After.bind (converted_local ha) fun _ _ => by logs

/-- The functions that an oracle runs are local. -/
def LocalOracle (φ : Oracle) (calm : Calm := {}) : Prop := ∀ b t vs, Local (φ b t vs) calm

theorem evalCall_local {φ : Oracle} (hφ : LocalOracle φ calm) {t : Ctypes.type}
    {f : Mem → Option (Out Item)} {args : Mem → List Ctypes.type → Option (Out (List Val))}
    (h : Local f calm) (ha : ∀ ts, Local (args · ts) calm) : Local (fun m => evalCall K φ t (f m) args) calm := by
  unfold evalCall
  refine After.bind (load_local h) fun v _ => ?_
  cases v with
  | Vptr b o =>
    refine After.fixed fun _ _ => ?_
    split
    · refine After.bind (ha _) fun _ _ => After.fixed fun _ _ => ?_
      exact After.bind (hφ _ _ _) fun _ _ => by logs
    · exact .none
  | _ => exact .none

theorem evalMore_local {r : Mem → Option (Out Val)} {rs : Mem → Option (Out (List Val))}
    (h : Local r calm) (k : Local rs calm) : Local (fun m => evalMore (r m) rs) calm := by
  unfold evalMore
  exact After.bind h fun _ _ => After.bind k fun _ _ => After.fixed fun _ _ => by logs

/-! ## Expressions -/

variable {Γ : Ctx}

mutual
theorem eval_local (hφ : LocalOracle Γ.call calm) : ∀ e, Local (eval Γ · e) calm
  | .mk d ty => by
      cases d with
      | EConst c =>
        cases c <;> simp only [eval] <;> first | exact .pure | exact After.fixed fun _ _ => by logs
      | ESizeof t => simp only [eval]; exact After.fixed fun _ _ => by logs
      | EAlignof t => simp only [eval]; exact After.fixed fun _ _ => by logs
      | EVar id => simp only [eval]; exact After.fixed fun _ _ => by logs
      | EUnop op e =>
        simp only [eval]; exact After.fixed fun _ _ => evalUnary_local (eval_local hφ e)
      | EBinop op a b u =>
        simp only [eval]
        exact After.fixed fun _ _ => After.fixed fun _ _ =>
          evalBinary_local (eval_local hφ a) (eval_local hφ b)
      | EConditional c a b =>
        simp only [eval]
        exact After.fixed fun _ _ => After.fixed fun _ _ => After.fixed fun _ _ => After.fixed fun _ _ =>
          evalConditional_local (eval_local hφ c) (eval_local hφ a) (eval_local hφ b)
      | ECast t e =>
        simp only [eval]
        exact After.fixed fun _ _ => After.fixed fun _ _ =>
          After.bind (converted_local (eval_local hφ e)) fun _ _ => by dsimp only; logs
      | ECompound => simp only [eval]; exact .none
      | ECall f args =>
        simp only [eval]
        exact After.fixed fun _ _ => After.fixed fun us _ =>
          evalCall_local hφ (eval_local hφ f) fun ts => evalArgs_local hφ args (ts ++ us)

theorem evalArgs_local (hφ : LocalOracle Γ.call calm) : ∀ es ts, Local (evalArgs Γ · es ts) calm
  | [], [] => by simp only [evalArgs]; exact .pure
  | a :: as, t :: ts => by
      simp only [evalArgs]
      exact After.fixed fun _ _ =>
        evalMore_local (converted_local (eval_local hφ a)) (evalArgs_local hφ as ts)
  | [], _ :: _ => by simp only [evalArgs]; exact .none
  | _ :: _, [] => by simp only [evalArgs]; exact .none
end

theorem value_local (hφ : LocalOracle Γ.call calm) (e : C.exp) : Local (value Γ · e) calm :=
  After.fixed fun _ _ => load_local (eval_local hφ e)

theorem valueAt_local (hφ : LocalOracle Γ.call calm) (t : Ctypes.type) (e : C.exp) :
    Local (valueAt Γ t · e) calm :=
  After.fixed fun _ _ => converted_local (eval_local hφ e)

theorem test_local (hφ : LocalOracle Γ.call calm) (e : C.exp) : Local (test Γ · e) calm :=
  After.fixed fun _ _ => After.operand (eval_local hφ e) fun _ _ hv =>
    After.step (fun _ _ hs => bool_looked (hv.right _) hs) fun _ => by logs

/-! ## Statements

Inner lifetimes change memory without an access in the log. The driver's
output has none (`nested`), and only for such statements the rules are local. -/

/-- Counting earlier accesses does not matter for what a computation does. -/
theorem after_local {c : Mem → Option (Out α)} (h : Local c calm) (X : Log) :
    After X (fun m => after X (c m)) calm := by
  unfold after
  exact After.bind h fun _ _ => by logs

theorem After.after {c : Mem → Option (Out α)} (h : After Y c calm) (X : Log) :
    After (X ++ Y) (fun m => Objects.after X (c m)) calm := by
  intro m a m₁ L e
  obtain ⟨⟨a, m₁, Z⟩, h₁, h₂⟩ := Option.bind_eq_some_iff.mp e
  cases h₂
  obtain ⟨r, w, f, p, d, s, fe, n, u⟩ := h m a m₁ Z h₁
  simp only [Reads.append, Writes.append, Free.append]
  refine ⟨fun b o h => h.imp_right (r b o), fun b o h => h.imp_right (w b o), fun n hn =>
    (f n hn).mono fun b o _ h => Writes.append.mpr (.inr h), p, d, fun F m' hs hF => ?_,
    fun b lo hi h => ⟨h.1, fe b lo hi h.2⟩, fun F P m' hs hF hP => ?_,
    fun b lo hi hv hfr => (u b lo hi hv hfr.2).imp_right fun ⟨k, q⟩ => ⟨k, fun o h₁ h₂ h =>
      h.imp_right (q o h₁ h₂)⟩⟩
  · obtain ⟨m₁', e, hs₁⟩ := s F m' hs fun b o h => hF b o (h.imp .inr .inr)
    exact ⟨m₁', Option.bind_eq_some_iff.mpr ⟨_, e, rfl⟩, hs₁⟩
  · obtain ⟨m₁', e, hs₁⟩ := n F P m' hs (fun b o h => hF b o (h.imp .inr .inr)) fun b lo hi d h => (hP b lo hi d h).2
    exact ⟨m₁', Option.bind_eq_some_iff.mpr ⟨_, e, rfl⟩, hs₁⟩

theorem andThen_local {c : Mem → Option (Out Flow)} {k : Mem → Option (Out Flow)} (h : Local c calm)
    (hk : Local k calm) : Local (fun m => (c m).bind fun r => andThen r k) calm := by
  refine After.bind h fun o X => ?_
  cases o with
  | normal => exact (after_local hk X).mono (by simp) (by simp) (by simp)
  | _ => simp only [andThen]; logs

theorem again_local {c : Mem → Option (Out Flow)} {k : Mem → Option (Out Flow)} (h : Local c calm)
    (hk : Local k calm) : Local (fun m => (c m).bind fun r => again r k) calm := by
  refine After.bind h fun o X => ?_
  cases o with
  | normal | continued => exact (after_local hk X).mono (by simp) (by simp) (by simp)
  | _ => simp only [again]; logs

theorem loop_local {head : Mem → Option (Out Bool)} {body : Mem → Option (Out Flow)}
    {next : Mem → Option (Out Unit)} (h : Local head calm) (b : Local body calm) (k : Local next calm) :
    ∀ n, Local (loop head body next n) calm
  | 0 => .none
  | n+1 => by
      change Local (fun m => (head m).bind _) calm
      refine After.bind h fun x X => ?_
      cases x with
      | false => logs
      | true =>
        refine (after_local ?_ X).mono (by simp) (by simp) (by simp)
        refine again_local b (After.bind k fun _ Y => ?_)
        exact (after_local (loop_local h b k n) Y).mono (by simp) (by simp) (by simp)

theorem perform_local (hφ : LocalOracle Γ.call calm) : ∀ es, Local (perform Γ es) calm
  | [] => .pure
  | e :: es => After.bind (value_local hφ e) fun _ X =>
      (after_local (perform_local hφ es) X).mono (by simp) (by simp) (by simp)

theorem action_local (hφ : LocalOracle Γ.call calm) (s : C.stmt) : Local (action Γ · s) calm := by
  unfold action
  split
  · exact .pure
  · exact perform_local hφ _
  · exact .none

end LCC.Cparser.CSemantics.Objects
