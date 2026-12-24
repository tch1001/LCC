/-
  Locality of the semantics of objects in memory. A computation with the
  log `X` keeps the old blocks outside of the writes in `X` (`Frame`), and it
  gives the same result in every memory that agrees on the reads in `X`
  (`Agree`). So computations whose logs do not conflict can change places.

  This file has the two relations and the operators.
-/
import LCC.Cparser.ObjectRun

namespace LCC.Mem

/-- Two memories with the same blocks and permissions, and the same contents
    of the bytes in `F`. The contents of a byte without permissions do not matter. -/
structure Agree (F : Block → Int → Prop) (m m' : Mem) : Prop where
  next : m'.nextblock = m.nextblock
  access : ∀ b, PMap.get b m'.mem_access = PMap.get b m.mem_access
  contents : ∀ b o, perm m b o .Max .Nonempty → F b o →
    ZMap.get o (PMap.get b m'.mem_contents) = ZMap.get o (PMap.get b m.mem_contents)

namespace Agree
variable {F G : Block → Int → Prop} {m m' : Mem}

theorem refl (F : Block → Int → Prop) (m : Mem) : Agree F m m := ⟨rfl, fun _ => rfl, fun _ _ _ _ => rfl⟩

theorem symm (h : Agree F m m') : Agree F m' m :=
  ⟨h.next.symm, fun b => (h.access b).symm, fun b o hv hf =>
    (h.contents b o (by unfold perm at *; rwa [← h.access]) hf).symm⟩

theorem mono (h : Agree F m m') (hs : ∀ b o, valid_block m b → G b o → F b o) : Agree G m m' :=
  ⟨h.next, h.access, fun b o hv hg => h.contents b o hv (hs b o (perm_valid_block _ _ _ _ _ hv) hg)⟩

theorem perm_iff (h : Agree F m m') {b : Block} {o : Int} {k : PermKind} {p : Permission} :
    perm m' b o k p ↔ perm m b o k p := by unfold perm; rw [h.access]

theorem range_iff (h : Agree F m m') {b : Block} {lo hi : Int} {k : PermKind} {p : Permission} :
    range_perm m' b lo hi k p ↔ range_perm m b lo hi k p :=
  forall_congr' fun _ => imp_congr_right fun _ => h.perm_iff

theorem valid_iff (h : Agree F m m') {b : Block} : valid_block m' b ↔ valid_block m b := by
  unfold valid_block; rw [h.next]

theorem pointer (h : Agree F m m') : valid_pointer m' = valid_pointer m := by
  funext b o; unfold valid_pointer; exact decide_eq_decide.mpr h.perm_iff

theorem getN (h : Agree F m m') {b : Block} {n : Nat} {o : Int} {k : PermKind} {p : Permission}
    (hv : range_perm m b o (o + n) k p) (hF : ∀ i, o ≤ i → i < o + n → F b i) :
    Mem.getN n o (PMap.get b m'.mem_contents) = Mem.getN n o (PMap.get b m.mem_contents) :=
  getN_exten _ _ n o fun i hi => h.contents b i (perm_max _ _ _ _ _ (perm_implies _ _ _ _ _ _ (hv i hi) (.perm_any_N _)))
    (hF i hi.1 hi.2)

theorem load (h : Agree F m m') {c : MemoryChunk} {b : Block} {o : Int}
    (hF : ∀ i, o ≤ i → i < o + size_chunk c → F b i) : Mem.load c m' b o = Mem.load c m b o := by
  unfold Mem.load
  have ha : valid_access m' c b o .Readable ↔ valid_access m c b o .Readable :=
    and_congr_left' h.range_iff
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
  · rw [if_pos hr, if_pos (h.range_iff.mpr hr)]
    by_cases hn : 0 < n
    · rw [h.getN (by rwa [show ((n.toNat : Nat) : Int) = n by omega]) (fun i h₁ h₂ => hF i h₁ (by omega))]
    · have : n.toNat = 0 := by omega
      rw [this]; rfl
  · rw [if_neg hr, if_neg (mt h.range_iff.mp hr)]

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

/-- Equal writes make the memories equal in the bytes written. -/
theorem same (h : Put b o vs m m₁) (h' : Put b o vs m' m₁') (hs : Agree F m m')
    (hW : ∀ c i, W c i → F c i ∨ (c = b ∧ o ≤ i ∧ i < o + vs.length)) : Agree W m₁ m₁' where
  next := by rw [h.next, h'.next, hs.next]
  access c := by rw [h.access, h'.access, hs.access]
  contents c i hc hw := by
    have hc : perm m c i .Max .Nonempty := by unfold perm at *; rwa [← h.access]
    rw [h.get, h'.get]
    split
    · rename_i he; subst he
      by_cases hr : o ≤ i ∧ i < o + vs.length
      · exact inside hr.1 hr.2
      · have ho : i < o ∨ i ≥ o + vs.length := by omega
        rw [setN_outside vs _ o i ho, setN_outside vs _ o i ho]
        rcases hW c i hw with hF | ⟨_, hF⟩
        · exact hs.contents c i hc hF
        · exact absurd hF hr
    · rename_i hne
      rcases hW c i hw with hF | ⟨he, _⟩
      · exact hs.contents c i hc hF
      · exact absurd he hne

end Put

namespace Agree
variable {F W : Block → Int → Prop} {m m' m₁ : Mem}

theorem store (hs : Agree F m m') {c : MemoryChunk} {b : Block} {o : Int} {v : Val}
    (h : Mem.store c m b o v = some m₁) : ∃ m₁', Mem.store c m' b o v = some m₁' := by
  unfold Mem.store at h
  split at h
  · rename_i ha
    exact ⟨_, if_pos ⟨hs.range_iff.mpr ha.1, ha.2⟩⟩
  · contradiction

theorem storebytes (hs : Agree F m m') {b : Block} {o : Int} {vs : List Memval}
    (h : Mem.storebytes m b o vs = some m₁) : ∃ m₁', Mem.storebytes m' b o vs = some m₁' := by
  unfold Mem.storebytes at h
  split at h
  · rename_i ha
    exact ⟨_, if_pos (hs.range_iff.mpr ha)⟩
  · contradiction

end Agree
end LCC.Mem

namespace LCC.Cparser.CSemantics.Objects
open Mem (Agree Frame Rest Same valid_pointer valid_block)

/-! ## Operators see only the permissions -/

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

/-- Logs without a conflict: neither side writes what the other one touches. -/
theorem apart_bytes {X Y : Log} (h : apart X Y) {b : Block} {o : Int} :
    (Writes X b o → ¬ Reads Y b o ∧ ¬ Writes Y b o) ∧ (Reads X b o → ¬ Writes Y b o) := by
  have key : ∀ {k k' lo hi lo' hi'}, .bytes k b lo hi ∈ X → .bytes k' b lo' hi' ∈ Y →
      lo ≤ o ∧ o < hi → lo' ≤ o ∧ o < hi' → k = .read ∧ k' = .read := by
    intro k k' lo hi lo' hi' hx hy h₁ h₂
    have := List.all_eq_true.mp (List.all_eq_true.mp h _ hx) _ hy
    simp only [Access.clash, beq_self_eq_true, Bool.true_and, Bool.not_eq_true',
      Bool.and_eq_false_iff, decide_eq_false_iff_not, Bool.or_eq_false_iff, bne_eq_false_iff_eq] at this
    rcases this with (h | h) | h
    · omega
    · omega
    · exact h
  constructor
  · rintro ⟨k, lo, hi, hk, hx, hr⟩
    exact ⟨fun ⟨_, _, hy, hs⟩ => hk (key hx hy hr hs).1, fun ⟨_, _, _, _, hy, hs⟩ => hk (key hx hy hr hs).1⟩
  · rintro ⟨lo, hi, hx, hr⟩ ⟨k, _, _, hk, hy, hs⟩
    exact hk (key hx hy hr hs).2

/-! ## Local computations -/

/-- The bytes that agree after a computation with the log `X`. -/
abbrev grow (F : Block → Int → Prop) (X : Log) (b : Block) (o : Int) : Prop := F b o ∨ Writes X b o

/-- What a computation does with permissions: old blocks have the `same` ones, new blocks are
    `dead` at the end. This is so for all functions but `malloc` and `free`. -/
structure Calm where
  same : Bool := true
  dead : Bool := true

/-- `c` continues a computation with the log `X`. Its own log includes `X`. It changes old blocks
    only where it writes, and it does the same in every memory that agrees on what it reads.
    With `calm.same` it changes no permissions of old blocks, otherwise `free` writes to the header
    of a block. With `calm.dead` its new blocks are dead at the end, otherwise some may be from `malloc`. -/
def After {α : Type} (X : Log) (c : Mem → Option (Out α)) (calm : Calm := {}) : Prop :=
  ∀ m a m₁ L, c m = some (a, m₁, L) →
    (∀ b o, Reads X b o → Reads L b o) ∧ (∀ b o, Writes X b o → Writes L b o) ∧
    (∀ n, Pos.le n m.nextblock → Rest (-margin) n (Writes L) m m₁) ∧
    (calm.same = true → Same m m₁) ∧ (calm.dead = true → Mem.Dead m m₁) ∧
    ∀ F m', Agree F m m' → (∀ b o, Reads L b o → F b o) → (∀ b o, Writes X b o → F b o) →
      ∃ m₁', c m' = some (a, m₁', L) ∧ Agree (grow F L) m₁ m₁'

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

/-- New blocks have the same contents in both memories. -/
theorem After.fresh {c : Mem → Option (Out α)} (hc : Local c calm) {m m₁ : Mem} {a : α} {L : Log}
    (h : c m = some (a, m₁, L)) {F : Block → Int → Prop} {m' : Mem} (hs : Agree F m m')
    (hr : ∀ b o, Reads L b o → F b o) :
    ∃ m₁', c m' = some (a, m₁', L) ∧ Agree (grow (fun b o => F b o ∨ ¬ valid_block m b) L) m₁ m₁' :=
  (hc m a m₁ L h).2.2.2.2.2 _ m' (hs.mono fun _ _ hv h => h.resolve_right fun h => h hv)
    (fun b o h => .inl (hr b o h)) fun _ _ h => absurd h Writes.nil

theorem After.none : After X (fun _ => (Option.none : Option (Out α))) calm := fun _ _ _ _ h => nomatch h

/-- The end of a computation, where the log may be written in another form and have more reads. -/
theorem After.done {a : α} {L : Log} (hr : ∀ b o, Reads X b o → Reads L b o)
    (hw : ∀ b o, Writes L b o ↔ Writes X b o) : After X (fun m => some (a, m, L)) calm := by
  intro m a' m₁ L' h
  cases h
  refine ⟨hr, fun b o => (hw b o).mpr, fun _ _ => .refl, fun _ _ _ => rfl, fun _ => .refl m, ?_⟩
  exact fun F m' hs _ hX => ⟨m', rfl, hs.mono fun b o _ h => h.elim id fun h => hX b o ((hw b o).mp h)⟩

theorem After.pure {a : α} : After X (fun m => some (a, m, X)) calm := .done (fun _ _ => id) fun _ _ => .rfl

/-- Run `c`, then go on with its result. -/
theorem After.bind {c : Mem → Option (Out α)} (hc : Local c calm) {k : Out α → Option (Out β)}
    (hk : ∀ a Y, After (X ++ Y) (fun m => k (a, m, Y)) calm) : After X (fun m => (c m).bind k) calm := by
  intro m b m₂ L h
  obtain ⟨⟨a, m₁, Y⟩, h₁, h₂⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨-, -, f₁, p₁, d₁, s₁⟩ := hc m a m₁ Y h₁
  obtain ⟨r₂, w₂, f₂, p₂, d₂, s₂⟩ := hk a Y m₁ b m₂ L h₂
  have hX : ∀ b o, Writes X b o → Writes L b o := fun b o h => w₂ b o (Writes.append.mpr (.inl h))
  have hY : ∀ b o, Writes Y b o → Writes L b o := fun b o h => w₂ b o (Writes.append.mpr (.inr h))
  have hn := (f₁ _ (Pos.le_refl _)).next
  refine ⟨fun b o h => r₂ b o (Reads.append.mpr (.inl h)), hX, fun n hn => ?_,
    fun h => (p₁ h).trans (p₂ h) hn, fun h => (d₁ h).trans_rest (d₂ h) (f₂ _ (Pos.le_refl _)),
    fun F m' hs hr hw => ?_⟩
  · have hn₁ := Pos.le_trans hn (f₁ n hn).next
    exact ((f₁ n hn).trans (f₂ n hn₁)).mono fun b o _ h => h.elim (hY b o) id
  · obtain ⟨m₁', e₁, hs₁⟩ := s₁ F m' hs (fun b o h => hr b o (r₂ b o (Reads.append.mpr (.inr h))))
      (fun b o h => absurd h Writes.nil)
    obtain ⟨m₂', e₂, hs₂⟩ := s₂ _ m₁' hs₁ (fun b o h => .inl (hr b o h)) fun b o h =>
      (Writes.append.mp h).elim (fun h => .inl (hw b o h)) .inr
    refine ⟨m₂', Option.bind_eq_some_iff.mpr ⟨_, e₁, e₂⟩, hs₂.mono fun b o _ h => ?_⟩
    exact h.elim (fun h => .inl (.inl h)) .inr

/-- A step that only depends on the permissions. -/
theorem After.step {f : Mem → Option α} (hf : ∀ m m', valid_pointer m' = valid_pointer m → f m' = f m)
    {k : α → Mem → Option (Out β)} (hk : ∀ a, After X (k a) calm) :
    After X (fun m => (f m).bind fun a => k a m) calm := by
  intro m b m₁ L h
  obtain ⟨a, h₁, h₂⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨r, w, fr, p, d, s⟩ := hk a m b m₁ L h₂
  refine ⟨r, w, fr, p, d, fun F m' hs hr hw => ?_⟩
  obtain ⟨m₁', e, hs₁⟩ := s F m' hs hr hw
  exact ⟨m₁', Option.bind_eq_some_iff.mpr ⟨a, (hf m m' hs.pointer).trans h₁, e⟩, hs₁⟩

/-- A step that does not depend on the memory. -/
theorem After.fixed {r : Option α} {k : α → Mem → Option (Out β)}
    (hk : ∀ a, r = some a → After X (k a) calm) : After X (fun m => r.bind fun a => k a m) calm := by
  cases r with
  | none => exact .none
  | some a => exact hk a rfl

theorem After.mono {c : Mem → Option (Out α)} (h : After X c calm) (hr : ∀ b o, Reads Y b o → Reads X b o)
    (hw : ∀ b o, Writes Y b o ↔ Writes X b o) : After Y c calm := by
  intro m a m₁ L e
  obtain ⟨r, w, f, p, d, s⟩ := h m a m₁ L e
  exact ⟨fun b o h => r b o (hr b o h), fun b o h => w b o ((hw b o).mp h), f, p, d, fun F m' hs hL hY =>
    s F m' hs hL fun b o h => hY b o ((hw b o).mpr h)⟩

/-! ## Loads and stores -/

variable {K : Composites}

theorem carrier_same {F : Block → Int → Prop} {m m' : Mem} (hs : Agree F m m') {b : Block} {o : Ptrofs}
    {sz : Ctypes.intsize} (hF : ∀ i, POfs.unsigned o ≤ i →
      i < POfs.unsigned o + size_chunk (Cop.chunk_for_carrier sz) → F b i) :
    carrier m' b o sz = carrier m b o sz := by
  unfold carrier; rw [hs.loadv hF]

/-- Read an object, then go on. -/
theorem After.fetch {t : Ctypes.type} {i : Item} {k : Val × Log → Mem → Option (Out β)}
    (hk : ∀ v Y, After (X ++ Y) (k (v, Y)) calm) :
    After X (fun m => (fetch K t m i).bind fun r => k r m) calm := by
  intro m b m₁ L h
  obtain ⟨⟨v, Y⟩, h₁, h₂⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨r, w, f, p, d, s⟩ := hk v Y m b m₁ L h₂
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
  refine ⟨fun b o h => r b o (Reads.append.mpr (.inl h)), fun b o h =>
    w b o (Writes.append.mpr (.inl h)), f, p, d, fun F m' hs hr hw => ?_⟩
  obtain ⟨m₁', e, hs₁⟩ := s F m' hs hr fun b o h => (Writes.append.mp h).elim (hw b o) fun h =>
    absurd h (hY b o).1
  refine ⟨m₁', Option.bind_eq_some_iff.mpr ⟨_, ?_, e⟩, hs₁⟩
  rw [← h₁]
  unfold Objects.fetch at h₁ ⊢
  split at h₁
  · rfl
  · obtain ⟨_, hv, h₁⟩ := Option.bind_eq_some_iff.mp h₁
    obtain ⟨x, hx, h₁⟩ := Option.bind_eq_some_iff.mp h₁
    cases h₁
    rw [carrier_same hs fun i h₁ h₂ => hr _ i ((hY _ i).2 (Reads.span.mpr ⟨rfl, h₁, h₂⟩))]
  · split at h₁
    · obtain ⟨_, hv, h₁⟩ := Option.bind_eq_some_iff.mp h₁
      obtain ⟨x, hx, h₁⟩ := Option.bind_eq_some_iff.mp h₁
      obtain ⟨_, _, h₁⟩ := Option.bind_eq_some_iff.mp h₁
      cases h₁
      rw [hs.loadv fun i h₁ h₂ => hr _ i ((hY _ i).2 (Reads.span.mpr ⟨rfl, h₁, h₂⟩))]
    · rfl
    · rfl
    · contradiction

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
  exact After.fixed fun Z hZ => .done (fun _ _ h => Reads.append.mpr (.inl h)) fun _ _ => by
    simp [Writes.append, Writes.of_look hZ]

theorem load_local {t : Ctypes.type} {r : Mem → Option (Out Item)} (h : Local r calm) :
    Local (fun m => load K t (r m)) calm :=
  After.bind h fun _ _ => After.fetch fun _ _ => .done (by simp [Reads.append]) (by simp [Writes.append])

theorem rvalue_local {t : Ctypes.type} {r : Mem → Option (Out Item)} (h : Local r calm) :
    Local (fun m => rvalue K t (r m)) calm :=
  After.bind (load_local h) fun _ _ => After.use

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

theorem assign_local {t : Ctypes.type} {b : Block} {o : Ptrofs} {v : Val} :
    Local (assign K t b o v) calm := by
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
        fun _ => .of_access hp.access, fun _ => .of_access hp.access, fun F m' hs _ _ => ?_⟩
      obtain ⟨m₁', hm'⟩ := hs.store hm
      refine ⟨m₁', ?_, hp.same (Mem.store_put hm') hs fun c i hw => hw.imp id fun hw => ?_⟩
      · rw [hv]
        simp only [Mem.storev, if_pos hlt, hm']
        rfl
      · obtain ⟨rfl, h₁, h₂⟩ := Writes.span.mp hw
        exact ⟨rfl, h₁, by rwa [hl]⟩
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
        by omega⟩)), fun _ => .of_access hp.access, fun _ => .of_access hp.access, fun F m' hs hr _ => ?_⟩
      obtain ⟨m₁', hm'⟩ := hs.storebytes hm
      have hb' : Mem.loadbytes m' c (POfs.unsigned q) (K.size t) = some vs := by
        rw [hs.loadbytes fun i h₁ h₂ => hr _ i (Reads.append.mpr (.inl (Reads.span.mpr ⟨rfl, h₁, h₂⟩)))]
        exact hb
      refine ⟨m₁', ?_, hp.same (Mem.storebytes_put hm') hs fun c i hw => hw.imp id fun hw => ?_⟩
      · dsimp only
        rw [hv, hb']
        simp only [Option.bind_eq_bind, Option.bind_some, hm']
        rfl
      · rcases Writes.append.mp hw with hw | hw
        · exact absurd hw Writes.of_read
        · obtain ⟨rfl, h₁, h₂⟩ := Writes.span.mp hw
          exact ⟨rfl, h₁, by omega⟩
    · contradiction
  · contradiction

/-- The log of a finished computation, up to its order and settled effects. -/
macro "logs" : tactic => `(tactic| exact .done
  (by intro b o; first | exact id | (simp only [Reads.append, Reads.settle, List.nil_append]; grind))
  (by intro b o; constructor <;> first | exact id | (simp only [Writes.append, Writes.settle, List.nil_append]; grind)))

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
        by rwa [hl] at h₂⟩)), fun _ => .of_access hp.access, fun _ => .of_access hp.access, fun F m' hs hr _ => ?_⟩
      obtain ⟨m₁', hm'⟩ := hs.store hm
      refine ⟨m₁', ?_, hp.same (Mem.store_put hm') hs fun c i hw => hw.imp id fun hw => ?_⟩
      · refine Option.bind_eq_some_iff.mpr ⟨_, hf, Option.bind_eq_some_iff.mpr ⟨n, ?_,
          Option.bind_eq_some_iff.mpr ⟨m₁', ?_, rfl⟩⟩⟩
        · rw [carrier_same hs fun i h₁ h₂ =>
            hr _ i (Reads.append.mpr (.inl (Reads.span.mpr ⟨rfl, h₁, h₂⟩)))]
          exact hn
        · simp only [hc, Mem.storev, if_pos hle, hm']
      · rcases Writes.append.mp hw with hw | hw
        · exact absurd hw Writes.of_read
        · obtain ⟨rfl, h₁, h₂⟩ := Writes.span.mp hw
          exact ⟨rfl, h₁, by rwa [hl]⟩
    | _ => exact .none

/-! ## Operators -/

theorem evalUnary_local {op : C.unary_operator} {t : Ctypes.type} {r : Mem → Option (Out Item)}
    (h : Local r calm) : Local (fun m => evalUnary K op t (r m)) calm := by
  unfold evalUnary
  split
  · exact After.bind (load_local h) fun _ _ => After.fixed fun _ _ => by logs
  · refine After.bind h fun i _ => ?_
    cases i with
    | place => logs
    | _ => exact .none
  · refine After.bind h fun i _ => ?_
    cases i with
    | place => exact After.fixed fun _ _ => by logs
    | _ => exact .none
  · refine After.bind (load_local h) fun v _ => ?_
    cases v with
    | Vptr b o =>
      dsimp only
      split
      · exact After.fixed fun _ _ => by logs
      · exact .none
    | _ => exact .none
  · split
    · exact After.bind (rvalue_local h) fun _ _ => After.step (fun _ _ => (unary_same · ..)) fun _ => by logs
    · exact After.bind (rvalue_local h) fun _ _ => by logs
    · refine After.bind h fun i _ => ?_
      refine After.fetch fun _ _ => After.step (fun _ _ => (stepped_same · ..)) fun _ => ?_
      exact After.bind store_local fun _ _ => After.fixed fun _ _ => by logs
    · exact .none

theorem evalSecond_local {t : Ctypes.type} {r : Mem → Option (Out Item)} (h : Local r calm) :
    After X (fun m => evalSecond K t X (r m)) calm := by
  unfold evalSecond
  exact After.bind (rvalue_local h) fun _ _ => After.step (fun _ _ => (bool_same · ..)) fun _ => by logs

theorem evalBinary_local {op : C.binary_operator} {s t : Ctypes.type} {u : Option Ctypes.type}
    {l r : Mem → Option (Out Item)} (h : Local l calm) (k : Local r calm) :
    Local (fun m => evalBinary K op s t u (l m) r) calm := by
  unfold evalBinary
  split
  · refine After.bind (load_local h) fun _ _ => After.bind (rvalue_local k) fun _ _ => ?_
    refine After.fixed fun _ _ => After.step (fun _ _ => (binary_same · ..)) fun _ => ?_
    exact After.fixed fun _ _ => by logs
  · split
    · refine After.bind (rvalue_local h) fun _ _ => After.bind (rvalue_local k) fun _ _ => ?_
      exact After.fixed fun _ _ => After.step (fun _ _ => (binary_same · ..)) fun _ => by logs
    · refine After.bind (load_local h) fun _ _ => After.bind (load_local k) fun _ _ => ?_
      logs
    · refine After.bind (rvalue_local h) fun _ _ => After.step (fun _ _ => (bool_same · ..)) fun b => ?_
      cases b
      · logs
      · exact evalSecond_local k
    · refine After.bind (rvalue_local h) fun _ _ => After.step (fun _ _ => (bool_same · ..)) fun b => ?_
      cases b
      · exact evalSecond_local k
      · logs
    · refine After.bind h fun i _ => ?_
      refine After.bind (rvalue_local k) fun _ _ => After.fixed fun _ _ => ?_
      refine After.step (fun _ _ => (cast_same · ..)) fun _ => ?_
      exact After.bind store_local fun _ _ => After.fixed fun _ _ => by logs
    · refine After.bind h fun i _ => ?_
      refine After.bind (rvalue_local k) fun _ Y => After.fetch fun _ R => After.fixed fun _ _ => ?_
      refine After.step (fun _ _ => (binary_same · ..)) fun _ => After.fixed fun _ _ => ?_
      refine After.step (fun _ _ => (cast_same · ..)) fun _ => ?_
      exact After.bind store_local fun _ _ => After.fixed fun _ _ => by logs
    · exact .none

theorem operand_local {s t : Ctypes.type} {r : Mem → Option (Out Item)} (h : Local r calm) :
    Local (fun m => operand K s t (r m)) calm := by
  unfold operand
  split
  · exact rvalue_local h
  · exact load_local h

theorem converted_local {s t : Ctypes.type} {r : Mem → Option (Out Item)} (h : Local r calm) :
    Local (fun m => converted K s t (r m)) calm := by
  unfold converted
  exact After.bind (operand_local h) fun _ _ => After.step (fun _ _ => (cast_same · ..)) fun _ => by logs

theorem evalConditional_local {q s t u : Ctypes.type} {c a b : Mem → Option (Out Item)}
    (h : Local c calm) (ha : Local a calm) (hb : Local b calm) :
    Local (fun m => evalConditional K q s t u (c m) a b) calm := by
  unfold evalConditional
  refine After.bind (rvalue_local h) fun _ _ => After.step (fun _ _ => (bool_same · ..)) fun b => ?_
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
        cases c <;> simp only [eval] <;> first | exact .done (fun _ _ => id) (fun _ _ => .rfl) | exact After.fixed fun _ _ => by logs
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
  | [], [] => by simp only [evalArgs]; exact .done (fun _ _ => id) fun _ _ => .rfl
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
  After.bind (value_local hφ e) fun _ _ => After.fixed fun _ _ =>
    After.step (fun _ _ => (bool_same · ..)) fun _ => by logs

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
  obtain ⟨r, w, f, p, d, s⟩ := h m a m₁ Z h₁
  simp only [Reads.append, Writes.append]
  refine ⟨fun b o h => h.imp_right (r b o), fun b o h => h.imp_right (w b o), fun n hn =>
    (f n hn).mono fun b o _ h => Writes.append.mpr (.inr h), p, d, fun F m' hs hr hw => ?_⟩
  obtain ⟨m₁', e, hs₁⟩ := s F m' hs (fun b o h => hr b o (.inr h)) fun b o h => hw b o (.inr h)
  exact ⟨m₁', Option.bind_eq_some_iff.mpr ⟨_, e, rfl⟩, hs₁.mono fun b o _ h => h.elim .inl fun h =>
    (Writes.append.mp h).elim (fun h => .inl (hw b o (.inl h))) .inr⟩

theorem andThen_local {c : Mem → Option (Out Flow)} {k : Mem → Option (Out Flow)} (h : Local c calm)
    (hk : Local k calm) : Local (fun m => (c m).bind fun r => andThen r k) calm := by
  refine After.bind h fun o X => ?_
  cases o with
  | normal => exact (after_local hk X).mono (by simp) (by simp)
  | _ => simp only [andThen]; logs

theorem again_local {c : Mem → Option (Out Flow)} {k : Mem → Option (Out Flow)} (h : Local c calm)
    (hk : Local k calm) : Local (fun m => (c m).bind fun r => again r k) calm := by
  refine After.bind h fun o X => ?_
  cases o with
  | normal | continued => exact (after_local hk X).mono (by simp) (by simp)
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
        refine (after_local ?_ X).mono (by simp) (by simp)
        refine again_local b (After.bind k fun _ Y => ?_)
        exact (after_local (loop_local h b k n) Y).mono (by simp) (by simp)

theorem perform_local (hφ : LocalOracle Γ.call calm) : ∀ es, Local (perform Γ es) calm
  | [] => .done (fun _ _ => id) fun _ _ => .rfl
  | e :: es => After.bind (value_local hφ e) fun _ X =>
      (after_local (perform_local hφ es) X).mono (by simp) (by simp)

theorem action_local (hφ : LocalOracle Γ.call calm) (s : C.stmt) : Local (action Γ · s) calm := by
  unfold action
  split
  · exact .done (fun _ _ => id) fun _ _ => .rfl
  · exact perform_local hφ _
  · exact .none

end LCC.Cparser.CSemantics.Objects
