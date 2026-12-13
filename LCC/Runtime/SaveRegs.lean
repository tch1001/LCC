/-
  SysV __compcert_va_saveregs, as a sequence of register stores. The
  compiler's scalar Val model does not expose upper XMM lanes or the high
  half of a narrow integer argument. Record those bytes as unspecified.
-/
import LCC.Runtime.Vararg

namespace LCC.Runtime.X86.Vararg

open Asm

structure Slot where
  off : Int
  reg : Preg
  vector : Bool
  deriving DecidableEq, Repr

def gpSlots : List Slot :=
  [⟨0,.IR .RDI,false⟩, ⟨8,.IR .RSI,false⟩, ⟨16,.IR .RDX,false⟩,
   ⟨24,.IR .RCX,false⟩, ⟨32,.IR .R8,false⟩, ⟨40,.IR .R9,false⟩]

def fpSlots : List Slot :=
  [⟨48,.FR .XMM0,true⟩, ⟨64,.FR .XMM1,true⟩, ⟨80,.FR .XMM2,true⟩,
   ⟨96,.FR .XMM3,true⟩, ⟨112,.FR .XMM4,true⟩, ⟨128,.FR .XMM5,true⟩,
   ⟨144,.FR .XMM6,true⟩, ⟨160,.FR .XMM7,true⟩]

def slots (vectors : Bool) : List Slot := if vectors then gpSlots ++ fpSlots else gpSlots

def Slot.width (s : Slot) : Int := if s.vector then 16 else 8

def Slot.chunk (s : Slot) (r : regset) : MemoryChunk :=
  match r s.reg with
  | .Vint _ => .Mint32
  | .Vsingle _ => .Mfloat32
  | .Vfloat _ => .Mfloat64
  | _ => .Mint64

def Slot.padding (s : Slot) : List Memval := List.replicate s.width.toNat .Undef

/-- A full-slot write followed by its typed low scalar projection. No
    original padding bytes survive. No other code observes the intermediate
    memory in this sequential model. -/
def Slot.store (s : Slot) (a : Address) (r : regset) (m : Mem) : Option Mem := do
  let m₁ ← Mem.storebytes m a.b (a.off + s.off) s.padding
  Mem.store (s.chunk r) m₁ a.b (a.off + s.off) (r s.reg)

def saveList (a : Address) (r : regset) : List Slot → Mem → Option Mem
  | [], m => some m
  | s::ss, m => do
    let m' ← s.store a r m
    saveList a r ss m'

/-- AL selects zero or eight MOVAPS stores, not a prefix of the SIMD bank.
    The stack base is supplied in R10 by Asmexpand. -/
def saveRegs (r : regset) (m : Mem) : Option Mem := do
  let .Vptr b offset := r (.IR .R10) | none
  let low ← match r (.IR .RAX) with
    | .Vint x => some (I32.unsigned x % 256)
    | .Vlong x => some (I64.unsigned x % 256)
    | _ => none
  let a : Address := ⟨b,POfs.unsigned offset⟩
  guard (low == 0 || a.off % 16 == 0)
  saveList a r (slots (low != 0)) m

structure SaveArea (a : Address) (m : Mem) : Prop where
  fit : a.fits 176
  aligned : a.off % 16 = 0
  writable : Mem.range_perm m a.b a.off (a.off + 176) .Cur .Writable

def Slot.recorded (s : Slot) (a : Address) (r : regset) (m : Mem) : Prop :=
  Mem.load (s.chunk r) m a.b (a.off + s.off) = some (r s.reg)

def Slot.skip (s : Slot) (a : Address) (b : Block) (i : Int) : Prop :=
  b ≠ a.b ∨ i < a.off + s.off ∨ a.off + s.off + s.width ≤ i

def Slot.placed (s : Slot) : Prop :=
  0 ≤ s.off ∧ s.off + s.width ≤ 176 ∧ s.off % s.width = 0

private theorem Slot.size (s : Slot) (r : regset) :
    size_chunk (s.chunk r) ≤ s.width := by
  unfold Slot.chunk Slot.width
  cases r s.reg <;> cases s.vector <;> simp [size_chunk]

private theorem Slot.aligned {s : Slot} {a : Address} {m : Mem} (h : SaveArea a m)
    (hs : s.placed) (r : regset) : align_chunk (s.chunk r) ∣ a.off + s.off := by
  have h₁ := h.aligned
  have h₂ := hs.2.2
  unfold Slot.width at h₂
  unfold Slot.chunk
  cases r s.reg <;> cases hv : s.vector <;>
    simp only [align_chunk, Archi.align_int64, Archi.align_float64, hv,
      Bool.false_eq_true, if_false, if_true] at * <;> omega

private theorem Slot.padding_size (s : Slot) : (s.padding.length : Int) = s.width := by
  simp only [Slot.padding, List.length_replicate, Slot.width]
  cases s.vector <;> decide

private theorem Slot.record (s : Slot) (r : regset) (a : Address) (m : Mem)
    (ha : SaveArea a m) (hs : s.placed) :
    ∃ m', s.store a r m = some m' ∧ SaveArea a m' ∧ s.recorded a r m' ∧
      Mem.unchanged_on (s.skip a) m m' := by
  have hsize := s.size r
  have hlo := hs.1
  have hhi := hs.2.1
  obtain ⟨m₁,h₁⟩ := Mem.range_perm_storebytes m a.b (a.off+s.off) s.padding
    (by
      rw [s.padding_size]
      intro i hi
      apply ha.writable
      omega)
  obtain ⟨m₂,h₂⟩ := Mem.valid_access_store m₁ (s.chunk r) a.b (a.off+s.off) (r s.reg)
    (Mem.storebytes_valid_access_1 _ _ _ _ _ h₁ _ _ _ _
      ⟨by intro i hi; apply ha.writable; omega, Slot.aligned ha hs r⟩)
  refine ⟨m₂,?_,⟨ha.fit,ha.aligned,?_⟩,?_,?_⟩
  · simp [Slot.store,h₁,h₂]
  · intro i hi
    exact Mem.perm_store_1 _ _ _ _ _ _ h₂ _ _ _ _
      (Mem.perm_storebytes_1 _ _ _ _ _ h₁ _ _ _ _ (ha.writable i hi))
  · unfold Slot.recorded
    rw [Mem.load_store_same _ _ _ _ _ _ h₂]
    unfold Slot.chunk
    cases r s.reg <;> rfl
  · apply Mem.unchanged_on_trans (Mem.storebytes_unchanged_on _ h₁ ?_)
      (Mem.store_unchanged_on _ h₂ ?_)
    · rw [s.padding_size]
      intro i hi hj
      simp [Slot.skip]; omega
    · intro i hi hj
      simp [Slot.skip]; omega

def untouched (ss : List Slot) (a : Address) (b : Block) (i : Int) : Prop :=
  ∀ s ∈ ss, s.skip a b i

private theorem saveList_correct (a : Address) (r : regset) (ss : List Slot) (m : Mem)
    (ha : SaveArea a m) (hs : ∀ s ∈ ss, s.placed)
    (ho : ss.Pairwise (fun s t => s.off + s.width ≤ t.off)) :
    ∃ m', saveList a r ss m = some m' ∧ SaveArea a m' ∧
      (∀ s ∈ ss, s.recorded a r m') ∧ Mem.unchanged_on (untouched ss a) m m' := by
  induction ss generalizing m with
  | nil => exact ⟨m,rfl,ha,by simp,Mem.unchanged_on_refl _ _⟩
  | cons s ss ih =>
    obtain ⟨hfirst,hrest⟩ := List.pairwise_cons.mp ho
    obtain ⟨m₁,h₁,ha₁,hr₁,hu₁⟩ := s.record r a m ha (hs s (.head _))
    obtain ⟨m₂,h₂,ha₂,hr₂,hu₂⟩ := ih m₁ ha₁ (fun t ht => hs t (.tail _ ht)) hrest
    refine ⟨m₂,?_,ha₂,?_,?_⟩
    · simp [saveList,h₁,h₂]
    · intro t ht
      rcases List.mem_cons.mp ht with rfl | htail
      · apply Mem.load_unchanged_on hu₂ _ hr₁
        intro i hlo hhi u hu
        right; left
        have := hfirst u hu
        have := t.size r
        omega
      · exact hr₂ t htail
    · exact Mem.unchanged_on_trans
        (Mem.unchanged_on_implies _ _ _ _ hu₁ (fun _ _ h _ => h s (.head _)))
        (Mem.unchanged_on_implies _ _ _ _ hu₂ (fun _ _ h _ u hu => h u (.tail _ hu)))

private theorem slots_valid (b : Bool) :
    (∀ s ∈ slots b, s.placed) ∧ (slots b).Pairwise (fun s t => s.off + s.width ≤ t.off) := by
  unfold Slot.placed
  cases b <;> decide +kernel

/-- The save helper succeeds from an aligned writable frame. All six
    integer registers and, precisely when AL is nonzero, all eight vector
    slots contain their original scalar values. Untouched slots are framed. -/
theorem save_correct (a : Address) (r : regset) (m : Mem) (count : Int)
    (h : SaveArea a m) (h10 : r (.IR .R10) = a.ptr 0)
    (hal : r (.IR .RAX) = .Vint (I32.repr count)) (hc : 0 ≤ count ∧ count ≤ 8) :
    ∃ m', saveRegs r m = some m' ∧ SaveArea a m' ∧
      (∀ s ∈ slots (count != 0), s.recorded a r m') ∧
      Mem.unchanged_on (untouched (slots (count != 0)) a) m m' := by
  have hb := slots_valid (count != 0)
  obtain ⟨m',hm,ht⟩ := saveList_correct a r _ m h hb.1 hb.2
  refine ⟨m',?_,ht⟩
  have hi := h.fit
  unfold Address.fits I64.modulus at hi
  have ho : POfs.unsigned (POfs.repr (a.off + 0)) = a.off := by
    rw [Int.add_zero]; exact I64.unsigned_repr _ hi.1 (by unfold I64.max_unsigned; omega)
  have hc' : I32.unsigned (I32.repr count) % 256 = count := by
    rw [I32.unsigned_repr _ hc.1 (by unfold I32.max_unsigned; omega)]
    omega
  simp only [saveRegs, h10, hal, Address.ptr, Option.bind_eq_bind, Option.bind_some, hc',
    ho, h.aligned, beq_self_eq_true, Bool.or_true, guard, if_true, Option.pure_def]
  exact hm

end LCC.Runtime.X86.Vararg
