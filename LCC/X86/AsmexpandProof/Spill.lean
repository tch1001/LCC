/-
  Stack-local memory operations inside established SysV frames. Alignment
  padding can move the return address, but does not change local offsets.
-/
import LCC.X86.AsmexpandProof.Simulation
import LCC.X86.AsmexpandProof.Relocation

namespace LCC.AsmexpandProof

open Asm Ireg Asmexpand

/-- A local slot ends before the return address and avoids the saved link.
    Its offset is relative to the adjusted RSP on both sides. -/
structure Slot (ch : MemoryChunk) (off ra link : Ptrofs) : Prop where
  aligned : align_chunk ch ∣ POfs.unsigned off
  below : POfs.unsigned off + size_chunk ch ≤ POfs.unsigned ra
  separate : POfs.unsigned link + 8 ≤ POfs.unsigned off ∨
    POfs.unsigned off + size_chunk ch ≤ POfs.unsigned link

private theorem shifted_offset {size : Int} {ra link entry off : Ptrofs}
    (hl : Layout size ra link) (hroom : adjustment size ≤ POfs.unsigned entry)
    (ho : POfs.unsigned off ≤ POfs.unsigned ra) :
    POfs.unsigned (POfs.add (base entry size) off) =
      POfs.unsigned entry - adjustment size + POfs.unsigned off := by
  have he : POfs.unsigned entry ≤ I64.max_unsigned := (I64.unsigned_range_2 entry).2
  have ho0 : 0 ≤ POfs.unsigned off := (I64.unsigned_range off).1
  have hr := hl.ret
  have hadj := adjustment_spec (size := size) (by omega)
  have h : POfs.repr (POfs.unsigned entry - adjustment size + POfs.unsigned off) =
      POfs.add (base entry size) off := by
    change BitVec.ofInt 64 _ = entry - BitVec.ofInt 64 (adjustment size) + off
    rw [BitVec.ofInt_add, Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg,
      ← BitVec.sub_eq_add_neg]
    rw [show BitVec.ofInt 64 (POfs.unsigned entry) = entry from I64.repr_unsigned entry,
      show BitVec.ofInt 64 (POfs.unsigned off) = off from I64.repr_unsigned off]
  rw [← h]
  exact I64.unsigned_repr _ (by omega) (by omega)

private theorem store_slot {ch : MemoryChunk} {m : Mem} {b : Block} {o : Ptrofs}
    (v : Val) (hb : POfs.unsigned o + size_chunk ch ≤ I64.modulus)
    (hv : Mem.valid_access m ch b (POfs.unsigned o) .Writable) :
    ∃ m', Mem.storev ch m (.Vptr b o) v = some m' ∧
      Mem.loadv ch m' (.Vptr b o) = some (Val.load_result ch v) := by
  obtain ⟨m', hs⟩ := Mem.valid_access_store _ _ _ _ _ hv
  simp only [Mem.storev, Mem.loadv, if_pos hb]
  exact ⟨m', hs, Mem.load_store_same _ _ _ _ _ _ hs⟩

private theorem saved_slot {ch : MemoryChunk} {m m' : Mem} {b : Block}
    {o saved : Ptrofs} {v : Val}
    (hs : Mem.storev ch m (.Vptr b o) v = some m')
    (hne : POfs.unsigned saved + 8 ≤ POfs.unsigned o ∨
      POfs.unsigned o + size_chunk ch ≤ POfs.unsigned saved) :
    Mem.loadv Mptr m' (.Vptr b saved) = Mem.loadv Mptr m (.Vptr b saved) := by
  have hw := Mem.storev_store _ _ _ _ _ _ hs
  simp only [Mem.loadv, Mem.load_store_other _ _ _ _ _ _ hw Mptr b
    (POfs.unsigned saved) (.inr hne)]

/-- The two slots are writable without assuming successful execution. A
    write preserves all four saved words and the right to free the source
    frame. The values may differ, for instance when spilling pointers. -/
theorem FrameMatch.local_store {size : Int} {ra link entry off : Ptrofs}
    {sb tb : Block} {parent saved tsaved : Val} {rs trs : regset} {m tm : Mem}
    {ch : MemoryChunk} (v tv : Val)
    (h : FrameMatch size ra link sb tb entry parent saved tsaved rs trs m tm)
    (hl : Layout size ra link) (slot : Slot ch off ra link)
    (hal : POfs.unsigned entry % 16 = 8)
    (hroom : adjustment size ≤ POfs.unsigned entry)
    (hperm : Mem.range_perm tm tb (POfs.unsigned entry - adjustment size)
      (POfs.unsigned entry) .Cur .Writable) :
    let toff := POfs.add (base entry size) off
    ∃ m' tm',
      Mem.storev ch m (.Vptr sb off) v = some m' ∧
      Mem.storev ch tm (.Vptr tb toff) tv = some tm' ∧
      Mem.loadv ch m' (.Vptr sb off) = some (Val.load_result ch v) ∧
      Mem.loadv ch tm' (.Vptr tb toff) = some (Val.load_result ch tv) ∧
      FrameMatch size ra link sb tb entry parent saved tsaved rs trs m' tm' := by
  have hop : 0 ≤ POfs.unsigned off := (I64.unsigned_range off).1
  have he : POfs.unsigned entry < I64.modulus := (I64.unsigned_range entry).2
  have hs := slot.below
  have hn := slot.separate
  have hz := size_chunk_pos ch
  have hr := hl.ret
  have hb := hl.bounded
  have hlink := hl.separate
  have hadj := adjustment_spec (size := size) (by omega)
  have hto := shifted_offset (off := off) hl hroom (by omega)
  have htl := shifted_offset (off := link) hl hroom (by omega)
  obtain ⟨m', hw, hd⟩ := store_slot (o := off) (ch := ch) (m := m) (b := sb) v
    (by omega) ⟨fun o ho => Mem.perm_implies _ _ _ _ _ _
      (h.frame o (by omega)) (.perm_F_any _), slot.aligned⟩
  obtain ⟨tm', htw, htd⟩ := store_slot (o := POfs.add (base entry size) off)
    (ch := ch) (m := tm) (b := tb) tv (by omega)
    (by
      rw [hto]
      exact ⟨fun o ho => hperm o (by omega),
        Int.dvd_add (Int.dvd_trans (align_chunk_max ch) (by omega)) slot.aligned⟩)
  refine ⟨m', tm', hw, htw, hd, htd, h.sp, h.tsp, ?_, ?_, ?_, ?_, ?_⟩
  · intro o ho
    exact Mem.perm_store_1 _ _ _ _ _ _ (Mem.storev_store _ _ _ _ _ _ hw) _ _ _ _
      (h.frame o ho)
  · exact (saved_slot hw hn).trans h.prev
  · exact (saved_slot hw (.inr hs)).trans h.ret
  · exact (saved_slot htw (saved := POfs.add (base entry size) link) (by omega)).trans h.tprev
  · exact (saved_slot htw (saved := entry) (by omega)).trans h.tret

/-- Typed local moves and the two Many64 register-save forms. -/
inductive Spill where
  | dword (src dst : ireg)
  | qword (src dst : ireg)
  | single (src dst : freg)
  | double (src dst : freg)
  | saveInt (src dst : ireg)
  | saveFloat (src dst : freg)

namespace Spill

def chunk : Spill → MemoryChunk
  | .dword .. => .Mint32
  | .qword .. => .Mint64
  | .single .. => .Mfloat32
  | .double .. => .Mfloat64
  | .saveInt .. | .saveFloat .. => .Many64

def src : Spill → preg
  | .dword r _ | .qword r _ | .saveInt r _ => .IR r
  | .single r _ | .double r _ | .saveFloat r _ => .FR r

def dst : Spill → preg
  | .dword _ r | .qword _ r | .saveInt _ r => .IR r
  | .single _ r | .double _ r | .saveFloat _ r => .FR r

def addr (off : Ptrofs) := linear_addr RSP (POfs.unsigned off)

def store (s : Spill) (off : Ptrofs) : Instruction :=
  match s with
  | .dword r _ => .Pmovl_mr (addr off) r
  | .qword r _ => .Pmovq_mr (addr off) r
  | .single r _ => .Pmovss_mf (addr off) r
  | .double r _ => .Pmovsd_mf (addr off) r
  | .saveInt r _ => .Pmov_mr_a (addr off) r
  | .saveFloat r _ => .Pmovsd_mf_a (addr off) r

def load (s : Spill) (off : Ptrofs) : Instruction :=
  match s with
  | .dword _ r => .Pmovl_rm r (addr off)
  | .qword _ r => .Pmovq_rm r (addr off)
  | .single _ r => .Pmovss_fm r (addr off)
  | .double _ r => .Pmovsd_fm r (addr off)
  | .saveInt _ r => .Pmov_rm_a r (addr off)
  | .saveFloat _ r => .Pmovsd_fm_a r (addr off)

theorem translate_pair (s : Spill) (off : Ptrofs) :
    translate [s.store off, s.load off] = [s.store off, s.load off] := by
  cases s <;> rfl

def after (s : Spill) (rs : regset) :=
  nextinstr_nf (Pregmap.set s.dst (Val.load_result s.chunk (rs s.src)) (nextinstr_nf rs))

theorem result (s : Spill) (rs : regset) :
    s.after rs s.dst = Val.load_result s.chunk (rs s.src) := by
  unfold after
  rw [Asmgenproof.nextinstr_nf_inv1 (by cases s <;> rfl)]
  simp [Pregmap.set]

theorem other (s : Spill) (rs : regset) {r : preg} (hd : data_preg r = true)
    (hne : r ≠ s.dst) : s.after rs r = rs r := by
  unfold after
  rw [Asmgenproof.nextinstr_nf_inv1 hd]
  simp only [Pregmap.set, if_neg hne]
  exact Asmgenproof.nextinstr_nf_inv1 hd

private theorem pair (ge : genv) (f : Asm.Function) (s : Spill)
    {off base : Ptrofs} {rs : regset} {m m' : Mem} {b : Block}
    (hsp : rs (.IR RSP) = .Vptr b base)
    (hs : Mem.storev s.chunk m (.Vptr b (POfs.add base off)) (rs s.src) = some m')
    (hl : Mem.loadv s.chunk m' (.Vptr b (POfs.add base off)) =
      some (Val.load_result s.chunk (rs s.src))) :
    exec_instr ge f (s.store off) rs m = .Next (nextinstr_nf rs) m' ∧
    exec_instr ge f (s.load off) (nextinstr_nf rs) m' = .Next (s.after rs) m' ∧
    Straight ge f [s.store off, s.load off] rs m (s.after rs) m' := by
  have ha : ∀ r : regset, r (.IR RSP) = .Vptr b base →
      eval_addrmode ge (addr off) r = .Vptr b (POfs.add base off) := by
    intro r hr
    simp only [eval_addrmode, Archi.ptr64, if_true, addr, linear_address ge r hr,
      show POfs.repr (POfs.unsigned off) = off from I64.repr_unsigned off]
  have hstore : exec_store ge s.chunk m (addr off) rs s.src [] =
      .Next (nextinstr_nf rs) m' := by
    unfold exec_store
    rw [ha rs hsp, hs]
    rfl
  have hload : exec_load ge s.chunk m' (addr off) (nextinstr_nf rs) s.dst =
      .Next (s.after rs) m' := by
    unfold exec_load
    rw [ha (nextinstr_nf rs) hsp, hl]
    rfl
  refine ⟨?_, ?_, .cons (r := nextinstr_nf rs) (t := m') ?_ rfl (.one ?_ ?_)⟩
  · cases s <;> exact hstore
  · cases s <;> exact hload
  · cases s <;> exact hstore
  · cases s <;> exact hload
  · cases s <;> rfl

/-- A store and reload in either frame recover the same typed value from
    equal source operands. The destination may alias the stored register.
    Each side retains the frame match needed by leave_simulation. -/
theorem simulation (ge tge : genv) (f tf : Asm.Function) (s : Spill)
    {size : Int} {ra link entry off : Ptrofs}
    {sb tb : Block} {parent saved tsaved : Val} {rs trs : regset} {m tm : Mem}
    (h : FrameMatch size ra link sb tb entry parent saved tsaved rs trs m tm)
    (hl : Layout size ra link) (slot : Slot s.chunk off ra link)
    (hne : .IR RSP ≠ s.dst) (hval : rs s.src = trs s.src)
    (hal : POfs.unsigned entry % 16 = 8)
    (hroom : adjustment size ≤ POfs.unsigned entry)
    (hperm : Mem.range_perm tm tb (POfs.unsigned entry - adjustment size)
      (POfs.unsigned entry) .Cur .Writable) :
    ∃ m' tm',
      exec_instr ge f (s.store off) rs m = .Next (nextinstr_nf rs) m' ∧
      exec_instr ge f (s.load off) (nextinstr_nf rs) m' = .Next (s.after rs) m' ∧
      Straight tge tf (translate [s.store off, s.load off]) trs tm (s.after trs) tm' ∧
      s.after rs s.dst = s.after trs s.dst ∧
      FrameMatch size ra link sb tb entry parent saved tsaved (s.after rs) (s.after trs) m' tm' := by
  obtain ⟨m', tm', hs, hts, hd, htd, hm⟩ :=
    h.local_store (rs s.src) (trs s.src) hl slot hal hroom hperm
  have heq : POfs.add POfs.zero off = off := I64.add_zero_l _
  obtain ⟨hw, hr, _⟩ := pair ge f s (off := off) (m' := m') h.sp
    (by rw [heq]; exact hs) (by rw [heq]; exact hd)
  rw [translate_pair]
  exact ⟨m', tm', hw, hr, (pair tge tf s h.tsp hts htd).2.2,
    by rw [result, result, hval], (s.other rs rfl hne).trans hm.sp,
    (s.other trs rfl hne).trans hm.tsp, hm.frame, hm.prev, hm.ret, hm.tprev, hm.tret⟩

end Spill
end LCC.AsmexpandProof
