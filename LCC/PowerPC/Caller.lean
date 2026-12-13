/-
  Memory agreement across a Cminor call's stack allocation. The source
  allocates and frees a fresh block even for a zero-byte frame. A leaf's
  machine code needs no such frame. All caller-visible bytes and access
  rights must still agree.
-/
import LCC.Target.Memory

namespace LCC.PowerPC.Stores

def SameCaller (before source after : Mem) : Prop :=
  ∀ b, Mem.valid_block before b →
    PMap.get b source.mem_contents = PMap.get b after.mem_contents ∧
    PMap.get b source.mem_access = PMap.get b after.mem_access

theorem SameCaller.read {before source after : Mem} (h : SameCaller before source after)
    (b : Block) (hb : Mem.valid_block before b) (ofs n : Int) :
    Mem.loadbytes source b ofs n = Mem.loadbytes after b ofs n := by
  obtain ⟨hbytes,hperm⟩ := h b hb
  have heq : Mem.range_perm source b ofs (ofs + n) .Cur .Readable ↔
      Mem.range_perm after b ofs (ofs + n) .Cur .Readable := by
    unfold Mem.range_perm Mem.perm
    rw [hperm]
  unfold Mem.loadbytes
  simp only [heq,hbytes]

theorem SameCaller.target_load {before source after : Mem} (h : SameCaller before source after)
    (t : Target) (ch : MemoryChunk) (b : Block) (hb : Mem.valid_block before b) (ofs : Int) :
    Target.Memory.load (t := t) ⟨source⟩ ch b ofs = Target.Memory.load ⟨after⟩ ch b ofs := by
  simp only [Target.Memory.load, h.read b hb]

theorem SameCaller.free {before source after final : Mem} {frame : Block}
    (h : SameCaller before source after) (hfresh : ¬ Mem.valid_block before frame)
    (hf : Mem.free source frame 0 0 = some final) :
    SameCaller before final after := by
  intro b hb
  have hne : b ≠ frame := fun he => hfresh (he ▸ hb)
  rw [Mem.free_access _ _ _ _ _ hf, Mem.free_contents _ _ _ _ _ hf,
    PMap.gso _ _ _ _ hne]
  exact h b hb

theorem same_alloc {m allocated : Mem} {frame : Block}
    (h : Mem.alloc m 0 0 = (allocated,frame)) :
    SameCaller m allocated m := by
  intro b hb
  have hne : b ≠ m.nextblock := fun he => absurd (he ▸ hb) (Pos.lt_irrefl _)
  rw [Mem.alloc_access _ _ _ _ _ h, Mem.alloc_contents _ _ _ _ _ h,
    PMap.gso _ _ _ _ hne, PMap.gso _ _ _ _ hne]
  exact ⟨rfl,rfl⟩

end LCC.PowerPC.Stores
