/-
  Store simulation across a Cminor call's stack allocation. The source
  allocates and frees a fresh block even for a zero-byte frame. A leaf's
  machine code needs no such frame. All caller-visible bytes and access
  rights must still agree.
-/
import LCC.PowerPC.Stores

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

theorem SameCaller.storebytes {m allocated after source : Mem} {b : Block} {ofs : Int}
    {bytes : List Memval} (h : SameCaller m allocated m)
    (hs : Mem.storebytes allocated b ofs bytes = some source)
    (ht : Mem.storebytes m b ofs bytes = some after) : SameCaller m source after := by
  intro b' hb'
  rw [Mem.storebytes_access _ _ _ _ _ hs, Mem.storebytes_access _ _ _ _ _ ht,
    Mem.storebytes_mem_contents _ _ _ _ _ hs, Mem.storebytes_mem_contents _ _ _ _ _ ht]
  obtain ⟨hc,ha⟩ := h b' hb'
  refine ⟨?_,ha⟩
  by_cases he : b' = b
  · subst b'
    rw [PMap.gss,PMap.gss,hc]
  · rw [PMap.gso _ _ _ _ he, PMap.gso _ _ _ _ he,hc]

theorem storev_alloc {t : Target} {m after : Target.Memory t}
    {allocated : Mem} {frame : Block} {ch : MemoryChunk} {a v : Target.Value t}
    (halloc : Mem.alloc m.raw 0 0 = (allocated,frame))
    (ht : m.storev ch a v = some after) :
    ∃ source : Target.Memory t, Target.Memory.storev ⟨allocated⟩ ch a v = some source ∧
      SameCaller m.raw source.raw after.raw := by
  cases a <;> simp only [Target.Memory.storev] at ht ⊢ <;> try contradiction
  rename_i block ofs
  split at ht
  next hbound =>
    rw [if_pos hbound]
    obtain ⟨ha,hw⟩ := Target.Memory.store_iff.mp ht
    have hp := Mem.storebytes_range_perm _ _ _ _ _ hw
    obtain ⟨source,hs⟩ := Mem.range_perm_storebytes allocated block ofs.toNat
      (t.encode_val ch v) (fun o ho => Mem.perm_alloc_1 _ _ _ _ _ halloc _ _ _ _ (hp o ho))
    exact ⟨⟨source⟩, Target.Memory.store_iff.mpr ⟨ha,hs⟩, (same_alloc halloc).storebytes hs hw⟩
  next => contradiction

end LCC.PowerPC.Stores
