/- Store simulation across a fresh Cminor stack allocation. -/
import LCC.PowerPC.Stores

namespace LCC.PowerPC.Stores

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
