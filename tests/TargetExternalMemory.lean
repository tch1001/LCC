import LCC.Target.ExternalMemory

open LCC LCC.Target.ExternalMemory

#print axioms LCC.Target.ExternalMemory.malloc_built
#print axioms LCC.Target.ExternalMemory.release_built
#print axioms LCC.Target.ExternalMemory.copy_built
#print axioms LCC.Target.ExternalMemory.malloc_exists
#print axioms LCC.Target.ExternalMemory.malloc_spec
#print axioms LCC.Target.ExternalMemory.malloc_release
#print axioms LCC.Target.ExternalMemory.copy_contents

private def memoryTest (t : Target) : Bool := Id.run do
  let size := if t.ptr64 then Vlong 16 else Vint 16
  let bad := if t.ptr64 then Vint 16 else Vlong 16
  let some (Vptr b 0, m) := malloc t Mem.empty size | return false
  let mem : Target.Memory t := ⟨m⟩
  let some m₁ := mem.store .Mint64 b 0 (.long 0x1234567887654321) | return false
  let some m₂ := copy t 8 8 m₁.raw b 8 b 0 | return false
  let some m₃ := release t m₂ (Vptr b 0) | return false
  let some (q, m₄) := malloc t m₃ (null t) | return false
  return (mem.load t.Mptr b (-(t.pointerBytes : Int))).map Target.Value.toVal == some size &&
    (mem.load .Mint8unsigned b (-(t.pointerBytes : Int) - 1)).isNone &&
    (mem.load .Mint8unsigned b 16).isNone &&
    (Target.Memory.load (t := t) ⟨m₂⟩ .Mint64 b 8) == some (.long 0x1234567887654321) &&
    (copy t 8 4 m₁.raw b 4 b 0).isNone &&
    (copy t 8 8 m₁.raw b 0 b 0).isSome &&
    (copy t 4 4 m₁.raw b 9 b 0).isNone &&
    (copy t 3 3 m₁.raw b 9 b 0).isNone &&
    (malloc t m₁.raw bad).isNone &&
    (release t m₃ (Vptr b 0)).isNone &&
    (release t m₃ (null t)).isSome &&
    (release t m₄ q).isSome

#guard Target.all.all memoryTest
