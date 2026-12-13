import LCC.Target.Memory

open LCC

#print axioms LCC.Target.encode_val_int64
#print axioms LCC.Target.decode_val_int64
#print axioms LCC.Target.Memory.loadv_built
#print axioms LCC.Target.Memory.storev_built
#print axioms LCC.Target.Memory.can_store
#print axioms LCC.Target.Memory.can_load
#print axioms LCC.Target.Memory.load_store_other
#print axioms LCC.Target.Memory.loadv_storev_same
#print axioms LCC.Target.Memory.loadv_int64_split
#print axioms LCC.Target.Memory.storev_int64_split

private def accessTest (t : Target) : Bool := Id.run do
  let (m, b) := (Target.Memory.empty t).alloc 0 16
  let addr : Target.Value t := .ptr b 0
  let other := addr.offset_ptr 8
  let x : Target.Value t := .long 0x123456789abcdef0
  let some m1 := m.storev .Mint64 addr x | return false
  let some m2 := m1.storev t.Mptr other addr | return false
  let some ro := m2.drop_perm b 0 8 .Readable | return false
  let some released := ro.free b 8 16 | return false
  return m2.loadv .Mint64 addr == some x &&
    m2.loadv .Mint32 addr == some (.int (if t.big_endian then 0x12345678 else 0x9abcdef0)) &&
    m2.loadv .Mint32 (addr.offset_ptr 4) ==
      some (.int (if t.big_endian then 0x9abcdef0 else 0x12345678)) &&
    m2.loadv t.Mptr other == some addr &&
    (m2.loadv .Mint64 (addr.offset_ptr 4)).isSome == (t.align_int64 == 4) &&
    (m2.storev .Mint32 (addr.offset_ptr 1) (.int 0)).isNone &&
    (m2.storev .Mint32 (addr.offset_ptr 16) (.int 0)).isNone &&
    (m2.loadv .Mint32 (.int 0)).isNone &&
    ro.loadv .Mint64 addr == some x && (ro.storev .Mint64 addr x).isNone &&
    (released.loadv t.Mptr other).isNone && released.loadv .Mint64 addr == some x

#guard Target.all.all accessTest

-- At the last aligned IA32 word an eight-byte read would cross the
-- pointer modulus. The block itself has permissions across the boundary.
private def wrapTest : Bool :=
  let t := Target.x86_32 .linux
  let (m, b) := (Target.Memory.empty t).alloc 0xfffffffc 0x100000004
  let a : Target.Value t := .ptr b 0xfffffffc
  (m.load .Mint64 b 0xfffffffc).isSome && (m.loadv .Mint64 a).isNone &&
    (m.store .Mint64 b 0xfffffffc (.long 1)).isSome &&
    (m.storev .Mint64 a (.long 1)).isNone && (m.storev .Mint32 a (.int 1)).isSome
#guard wrapTest
