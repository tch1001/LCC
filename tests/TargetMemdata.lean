import LCC.Target.Memdata

open LCC

#print axioms LCC.Target.Value.ofVal_toVal
#print axioms LCC.Target.Value.offset_assoc
#print axioms LCC.Target.decode_encode_val
#print axioms LCC.Target.encode_val_built
#print axioms LCC.Target.decode_val_built

private def arm : Target := .arm .armv7a true .hardfloat
#guard arm.encode_int 4 0x12345678 == [0x12,0x34,0x56,0x78]
#guard Target.rv32.encode_int 4 0x12345678 == [0x78,0x56,0x34,0x12]
#guard arm.decode_int [0xab,0xcd] == 0xabcd
#guard Target.rv64.decode_int [0xab,0xcd] == 0xcdab
#guard (Target.rv32.decode_val .Mint32 (inj_value .Q32 (Vptr .xH 0x100000000))) == .undef
#guard (Target.rv32.decode_val .Mint32 (inj_value .Q32 (Vptr .xH 0xffffffff))) ==
  .ptr .xH 0xffffffff
#guard (Target.rv64.decode_val .Mint32 (inj_value .Q32 (Vptr .xH 1))) == .undef
#guard (Target.rv32.decode_val .Mint32 (inj_value .Q32 (Vptr .xH 1)).reverse) == .undef
#guard (Target.rv32.decode_val .Mint64 (inj_value .Q64 (Vptr .xH 1))) == .undef
#guard Target.all.all fun t =>
  let c : MemoryChunk := if t.ptr64 then .Mint64 else .Mint32
  let d : MemoryChunk := if t.ptr64 then .Mint32 else .Mint64
  let p : Target.Value t := .ptr .xH (BitVec.ofInt _ (-1))
  let encoded := t.encode_val c p
  (proj_bytes encoded).isNone &&
    encoded.length == t.pointerBytes &&
    t.decode_val c encoded == p &&
    t.decode_val d (t.encode_val d p) == .undef &&
    p.offset_ptr 1 == .ptr .xH 0 &&
    t.decode_val .Mint16signed (t.encode_val .Mint16signed (.int 0x1234ff80)) == .int 0xffffff80
