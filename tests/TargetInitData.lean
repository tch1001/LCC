import LCC.Target.InitDataSize

open LCC LCC.Ctypes LCC.Target.Initializers

#print axioms normalize_built
#print axioms trisection_built
#print axioms singleData_size
#print axioms singleData_built
#print axioms loadInt_built
#print axioms storeData_built
#print axioms storeData_bounds
#print axioms normalize_size
#print axioms trisection_size
#print axioms store_sized
#print axioms finish_size

private def ptr := type.Tpointer type_int32s noattr

private def test (t : Target) : Bool := Id.run do
  let size : Int := 4 + t.pointerBytes
  let s := Initializers.initial_state size
  let .ok addr := singleData t (.ptr .xH (BitVec.ofNat _ 4)) ptr | return false
  let .ok a := storeData t s 0 (.Init_int32 (I32.repr 0x01020304)) | return false
  let .ok b := storeInt t a 1 .I16 (I32.repr 0xaabb) | return false
  let .ok x := loadInt t b 0 .I32 | return false
  let .ok c := storeData t b 4 addr | return false
  let .ok il := Initializers.init_data_list_of_state c | return false
  let .error _ := storeData t c 5 addr | return false
  let .error _ := storeInt t c 5 .I8 I32.zero | return false
  let .error _ := storeInt t c (-1) .I32 I32.zero | return false
  let .ok lo := loadInt t b 0 .I8 | return false
  let .ok hi := loadInt t b 3 .I8 | return false
  let .error _ := singleData t (if t.ptr64 then .int I32.zero else .long I64.zero) ptr
    | return false
  return t.initListSize il == size && x == I32.repr 0x01aabb04 &&
    addr == .Init_addrof .xH (POfs.repr 4) && lo == (if t.big_endian then 1 else 4) &&
    hi == (if t.big_endian then 4 else 1)

#guard Target.all.all test
