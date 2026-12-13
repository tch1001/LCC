import LCC.Target.Spec

open LCC
#print axioms LCC.Target.all_complete
#print axioms LCC.Target.all_nodup
#print axioms LCC.Target.splitlong_ptr32

#guard Target.all.length == 39
#guard (Target.all.filter Target.ptr64).length == 7
#guard (Target.all.filter Target.big_endian).length == 19
#guard (Target.all.filter Target.win64) == [.x86_64 .cygwin]
#guard ! (Target.powerpc .ppc64 .linux).splitlong
#guard (Target.powerpc .ppc64 .linux).pointerBits == 32
#guard (BitVec.ofInt _ (-1) : Target.Ptrofs .rv32).toNat == 4294967295
#guard (BitVec.ofInt _ (-1) : Target.Ptrofs .rv64).toNat == 18446744073709551615
