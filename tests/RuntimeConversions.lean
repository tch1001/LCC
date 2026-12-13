import LCC.Runtime.Call

namespace LCC.Runtime.X86

#print axioms utod_builtin
#print axioms utof_builtin
#print axioms dtou_builtin
#print axioms invoke_correct
#print axioms invoke_after_push

-- Rounding just to either side of the first tie above 2^63.
#guard Float.to_bits (utod (I64.repr 0x8000000000000400)) == I64.repr 0x43e0000000000000
#guard Float.to_bits (utod (I64.repr 0x8000000000000401)) == I64.repr 0x43e0000000000001
#guard Float32'.to_bits (utof (I64.repr 0x8000008000000000)) == I32.repr 0x5f000000
#guard Float32'.to_bits (utof (I64.repr 0x8000008000000001)) == I32.repr 0x5f000001
#guard Float.to_bits (utod I64.mone) == I64.repr 0x43f0000000000000
#guard Float32'.to_bits (utof I64.mone) == I32.repr 0x5f800000
-- Negative fractions truncate to zero. The upper endpoint is excluded.
#guard dtou (Float.of_bits (I64.repr 0xbfe0000000000000)) == some I64.zero
#guard dtou floatBias == some intBias
#guard dtou (Float.of_bits (I64.repr 0x43efffffffffffff)) == some (I64.repr (-2048))
#guard (dtou (Float.of_bits (I64.repr 0x43f0000000000000))).isNone

end LCC.Runtime.X86
