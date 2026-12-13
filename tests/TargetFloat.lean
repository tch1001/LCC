import LCC.Target.Float

open LCC LCC.Target

#print axioms LCC.Target.choose_signaling
#print axioms LCC.Target.arithmetic_agreement
#print axioms LCC.Target.conversion_agreement
#print axioms LCC.Target.built_fp64
#print axioms LCC.Target.built_fp32

private def q32 := Float32'.of_bits 0xffc0007f
private def s32 := Float32'.of_bits 0x7f800003
private def q64 := LCC.Float.of_bits 0xfff800000000007f
private def s64 := LCC.Float.of_bits 0x7ff0000000000003
private def arm : Target := .arm .armv6t2 true .eabi
private def ppc : Target := .powerpc .ppc64 .linux

-- First NaN, first signaling NaN, and unconditional canonicalization.
#guard Float32'.to_bits (fp32.add .rv32 q32 s32) == 0x7fc00000
#guard Float32'.to_bits (fp32.add built q32 s32) == 0xffc0007f
#guard Float32'.to_bits (fp32.add arm q32 s32) == 0x7fc00003
#guard LCC.Float.to_bits (fp64.add .rv64 q64 s64) == 0x7ff8000000000000
#guard LCC.Float.to_bits (fp64.add (.aarch64 .macos) q64 s64) == 0x7ff8000000000003
-- PowerPC examines x,z,y. ARM gives invalid multiply its own payload.
#guard Float32'.to_bits (fp32.fma ppc Float32'.zero s32 q32) == 0xffc0007f
#guard Float32'.to_bits (fp32.fma arm Float32'.zero (.B754_infinity false) q32) == 0x7fc00000
#guard Float32'.to_bits (fp32.fma arm Float32'.zero (.B754_infinity false) s32) == 0x7fc00003
-- Widening an sNaN preserves it on PowerPC, quiets it on x86 and uses
-- the canonical default on RISC-V.
#guard LCC.Float.to_bits (ppc.of_single s32) == 0x7ff0000060000000
#guard LCC.Float.to_bits (built.of_single s32) == 0x7ff8000060000000
#guard LCC.Float.to_bits (Target.rv64.of_single s32) == 0x7ff8000000000000
#guard Float32'.to_bits (Target.rv32.to_single q64) == 0x7fc00000
