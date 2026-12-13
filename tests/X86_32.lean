import LCC.X86_32.Stack

namespace LCC.X86_32.Tests

def mixed : Signature := ⟨[.Xptr, .Xfloat, .Xlong, .Xsingle], .Xptr, cc_default⟩

#guard offset 0xfffffff0 24 = 8
#guard offset 0 (-1) = 0xffffffff
#guard (machine .linux).struct_return_style = .SR_ref
#guard (machine .bsd).struct_return_style = .SR_int1248
#guard loc_result mixed = .One .AX
#guard loc_result {mixed with sig_res := .Xlong} = .Twolong .DX .AX
#guard loc_result {mixed with sig_res := .Xsingle} = .One .FP0
#guard loc_result {mixed with sig_res := .Xfloat} = .One .FP0
#guard size_arguments mixed = 6
#guard loc_arguments mixed = [
  .One (.S .Outgoing 0 .Tint), .One (.S .Outgoing 1 .Tfloat),
  .Twolong (.S .Outgoing 4 .Tint) (.S .Outgoing 3 .Tint),
  .One (.S .Outgoing 5 .Tsingle)]
#guard pack [.int 7, .double (Float.of_bits 0xfff8000000000021),
  .long 0x1234567800000009, .single (Float32'.of_bits 0x80000000)] =
  [7, 33, 0xfff80000, 9, 0x12345678, 0x80000000]
#guard (unpack [.Tint, .Tfloat] [0, 1]).isNone
#guard (unpack [.Tany64] [0, 1]).isNone

#print axioms target_agreement
#print axioms offset_unsigned
#print axioms register_partition
#print axioms loc_result_spec
#print axioms arguments_disjoint
#print axioms arguments_acceptable
#print axioms stack_call

end LCC.X86_32.Tests
