/- Run with lake env lean tests/AArch64.lean -/
import LCC.AArch64.ConventionsProof

namespace LCC.AArch64

#guard Archi.abi .linux == .AAPCS64
#guard Archi.abi .macos == .Apple
#guard Archi.choose_nan_64 [] == (false, Pos.ofNat2 (2^51))
#guard Archi.choose_nan_32 [Archi.default_nan_32, (true, .xH)] == (true, .xH)
#guard Archi.fma_order 1 2 3 == (3, 1, 2)
#guard (mk_amount64 (I32.repr 65)).val == I32.one
#guard all_mregs.length == 60
#guard destroyed_at_call.length == 41
#guard register_names.length == 60
#guard register_aliases.length == 188
#guard register_names.all fun (name, r) => register_by_name name == some r
#guard register_aliases.all fun (name, r) => register_by_name name == some r
#guard ["X16", "W18", "X30", "X31", "D32", "V32", "D01", "x1"].all
  fun name => (register_by_name name).isNone
#guard destroyed_by_clobber ["W17", "S16", "cc", "V31", "X16", "H8"] ==
  [.R17, .F16, .F31, .F8]
#guard destroyed_by_op (.Oshrlximm I32.one) == [.R17]
#guard two_address_op .Olowlong && !two_address_op .Ohighlong
#guard parameter_needs_normalization .AAPCS64 .Xint8signed
#guard !return_value_needs_normalization .Apple .Xint16unsigned

private def var : Signature :=
  ⟨[.Xint, .Xfloat, .Xlong, .Xfloat, .Xint], .Xfloat, {cc_default with cc_vararg := some 2}⟩
#guard loc_result var == .One .F0
#guard arg_locations .AAPCS64 var == [.R .R0, .R .F0, .R .R1, .R .F1, .R .R2]
#guard arg_locations .Apple var == [.R .R0, .R .F0, .S .Outgoing 0 .Tany64,
  .S .Outgoing 2 .Tany64, .S .Outgoing 4 .Tany64]

private def spilled : Signature :=
  ⟨List.replicate 11 .Xint ++ [.Xptr, .Xsingle], .Xvoid, cc_default⟩
#guard (arg_locations .AAPCS64 spilled).drop 8 == [.S .Outgoing 0 .Tint, .S .Outgoing 2 .Tint,
  .S .Outgoing 4 .Tint, .S .Outgoing 6 .Tlong, .R .F0]
#guard (arg_locations .Apple spilled).drop 8 == [.S .Outgoing 0 .Tint, .S .Outgoing 1 .Tint,
  .S .Outgoing 2 .Tint, .S .Outgoing 4 .Tlong, .R .F0]
#guard (arg_locations .Apple {spilled with sig_cc := {cc_default with cc_vararg := some 9}}).drop 8 ==
  [.S .Outgoing 0 .Tint, .S .Outgoing 2 .Tany64, .S .Outgoing 4 .Tany64,
   .S .Outgoing 6 .Tany64, .S .Outgoing 8 .Tany64]
#guard (arg_locations .Apple ⟨List.replicate 10 .Xsingle ++ [.Xint], .Xint, cc_default⟩).drop 8 ==
  [.S .Outgoing 0 .Tsingle, .S .Outgoing 1 .Tsingle, .R .R0]

#print axioms Archi.choose_nan_64_idem
#print axioms IndexedMreg.index_injective
#print axioms loc_arguments_acceptable
#print axioms loc_arguments_disjoint
#print axioms loc_arguments_type
#print axioms loc_arguments_length

end LCC.AArch64
