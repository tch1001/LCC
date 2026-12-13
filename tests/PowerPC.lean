import LCC.PowerPC

namespace LCC.PowerPC.Tests

def plain : Config := ⟨.ppc32, .linux⟩
def native : Config := ⟨.ppc64, .eabi⟩
def eref : Config := ⟨.e5500, .diab⟩

#guard Config.ofTarget .rv64 == none
#guard Archi.splitlong plain && !Archi.splitlong native && !Archi.splitlong eref
#guard Archi.eref eref && !Archi.eref native
#guard Archi.choose_nan_32 [] == (false, Pos.ofNat 4194304)
#guard Archi.fma_order 1 2 3 == (1,3,2)
#guard register_by_name "R13" == none && register_by_name "R0" == none
#guard all_mregs.all fun r => register_by_name (register_name r) == some r
#guard mreg_type plain .R31 == .Tany32 && mreg_type eref .R31 == .Tany64
#guard callee_save_type .R31 == .Tany32
#guard destroyed_by_op (.Oaddlimm 123) == [.R12]
#guard destroyed_by_builtin (.EF_inline_asm "" signature_main ["R0","R3","F31","R13"]) == [.R3,.F31]
#guard loc_result ⟨[], .Xlong, cc_default⟩ == .Twolong .R3 .R4
#guard loc_result ⟨[], .Xptr, cc_default⟩ == .One .R3
#guard loc_arguments native ⟨[.Xptr,.Xlong,.Xsingle,.Xint], .Xvoid, cc_default⟩ ==
  [.One (.R .R3), .Twolong (.R .R5) (.R .R6), .One (.R .F1), .One (.R .R7)]

def spill : Signature :=
  ⟨List.replicate 7 .Xint ++ [.Xlong,.Xptr] ++ List.replicate 9 .Xsingle, .Xvoid, cc_default⟩
#guard ((loc_arguments plain spill).drop 7).take 2 ==
  [.Twolong (.S .Outgoing 0 .Tint) (.S .Outgoing 1 .Tint), .One (.S .Outgoing 2 .Tint)]
#guard (loc_arguments native spill).getLast? == some (.One (.S .Outgoing 3 .Tsingle))
#guard (loc_arguments eref spill).getLast? == some (.One (.S .Outgoing 4 .Tany64))

#print axioms Archi.parameters
#print axioms IndexedMreg.index_injective
#print axioms loc_result_type
#print axioms loc_arguments_acceptable
end LCC.PowerPC.Tests
