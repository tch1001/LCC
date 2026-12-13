import LCC.ARM.Machregs

namespace LCC.ARM.Tests

def v6 : Config := ⟨.armv6, false, .eabi, false, by decide⟩
def v7a : Config := ⟨.armv7a, false, .hardfloat, false, by decide⟩
def v7m : Config := ⟨.armv7m, true, .hardfloat, true, by decide⟩
def v7r : Config := ⟨.armv7r, true, .eabi, false, by decide⟩

#guard Config.ofTarget v7m.target = some v7m
#guard Config.ofTarget v6.target (some true) = none
#guard Config.ofTarget v7m.target (some false) = none
#guard Config.ofTarget (.x86_64 .linux) = none
#guard !v6.thumb2_support && v7a.thumb2_support
#guard !v7r.hardware_idiv && v7m.hardware_idiv && {v7r with thumb := true}.hardware_idiv
#guard proj_sig_args (ef_sig .EF_malloc) = [.Tint]
#guard proj_sig_res (ef_sig .EF_malloc) = .Tint
#guard shift_stack_operation 1 (.Oaddrstack 0xFFFFFFFF) = .Oaddrstack 0
#guard (mk_shift_amount 65).s_amount = 1
#guard destroyed_by_op v7a .Odiv = [.R0, .R1, .R2, .R3, .R12, .F0, .F1, .F2, .F3, .F4, .F5, .F6, .F7]
#guard destroyed_by_op v7m .Odiv = []
#guard mregs_for_operation v7r .Odivu = ([some .R0, some .R1], some .R0)
#guard destroyed_by_clobber ["R12", "R14", "F15", "x0"] = [.R12, .F15]

#print axioms Config.ofTarget_sound
#print axioms IndexedMreg.index_injective
#print axioms register_roundtrip
#print axioms mk_shift_amount_eq

end LCC.ARM.Tests
