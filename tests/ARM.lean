import LCC.ARM.Stacklayout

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

def mix : Signature := ⟨[.Xptr, .Xfloat, .Xlong, .Xsingle, .Xint], .Xlong, cc_default⟩
#guard loc_arguments v7a mix = [
  .One (.R .R0), .One (.R .F0), .Twolong (.R .R3) (.R .R2), .One (.R .F1),
  .One (.S .Outgoing 0 .Tint)]
#guard loc_arguments v6 mix = [
  .One (.R .R0), .One (.R .F2), .Twolong (.S .Outgoing 1 .Tint) (.S .Outgoing 0 .Tint),
  .One (.S .Outgoing 2 .Tsingle), .One (.S .Outgoing 3 .Tint)]
#guard loc_arguments v7m {mix with sig_cc := {cc_default with cc_vararg := some 2}} =
    loc_arguments v7r mix
#guard loc_result v7a mix = .Twolong .R1 .R0
#guard loc_result v7m mix = .Twolong .R0 .R1
#guard size_arguments v7a mix = 1
#guard size_arguments v6 mix = 4
#guard !tailcall_is_possible v7a mix && tailcall_is_possible v7a signature_main
#guard (loc_arguments v7m ⟨List.replicate 9 .Xsingle ++ [.Xfloat], .Xvoid, cc_default⟩).drop 8 =
    [.One (.S .Outgoing 0 .Tsingle), .One (.S .Outgoing 2 .Tfloat)]
def frame : Bounds :=
  ⟨[.R4, .F8], 1, 3, 13, by decide, by decide, by decide, by decide,
    by intro r h; simp at h; rcases h with rfl | rfl <;> rfl⟩
#guard (make_env frame).fe_ofs_link = 12
#guard (make_env frame).fe_ofs_local = 24
#guard (make_env frame).fe_stack_data = 40
#guard (make_env frame).fe_size = 56

#print axioms loc_arguments_acceptable
#print axioms loc_arguments_typed
#print axioms zero_size_arguments_tailcall_possible
#print axioms frame_env_bounds

end LCC.ARM.Tests
