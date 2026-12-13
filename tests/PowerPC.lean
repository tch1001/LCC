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

namespace LCC.PowerPC.Tests
open Stacklayout
def bounds : Bounds := ⟨3, 1, 17, [.R31, .F30], by decide, by decide, by decide⟩
#guard make_env plain bounds == ⟨80,0,28,16,32,48,[.R31,.F30]⟩
#guard size_callee_save_area_rec plain [.R31] 36 == 40
#guard size_callee_save_area_rec native [.R31] 36 == 48
#print axioms frame_env_separated
#print axioms frame_env_aligned
end LCC.PowerPC.Tests

namespace LCC.PowerPC.Tests

open Asm Leaf

def submul : Cminor.Function :=
  ⟨wordSig 2, [.xH, .xO .xH], [], 0, .Sreturn (some
    (.Ebinop .Osub (.Ebinop .Omul (.Evar .xH) (.Evar (.xO .xH))) (.Econst (.Ointconst 0x89abcdef))))⟩

def rs : Regset := fun r => if r = 3 then 14 else if r = 4 then 9 else 0xdeadbeef
#guard (compile submul).map (fun code => run code rs 3) == some (126 - 0x89abcdef)
#guard (compile submul).map (fun code => run code rs 31) == some 0xdeadbeef
#guard compile {submul with fn_sig := ⟨[.Xptr,.Xptr], .Xint, cc_default⟩} == none
#guard compile {submul with fn_body := .Sreturn (some (.Evar (.xI .xH)))} == none
#guard compile {submul with fn_body := .Sreturn (some (.Eload .Mint32 (.Evar .xH)))} == none
#guard compileExpr (fun _ => none) 11 [] (.Ebinop .Oadd (.Econst (.Ointconst 7))
  (.Econst (.Ointconst 8))) == none
#guard Asmgen.loadimm 3 0xffff8000 == [.Pli 3 0x8000]
#guard Asmgen.loadimm 3 0x80000000 == [.Plis 3 0x8000]
#guard Asmgen.loadimm 3 0x8000 == [.Plis 3 0,.Pori 3 3 0x8000]
#print axioms Asmgen.loadimm_correct
#print axioms Asmgen.transl_binary_correct
#print axioms Leaf.compileExpr_correct
#print axioms Leaf.abi
#print axioms Leaf.compile_correct

end LCC.PowerPC.Tests

namespace LCC.PowerPC.Tests

open Encoding
#guard (compileBytes submul).bind (fun image => (runBytes image rs).map (· 3)) ==
  some (126 - 0x89abcdef)
#guard emit [.Pli 3 42] == [0x38,0x60,0,42,0x4e,0x80,0,0x20]
#guard parse [0x4e,0x80,0] == none
#guard parse (bytes blr ++ bytes blr) == none
#guard parse (bytes 0 ++ bytes blr) == none
#guard parse (bytes (encode (.Pli 3 42))) == none
#guard TargetPrinter.compile eref submul == none
#guard (TargetPrinter.compile ⟨.e5500,.linux⟩ submul).isSome
#print axioms decode_encode
#print axioms parse_emit
#print axioms compileBytes_correct

end LCC.PowerPC.Tests

namespace LCC.PowerPC.Tests

#guard plain.target.machine.sizeof_intreg == 4 && eref.target.machine.sizeof_intreg == 8
#guard native.target.machine.sizeof_ptr == 4 && native.target.machine.bigendian
#guard eref.target.machine.wchar_ikind == .IUShort
#print axioms Config.machine_agreement
#print axioms Config.float_agreement
#print axioms loc_arguments_disjoint
#print axioms loc_arguments_type

end LCC.PowerPC.Tests

#print axioms LCC.PowerPC.Leaf.compileExpr_target
#print axioms LCC.PowerPC.Leaf.compile_target
#print axioms LCC.PowerPC.Encoding.compileBytes_target
#print axioms LCC.PowerPC.Long.compile_target
#print axioms LCC.PowerPC.Select.compile_target
#print axioms LCC.PowerPC.Main.compile_execute
#print axioms LCC.PowerPC.Main.compile_target
#print axioms LCC.PowerPC.Compiler.compile_execute
