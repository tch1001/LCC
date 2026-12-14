/- Run with lake env lean tests/AArch64Stacking.lean -/
import LCC.AArch64.StackingFrames
import LCC.AArch64.Stackingproof

namespace LCC.AArch64

private def spillSig : Signature := ⟨List.replicate 10 .Xint, .Xint, cc_default⟩

private def variadicSig : Signature :=
  ⟨[.Xint, .Xint, .Xfloat], .Xint, {cc_default with cc_vararg := some 1}⟩

private def lower (a : Archi.AbiKind) (sg : Signature) (code : Linear.code)
    (size : Int := 0) : Option Mach.Function :=
  letI : ABI := ⟨a⟩
  match Stacking.transf_function ⟨sg, size, code⟩ with
  | .error _ => none
  | .ok f => some f

private def callLayout (a : Archi.AbiKind) (sg : Signature) :=
  (lower a signature_main [.Lcall sg (.inr .xH), .Lreturn]).map fun f =>
    (f.fn_link_ofs, f.fn_retaddr_ofs, f.fn_stacksize)

#guard callLayout .AAPCS64 spillSig == some (16, 24, 32)
#guard callLayout .Apple spillSig == some (8, 16, 32)
#guard callLayout .AAPCS64 variadicSig == some (0, 8, 16)
#guard callLayout .Apple variadicSig == some (16, 24, 32)
#guard (lower .Apple spillSig [.Lgetstack .Incoming 1 .Tint .R0, .Lreturn]).isSome
#guard (lower .AAPCS64 spillSig [.Lgetstack .Incoming 1 .Tint .R0, .Lreturn]).isNone
#guard (lower .AAPCS64 signature_main [.Ltailcall variadicSig (.inr .xH)]).isSome
#guard (lower .Apple signature_main [.Ltailcall variadicSig (.inr .xH)]).isNone
#guard (lower .Apple signature_main [.Lsetstack .R0 .Incoming 0 .Tint]).isNone
#guard (lower .AAPCS64 signature_main [.Lgetstack .Local 1 .Tlong .R1]).isNone
#guard (lower .Apple signature_main [.Lreturn] POfs.max_unsigned).isNone

private def overlap : Locmap.t :=
  Locmap.set (.S .Local 1 .Tint) (.Vint 9)
    (Locmap.set (.S .Local 0 .Tlong) (.Vlong 37) (Locmap.init .Vundef))
#guard overlap (.S .Local 0 .Tlong) == .Vundef
#guard overlap (.S .Local 1 .Tint) == .Vint 9

#guard (match lower .AAPCS64 signature_main
    [.Lop (.Ointconst 42) [] .R19, .Lsetstack .R19 .Local 0 .Tint,
     .Lgetstack .Local 0 .Tint .R0, .Lop (.Oaddrstack 8) [] .R1, .Lreturn] 16 with
  | some f => f.fn_stacksize == 48 && f.fn_code ==
    [.Msetstack .R19 16 .Tany64, .Mop (.Ointconst 42) [] .R19,
     .Msetstack .R19 24 .Tint, .Mgetstack 24 .Tint .R0,
     .Mop (.Oaddrstack 40) [] .R1, .Mgetstack 16 .Tany64 .R19, .Mreturn]
  | none => false)

#print axioms Lineartyping.step_type_preservation
#print axioms Bounds.function_is_within_bounds
#print axioms Stackingproof.transf_program_match
#print axioms Stackingproof.frame_get_local
#print axioms Stackingproof.frame_set_local
#print axioms Stackingproof.frame_set_outgoing
#print axioms Stackingproof.save_callee_save_correct
#print axioms Stackingproof.restore_callee_save_correct
#print axioms Stackingproof.function_prologue_correct
#print axioms Stackingproof.function_epilogue_correct
#print axioms Stackingproof.transl_find_label

#print axioms eval_condition_inject
#print axioms eval_operation_inject
#print axioms eval_addressing_inject
#print axioms Stackingproof.external_call_parallel
#print axioms Stackingproof.transf_step_correct
#print axioms Stackingproof.transf_program_correct

end LCC.AArch64
