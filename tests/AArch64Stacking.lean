/- Run with lake env lean tests/AArch64Stacking.lean -/
import LCC.AArch64.StackingFrames
import LCC.AArch64.Stackingproof
import LCC.AArch64.LinearBackend
import LCC.AArch64.LinearRun
import LCC.AArch64.LinearLink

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

namespace LCC.AArch64
open LinearBackend Smallstep

private def symbols : Asmgen.Symbols := { relocatable := fun _ => false, aligned := fun _ _ => true }

private def mainOnly (code : Linear.code) (size : Int := 0) : Linear.program :=
  ⟨[(.xH, .Gfun (.Internal ⟨signature_main, size, code⟩))], [.xH], .xH⟩

private def compiles (a : Archi.AbiKind) (p : Linear.program) : Bool :=
  match compile a symbols p with
  | .ok _ => true
  | .error _ => false

private def sum (x : Int32) : Linear.program :=
  mainOnly [.Lop (.Ointconst x) [] .R1, .Lop (.Ointconst 0) [] .R19,
    .Llabel .xH, .Lop .Oadd [.R19, .R1] .R19, .Lop (.Oaddimm I32.mone) [.R1] .R1,
    .Lsetstack .R19 .Local 0 .Tint, .Lcond (.Ccompimm .Cgt 0) [.R1] .xH,
    .Lgetstack .Local 0 .Tint .R0, .Lreturn]

#guard compiles .AAPCS64 (sum 17)
#guard compiles .Apple (sum 42)
#guard !compiles .Apple (mainOnly [.Lop .Oadd [.R0] .R0, .Lreturn])
#guard !compiles .AAPCS64 (mainOnly [.Lsetstack .R1 .Incoming 0 .Tint, .Lreturn])
#guard !compiles .Apple (mainOnly [.Lreturn] POfs.max_unsigned)

example [ExternalCalls] (a : Archi.AbiKind) (rel : Asm.Relocation) (syms : Asmgen.Symbols)
    (p : Linear.program) (tp : Asm.Program) (tr : compile a syms p = .ok tp) :
    ForwardSimulation (Linear.semantics (abi := ⟨a⟩) p) (Asm.semantics a rel tp) ∧
    BackwardSimulation (Linear.semantics (abi := ⟨a⟩) p) (Asm.semantics a rel tp) :=
  ⟨compile_forward rel tr, compile_backward rel tr⟩

#print axioms Linear.semantics_receptive
#print axioms compile_inv
#print axioms stacking_correct
#print axioms compile_forward
#print axioms compile_backward
#print axioms LinearBackend.behavior_improves
#print axioms same_behaviors

end LCC.AArch64

namespace LCC.AArch64
open LinearBackend

private def relocation := Asm.Relocation.ofLow fun _ _ ofs => I64.zero_ext 12 ofs

/-- Independent execution of the generated, unexpanded assembly.
    It is deliberately not used by LinearBackend.check or its proof. -/
private def runTarget (ge : Asm.Genv) (rs : Asm.Regset) (m : Mem) : Nat → Option Int32
  | 0 => none
  | fuel + 1 => do
    if rs .PC = Vnullptr then
      let .Vint n := rs (.IR .X0) | none
      if rs .SP = Vnullptr then some n else none
    else
      let .Vptr b ofs := rs .PC | none
      let some (.Internal f) := LCC.Genv.find_funct_ptr ge b | none
      let i ← Asm.find_instr (POfs.unsigned ofs) f.fn_code
      let .Next rs' m' := Asm.exec_instr relocation ge f i rs m | none
      runTarget ge rs' m' fuel

private def runTargetProgram (tp : Asm.Program) : Option Int32 := do
  let ge := LCC.Genv.globalenv tp
  let m ← LCC.Genv.init_mem tp
  let rs : Asm.Regset := fun
    | .PC => LCC.Genv.symbol_address ge tp.prog_main 0
    | .SP | .IR .X30 => Vnullptr
    | _ => .Vundef
  runTarget ge rs m 4096

private def runBoth (a : Archi.AbiKind) (p : Linear.program) : Option Int32 := do
  let (tp, n) ← check a symbols p 1024
  let actual ← runTargetProgram tp
  if n = actual then some n else none

private def callProgram (sg : Signature) (pos : Int) (ty : Typ) (indirect : Bool) :
    Linear.program :=
  let target := Pos.xO .xH
  let actual : Linear.code :=
    if indirect then [.Lop (.Oaddrsymbol target 0) [] .R3, .Lcall sg (.inl .R3)]
    else [.Lcall sg (.inr target)]
  let caller : Linear.Function := ⟨signature_main, 0,
    [.Lop (.Ointconst 13) [] .R19, .Lop (.Ointconst 29) [] .R1,
      .Lsetstack .R1 .Outgoing pos ty] ++ actual ++ [.Lop .Oadd [.R0, .R19] .R0, .Lreturn]⟩
  let callee : Linear.Function := ⟨sg, 0,
    [.Lop (.Ointconst 100) [] .R19, .Lgetstack .Incoming pos ty .R15,
     .Lgetstack .Incoming pos ty .R0, .Lreturn]⟩
  ⟨[(.xH, .Gfun (.Internal caller)), (target, .Gfun (.Internal callee))], [.xH], .xH⟩

private def tailProgram : Linear.program :=
  let caller : Linear.Function := ⟨signature_main, 0, [.Lop (.Ointconst 47) [] .R0,
    .Lop (.Ointconst 63) [] .R19, .Ltailcall signature_main (.inr (.xO .xH))]⟩
  let callee : Linear.Function := ⟨signature_main, 0, [.Lop (.Oaddimm 9) [.R0] .R0, .Lreturn]⟩
  ⟨[(.xH, .Gfun (.Internal caller)), (.xO .xH, .Gfun (.Internal callee))], [.xH], .xH⟩

private def memoryProgram : Linear.program :=
  mainOnly [.Lop (.Ointconst 271) [] .R1, .Lop (.Oaddrstack 8) [] .R2,
    .Lstore .Mint32 (.Aindexed 0) [.R2] .R1, .Lload .Mint32 (.Ainstack 8) [] .R0,
    .Lop (.Oaddrsymbol .xH 0) [] .R3, .Lstore .Mint64 (.Ainstack 0) [] .R3,
    .Lload .Mint64 (.Ainstack 0) [] .R4, .Lcond (.Ccomplu .Cne) [.R4, .R3] .xH,
    .Lreturn, .Llabel .xH, .Lop (.Ointconst 0) [] .R0, .Lreturn] 16

private def tableProgram : Linear.program :=
  mainOnly [.Lop (.Ointconst 1) [] .R1, .Ljumptable .R1 [.xH, .xO .xH],
    .Llabel .xH, .Lop (.Ointconst 3) [] .R0, .Lreturn,
    .Llabel (.xO .xH), .Lop (.Ointconst 91) [] .R0, .Lreturn]

private def floatProgram : Linear.program :=
  mainOnly [.Lop (.Ointconst 11) [] .R1, .Lop .Ofloatofint [.R1] .F8,
    .Lop .Omulf [.F8, .F8] .F0, .Lop .Ointoffloat [.F0] .R0, .Lreturn]

#guard runBoth .AAPCS64 (sum 17) == some 153
#guard runBoth .Apple (sum 42) == some 903
#guard runBoth .AAPCS64 (callProgram spillSig 2 .Tint false) == some 42
#guard runBoth .Apple (callProgram spillSig 1 .Tint true) == some 42
#guard runBoth .Apple (callProgram variadicSig 0 .Tany64 false) == some 42
#guard runBoth .AAPCS64 tailProgram == some 56
#guard runBoth .Apple tailProgram == some 56
#guard runBoth .AAPCS64 memoryProgram == some 271
#guard runBoth .Apple memoryProgram == some 271
#guard runBoth .AAPCS64 tableProgram == some 91
#guard runBoth .Apple tableProgram == some 91
#guard runBoth .AAPCS64 floatProgram == some 121
#guard runBoth .Apple floatProgram == some 121
#guard (check .Apple symbols (sum 17) 8).isNone
#guard (check .AAPCS64 symbols (mainOnly [.Llabel .xH, .Lgoto .xH]) 70).isNone
#guard (check .Apple symbols (mainOnly [.Lgoto .xH]) 8).isNone
#guard (check .AAPCS64 symbols (mainOnly [.Lcall spillSig (.inr .xH)]) 30).isNone
#guard (check .Apple symbols (mainOnly [.Lreturn]) 12).isNone
#guard (check .AAPCS64 symbols (mainOnly [.Lload .Mint32 (.Ainstack 0) [] .R0, .Lreturn]) 7).isNone
#guard (check .Apple symbols (mainOnly [.Lop (.Ointconst 8) [] .R0, .Lreturn]) 0).isNone

#print axioms Linear.advance_sound
#print axioms Linear.advance_unique
#print axioms Linear.runFuel_sound
#print axioms Linear.run_correct
#print axioms check_correct

end LCC.AArch64

namespace LCC.AArch64
open LinearBackend

/-- One unit declares a helper. The second unit supplies its implementation. -/
private def splitCall (sg : Signature) (pos : Int) (ty : Typ) (indirect : Bool) :
    NList Linear.program :=
  let p := callProgram sg pos ty indirect
  let callee := Pos.xO .xH
  let stub : Linear.fundef := .External (.EF_external "helper" sg)
  let first := p.prog_defs.take 1 ++ [(callee, .Gfun stub)]
  .ncons ⟨first, [.xH, callee], .xH⟩ (.nbase ⟨p.prog_defs.drop 1, [callee], .xH⟩)

private def runUnits (a : Archi.AbiKind) (ps : NList Linear.program) : Option Int32 := do
  let .ok ts := compile_units a symbols ps | none
  let tp ← link_list ts
  let p ← link_list ps
  let expected ← Linear.run p 100
  let actual ← runTargetProgram tp
  if expected = actual then some actual else none

#guard runUnits .AAPCS64 (splitCall spillSig 2 .Tint false) == some 42
#guard runUnits .Apple (splitCall spillSig 1 .Tint true) == some 42
#guard runUnits .Apple (splitCall variadicSig 0 .Tany64 true) == some 42
#guard (runUnits .AAPCS64 (splitCall spillSig 1 .Tint true)).isNone
#guard (runUnits .Apple (.ncons tailProgram (.nbase tailProgram))).isNone
#guard (runUnits .AAPCS64 (.ncons (sum 4)
  (.nbase ⟨[], [], .xO .xH⟩))).isNone

#print axioms matched_translation
#print axioms link_translation
#print axioms compile_link
#print axioms separate_correct
#print axioms separate_execution

end LCC.AArch64

namespace LCC.AArch64
open LinearBackend

private def builtinOnly : Linear.program :=
  mainOnly [.Lbuiltin (.EF_memcpy 8 8) [] .BR_none, .Lop (.Ointconst 1) [] .R0, .Lreturn]

private def callsUnknown : Linear.program :=
  ⟨[(.xH, .Gfun (.Internal ⟨signature_main, 0, [.Lcall signature_main (.inr (.xO .xH)), .Lreturn]⟩)),
    (.xO .xH, .Gfun (.External (.EF_external "unknown" signature_main)))], [.xH, .xO .xH], .xH⟩

#guard compiles .AAPCS64 builtinOnly && (check .AAPCS64 symbols builtinOnly 20).isNone
#guard compiles .Apple callsUnknown && (check .Apple symbols callsUnknown 20).isNone
#guard (check .Apple symbols ⟨[], [], .xH⟩ 20).isNone

end LCC.AArch64
