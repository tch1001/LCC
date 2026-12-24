/- Run with lake env lean tests/AArch64.lean -/
import LCC.AArch64.AsmSimulation
import LCC.AArch64.AsmCond
import LCC.AArch64.AsmCoverage
import LCC.AArch64.AsmReturn
import LCC.AArch64.AsmLeaf
import LCC.AArch64.AsmFrames
import LCC.AArch64.AsmStraight
import LCC.AArch64.AsmStep
import LCC.AArch64.Asmgen
import LCC.AArch64.AsmgenProof
import LCC.AArch64.OpTyping
import LCC.AArch64.EvalProof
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

private def ge : Genv.T Unit Unit := Genv.empty_genv []

private def evaluate (op : Operation) (args : List Val) :=
  eval_operation ge .Vundef op args Mem.empty

#guard evaluate .Oadd [] == none
#guard evaluate .Odiv [.Vint I32.one, .Vint I32.zero] == none
#guard evaluate .Odiv [.Vint (I32.repr I32.min_signed), .Vint I32.mone] == none
#guard evaluate (.Oaddlshift .Slsl (mk_amount64 (I32.repr 4)))
  [.Vptr .xH (I64.repr 8), .Vlong (I64.repr 3)] == some (.Vptr .xH (I64.repr 56))
#guard evaluate (.Oextend .Xsgn32 (mk_amount64 I32.one)) [.Vint I32.mone] ==
  some (.Vlong (I64.repr (-2)))
#guard evaluate (.Osel (.Cmasklzero I64.one) .Tlong)
  [.Vlong I64.one, .Vlong I64.zero, .Vlong I64.one] == some (.Vlong I64.zero)
#guard evaluate .Odivf [.Vfloat Float.zero, .Vfloat Float.zero] ==
  some (.Vfloat (Float.of_bits 0x7ff8000000000000))
#guard evaluate .Oaddfs [.Vsingle (Float32'.of_bits 0x7fc00003),
  .Vsingle (Float32'.of_bits 0xff800001)] == some (.Vsingle (Float32'.of_bits 0xffc00001))
#guard Float.to_bits (FP64.fma (Float.of_bits 0x7ff8000000000001) Float.zero
  (Float.of_bits 0xfff8000000000002)) == 0xfff8000000000002

#print axioms type_of_operation_sound
#print axioms eval_negate_condition
#print axioms op_depends_on_memory_correct
#print axioms eval_shift_stack_operation
#print axioms eval_offset_addressing
#print axioms eval_operation_preserved

end LCC.AArch64

namespace LCC.AArch64
open Asmgen Asm

#guard is_logical_imm32 0x55555555
#guard is_logical_imm32 0x80000001
#guard is_logical_imm64 0x00ff00ff00ff00ff
#guard !is_logical_imm32 0 && !is_logical_imm64 I64.mone && !is_logical_imm64 0x12345678
#guard loadimm32 .X0 0 [] == [.Pmovz .W .X0 0 0]
#guard loadimm64 .X0 I64.mone [] == [.Pmovn .X .X0 0 0]
#guard loadimm64 .X0 0xffff1234ffff5678 [] ==
  [.Pmovn .X .X0 0xa987 0, .Pmovk .X .X0 0x1234 32]
#guard loadimm64 .X0 0x00120000abcd0000 [] ==
  [.Pmovz .X .X0 0xabcd 16, .Pmovk .X .X0 0x12 48]

private def compile (op : Operation) (args : List Mreg) (r : Mreg) : Option Code :=
  match transl_op (fun _ => false) op args r [] with
  | .ok c => some c
  | .error _ => none

#guard compile .Olowlong [.R2] .R1 == none
#guard compile .Olowlong [.R2] .R2 == some [.Pcvtx2w .X2]
#guard compile .Omove [.R4] .F0 == none
#guard compile .Oadd [.R4] .R2 == none
#guard compile .Omulladd [.R1,.R2,.R3] .R0 ==
  some [.Pmadd .X .X0 .X2 .X3 (.RR0 .X1)]
#guard compile (.Oaddimm 0x123456) [.R1] .R2 ==
  some [.Paddimm .W (.RR1 .X2) (.RR1 .X1) 0x123000, .Paddimm .W (.RR1 .X2) (.RR1 .X2) 0x456]
#guard compile (.Osel (.Ccompf .Clt) .Tint) [.R1,.R2,.F0,.F1] .R0 ==
  some [.Pfcmp .D .D0 .D1, .Pcsel .X0 .X1 .X2 .TCmi]
#guard compile (.Ocmp (.Cnotcompfszero .Cle)) [.F1] .R1 ==
  some [.Pfcmp0 .S .D1, .Pcset .X1 .TChi]

#print axioms preg_of_injective
#print axioms loadimm_correct
#print axioms transl_intconst_correct
#print axioms transl_longconst_correct

end LCC.AArch64

namespace LCC.AArch64
open Asmgen Asm

private def b : Stacklayout.Bounds :=
  ⟨[.R19, .F9], 5, 3, 47, by decide, by decide, by decide, by decide, by decide⟩
#guard (Stacklayout.make_env b).fe_ofs_link == 16
#guard (Stacklayout.make_env b).fe_ofs_retaddr == 24
#guard (Stacklayout.make_env b).fe_ofs_local == 48
#guard (Stacklayout.make_env b).fe_stack_data == 72
#guard (Stacklayout.make_env b).fe_size == 128

private def symbols : Symbols := { relocatable := fun _ => false, aligned := fun _ _ => true }
private def fn : Mach.Function :=
  ⟨signature_main, [.Mgetparam 0 .Tint .R1, .Mop (.Ointconst 42) [] .R0,
    .Mcall signature_main (.inr .xH), .Mgetparam 4 .Tint .R2, .Mreturn], 16, 0, 8⟩
private def output (r : Res Code) : Option Code :=
  match r with | .ok c => some c | .error _ => none

#guard output (transl_cond_branch (.Cmasklzero 0x8000000000000000) [.R2] .xH []) ==
  some [.Ptbz .X .X2 63 .xH]
#guard output (transl_load symbols .Mint64 (.Aindexed2shift (mk_amount64 3)) [.R2,.R3] .R1 []) ==
  some [.Pldrx .X1 (.ADlsl (.RR1 .X2) .X3 3)]
#guard output (transl_load symbols .Mfloat32 (.Aglobal .xH 8) [] .F2 []) ==
  some [.Padrp .X16 .xH 8, .Pldrs .D2 (.ADadr (.RR1 .X16) .xH 8)]
#guard output (transl_load {symbols with relocatable := fun _ => true}
  .Mint64 (.Aglobal .xH 0) [] .R1 []) == none
#guard offset_representable 8 (I64.repr (-256)) && !offset_representable 8 (I64.repr (-257))
#guard offset_representable 4 16380 && !offset_representable 4 16384
#guard output (transl_store symbols .Mint8signed (.Ainstack 0) [] .R0 []) == none
#guard output (do return (← transf_function symbols fn).fn_code) == some
  [.Pallocframe 16 0 8, .Pcfi_rel_offset 8, .Pldrw .X1 (.ADimm (.RR1 .X15) 0),
   .Pmovz .W .X0 42 0, .Pbl .xH signature_main,
   .Pldrx .X15 (.ADimm .XSP 0), .Pldrw .X2 (.ADimm (.RR1 .X15) 4),
   .Pldrx .X30 (.ADimm .XSP 8), .Pfreeframe 16 0, .Pret .X30]
#guard output (transl_code' symbols fn fn.fn_code true) ==
  output (transl_code symbols fn fn.fn_code true)
#guard (match transf_program symbols ⟨[(.xH, .Gfun (.Internal fn))], [.xH], .xH⟩ with
  | .ok ⟨[(_, .Gfun (.Internal tf))], _, _⟩ => tf.fn_code.length == 10
  | _ => false)

#print axioms Stacklayout.frame_env_separated
#print axioms external_call_spec
#print axioms Mach.wf_step
#print axioms transl_code'_correct
#print axioms transf_function_inv

end LCC.AArch64

namespace LCC.AArch64
open Asmgen Asm

private def reloc : Relocation := Relocation.ofLow fun _ _ ofs => I64.zero_ext 12 ofs
private def init : Regset := fun
  | .PC => .Vptr .xH 0
  | .SP | .IR .X30 => Vnullptr
  | _ => .Vundef

private def run (f : Asm.Function) (rs : Regset) (m : Mem) (fuel : Nat) : Option Int32 := do
  if rs .PC = Vnullptr then
    let .Vint r := rs (.IR .X0) | none
    if rs .SP = Vnullptr then some r else none
  else
    match fuel with
    | 0 => none
    | n + 1 =>
      let .Vptr .xH ofs := rs .PC | none
      let i ← find_instr (POfs.unsigned ofs) f.fn_code
      let .Next rs' m' := exec_instr reloc (LCC.Genv.empty_genv []) f i rs m | none
      run f rs' m' n

private def runMach (c : Mach.code) : Option Int32 :=
  match transf_function symbols ⟨signature_main, c, 32, 0, 8⟩ with
  | .error _ => none
  | .ok f => run f init Mem.empty 100

#guard runMach [.Mop (.Ointconst 0x12345678) [] .R0, .Mreturn] == some 0x12345678
#guard runMach [.Mop (.Ointconst 100) [] .R1, .Msetstack .R1 16 .Tint,
  .Mgetstack 16 .Tint .R2, .Mop (.Oaddimm 27) [.R2] .R0, .Mreturn] == some 127
#guard runMach [.Mop (.Ointconst 5) [] .R1, .Mop (.Ointconst 0) [] .R0,
  .Mlabel .xH, .Mop .Oadd [.R0, .R1] .R0, .Mop (.Oaddimm (I32.repr (-1))) [.R1] .R1,
  .Mcond (.Ccompimm .Cgt 0) [.R1] .xH, .Mreturn] == some 15
#guard runMach [.Mop (.Olongconst 0x100000001) [] .R0, .Mop .Olowlong [.R0] .R0,
  .Mreturn] == some 1
#guard runMach [.Mop (.Ointconst 7) [] .R0, .Mop .Ofloatofint [.R0] .F0,
  .Mop .Oaddf [.F0,.F0] .F0, .Mop .Ointoffloat [.F0] .R0, .Mreturn] == some 14
#guard eval_testcond .TCls (set init (.CR .CC) (.Vint 0)) == none
#guard eval_testcond .TCgt (compare_int init (.Vint 0x7fffffff) (.Vint 0xffffffff) Mem.empty)
  == some true
#guard eval_testcond .TClo (compare_long init (.Vlong 0) (.Vlong 0xffffffffffffffff) Mem.empty)
  == some true
#guard eval_testbit .X (.Vlong 0x8000000000000000) 63 == some true
#guard (match exec_instr reloc (LCC.Genv.empty_genv []) ⟨signature_main, []⟩
  (.Pallocframe 8 0 8) init Mem.empty with | .Stuck => true | _ => false)

#print axioms Relocation.ofLow
#print axioms exec_instr_move
#print axioms semantics_determinate

end LCC.AArch64

namespace LCC.AArch64
open Asmgen

private def muladd (x y z : Int32) : Mach.code :=
  [.Mop (.Ointconst x) [] .R0, .Mop (.Ointconst y) [] .R1,
   .Mop .Omul [.R0,.R1] .R1, .Mop (.Ointconst z) [] .R0,
   .Mop .Oadd [.R1,.R0] .R0, .Mreturn]

private theorem muladd_computes (x y z : Int32) (ms : Mach.regset) :
    Computes ms (muladd x y z) (I32.add (I32.mul x y) z) :=
  .int x (.int y (.bin .Omul .R0 .R1 (.int z (.bin .Oadd .R1 .R0 (.ret rfl)))))

#guard runMach (muladd 0x7fffffff 2 5) == some 3

#print axioms loadimm32_steps
#print axioms loadimm64_steps
#print axioms BinaryInt.steps
#print axioms function_entry
#print axioms prologue_steps
#print axioms direct_return_steps
#print axioms Computes.mach_steps
#print axioms Computes.asm_steps

end LCC.AArch64

namespace LCC.AArch64
open Asmgen

private def arithmeticProgram (x y z : Int32) : Mach.program :=
  ⟨[(.xH, .Gfun (.Internal (int_main (muladd x y z) 16)))], [.xH], .xH⟩

example [ExternalCalls] (abi : Archi.AbiKind) (rel : Asm.Relocation)
    (ret : Mach.Function → Mach.code → Ptrofs → Prop) (x y z : Int32) {tp : Asm.Program}
    {m : Mem} (hm : LCC.Genv.init_mem (arithmeticProgram x y z) = some m)
    (h : transf_program symbols (arithmeticProgram x y z) = .ok tp) :
    ProgramBehaves (Mach.semantics abi ret (arithmeticProgram x y z))
      (.Terminates E0 (I32.add (I32.mul x y) z)) ∧
    ProgramBehaves (Asm.semantics abi rel tp) (.Terminates E0 (I32.add (I32.mul x y) z)) :=
  int_main_correct abi ret rel (fb := .xH) (sz := 16) h hm rfl rfl (by decide)
    (muladd_computes x y z _)

#print axioms main_frame_exists
#print axioms int_main_correct

end LCC.AArch64

namespace LCC.AArch64
open Asmgen Smallstep

private theorem muladd_syntax (x y z : Int32) : IntegerCode (muladd x y z) :=
  .op (.int x) (.op (.int y) (.op (.bin .Omul .R0 .R1)
    (.op (.int z) (.op (.bin .Oadd .R1 .R0) .ret))))

example [ExternalCalls] (abi : Archi.AbiKind) (rel : Asm.Relocation)
    (ret : Mach.Function → Mach.code → Ptrofs → Prop) (x y z : Int32) {tp : Asm.Program}
    (h : transf_program symbols (arithmeticProgram x y z) = .ok tp) :
    BackwardSimulation (Mach.semantics abi ret (arithmeticProgram x y z))
      (Asm.semantics abi rel tp) :=
  integer_backward abi ret rel (fb := .xH) (f := int_main (muladd x y z) 16)
    h rfl rfl (muladd_syntax x y z)

#guard output (transl_instr symbols { fn with fn_retaddr_ofs := 65536 } .Mreturn false [])
  == some [.Porrimm .X .X16 .XZR 65536, .Pldrx .X30 (.ADreg .XSP .X16),
           .Pfreeframe 16 0, .Pret .X30]

#print axioms Mach.semantics_receptive
#print axioms epilogue_steps
#print axioms integer_forward
#print axioms integer_backward

end LCC.AArch64

namespace LCC.AArch64
open Asmgen Smallstep

private def loopSum (x : Int32) : Mach.code :=
  [.Mop (.Ointconst x) [] .R1, .Mop (.Ointconst 0) [] .R0, .Mop (.Ointconst 1) [] .R2,
   .Mlabel .xH, .Mcond (.Ccompimm .Ceq I32.zero) [.R1] (.xO .xH),
   .Mop .Oadd [.R0,.R1] .R0, .Mop .Osub [.R1,.R2] .R1, .Mgoto .xH,
   .Mlabel (.xO .xH), .Mreturn]

private theorem loop_syntax (x : Int32) : IntegerCode (loopSum x) :=
  .op (.int x) (.op (.int 0) (.op (.int 1) (.label (.cond ⟨.W, false, true⟩
    (.op (.bin .Oadd .R0 .R1) (.op (.bin .Osub .R1 .R2) (.jump (.label .ret))))))))

#guard runMach (loopSum 10) == some 55
#guard runMach (loopSum 0) == some 0

private def loopProgram (x : Int32) : Mach.program :=
  ⟨[(.xH, .Gfun (.Internal (int_main (loopSum x) 16)))], [.xH], .xH⟩

example [ExternalCalls] (abi : Archi.AbiKind) (rel : Asm.Relocation)
    (ret : Mach.Function → Mach.code → Ptrofs → Prop) (x : Int32) {tp : Asm.Program}
    (h : transf_program symbols (loopProgram x) = .ok tp) :
    BackwardSimulation (Mach.semantics abi ret (loopProgram x)) (Asm.semantics abi rel tp) :=
  integer_backward abi ret rel (fb := .xH) (f := int_main (loopSum x) 16)
    h rfl rfl (loop_syntax x)

private def jumpTable : Mach.code :=
  [.Mop (.Ointconst 1) [] .R1, .Mjumptable .R1 [.xH, .xO .xH], .Mlabel .xH,
   .Mop (.Ointconst 8) [] .R0, .Mgoto (.xI .xH), .Mlabel (.xO .xH),
   .Mop (.Ointconst 42) [] .R0, .Mlabel (.xI .xH), .Mreturn]

example : IntegerCode jumpTable :=
  .op (.int 1) (.table (.label (.op (.int 8) (.jump (.label (.op (.int 42) (.label .ret)))))))
#guard runMach jumpTable == some 42

#print axioms resolve_function
#print axioms branch_step
#print axioms ZeroTest.execute

end LCC.AArch64

namespace LCC.AArch64
open Asmgen Smallstep

private def spillCode (x : Int32) (ofs : Ptrofs) : Mach.code :=
  [.Mop (.Ointconst x) [] .R1, .Msetstack .R1 ofs .Tint,
   .Mgetstack ofs .Tint .R0, .Mreturn]

private def spillProgram (x : Int32) (ofs : Ptrofs) (size : Int) : Mach.program :=
  ⟨[(.xH, .Gfun (.Internal (int_main (spillCode x ofs) size)))], [.xH], .xH⟩

example [ExternalCalls] (abi : Archi.AbiKind) (rel : Asm.Relocation)
    (ret : Mach.Function → Mach.code → Ptrofs → Prop) (x : Int32)
    (ofs : Ptrofs) (size : Int) {tp : Asm.Program}
    (h : transf_program symbols (spillProgram x ofs size) = .ok tp) :
    BackwardSimulation (Mach.semantics abi ret (spillProgram x ofs size)) (Asm.semantics abi rel tp) :=
  integer_backward abi ret rel (fb := .xH) (f := int_main (spillCode x ofs) size)
    h rfl rfl (.op (.int x) (.put (.get .ret)))

#guard runMach (spillCode 111 16) == some 111
#guard runMach (spillCode 113 32) == none
#guard (match transf_function symbols (int_main (spillCode 0xabcd1234 16384) 16400) with
  | .error _ => false
  | .ok f => run f init Mem.empty 100 == some 0xabcd1234)

#print axioms loadind_steps
#print axioms storeind_steps
#print axioms ZeroTest.extends_eval

end LCC.AArch64

namespace LCC.AArch64
open Asmgen Smallstep

private def byteLoad (x : Int32) : Mach.code :=
  [.Mop (.Ointconst x) [] .R1, .Mstore .Mint8unsigned (.Ainstack 16) [] .R1,
   .Mload .Mint8signed (.Ainstack 16) [] .R0, .Mreturn]

#guard runMach (byteLoad 254) == some 0xfffffffe
#guard runMach [.Mop (.Oaddrstack 16) [] .R1, .Mop (.Ointconst 1) [] .R2,
  .Mop (.Ointconst 0xabcde) [] .R3,
  .Mstore .Mint32 (.Aindexed2ext .Xuns32 (mk_amount64 2)) [.R1,.R2] .R3,
  .Mload .Mint32 (.Aindexed 4) [.R1] .R0, .Mreturn] == some 0xabcde
#guard runMach [.Mop (.Oaddrstack 16) [] .R1, .Mop (.Olongconst 1) [] .R2,
  .Mop (.Ointconst 0xabcde) [] .R3,
  .Mstore .Mint16unsigned (.Aindexed2shift (mk_amount64 3)) [.R1,.R2] .R3,
  .Mload .Mint16unsigned (.Aindexed 8) [.R1] .R0, .Mreturn] == some 0xbcde

private def byteProgram (x : Int32) : Mach.program :=
  ⟨[(.xH, .Gfun (.Internal (int_main (byteLoad x) 32)))], [.xH], .xH⟩

example [ExternalCalls] (abi : Archi.AbiKind) (rel : Asm.Relocation)
    (ret : Mach.Function → Mach.code → Ptrofs → Prop) (x : Int32) {tp : Asm.Program}
    (h : transf_program symbols (byteProgram x) = .ok tp) :
    BackwardSimulation (Mach.semantics abi ret (byteProgram x)) (Asm.semantics abi rel tp) :=
  integer_backward abi ret rel (fb := .xH) (f := int_main (byteLoad x) 32)
    h rfl rfl (.op (.int x) (.store (.load .ret)))

#print axioms address_plan
#print axioms address_lessdef
#print axioms transl_load_steps
#print axioms transl_store_steps

end LCC.AArch64

namespace LCC.AArch64
open Asmgen Smallstep

private def indexedProgram (x d : Int32) : Mach.program :=
  ⟨[(.xH, .Gfun (.Internal (int_main
    [.Mop (.Oaddrstack 16) [] .R1, .Mop (.Ointconst 1) [] .R2,
     .Mop (.Ointconst x) [] .R3, .Mop (.Oaddimm d) [.R3] .R3,
     .Mstore .Mint32 (.Aindexed2ext .Xuns32 (mk_amount64 2)) [.R1,.R2] .R3,
     .Mload .Mint32 (.Aindexed 4) [.R1] .R0, .Mreturn] 32)))], [.xH], .xH⟩

example [ExternalCalls] (abi : Archi.AbiKind) (rel : Asm.Relocation)
    (ret : Mach.Function → Mach.code → Ptrofs → Prop) (x d : Int32) {tp : Asm.Program}
    (h : transf_program symbols (indexedProgram x d) = .ok tp) :
    BackwardSimulation (Mach.semantics abi ret (indexedProgram x d)) (Asm.semantics abi rel tp) :=
  integer_backward abi ret rel (fb := .xH) (f := int_main
    [.Mop (.Oaddrstack 16) [] .R1, .Mop (.Ointconst 1) [] .R2, .Mop (.Ointconst x) [] .R3,
     .Mop (.Oaddimm d) [.R3] .R3,
     .Mstore .Mint32 (.Aindexed2ext .Xuns32 (mk_amount64 2)) [.R1,.R2] .R3,
     .Mload .Mint32 (.Aindexed 4) [.R1] .R0, .Mreturn] 32)
    h rfl rfl (.op (.reg (.stack 16)) (.op (.int 1) (.op (.int x)
      (.op (.reg (.add d .R3)) (.store (.load .ret))))))

#guard runMach [.Mop (.Olongconst 0x100001234) [] .R0,
  .Mop (.Oaddlimm 0xffffffff00000000) [.R0] .R0, .Mop .Olowlong [.R0] .R0,
  .Mop (.Oaddimm (I32.repr (-0x1234))) [.R0] .R1, .Mop .Omove [.R1] .R0,
  .Mreturn] == some 0

#print axioms addimm32_plan
#print axioms addimm64_plan
#print axioms loadsymbol_plan
#print axioms RegisterOp.plan

end LCC.AArch64

namespace LCC.AArch64
open Asmgen Asm Smallstep

private def runGlobal (ge : Asm.Genv) (rs : Regset) (m : Mem) (fuel : Nat) : Option Int32 := do
  if rs .PC = Vnullptr then
    let .Vint r := rs (.IR .X0) | none
    if rs .SP = Vnullptr then some r else none
  else
    match fuel with
    | 0 => none
    | n + 1 =>
      let .Vptr b ofs := rs .PC | none
      let some (.Internal f) := LCC.Genv.find_funct_ptr ge b | none
      let i ← find_instr (POfs.unsigned ofs) f.fn_code
      let .Next rs' m' := exec_instr reloc ge f i rs m | none
      runGlobal ge rs' m' n

private def runProgram (p : Mach.program) : Option Int32 := do
  let .ok tp := transf_program symbols p | none
  let ge := LCC.Genv.globalenv tp
  let m ← LCC.Genv.init_mem tp
  let rs := Asm.set init .PC (LCC.Genv.symbol_address ge tp.prog_main POfs.zero)
  runGlobal ge rs m 200

private def pairProgram (x : Int32) (indirect : Bool) : Mach.program :=
  let call := if indirect then [.Mop (.Oaddrsymbol (.xO .xH) 0) [] .R1,
      .Mcall signature_main (.inl .R1)] else [.Mcall signature_main (.inr (.xO .xH))]
  let caller := int_main (call ++ [.Mop (.Oaddimm 1) [.R0] .R0, .Mreturn]) 16
  let callee := int_main [.Mop (.Ointconst x) [] .R0, .Mreturn] 16
  ⟨[(.xH, .Gfun (.Internal caller)), (.xO .xH, .Gfun (.Internal callee))], [.xH], .xH⟩

#guard runProgram (pairProgram 41 false) == some 42
#guard runProgram (pairProgram 234 true) == some 235

example [ExternalCalls] (abi : Archi.AbiKind) (rel : Asm.Relocation) (x : Int32)
    (indirect : Bool) {tp : Asm.Program}
    (h : transf_program symbols (pairProgram x indirect) = .ok tp) :
    BackwardSimulation (Mach.semantics abi (return_address_offset symbols) (pairProgram x indirect))
      (Asm.semantics abi rel tp) := by
  apply calls_backward abi rel h
  apply eligible_defs
  intro id f hfn
  simp [pairProgram] at hfn
  rcases hfn with ⟨_, rfl⟩ | ⟨_, rfl⟩
  · cases indirect
    · exact .call rfl (.op (.reg (.add 1 .R0)) .ret)
    · exact .op (.reg (.symbol _ _)) (.call rfl (.op (.reg (.add 1 .R0)) .ret))
  · exact .op (.int x) .ret

#print axioms call_site
#print axioms external_step
#print axioms calls_forward
#print axioms calls_backward

end LCC.AArch64

namespace LCC.AArch64
open Asmgen Smallstep

private def tailProgram (x : Int32) (indirect : Bool) : Mach.program :=
  let code := [.Mgoto .xH, .Mreturn, .Mlabel .xH] ++
    (if indirect then [.Mop (.Oaddrsymbol (.xO .xH) 0) [] .R1,
      .Mtailcall signature_main (.inl .R1)] else [.Mtailcall signature_main (.inr (.xO .xH))])
  let caller : Mach.Function := ⟨signature_main, code, 32784, 0, 32768⟩
  let callee := int_main [.Mop (.Ointconst x) [] .R0, .Mreturn] 16
  ⟨[(.xH, .Gfun (.Internal caller)), (.xO .xH, .Gfun (.Internal callee))], [.xH], .xH⟩

#guard runProgram (tailProgram 0xbeef false) == some 0xbeef
#guard runProgram (tailProgram 0xcafe true) == some 0xcafe

example [ExternalCalls] (abi : Archi.AbiKind) (rel : Asm.Relocation) (x : Int32)
    (indirect : Bool) {tp : Asm.Program}
    (h : transf_program symbols (tailProgram x indirect) = .ok tp) :
    BackwardSimulation (Mach.semantics abi (return_address_offset symbols) (tailProgram x indirect))
      (Asm.semantics abi rel tp) := by
  apply calls_backward abi rel h
  apply eligible_defs
  intro id f hfn
  simp [tailProgram] at hfn
  rcases hfn with ⟨_, rfl⟩ | ⟨_, rfl⟩
  · cases indirect
    · exact .jump (.returning (.label (.tailcall rfl .nil)))
    · exact .jump (.returning (.label (.op (.reg (.symbol _ _)) (.tailcall rfl .nil))))
  · exact .op (.int x) .ret

#print axioms restore_steps
#print axioms transl_tailcall_inv

end LCC.AArch64

namespace LCC.AArch64
open Asmgen Smallstep

private def builtinProgram (ef : ExternalFunction) (args : List (BuiltinArg Mreg))
    (res : BuiltinRes Mreg) : Mach.program :=
  ⟨[(.xH, .Gfun (.Internal (int_main [.Mbuiltin ef args res, .Mreturn] 16)))], [.xH], .xH⟩

example [ExternalCalls] (abi : Archi.AbiKind) (rel : Asm.Relocation)
    (ret : Mach.Function → Mach.code → Ptrofs → Prop)
    (ef : ExternalFunction) (args : List (BuiltinArg Mreg)) (res : BuiltinRes Mreg)
    {tp : Asm.Program} (h : transf_program symbols (builtinProgram ef args res) = .ok tp) :
    BackwardSimulation (Mach.semantics abi ret (builtinProgram ef args res)) (Asm.semantics abi rel tp) :=
  integer_backward abi ret rel (fb := .xH)
    (f := int_main [.Mbuiltin ef args res, .Mreturn] 16) h rfl rfl (.builtin .ret)

#print axioms builtin_args
#print axioms builtin_result
#print axioms builtin_step

end LCC.AArch64

namespace LCC.AArch64
open Asmgen Smallstep

-- The ninth integer is passed on the stack at offset 0. The callee
-- preserves the entry cache across a write to its own stack, overwrites
-- X15 with the first load, then reloads the saved link from a large offset.
private def paramProgram (x : Int32) : Mach.program :=
  let sig : Signature := ⟨List.replicate 9 .Xint, .Xint, cc_default⟩
  let caller : Mach.Function := ⟨signature_main,
    [.Mop (.Ointconst x) [] .R1, .Msetstack .R1 0 .Tint, .Mcall sig (.inr (.xO .xH)),
     .Mreturn], 32, 16, 24⟩
  let callee : Mach.Function := ⟨sig,
    [.Mop (.Ointconst 7) [] .R2, .Msetstack .R2 16 .Tint, .Mgetparam 0 .Tint .R15,
     .Mop .Omove [.R15] .R1, .Mgetparam 0 .Tint .R0, .Mop .Oadd [.R1,.R0] .R0,
     .Mreturn], 32784, 32768, 8⟩
  ⟨[(.xH, .Gfun (.Internal caller)), (.xO .xH, .Gfun (.Internal callee))], [.xH], .xH⟩

#guard runProgram (paramProgram 21) == some 42
#guard runProgram (paramProgram 0xffffffff) == some 0xfffffffe

example [ExternalCalls] (abi : Archi.AbiKind) (rel : Asm.Relocation) (x : Int32)
    {tp : Asm.Program} (h : transf_program symbols (paramProgram x) = .ok tp) :
    BackwardSimulation (Mach.semantics abi (return_address_offset symbols) (paramProgram x))
      (Asm.semantics abi rel tp) := by
  apply calls_backward abi rel h
  apply eligible_defs
  intro id f hfn
  simp [paramProgram] at hfn
  rcases hfn with ⟨_, rfl⟩ | ⟨_, rfl⟩
  · exact .op (.int x) (.put (.call rfl .ret))
  · exact .op (.int 7) (.put (.param (.op (.reg (.move .R15))
      (.param (.op (.bin .Oadd .R1 .R0) .ret)))))

#print axioms parent_steps
#print axioms getparam_steps

end LCC.AArch64

namespace LCC.AArch64
open Asmgen Smallstep

private def scaled (x : Int32) (y : Float) : Mach.code :=
  [.Mop (.Ointconst x) [] .R0, .Mop .Ofloatofint [.R0] .F0, .Mop (.Ofloatconst y) [] .F1,
   .Mop .Omulf [.F0,.F1] .F0, .Mop .Osingleoffloat [.F0] .F0, .Mop .Ointofsingle [.F0] .R0,
   .Mreturn]

#guard runMach (scaled 21 (Float.of_bits 0x4000000000000000)) == some 42
#guard runMach (scaled 21 Float.zero) == some 0
#guard runMach (scaled 21 (Float.of_bits 0x7ff8000000000001)) == none
#guard runMach [.Mop (.Ointconst 3) [] .R1, .Mop (.Ointconst 13) [] .R2,
  .Mop .Omuladd [.R1,.R1,.R2] .R0, .Mop .Odivu [.R0,.R1] .R0, .Mreturn] == some 14

private def scaledProgram (x : Int32) (y : Float) : Mach.program :=
  ⟨[(.xH, .Gfun (.Internal (int_main (scaled x y) 16)))], [.xH], .xH⟩

example [ExternalCalls] (abi : Archi.AbiKind) (rel : Asm.Relocation)
    (x : Int32) (y : Float) {tp : Asm.Program}
    (h : transf_program symbols (scaledProgram x y) = .ok tp) :
    BackwardSimulation (Mach.semantics abi (return_address_offset symbols) (scaledProgram x y))
      (Asm.semantics abi rel tp) := by
  apply calls_backward abi rel h
  apply eligible_defs
  intro id f hfn
  simp [scaledProgram] at hfn
  rcases hfn with ⟨_, rfl⟩
  exact .op (.int x) (.op (.reg (.scalar (.Ofloatofint .R0)))
    (.op (.reg (.float y)) (.op (.reg (.scalar (.Omulf .F0 .F1)))
      (.op (.reg (.scalar (.Osingleoffloat .F0))) (.op (.reg (.scalar (.Ointofsingle .F0))) .ret)))))

#print axioms ScalarOp.lessdef
#print axioms ScalarOp.plan

end LCC.AArch64

namespace LCC.AArch64
open Asmgen Smallstep

private def shifted (x mask : Int32) (n : Amount32) : Mach.code :=
  [.Mop (.Ointconst x) [] .R0, .Mop (.Oaddshift .Slsl n) [.R0,.R0] .R0,
   .Mop (.Oxorimm mask) [.R0] .R0, .Mreturn]

#guard runMach (shifted 7 0xff (mk_amount32 2)) == some 220
#guard runMach (shifted 7 0x12345678 (mk_amount32 2)) == some 0x1234565b
#guard runMach [.Mop (.Olongconst 2) [] .R0,
  .Mop (.Oshiftl .Slsl (mk_amount64 55)) [.R0] .R0,
  .Mop (.Oorlimm 0xabcd12345678) [.R0] .R0,
  .Mop (.Oshiftl .Sror (mk_amount64 32)) [.R0] .R0, .Mop .Olowlong [.R0] .R0,
  .Mreturn] == some 0x0100abcd

private def shiftProgram (x mask : Int32) (n : Amount32) : Mach.program :=
  ⟨[(.xH, .Gfun (.Internal (int_main (shifted x mask n) 16)))], [.xH], .xH⟩

example [ExternalCalls] (abi : Archi.AbiKind) (rel : Asm.Relocation)
    (x mask : Int32) (n : Amount32) {tp : Asm.Program}
    (h : transf_program symbols (shiftProgram x mask n) = .ok tp) :
    BackwardSimulation (Mach.semantics abi (return_address_offset symbols) (shiftProgram x mask n))
      (Asm.semantics abi rel tp) := by
  apply calls_backward abi rel h
  apply eligible_defs
  intro id f hfn
  simp [shiftProgram] at hfn
  rcases hfn with ⟨_, rfl⟩
  exact .op (.int x) (.op (.reg (.shifted (.Oaddshift .Slsl n .R0 .R0)))
    (.op (.reg (.logical (.Oxorimm mask .R0))) .ret))

#print axioms Logical.plan
#print axioms Shifted.plan

end LCC.AArch64

namespace LCC.AArch64
open Asmgen Smallstep

private def extendFields (x : Int32) (s : Int) (a : Amount32) (b : Amount64) : Mach.code :=
  [.Mop (.Ointconst x) [] .R1, .Mop (.Osextshr a s) [.R1] .R1,
   .Mop (.Oextend .Xsgn32 b) [.R1] .R2, .Mop (.Oaddlext .Xuns32 b) [.R2,.R1] .R2,
   .Mop (.Ozextshrl b 64) [.R2] .R0, .Mop .Olowlong [.R0] .R0, .Mreturn]

#guard runMach (extendFields 0x70000000 32 (mk_amount32 28) (mk_amount64 2)) == some 14
#guard runMach (extendFields 0xf0000000 32 (mk_amount32 28) (mk_amount64 27)) == some 0xfffffffe
#guard runMach [.Mop (.Ointconst 0xff) [] .R0, .Mop (.Oshlzext 100 (mk_amount32 30)) [.R0] .R0,
  .Mop (.Osextshr (mk_amount32 31) 31) [.R0] .R0, .Mreturn] == some 0xffffffff

private def extendProgram (x : Int32) (s : Int) (a : Amount32) (b : Amount64) : Mach.program :=
  ⟨[(.xH, .Gfun (.Internal (int_main (extendFields x s a b) 16)))], [.xH], .xH⟩

example [ExternalCalls] (abi : Archi.AbiKind) (rel : Asm.Relocation)
    (x : Int32) (s : Int) (a : Amount32) (b : Amount64) {tp : Asm.Program}
    (h : transf_program symbols (extendProgram x s a b) = .ok tp) :
    BackwardSimulation (Mach.semantics abi (return_address_offset symbols) (extendProgram x s a b))
      (Asm.semantics abi rel tp) := by
  apply calls_backward abi rel h
  apply eligible_defs
  intro id f hfn
  simp [extendProgram] at hfn
  rcases hfn with ⟨_, rfl⟩
  exact .op (.int x) (.op (.reg (.field (.Osextshr a s) .R1))
    (.op (.reg (.extend .Xsgn32 b .R1)) (.op (.reg (.addext .Xuns32 b .R2 .R1))
      (.op (.reg (.field (.Ozextshrl b 64) .R2)) (.op (.reg (.low .R0)) .ret)))))

#print axioms Bitfield.sign_shr
#print axioms Field.effect_eq
#print axioms move_extended_plan
#print axioms arith_extended_plan

end LCC.AArch64

namespace LCC.AArch64
open Asmgen Smallstep

private def rounded (x n : Int32) : Mach.code :=
  [.Mop (.Ointconst x) [] .R0, .Mop (.Oshrximm n) [.R0] .R0, .Mreturn]

#guard runMach (rounded (I32.repr (-17)) 2) == some (I32.repr (-4))
#guard runMach (rounded 4 0) == some 4
#guard runMach [.Mop (.Olongconst (I64.repr (-17))) [] .R1, .Mop (.Oshrlximm 2) [.R1] .R0,
  .Mop .Olowlong [.R0] .R0, .Mreturn] == some (I32.repr (-4))

private def roundedProgram (x n : Int32) : Mach.program :=
  ⟨[(.xH, .Gfun (.Internal (int_main (rounded x n) 16)))], [.xH], .xH⟩

example [ExternalCalls] (abi : Archi.AbiKind) (rel : Asm.Relocation)
    (x n : Int32) {tp : Asm.Program} (h : transf_program symbols (roundedProgram x n) = .ok tp) :
    BackwardSimulation (Mach.semantics abi (return_address_offset symbols) (roundedProgram x n))
      (Asm.semantics abi rel tp) := by
  apply calls_backward abi rel h
  apply eligible_defs
  intro id f hfn
  simp [roundedProgram] at hfn
  rcases hfn with ⟨_, rfl⟩
  exact .op (.int x) (.op (.rounded .W n .R0) .ret)

#print axioms rounded_eval
#print axioms rounded_plan

end LCC.AArch64

namespace LCC.AArch64
open Asmgen Asm

#guard eval_testcond .TClt (compare_int init (.Vint 0x80000000) (.Vint 1) Mem.empty) == some true
#guard eval_testcond .TCgt (compare_long init (.Vlong 0x7fffffffffffffff) (.Vlong 0xffffffffffffffff)
  Mem.empty) == some true
#guard eval_testcond (cond_for_float_cmp .Cle)
  (compare_float init (.Vfloat (Float.of_bits 0xfff8000000000001)) (.Vfloat Float.zero)) == some false
#guard eval_testcond (cond_for_float_not_cmp .Cle)
  (compare_float init (.Vfloat (Float.of_bits 0xfff8000000000001)) (.Vfloat Float.zero)) == some true

#print axioms signed64_test
#print axioms unsigned64_test
#print axioms float_test
#print axioms condition_refine
#print axioms condition_plan
#print axioms CondPlan.steps

end LCC.AArch64

namespace LCC.AArch64
open Asmgen Smallstep

private def chooseValue (x y : Int32) : Mach.code :=
  [.Mop (.Ointconst x) [] .R1, .Mop (.Ointconst y) [] .R2,
   .Mop (.Osel (.Ccomp .Clt) .Tint) [.R1,.R2,.R1,.R2] .R0,
   .Mop (.Ocmp (.Ccompimm .Cge 0x12345678)) [.R0] .R0, .Mreturn]

#guard runMach (chooseValue 0x12345678 0x12345679) == some 1
#guard runMach (chooseValue 0x80000000 0x7fffffff) == some 0
#guard runMach [.Mop (.Ofloatconst (Float.of_bits 0x4000000000000000)) [] .F1,
  .Mop (.Ofloatconst Float.zero) [] .F2,
  .Mop (.Osel (.Ccompfzero .Cle) .Tfloat) [.F2,.F1,.F1] .F0,
  .Mop .Ointoffloat [.F0] .R0, .Mreturn] == some 2

private def chooseProgram (x y : Int32) : Mach.program :=
  ⟨[(.xH, .Gfun (.Internal (int_main (chooseValue x y) 16)))], [.xH], .xH⟩

example [ExternalCalls] (abi : Archi.AbiKind) (rel : Asm.Relocation)
    (x y : Int32) {tp : Asm.Program} (h : transf_program symbols (chooseProgram x y) = .ok tp) :
    BackwardSimulation (Mach.semantics abi (return_address_offset symbols) (chooseProgram x y))
      (Asm.semantics abi rel tp) := by
  apply calls_backward abi rel h
  apply eligible_defs
  intro id f hfn
  simp [chooseProgram] at hfn
  rcases hfn with ⟨_, rfl⟩
  exact .op (.int x) (.op (.int y) (.op (.sel _ _ _ _ _) (.op (.cmp _ _) .ret)))

#print axioms cmp_plan
#print axioms select_plan
#print axioms SupportedOp.of_translation
#print axioms SupportedOp.simulate

end LCC.AArch64

namespace LCC.AArch64
open Asmgen Smallstep

private def branchCode (setup : Mach.code) (c : Condition) (args : List Mreg) : Mach.code :=
  setup ++ [.Mcond c args .xH, .Mop (.Ointconst 0) [] .R0, .Mreturn,
    .Mlabel .xH, .Mop (.Ointconst 1) [] .R0, .Mreturn]

#guard runMach (branchCode [.Mop (.Ointconst 0x80000000) [] .R1]
  (.Ccompimm .Clt 0x12345678) [.R1]) == some 1
#guard runMach (branchCode [.Mop (.Ointconst 0xffffffff) [] .R1]
  (.Ccompuimm .Clt 0x12345678) [.R1]) == some 0
#guard runMach (branchCode [.Mop (.Ointconst 0x4000) [] .R1]
  (.Cmasknotzero 0x4000) [.R1]) == some 1
#guard runMach (branchCode [.Mop (.Olongconst 0x8000000000000000) [] .R1]
  (.Cmasklzero 0x8000000000000000) [.R1]) == some 0
#guard runMach (branchCode [.Mop (.Olongconst 0x100000000) [] .R1]
  (.Cmasklzero 0x1234567812345678) [.R1]) == some 1
#guard runMach (branchCode [.Mop (.Ofloatconst (Float.of_bits 0x7ff8000000000001)) [] .F1]
  (.Cnotcompfzero .Cle) [.F1]) == some 1
#guard runMach (branchCode [.Mop (.Oaddrstack 16) [] .R1, .Mop (.Oaddrstack 24) [] .R2]
  (.Ccomplu .Clt) [.R1,.R2]) == some 1

example [ExternalCalls] (abi : Archi.AbiKind) (rel : Asm.Relocation) (syms : Symbols)
    (p : Mach.program) (tp : Asm.Program) (h : transf_program syms p = .ok tp) :
    ForwardSimulation (Mach.semantics abi (return_address_offset syms) p) (Asm.semantics abi rel tp) ∧
    BackwardSimulation (Mach.semantics abi (return_address_offset syms) p) (Asm.semantics abi rel tp) :=
  ⟨transf_program_correct abi rel h, transf_program_backward abi rel h⟩

example (syms : Symbols) (ros : Sum Mreg Ident) (x : Int64) :
    ∃ ra, return_address_offset syms
      (int_main [.Mop (.Olongconst x) [] .R1, .Mcall signature_main ros, .Mreturn] 16)
      [.Mreturn] ra :=
  return_address_exists syms (sg := signature_main) (ros := ros)
    ⟨[.Mop (.Olongconst x) [] .R1], rfl⟩

#print axioms transl_instr_tail
#print axioms return_address_exists
#print axioms branch_plan
#print axioms SupportedCode.of_translation
#print axioms translated_eligible
#print axioms transf_program_correct
#print axioms transf_program_backward

end LCC.AArch64
