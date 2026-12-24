import LCC.ARM.CoreExample
import LCC.ARM.ForwardSimulation
import LCC.ARM.FixupExecution
import LCC.ARM.FixupLocations
import LCC.ARM.ExpandFrameProof
import LCC.ARM.PrintAsmProof
import LCC.ARM.LinearBackend
import LCC.ARM.StackingSlots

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

open Asmgen

def tiny : Mach.Function :=
  ⟨signature_main, [.Mop (.Ointconst 42) [] .R0, .Mreturn], 8, 0, 4⟩

def mainProgram : Mach.Program :=
  ⟨[(.xH, .Gfun (.Internal tiny))], [.xH], .xH⟩

def tiny_ok (cfg : Config) : Bool :=
  match transf_program cfg mainProgram with
  | .ok ⟨[(.xH, .Gfun (.Internal f))], [.xH], .xH⟩ =>
    decide (f.fn_code = [.Pallocframe 8 0, .Pstr .IR14 .IR13 (.SOimm 4),
      .Pcfi_rel_offset 4, .Pmov .IR0 (.SOimm 42), .Pldr .IR14 .IR13 (.SOimm 4),
      .Pfreeframe 8 0, .Pbreg .IR14 signature_main])
  | _ => false

def code? : Res Asm.Code → Option Asm.Code
  | .ok c => some c
  | .error _ => none

#guard tiny_ok v6 && tiny_ok v7m
#guard init_data_size (.Init_addrof .xH 9) = 4
#guard code? (transl_op v6 .Odiv [.R2, .R3] .R1 []) = none
#guard code? (transl_op v6 .Odiv [.R0, .R1] .R0 []) = some [.Psdiv .IR0 .IR0 .IR1]
#guard code? (transl_op v7m .Odiv [.R2, .R3] .R1 []) = some [.Psdiv .IR1 .IR2 .IR3]
#guard code? (transl_op v6 .Ocast8signed [.R2] .R4 []) =
    some [.Pmov .IR4 (.SOlsl .IR2 24), .Pmov .IR4 (.SOasr .IR4 24)]
#guard code? (transl_op v7m .Ocast8signed [.R2] .R4 []) = some [.Psbfx .IR4 .IR2 0 8]
#guard code? (transl_op v7m .Oaddf [.F0, .F2] .F1 []) = some [.Pfaddd .FR1 .FR0 .FR2]
#guard code? (transl_op v7m .Oaddf [.F0, .R2] .F1 []) = none
#guard code? (transl_load v7m .Mfloat64 .Aindexed2 [.R1, .R2] .F0 []) = none
#guard code? (transl_load v7a .Mint32 (.Aindexed (I32.repr (-256))) [.R1] .R2 []) =
    some [.Pldr .IR2 .IR1 (.SOimm (I32.repr (-256)))]
#guard mk_immed_mem_word v7m (I32.repr (-256)) = 0
#guard loadimm v7m .IR4 0x12345678 [] = [.Pmovw .IR4 0x5678, .Pmovt .IR4 0x1234]
#guard loadimm v7m .IR0 0x31313131 [] = [.Pmov .IR0 (.SOimm 0x31313131)]
#guard (loadimm v6 .IR0 0x31313131 []).length = 4
#guard is_immed_arith v7a 0xF000000F && !is_immed_arith v7m 0xF000000F
#guard code? (transl_code v7m tiny [.Mgetparam 12 .Tint .R1, .Mgetparam 16 .Tint .R2] false) =
    some [.Pldr .IR12 .IR13 (.SOimm 0), .Pldr .IR1 .IR12 (.SOimm 12), .Pldr .IR2 .IR12 (.SOimm 16)]

#print axioms Asm.preg_of_injective
#print axioms transl_code'_correct
#print axioms transf_function_inv
#print axioms transf_program_inv
#print axioms decompose_int_add
#print axioms decompose_int_xor

def valid (b : Block) (ofs : Int) := b == .xH && 0 ≤ ofs && ofs < 8
def symbols : Symbols := fun id => some id
def init : Asm.Regset
  | .PC => .Vptr .xH 0
  | .IR .IR1 => .Vptr .xH 4
  | _ => .Vundef

def runData (cfg : Config) (code : Asm.Code) (r : Asm.Preg) :=
  (code.foldlM (fun s i => Asm.exec_data cfg symbols valid i s) init).map (· r)

#guard eval_condition (.Ccompu .Clt) [.Vptr .xH 1, .Vptr .xH 8] valid = some true
#guard eval_condition (.Ccompu .Clt) [.Vptr .xH 1, .Vptr .xH 9] valid = none
#guard eval_operation v6 symbols .Vundef .Odiv [.Vint 0x80000000, .Vint 0xFFFFFFFF] valid = none
#guard eval_operation v6 symbols .Vundef .Omakelong [.Vint 5, .Vint 2] valid =
    some (.Vlong 0x500000002)
#guard runData v6 (loadimm v6 .IR2 0x31415926 []) (.IR .IR2) = some (.Vint 0x31415926)
#guard runData v7m (loadimm v7m .IR2 0x31415926 []) (.IR .IR2) = some (.Vint 0x31415926)
#guard runData v7m (loadimm v7m .IR2 0x31415926 []) .PC = some (.Vptr .xH 2)
#guard runData v7m (addimm v7m .IR1 .IR1 (I32.repr (-5)) []) (.IR .IR1) =
    some (.Vptr .xH 0xFFFFFFFF)
#guard runData v6 (loadimm v6 .IR2 0x31415926 (andimm v6 .IR2 .IR2 0xF0F0F0F0 [])) (.IR .IR2) =
    some (.Vint 0x30405020)
#guard runData v6 [.Psdiv .IR0 .IR0 .IR0] .PC = none

#print axioms eval_shift_stack_operation
#print axioms eval_negate_condition
#print axioms loadimm_correct
#print axioms addimm_correct
#print axioms rsubimm_correct
#print axioms andimm_correct
#print axioms orimm_correct
#print axioms xorimm_correct
#print axioms float_cmp_correct

def execute (cfg : Config) (p : Mach.Program) (fuel : Nat := 128) : Option Int32 := do
  let .ok tp := transf_program cfg p | none
  let s ← Asm.initial_state cfg tp
  Asm.run cfg (Genv.globalenv tp) fuel s

#guard execute v6 mainProgram = some 42
#guard execute v7m mainProgram = some 42
#guard execute v7m mainProgram 6 = none
#guard execute v7m mainProgram 7 = some 42

def word : Globvar Unit := ⟨(), [.Init_int32 0xABCD1234], true, false⟩
def wordPtr : Globvar Unit := ⟨(), [.Init_addrof (Pos.ofNat 2) 0], true, false⟩

def byteProgram : Mach.Program :=
  let f := {tiny with fn_code :=
    [.Mop (.Oaddrsymbol (Pos.ofNat 3) 0) [] .R1, .Mload .Mint32 (.Aindexed 0) [.R1] .R1,
     .Mload .Mint8unsigned (.Aindexed 0) [.R1] .R0, .Mreturn]}
  ⟨[(.xH, .Gfun (.Internal f)), (Pos.ofNat 2, .Gvar word),
     (Pos.ofNat 3, .Gvar wordPtr)], [.xH], .xH⟩

#guard execute v6 byteProgram = some 0x34
#guard execute v7m byteProgram = some 0xAB

def callProgram : Mach.Program :=
  let caller := {tiny with fn_code :=
    [.Mcall signature_main (.inr (Pos.ofNat 2)),
     .Mcond (.Ccompimm .Ceq 42) [.R0] .xH, .Mop (.Ointconst 9) [] .R0,
     .Mlabel .xH, .Mop (.Oaddimm 1) [.R0] .R0, .Mreturn]}
  ⟨[(.xH, .Gfun (.Internal caller)), (Pos.ofNat 2, .Gfun (.Internal tiny))], [.xH], .xH⟩
#guard execute v7r callProgram = some 43
#guard execute v7a callProgram = some 43

def spillProgram : Mach.Program :=
  let f := {tiny with fn_stacksize := 16, fn_code :=
    [.Mop (.Ointconst 0x12345678) [] .R2, .Msetstack .R2 8 .Tany32, .Mgetstack 8 .Tany32 .R0,
     .Mreturn]}
  ⟨[(.xH, .Gfun (.Internal f))], [.xH], .xH⟩
#guard execute v7m spillProgram = some 0x12345678
#guard execute v6 spillProgram = some 0x12345678
#guard (Memory.store v6 .Mint32 (Mem.alloc Mem.empty 0 8).1 .xH 2 Vzero).isNone

#print axioms Memory.load_store_same
#print axioms Memory.load_store_other
#print axioms Asm.run_sound
#print axioms Writes.steps
#print axioms transl_intconst_steps
#print axioms globalenv_preserved
#print axioms symbol_env_preserved
#print axioms init_mem_preserved

def indirectProgram (directTail : Bool) : Mach.Program :=
  let caller := {tiny with fn_code :=
    [.Mop (.Oaddrsymbol (Pos.ofNat 2) 0) [] .R3, .Mcall signature_main (.inl .R3),
     .Mop (.Oaddimm 5) [.R0] .R0, .Mreturn]}
  let callee := {tiny with fn_code :=
    [.Mop (.Oaddrsymbol (Pos.ofNat 3) 0) [] .R4,
     .Mtailcall signature_main (if directTail then .inr (Pos.ofNat 3) else .inl .R4)]}
  ⟨[(.xH, .Gfun (.Internal caller)), (Pos.ofNat 2, .Gfun (.Internal callee)),
    (Pos.ofNat 3, .Gfun (.Internal tiny))], [.xH], .xH⟩

#guard execute v7m (indirectProgram false) = some 47
#guard execute v6 (indirectProgram true) = some 47
#guard !save_lr_preserves_R12 v7m 4096

#print axioms prepare_address
#print axioms match_initial_states
#print axioms match_final_states
#print axioms exec_function_internal
#print axioms exec_Mreturn
#print axioms exec_return
#print axioms AtCode.after_call
#print axioms exec_Mcall
#print axioms exec_Mtailcall

#guard execute v7m (Affine.prog 0xffffffff 0xffffffff) = some 0
#guard execute v6 (Affine.prog 6 6) = some 42
#guard execute v7a (Affine.prog 0x12345678 1) = some 0x2468acf0
#guard execute v7r (Affine.prog 0xFFFFFFFE 5) = some 0xFFFFFFF4

#print axioms CoreOp.correct
#print axioms exec_Mop
#print axioms memory_step
#print axioms core_termination_preserved
#print axioms Affine.compile
#print axioms Affine.core
#print axioms Affine.run_mach
#print axioms Affine.run_asm

def stackParamProgram : Mach.Program :=
  let caller := {tiny with fn_stacksize := 16, fn_code :=
    [.Mop (.Oaddrstack 0) [] .R1, .Mop (.Ointconst 2) [] .R2, .Mop (.Ointconst 21) [] .R3,
     .Mstore .Mint32 (.Aindexed2shift (.Slsl (mk_shift_amount 2))) [.R1,.R2] .R3,
     .Mcall signature_main (.inr (Pos.ofNat 2)), .Mreturn]}
  let callee := {tiny with fn_code :=
    [.Mgetparam 8 .Tint .R2, .Mop (.Ointconst 1) [] .R1,
     .Mgetparam 8 .Tint .R3, .Mop .Oadd [.R2,.R3] .R0, .Mreturn]}
  ⟨[(.xH, .Gfun (.Internal caller)), (Pos.ofNat 2, .Gfun (.Internal callee))], [.xH], .xH⟩

#guard execute v7m stackParamProgram = some 42
#guard execute v6 stackParamProgram = some 42

example : CoreProgram (Genv.globalenv byteProgram) := by
  apply CoreProgram.of_defs
  intro d hd
  simp only [byteProgram, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl|rfl|rfl <;> try exact True.intro
  intro i hi
  simp at hi
  rcases hi with rfl|rfl|rfl|rfl <;> exact True.intro

#print axioms memory_access_ready
#print axioms exec_Mload
#print axioms exec_Mstore
#print axioms exec_Mgetparam
#print axioms exec_Mgetstack
#print axioms exec_Msetstack
#print axioms Extends.store

def jumpProgram (idx : Int32) : Mach.Program :=
  let yes := Pos.ofNat 2
  let done := Pos.ofNat 3
  let f := {tiny with fn_code :=
    [.Mop (.Ointconst idx) [] .R1, .Mjumptable .R1 [.xH,yes], .Mlabel .xH,
     .Mop (.Ointconst 1) [] .R0, .Mgoto done, .Mlabel yes, .Mop (.Ointconst 42) [] .R0,
     .Mlabel done, .Mreturn, .Mlabel yes, .Mop (.Ointconst 0) [] .R0, .Mreturn]}
  ⟨[(.xH, .Gfun (.Internal f))], [.xH], .xH⟩

#guard execute v6 (jumpProgram 0) = some 1
#guard execute v7m (jumpProgram 1) = some 42
#guard execute v7a (jumpProgram 2) = none

#print axioms transl_instr_labels
#print axioms return_address_exists
#print axioms find_label_preserved
#print axioms exec_Mgoto
#print axioms exec_Mjumptable

def condProgram (pre : Mach.Code) (cond : Condition) (args : List Mreg) : Mach.Program :=
  let f := {tiny with fn_code := pre ++ [.Mop (.Ointconst 1) [] .R0,
    .Mcond cond args .xH, .Mop (.Ointconst 0) [] .R0, .Mlabel .xH, .Mreturn]}
  ⟨[(.xH, .Gfun (.Internal f))], [.xH], .xH⟩

#guard execute v6 (condProgram [.Mop (.Ointconst 0x80000000) [] .R1]
    (.Ccompimm .Clt 1) [.R1]) = some 1
#guard execute v7m (condProgram [.Mop (.Ointconst 0x80000000) [] .R1]
    (.Ccompuimm .Clt 1) [.R1]) = some 0
#guard execute v6 (condProgram [.Mop (.Ointconst 0xabcdef12) [] .R1]
    (.Ccompuimm .Ceq 0xabcdef12) [.R1]) = some 1
#guard execute v7a (condProgram [.Mop (.Ointconst 0xFFFFFFFF) [] .R1]
    (.Ccompimm .Ceq 0xFFFFFFFF) [.R1]) = some 1
#guard execute v7m (condProgram [.Mop (.Oaddrstack 4) [] .R1, .Mop (.Oaddrstack 8) [] .R2]
    (.Ccompu .Clt) [.R1,.R2]) = some 1
#guard execute v6 (condProgram [.Mop (.Ofloatconst (Float.of_bits 0x7FF8000000000000)) [] .F1]
    (.Cnotcompfzero .Cle) [.F1]) = some 1

def countdown : Mach.Program :=
  let f := {tiny with fn_code := [.Mop (.Ointconst 8) [] .R0, .Mlabel .xH,
    .Mop (.Oaddimm 0xFFFFFFFF) [.R0] .R0, .Mcond (.Ccompimm .Cgt 0) [.R0] .xH, .Mreturn]}
  ⟨[(.xH, .Gfun (.Internal f))], [.xH], .xH⟩

#guard execute v7m countdown = some 0
#guard execute v6 countdown = some 0

#print axioms signed_flags
#print axioms compare_unsigned_correct
#print axioms transl_cond_correct
#print axioms exec_Mcond_true
#print axioms exec_Mcond_false

def opProgram (ops : Mach.Code) : Mach.Program :=
  let f := {tiny with fn_code := ops ++ [.Mreturn]}
  ⟨[(.xH, .Gfun (.Internal f))], [.xH], .xH⟩

def casts : Mach.Program := opProgram
  [.Mop (.Ointconst 0xF8) [] .R2, .Mop .Ocast8signed [.R2] .R2,
   .Mop (.Oshrximm 2) [.R2] .R0]

#guard execute v6 casts = some 0xFFFFFFFE
#guard execute v7m casts = some 0xFFFFFFFE
#guard execute v6 (opProgram [.Mop (.Ointconst 85) [] .R0,
  .Mop (.Ointconst 2) [] .R1, .Mop .Odiv [.R0,.R1] .R0]) = some 42
#guard execute v7m (opProgram [.Mop (.Ointconst 85) [] .R2,
  .Mop (.Ointconst 2) [] .R3, .Mop .Odivu [.R2,.R3] .R0]) = some 42
#guard execute v7a (opProgram [.Mop (.Ointconst 42) [] .R2,
  .Mop .Osingleofint [.R2] .F2, .Mop .Ointofsingle [.F2] .R0]) = some 42
#guard execute v6 (opProgram [.Mop (.Ointconst 42) [] .R2,
  .Mop (.Ocmp (.Ccompimm .Clt 97)) [.R2] .R3,
  .Mop (.Osel (.Ccompimm .Ceq 1) .Tint) [.R2,.R3,.R3] .R0]) = some 42
#guard execute v7m (opProgram [.Mop (.Ointconst 42) [] .R2,
  .Mop (.Osel (.Ccompimm .Ceq 0) .Tint) [.R2,.R2,.R3] .R0]) = some 42

#print axioms cast_writes
#print axioms shrx_register
#print axioms ExtraOp.correct
#print axioms cmp_correct
#print axioms sel_correct
#print axioms transl_op_cases
#print axioms transl_op_correct

/- Mach undefines R12 on entry. Assembly caches the initial parent SP in
   it. Saving and reloading it therefore exercises a refining store. -/
def refiningStore : Mach.Program :=
  let f := {tiny with fn_stacksize := 16, fn_code :=
    [.Msetstack .R12 8 .Tint, .Mgetstack 8 .Tint .R1,
     .Mop (.Ointconst 42) [] .R0, .Mreturn]}
  ⟨[(.xH, .Gfun (.Internal f))], [.xH], .xH⟩

#guard execute v6 refiningStore = some 42
#guard execute v7m refiningStore = some 42

example : CoreProgram (Genv.globalenv refiningStore) := by
  apply CoreProgram.of_defs
  intro d hd
  simp only [refiningStore, List.mem_singleton] at hd
  subst d
  intro i hi
  simp at hi
  rcases hi with rfl|rfl|rfl|rfl <;> exact True.intro

#print axioms encode_val_lessdef
#print axioms decode_val_lessdef
#print axioms Extends.load
#print axioms Extends.free
#print axioms Extends.alloc
#print axioms core_steps

namespace External

def readWord : ExternalFunction := .EF_external "read_word" signature_main
def trace (n : Int32) : Trace := [.Event_syscall "read_word" [] (.EVint n)]
def read (n : Int32) : ExternalCall :=
  fun ef _ args m tr v m' => ef = readWord ∧ args = [] ∧ tr = trace n ∧ v = Vint n ∧ m' = m

theorem compatible (n : Int32) : ExternalCompatible (read n) := by
  rintro ef se args m tr v m' targs tm ⟨rfl,rfl,rfl,rfl,rfl⟩ ld mem
  cases ld
  exact ⟨Vint n,tm,⟨rfl,rfl,rfl,rfl,rfl⟩,.inr rfl,mem⟩

def source : Mach.Program := ⟨[(.xH, .Gfun (.External readWord))], [.xH], .xH⟩
def target : Asm.Program := ⟨[(.xH, .Gfun (.External readWord))], [.xH], .xH⟩

theorem run (cfg : Config) (n : Int32) :
    ∃ s t, Asm.initial_state cfg target = some s ∧
      Asm.Steps cfg (Genv.globalenv target) (read n) s (trace n) t ∧ Asm.final_state t = some n := by
  obtain ⟨⟨mg,b⟩, alloc⟩ := (show ∃ a, Mem.alloc Mem.empty 0 1 = a from ⟨_,rfl⟩)
  obtain ⟨m, drop⟩ := Mem.range_perm_drop_2 mg b 0 1 .Nonempty
    (fun o h => Mem.perm_alloc_2 _ _ _ _ _ alloc o _ h)
  have init : Genv.init_mem cfg source = some m := by
    simp [Genv.init_mem,source,Genv.alloc_global,alloc,drop]
  let ms := Mach.Regmap.init Vundef
  let ms' := Mach.set_pair (loc_result cfg signature_main) (Vint n) (Mach.undef_caller_save_regs ms)
  have step : Mach.Step cfg (read n) (return_address_offset cfg) (Genv.globalenv source)
      (.Callstate [] .xH ms m) (trace n) (.Returnstate [] ms' m) :=
    .exec_function_external [] .xH ms m (trace n) ms' readWord [] (Vint n) m rfl
      (by unfold Mach.extcall_arguments loc_arguments; split <;> rfl)
      ⟨rfl,rfl,rfl,rfl,rfl⟩ rfl
  exact termination_preserved (p := source) (cfg := cfg) rfl (compatible n)
    (.initial_state_intro .xH m init rfl) (.cons step (.refl _))
    (.final_state_intro ms' m .R0 n rfl rfl)

end External

#print axioms exec_Mbuiltin
#print axioms exec_function_external
#print axioms step_preserved
#print axioms steps_preserved
#print axioms termination_preserved
#print axioms External.run

example (cfg : Config) (x y : Int32) (ext : ExternalCall) :
    Smallstep.ForwardSimulation (Mach.semantics cfg ext (Affine.prog x y))
      (Asm.semantics cfg ext (Affine.target cfg x y)) :=
  internal_program_correct (Affine.compile cfg x y) (Affine.core x y) ext

example (cfg : Config) (n : Int32) :
    Smallstep.ForwardSimulation (Mach.semantics cfg (External.read n) External.source)
      (Asm.semantics cfg (External.read n) External.target) :=
  transf_program_correct rfl (External.compatible n)

#print axioms Adapter.trace_injective
#print axioms Adapter.symbol_lookup
#print axioms internal_progress
#print axioms internal_program_correct
#print axioms transf_program_correct
#print axioms safe_behavior_preserved
#print axioms behavior_improved

open Asmexpand

def mixedPrecision : Signature :=
  ⟨[.Xsingle, .Xfloat, .Xsingle, .Xsingle, .Xfloat], .Xfloat, cc_default⟩

#guard fixup_arguments v7a .outgoing mixedPrecision =
  [.Pfcpy_sf .SR1 .FR2, .Pfcpy_sf .SR4 .FR3, .Pfcpyd .FR3 .FR4]
#guard fixup_arguments v7m .incoming mixedPrecision =
  [.Pfcpyd .FR4 .FR3, .Pfcpy_fs .FR3 .SR4, .Pfcpy_fs .FR2 .SR1]
#guard fixup_arguments v6 .outgoing mixedPrecision =
  [.Pfcpy_if .IR0 .FR0, .Pfcpy_iif .IR2 .IR3 .FR2]
#guard fixup_arguments v7r .incoming mixedPrecision =
  [.Pfcpy_fi .FR0 .IR0, .Pfcpy_fii .FR2 .IR3 .IR2]
#guard fixup_arguments v7m .outgoing
    {mixedPrecision with sig_cc := {cc_default with cc_vararg := some 2}} =
  [.Pfcpy_if .IR0 .FR0, .Pfcpy_iif .IR3 .IR2 .FR2]
#guard fixup_result v7m .outgoing mixedPrecision = []
#guard fixup_result v7r .outgoing mixedPrecision = [.Pfcpy_iif .IR1 .IR0 .FR0]
#guard fixup_result v6 .incoming mixedPrecision = [.Pfcpy_fii .FR0 .IR0 .IR1]
#guard (argumentCopies v7a ⟨List.replicate 17 .Xsingle, .Xvoid, cc_default⟩).length = 8
#guard (runMoves (fun i => BitVec.ofNat 32 i) (fixup_arguments v7a .outgoing mixedPrecision)).map
  (fun f => (f 17, f 20, f 22, f 23)) = some (20, 22, 24, 25)

#print axioms Asmexpand.first_free_single
#print axioms Asmexpand.first_free_double
#print axioms Asmexpand.argument_locations
#print axioms Asmexpand.arguments_correct
#print axioms Asmexpand.results_correct
#print axioms Asmexpand.call_roundtrip

def variadic : Signature :=
  ⟨[.Xint,.Xlong,.Xsingle,.Xfloat], .Xint, {cc_default with cc_vararg := some 4}⟩

#guard nextArg (proj_sig_args variadic) (-4) = 32
#guard code? (vaStart v7m variadic 24 .IR1) =
  some [.Padd .IR14 .IR13 (.SOimm 56),.Pstr .IR14 .IR1 (.SOimm 0)]
#guard code? (vaStart v7m mixedPrecision 24 .IR1) = none
#guard code? (allocate v6 variadic 8 0) =
  some [.Pmov .IR12 (.SOreg .IR13),.Ppush [.IR0,.IR1,.IR2,.IR3],.Pcfi_adjust 16,
    .Psub .IR13 .IR13 (.SOimm 8),.Pcfi_adjust 8,.Pstr .IR12 .IR13 (.SOimm 0)]
#guard code? (release v7m variadic 8 0) = some [.Padd .IR13 .IR13 (.SOimm 24)]
#guard code? (allocate v7a signature_main 4104 4096) =
  some [.Pmov .IR12 (.SOreg .IR13),.Psub .IR13 .IR13 (.SOimm 4),.Ppush [.IR12],
    .Psub .IR13 .IR13 (.SOimm 4096),.Pcfi_adjust 4104]
#guard code? (release v7a signature_main 4104 4096) =
  some [.Padd .IR13 .IR13 (.SOimm 4096),.Pldr .IR13 .IR13 (.SOimm 0)]
#guard code? (allocate v7r signature_main 8 8) = none
#guard code? (vload v7m .Mint64 .IR1 12 (.BR_splitlong (.BR (.IR .IR0)) (.BR (.IR .IR1)))) =
  some [.Pldr .IR0 .IR1 (.SOimm 12),.Pldr .IR1 .IR1 (.SOimm 16)]
#guard code? (vstore v6 .Mint64 .IR1 12 (.BA_splitlong (.BA (.IR .IR0)) (.BA (.IR .IR2)))) =
  some [.Pstr .IR2 .IR1 (.SOimm 12),.Pstr .IR0 .IR1 (.SOimm 16)]
#guard code? (memcpy v6 .xH 12 4 (.BA (.IR .IR0)) (.BA (.IR .IR1))) =
  some [.Pfldd .FR7 .IR1 0,.Pfstd .FR7 .IR0 0,.Pldr .IR14 .IR1 (.SOimm 8),
    .Pstr .IR14 .IR0 (.SOimm 8)]
#guard code? (memcpy v7m .xH 64 4 (.BA (.IR .IR2)) (.BA (.IR .IR3))) =
  some [.Pmov .IR14 (.SOimm 16),.Plabel .xH,.Pldr_p .IR12 .IR3 (.SOimm 4),
    .Psubs .IR14 .IR14 (.SOimm 1),.Pstr_p .IR12 .IR2 (.SOimm 4),.Pbne .xH]
#guard code? (inlineBuiltin v7m signature_main 0 .xH "__builtin_negl"
    [.BA_splitlong (.BA (.IR .IR1)) (.BA (.IR .IR2))]
    (.BR_splitlong (.BR (.IR .IR0)) (.BR (.IR .IR1)))) =
  some [.Prsbs .IR14 .IR2 (.SOimm 0),.Pmvn .IR0 (.SOreg .IR1),.Padc .IR0 .IR0 (.SOimm 0),
    .Pmov .IR1 (.SOreg .IR14)]
#guard code? (inlineBuiltin v7a signature_main 0 .xH "__unknown" [] .BR_none) = none
#guard (fresh [.Plabel .xH,.Pbtbl .IR0 [.xH,.xO (.xO .xH)],.Pb (.xI .xH)]).toNat = 5

def expandedTiny (cfg : Config) : Bool :=
  match transf_program cfg mainProgram >>= expand_program cfg with
  | .ok ⟨[(.xH,.Gfun (.Internal f))],[.xH],.xH⟩ =>
    decide (f.fn_code = [.Pmov .IR12 (.SOreg .IR13),.Psub .IR13 .IR13 (.SOimm 8),
      .Pcfi_adjust 8,.Pstr .IR12 .IR13 (.SOimm 0),.Pstr .IR14 .IR13 (.SOimm 4),
      .Pcfi_rel_offset 4,.Pmov .IR0 (.SOimm 42),.Pldr .IR14 .IR13 (.SOimm 4),
      .Padd .IR13 .IR13 (.SOimm 8),.Pbreg .IR14 signature_main])
  | _ => false
#guard expandedTiny v6 && expandedTiny v7m

#print axioms Asmexpand.fresh_table
#print axioms Asmexpand.expand_program_inv
#print axioms Asmexpand.allocate_correct
#print axioms Asmexpand.release_correct
#print axioms Asmexpand.frame_roundtrip

def emitted (cfg : Config) (names : TargetPrinter.Names) (p : Mach.Program) : Option String :=
  match TargetPrinter.emitMach cfg names p with
  | .ok s => some s
  | .error _ => none

def instructionText (cfg : Config) (i : Asm.Instruction) : Option String :=
  match TargetPrinter.instruction cfg (fun _ => "function") .xH i with
  | .ok s => some s
  | .error _ => none

#guard ((emitted v7m (fun _ => "main") mainProgram).getD "").contains "\t.thumb_func\nmain:\n"
#guard emitted v7a (fun _ => "bad\nname") mainProgram = none
#guard instructionText v6 (.Psdiv .IR0 .IR0 .IR1) = some "\tbl\t__aeabi_idiv\n"
#guard instructionText v6 (.Psdiv .IR1 .IR0 .IR1) = none
#guard instructionText v7m (.Pudiv .IR3 .IR1 .IR2) = some "\tudiv\tr3, r1, r2\n"
#guard instructionText v7r (.Pldr .IR2 .IR13 (.SOimm 0xFFFFFFF8)) = some "\tldr\tr2, [sp, #-8]\n"
#guard instructionText v7m (.Pallocframe 8 0) = none
#guard instructionText v7a (.Pbuiltin (.EF_inline_asm "mov" signature_main []) [] .BR_none) = none
#guard TargetPrinter.words64 true 0x100000003 = "\t.word\t1, 3\n"
#guard TargetPrinter.words64 false 0x100000003 = "\t.word\t3, 1\n"

#print axioms TargetPrinter.inverse_correct
#print axioms TargetPrinter.words64_image
#print axioms TargetPrinter.printProgram_inv
#print axioms TargetPrinter.emitMach_boundary

def lin : Linear.Function :=
  ⟨signature_main, 5, [.Lop (.Ointconst 42) [] .R4,
    .Lsetstack .R4 .Local 0 .Tany32,.Lgetstack .Local 0 .Tany32 .R0,.Lreturn]⟩

def linearProgram : Linear.Program := ⟨[(.xH,.Gfun (.Internal lin))],[.xH],.xH⟩

def linearCode (cfg : Config) (f : Linear.Function) : Option Mach.Code :=
  match Stacking.transf_function cfg f with
  | .ok tf => some tf.fn_code
  | .error _ => none

#guard (Bounds.function_bounds v6 lin).used_callee_save = [.R4]
#guard (Bounds.function_bounds v7a lin).bound_local = 1
#guard (make_env (Bounds.function_bounds v7m lin)).fe_size = 24
#guard linearCode v7m lin = some [.Msetstack .R4 12 .Tany32,.Mop (.Ointconst 42) [] .R4,
  .Msetstack .R4 8 .Tany32,.Mgetstack 8 .Tany32 .R0,.Mgetstack 12 .Tany32 .R4,.Mreturn]
#guard linearCode v7a {lin with fn_stacksize := 0xFFFFFFFF} = none
#guard linearCode v6 {lin with fn_code := [.Lsetstack .R1 .Incoming 0 .Tint]} = none
#guard linearCode v7a {lin with fn_code := [.Lgetstack .Local 1 .Tfloat .F0]} = none
#guard linearCode v6 {lin with fn_code := [.Ltailcall mix (.inr .xH)]} = none
#guard (Bounds.function_bounds v6 {lin with fn_code := [.Lcall mix (.inr .xH)]}).bound_outgoing = 4
#guard (Bounds.function_bounds v7a {lin with fn_code := [.Lcall mix (.inr .xH)]}).bound_outgoing = 1
#guard (match emitLinear v7a (fun _ => "main") linearProgram with
        | .ok text => text.contains "\tstr\tr4, [sp, #12]\n" && text.contains "\tldr\tr4, [sp, #12]\n"
        | .error _ => false)

#print axioms Bounds.function_is_within_bounds
#print axioms Stacking.find_label_body
#print axioms Stacking.header_offsets
#print axioms Stacking.save_correct
#print axioms Stacking.restore_correct
#print axioms Stacking.callee_save_roundtrip
#print axioms Stacking.simplify_load_correct
#print axioms Stacking.simplify_store_correct
#print axioms emitLinear_boundary

def slots : Linear.locset :=
  Locmap.set (.S .Local 0 .Tany64) (Vlong 0x12345678)
    (Locmap.set (.S .Outgoing 0 .Tint) (Vint 42) (Locmap.init Vundef))

#guard slots (.S .Local 0 .Tany64) = Vlong 0x12345678
#guard Locmap.set (.S .Local 1 .Tint) (Vint 9) slots (.S .Local 0 .Tany64) = Vundef
#guard Locmap.set (.S .Local 2 .Tint) (Vint 9) slots (.S .Local 0 .Tany64) = Vlong 0x12345678
#guard LTL.call_regs slots (.S .Incoming 0 .Tint) = Vint 42
#guard LTL.call_regs slots (.S .Local 0 .Tany64) = Vundef
#guard LTL.return_regs slots (Locmap.init Vundef) (.S .Local 0 .Tany64) = Vlong 0x12345678
#guard LTL.return_regs slots (Locmap.init Vundef) (.S .Outgoing 0 .Tint) = Vundef

example (cfg : Config) (ext : ExternalCall) (ge : Linear.genv) (s : List Linear.Stackframe)
    (f : Linear.Function) (sp : Val) (c : Linear.Code) (m : Mem) :
    Linear.Step cfg ext ge
      (.State s f sp (.Lgetstack .Incoming 0 .Tint .R0 :: c) (LTL.call_regs slots) m) []
      (.State s f sp c (Locmap.set (.R .R0) (Vint 42)
        (Locmap.set (.R .R12) Vundef (LTL.call_regs slots))) m) :=
  .exec_Lgetstack _ _ _ _ _ _ _ _ _ _ _ rfl

#print axioms Locmap.gss_typed
#print axioms Stacking.SlotOk.disjoint
#print axioms Stacking.alloc_frame
#print axioms Stacking.SlotMatch.write
#print axioms Stacking.outgoing_to_incoming
#print axioms Stacking.setstack_preserved
#print axioms Stacking.getstack_preserved
#print axioms Stacking.SlotMatch.setres

end LCC.ARM.Tests
