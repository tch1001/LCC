import LCC.X86.AsmexpandProof
import LCC.X86.AsmexpandProof.ConstantMain
import LCC.X86.AsmexpandProof.Cycle
import LCC.X86.AsmexpandProof.Behavior
import LCC.X86.AsmexpandProof.Spill
import LCC.Driver.PipelineTest

/-! Executable regressions. Only the theorems printed below are proof claims. -/

namespace LCC.AsmexpandProof.Test

open Asm

local instance : CompilerOptions := Clflags.compilerOptions Clflags.defaultFlags
local instance : Asmexpandaux.InternStringOracle := Atoms.Table.toOracle PipelineTest.atoms

def validates (p : Asm.program) (fuel := 100) : Bool :=
  match Asmexpand.expand_program {} p with
  | .error _ => false
  | .ok tp => check fuel p tp

-- Actual LCC-generated Asm for int main(void) { return 42; }.
#guard match PipelineTest.program with
  | .error _ => false
  | .ok c =>
    match (Pipeline.compile_csyntaxTrace c PipelineTest.atoms).outcome with
    | .error _ => false
    | .ok p => validates p

def framed (body : code) : Asm.fundef :=
  .Internal ⟨signature_main,
    [.Pallocframe 24 16 0] ++ body ++ [.Pfreeframe 24 16 0, .Pret]⟩

def nested (n : Int32) : Asm.program :=
  let main := Pos.xH
  let helper := Pos.ofNat 2
  let loop := Pos.ofNat 10
  let done := Pos.ofNat 20
  let callee := framed [
    .Pmovl_ri .RAX n,
    .Plabel loop,
    .Paddl_ri .RAX 1,
    .Pcmpl_ri .RAX 42,
    .Pjcc .Cond_ne loop,
    .Pjmp_l done,
    .Pmovl_ri .RAX 0,
    .Plabel done]
  ⟨[(main, .Gfun (framed [.Pcall_s helper signature_main, .Paddl_ri .RAX 1])),
    (helper, .Gfun callee)], [main], main⟩

#guard validates (nested 37)
#guard !(validates (nested 37) 10)
#guard !(check 100 (nested 37) (nested 37)) -- surviving pseudo-frames
#guard !(validates (nested 43)) -- cycle exceeds fuel
#guard match Asmexpand.expand_program {} (nested 37) with
  | .error _ => false
  | .ok tp => (start tp >>= targetRun tp 100) == some 43

def leaf (n : Int32) : Asm.program :=
  ⟨[(Pos.xH, .Gfun (framed [.Pmovl_ri .RAX n]))], [Pos.xH], Pos.xH⟩

#guard validates (leaf 42)
#guard match Asmexpand.expand_program {} (leaf 43) with
  | .error _ => false
  | .ok tp => !(check 100 (leaf 42) tp)

-- Scanning for a label must count a four-instruction prologue and a
-- two-instruction variadic call, then stop at the first duplicate.
def branchCode : Asm.code :=
  let sg := { signature_main with sig_cc := {cc_default with cc_vararg := some 0} }
  [.Pallocframe 16 8 0, .Pcall_s Pos.xH sg, .Plabel Pos.xH,
   .Pfreeframe 16 8 0, .Pret, .Plabel Pos.xH]

#guard branchCode.all supported
#guard label_pos Pos.xH 0 branchCode == some 3
#guard relocate branchCode 3 == 7
#guard label_pos Pos.xH 0 (translate branchCode) == some 7
#guard match Asmexpand.expand_function {} Pos.xH ⟨signature_main, branchCode⟩ with
  | .ok f => f.fn_code == translate branchCode
  | .error _ => false

def known (body : Asm.code) : Asm.program :=
  ⟨[(Pos.xH, .Gfun (framed body))], [Pos.xH], Pos.xH⟩

def resultIs (body : Asm.code) (n : Int32) : Bool :=
  let p := known body
  match Asmexpand.expand_program {} p with
  | .ok tp => check 20 p tp && (start tp >>= targetRun tp 20) == some n
  | .error _ => false

-- A 24-byte frame has padding above this local slot at target entry.
def spillPair (s : Spill) (setup : Instruction) (finish : Asm.code) (off : Ptrofs := 8) :=
  resultIs ([setup, s.store off, s.load off] ++ finish) 42

#guard spillPair (.dword .RCX .RAX) (.Pmovl_ri .RCX 42) []
#guard spillPair (.qword .RAX .RAX) (.Pmovq_ri .RAX 42) [.Pmovls_rr .RAX]
#guard spillPair (.saveInt .RCX .RAX) (.Pmovl_ri .RCX 42) []
#guard spillPair (.single .XMM1 .XMM0) (.Pmovss_fi .XMM1 (Float32'.of_int 42))
  [.Pcvttss2si_rf .RAX .XMM0]
#guard spillPair (.double .XMM1 .XMM0) (.Pmovsd_fi .XMM1 (Float.of_int 42))
  [.Pcvttsd2si_rf .RAX .XMM0]
#guard spillPair (.saveFloat .XMM1 .XMM0) (.Pmovsd_fi .XMM1 (Float.of_int 42))
  [.Pcvttsd2si_rf .RAX .XMM0]
#guard !(spillPair (.dword .RCX .RAX) (.Pmovl_ri .RCX 42) [] 9)
#guard !(spillPair (.qword .RAX .RAX) (.Pmovq_ri .RAX 42) [.Pmovls_rr .RAX] 16)

#guard resultIs [.Pmovl_ri .RAX 0x1234, Swap.word.pseudo .RAX .RAX] 0x3412
#guard resultIs [.Pmovl_ri .RCX 0x12345678, Swap.dword.pseudo .RCX .RAX] 0x78563412
#guard resultIs [.Pmovl_ri .RAX 0x12345678, Swap.dwordAlias.pseudo .RAX .RAX] 0x78563412
#guard resultIs [.Pmovq_ri .RDX 0x1234567812345678, Swap.qword.pseudo .RDX .RAX,
  .Pmovls_rr .RAX] 0x78563412
#guard resultIs [.Pmovsd_fi .XMM1 (Float.of_int 144),
  SquareRoot.pseudo false .XMM1 .XMM0, .Pcvttsd2si_rf .RAX .XMM0] 12
-- ROLW leaves high bits unchanged. The source operation discards them.
#guard !(validates (known [.Pmovl_ri .RAX 0xabcd1234, Swap.word.pseudo .RAX .RAX]))
-- Reject a familiar name with the wrong signature even if it would expand.
#guard !(validates (known [.Pmovl_ri .RAX 0x1234,
  .Pbuiltin (.EF_builtin "__builtin_bswap" signature_main) [.BA (.IR .RAX)] (.BR (.IR .RAX))]))

def frameResult (body : Asm.code) (n : Int32) : Bool :=
  let f : Asm.Function := ⟨signature_main, [.Pallocframe 112 104 96] ++ body ++
    [.Pfreeframe 112 104 96, .Pret]⟩
  let p : Asm.program := ⟨[(Pos.xH, .Gfun (.Internal f))], [Pos.xH], Pos.xH⟩
  match Asmexpand.expand_program {} p with
  | .ok tp => check 50 p tp && (start tp >>= targetRun tp 50) == some n
  | .error _ => false

def copyInst (sz al : Int) (dst : Ptrofs := 48) : Asm.Instruction :=
  .Pbuiltin (.EF_memcpy sz al) [.BA_addrstack dst, .BA_addrstack 0] .BR_none

open Asmexpand in
#guard frameResult [
  .Pmovl_ri .RAX 0x12345678, .Pmovl_mr (linear_addr .RSP 0) .RAX,
  .Pmovw_mr (linear_addr .RSP 4) .RAX, .Pmovb_mr (linear_addr .RSP 6) .RAX,
  copyInst 7 1, .Pmovzb_rm .RAX (linear_addr .RSP 54)] 0x78

open Asmexpand in
#guard frameResult [
  .Pmovq_ri .RDX 0x123456789abcdef0, .Pmovq_mr (linear_addr .RSP 0) .RDX,
  copyInst 8 8, .Pmovq_rm .RAX (linear_addr .RSP 48), .Pmovls_rr .RAX] 0x9abcdef0

-- 39 bytes uses REP MOVSL, MOVSW, MOVSB in sequence.
open Asmexpand in
#guard frameResult [
  .Pmovl_ri .RAX 91, .Pmovb_mr (linear_addr .RSP 38) .RAX,
  copyInst 39 1, .Pmovzb_rm .RAX (linear_addr .RSP 86)] 91

#guard frameResult [
  .Pmovl_ri .RDX 33,
  .Pbuiltin (.EF_vstore .Mint32) [.BA_addrstack 4, .BA (.IR .RDX)] .BR_none,
  .Pbuiltin (.EF_vload .Mint32) [.BA_addrstack 4] (.BR (.IR .RAX))] 33

#guard !(frameResult [copyInst 8 1 4, .Pmovl_ri .RAX 7] 7) -- overlap
#guard !(frameResult [copyInst 4 8, .Pmovl_ri .RAX 7] 7) -- invalid alignment

open Asmexpand in
#guard frameResult [
  .Pmovl_ri .RAX 42, .Pmovl_mr (linear_addr .RSP 32) .RAX,
  .Pleaq .RSI (linear_addr .RSP 0), .Pleaq .RDI (linear_addr .RSP 48),
  LargeCopy.instruction 9 4, .Pmovl_rm .RAX (linear_addr .RSP 80)] 42

open Asmexpand in
#guard frameResult [
  .Pmovl_ri .RAX 72, .Pmovl_mr (linear_addr .RSP 32) .RAX,
  .Pleaq .RSI (linear_addr .RSP 0), .Pleaq .RDI (linear_addr .RSP 0),
  LargeCopy.instruction 9 4, .Pmovl_rm .RAX (linear_addr .RSP 32)] 72

-- Matching the stack offset on an unrelated block cannot validate a return.
private def wrongBlock : Asm.State :=
  .State (Pregmap.set .PC Vnullptr
    (Pregmap.set (.IR .RAX) (.Vint 42)
      (Pregmap.set (.IR .RSP) (.Vptr Pos.xH (POfs.repr stackSize))
        (Pregmap.init .Vundef)))) Mem.empty

#guard result wrongBlock == some 42
#guard exitResult wrongBlock == none

def validatesCycle (body : Asm.code) (period : Nat) : Bool :=
  let p := known ([.Pmovl_ri .RAX 42, .Plabel Pos.xH] ++ body ++ [.Pjmp_l Pos.xH])
  match Asmexpand.expand_program {} p with
  | .ok tp => Cycle.check ⟨3, period⟩ ⟨6, period⟩ p tp
  | .error _ => false

#guard validatesCycle [] 1
#guard validatesCycle [.Pxorl_ri .RAX 5] 4
#guard !(validatesCycle [.Pxorl_ri .RAX 5] 2) -- same PC but different accumulator
#guard !(validatesCycle [] 0)
#guard !(validatesCycle [.Pmovl_mr (Asmexpand.linear_addr .RSP 8) .RAX] 2)

#print axioms FrameMatch.local_store
#print axioms Spill.translate_pair
#print axioms Spill.simulation
#print axioms deterministic
#print axioms determinate
#print axioms targetRun_sound
#print axioms targetRun_complete
#print axioms check_behaviors
#print axioms Cycle.check_behaviors
#print axioms check_mono
#print axioms check_excludes_cycle
#print axioms behaviors_eq
#print axioms exec_footprint
#print axioms star_footprint
#print axioms stack_invariant
#print axioms balanced_exit
#print axioms Cycle.repeats_sound
#print axioms Cycle.check_sound
#print axioms Cycle.expand_program_correct
#print axioms moves_copy
#print axioms LargeCopy.emitted
#print axioms LargeCopy.simulation
#print axioms argument_sound
#print axioms memoryResult_sound
#print axioms repMovsl_effect
#print axioms sourceStep_sound
#print axioms Swap.emitted
#print axioms Swap.simulation
#print axioms SquareRoot.emitted
#print axioms SquareRoot.simulation
#print axioms constant_main_target
#print axioms constant_main_correct
#print axioms expand_function_exact
#print axioms relocate_tail
#print axioms label_relocate
#print axioms jump_simulation
#print axioms emit_prologue
#print axioms emit_epilogue
#print axioms Straight.steps
#print axioms generated_layout
#print axioms push_correct
#print axioms enter_simulation
#print axioms leave_simulation
#print axioms expand_program_match
#print axioms symbols_preserved
#print axioms init_mem_preserved
#print axioms sourceRun_sound
#print axioms expand_program_correct

end LCC.AsmexpandProof.Test
