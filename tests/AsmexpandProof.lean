import LCC.X86.AsmexpandProof
import LCC.X86.AsmexpandProof.ConstantMain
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
