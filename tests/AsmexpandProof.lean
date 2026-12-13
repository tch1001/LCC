import LCC.X86.AsmexpandProof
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
