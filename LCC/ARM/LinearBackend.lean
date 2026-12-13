/- Entry to the ARM backend at register-allocated Linear functions. -/
import LCC.ARM.Stackingproof
import LCC.ARM.PrintAsmProof

namespace LCC.ARM

def emitLinear (cfg : Config) (names : TargetPrinter.Names) (p : Linear.Program) : Res String := do
  let mach ← Stacking.transf_program cfg p
  TargetPrinter.emitMach cfg names mach

/-- Pin down all three intermediate programs. The semantic theorem is
    specifically the Mach to pre-expansion assembly part of the pipeline. -/
theorem emitLinear_boundary {cfg : Config} {names : TargetPrinter.Names}
    {p : Linear.Program} {text : String} (h : emitLinear cfg names p = .ok text)
    {ext : ExternalCall} (compat : Asmgen.ExternalCompatible ext) :
    ∃ mach asm expanded,
      Stacking.transf_program cfg p = .ok mach ∧
      Asmgen.transf_program cfg mach = .ok asm ∧
      Smallstep.ForwardSimulation (Mach.semantics cfg ext mach) (Asm.semantics cfg ext asm) ∧
      Asmexpand.expand_program cfg asm = .ok expanded ∧
      expanded.prog_main = p.prog_main ∧ expanded.prog_public = p.prog_public ∧
      TargetPrinter.printProgram cfg names expanded = .ok text := by
  unfold emitLinear at h
  obtain ⟨mach,hm,he⟩ := Res.bind_inversion h
  obtain ⟨asm,expanded,sim,ha,hx,main,pub,ht⟩ := TargetPrinter.emitMach_boundary he compat
  refine ⟨mach,asm,expanded,hm,ha,sim,hx,?_,?_,ht⟩
  all_goals
    unfold Stacking.transf_program at hm
    obtain ⟨gl,_,e⟩ := Res.bind_inversion hm
    cases e
  · exact main
  · exact pub

end LCC.ARM
