/-
  LCC — Lean C Compiler
  Alternate x86-64 object formats using the existing SysV compiler, expansion
  and printer. This pure entry point does not invoke a preprocessor or linker.
-/
import LCC.X86.PlatformABI
import LCC.Driver.Pipeline

namespace LCC.X86_64

/-- Host tools and system headers are deliberately unspecified here. The
    object format and relocation mode belong to the assembly producer. -/
def options (sys : System) : Pipeline.Options :=
  let k := (target sys).key
  { config := { arch := k.arch, model := k.model, abi := k.abi, system := k.system,
                isBigEndian := k.isBigEndian, asmSupportsCfi := true,
                picSupported := !win64 sys, elfTarget := platform sys == .ELF } }

theorem printer_agreement (sys : System) (a : Atoms.Table) (decl : C2C.AtomTable) :
    TargetPrinter.platform_of_string (Pipeline.printerConfig a (options sys) decl).system =
      some (platform sys) := (platform_agreement sys).1

theorem reloc_agreement (sys : System) (decl : C2C.AtomTable) :
    Pipeline.symbolIsRelocatable (options sys) decl =
      if platform sys = .ELF then C2C.atom_needs_GOT_access (options sys).flags decl
      else C2C.atom_is_external (options sys).flags decl := by
  cases sys <;> rfl

/-- Retain the pre-expansion program as the semantic handoff. -/
structure Output where
  program : Asm.program
  text : String

/-- This path accepts the three SysV variants. Cygwin requires Win64 register
    assignment and frame layout, and must not enter the SysV allocator. -/
def compileCsyntax (sys : System) (p : Csyntax.program) (atoms : Atoms.Table)
    (decl : C2C.AtomTable) : Except String Output :=
  if win64 sys then .error "Cygwin requires the Win64 calling convention"
  else
    let opts := options sys
    match (Pipeline.compile_csyntaxTrace p atoms opts decl).outcome with
    | .error e => .error (Pipeline.errmsgToString atoms e)
    | .ok asm =>
      match Pipeline.finish_csyntax (.ok asm) atoms opts decl with
      | .error e => .error e
      | .ok txt => .ok ⟨asm, txt⟩

/-- The existing semantic boundary is preserved for the selected SysV
    platform and the actual per-unit frontend, relocation and allocation
    oracles. This statement deliberately stops before expansion. -/
theorem compileCsyntax_correct [ExternalCalls] (sys : System) (p : Csyntax.program)
    (atoms : Atoms.Table) (decl : C2C.AtomTable) (out : Output)
    [Cstrategy.StrategyDecisions (Csem.globalenv p)]
    (h : compileCsyntax sys p atoms decl = .ok out) :
    sys ≠ .cygwin ∧
    Pipeline.compile_csyntax p atoms (options sys) decl = .ok out.text ∧
    Smallstep.BackwardSimulation (Csem.semantics p) (Asm.semantics out.program) := by
  unfold compileCsyntax at h
  split at h <;> try contradiction
  rename_i hw
  dsimp only at h
  split at h <;> try contradiction
  rename_i asm hc
  split at h <;> try contradiction
  rename_i txt ht
  obtain rfl := Except.ok.inj h
  refine ⟨by intro he; subst sys; contradiction, ?_, ?_⟩
  · unfold Pipeline.compile_csyntax
    rw [hc]
    exact ht
  · let opts := options sys
    letI : CompilerOptions := Clflags.compilerOptions opts.flags
    letI : SimplExpr.FreshIdentOracle := Pipeline.freshIdentOracle atoms
    letI : SelectOp.SymbolRelocationOracle := ⟨Pipeline.symbolIsRelocatable opts decl⟩
    letI : Selection.IfConversionHeuristic :=
      Backend.Selectionaux.mkIfConversionHeuristic
        { option_fifconversion := opts.flags.option_fifconversion
          option_Obranchless := opts.flags.option_Obranchless }
    letI : Inlining.InliningOracle := Inliningaux.mkInliningOracle
      { flags := opts.flags, atoms := decl }
    letI : SplitLong.HelperFunctions := (SplitLong.mkHelperFunctions atoms).1
    letI : Allocation.RegallocOracle := ⟨Regalloc.regalloc_with_config IRC.defaultConfig⟩
    change (CompilerTrace.transf_c_program p).outcome = .ok asm at hc
    rw [CompilerTrace.transf_c_program_outcome] at hc
    exact Compiler.transf_c_program_correct p asm hc

end LCC.X86_64
