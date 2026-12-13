/-
  Semantic boundary of the actual x86 driver. The core theorem is parametric
  in the compiler oracles. Here they are fixed by the compilation unit and
  flags, including pragma-reserved registers. No correctness of an external
  assembler, debug generator or text renderer is assumed.
-/
import LCC.Driver.Pipeline
import LCC.Driver.Complements

namespace LCC.Pipeline

/-- Specialize the compiler theorem to the real per-unit oracles. The two
    strategy decisions are propositions used only in the simulation proof.
    Classical logic closes them locally without affecting execution. -/
theorem compile_csyntaxTrace_correct [ExternalCalls]
    (p : Csyntax.program) (atoms : Atoms.Table) (opts : Options)
    (declAtom : C2C.AtomTable) (allocatorConfig : IRC.Config)
    {asm : Asm.program}
    (h : (compile_csyntaxTrace p atoms opts declAtom allocatorConfig).outcome = .ok asm) :
    Smallstep.BackwardSimulation (Csem.semantics p) (Asm.semantics asm) := by
  letI : Cstrategy.StrategyDecisions (Csem.globalenv p) :=
    ⟨fun _ _ _ _ => Classical.propDecidable _, fun _ _ _ _ _ _ => Classical.propDecidable _⟩
  letI : CompilerOptions := Clflags.compilerOptions opts.flags
  letI : SimplExpr.FreshIdentOracle := freshIdentOracle atoms
  letI : SelectOp.SymbolRelocationOracle := ⟨symbolIsRelocatable opts declAtom⟩
  letI : Selection.IfConversionHeuristic :=
    Backend.Selectionaux.mkIfConversionHeuristic
      { option_fifconversion := opts.flags.option_fifconversion
        option_Obranchless := opts.flags.option_Obranchless }
  letI : Inlining.InliningOracle :=
    Inliningaux.mkInliningOracle { flags := opts.flags, atoms := declAtom }
  letI : Allocation.RegallocOracle := ⟨Regalloc.regalloc_with_config allocatorConfig⟩
  apply Compiler.transf_c_program_correct p asm
  exact (CompilerTrace.transf_c_program_outcome p).symm.trans h

/-- A client knowing the entire source behavior set consists of a single
    successful exit can use that specification directly on the driver's Asm.
    This statement covers all Asm behaviors, including potential divergence
    and stuck runs. -/
theorem compile_csyntaxTrace_returns [ExternalCalls]
    (p : Csyntax.program) (atoms : Atoms.Table) (opts : Options)
    (declAtom : C2C.AtomTable) (allocatorConfig : IRC.Config)
    {asm : Asm.program} {result : Int32}
    (h : (compile_csyntaxTrace p atoms opts declAtom allocatorConfig).outcome = .ok asm)
    (hspec : ∀ b, ProgramBehaves (Csem.semantics p) b → b = .Terminates E0 result)
    {b : ProgramBehavior} (hb : ProgramBehaves (Asm.semantics asm) b) :
    b = .Terminates E0 result := by
  have safe : ∀ b, ProgramBehaves (Csem.semantics p) b → not_wrong b := by
    intro b hb
    rw [hspec b hb]
    trivial
  exact hspec b (backward_simulation_same_safe_behavior
    (compile_csyntaxTrace_correct p atoms opts declAtom allocatorConfig h) safe hb)

/-- Successful non-debug output exposes both the compiler result fed into
    expansion and the exact expanded program passed to the GNU renderer. -/
theorem finish_csyntax_ok (compiler : Res Asm.program) (atoms : Atoms.Table)
    (opts : Options) (declAtom : C2C.AtomTable) {assembly : String}
    (h : finish_csyntax compiler atoms opts declAtom = .ok assembly) :
    ∃ asm expanded, compiler = .ok asm ∧
      @Asmexpand.expand_program (Clflags.compilerOptions opts.flags)
        (Atoms.Table.toOracle atoms) {} asm = .ok expanded ∧
      PrintAsm.renderProgram (printerConfig (withExpanderAtoms atoms) opts declAtom)
        expanded = assembly := by
  cases compiler with
  | error _ => contradiction
  | ok asm =>
    simp only [finish_csyntax] at h
    split at h
    · contradiction
    next _ expanded hexpand =>
      exact ⟨asm, expanded, rfl, hexpand, Except.ok.inj h⟩

/-- The pure Csyntax-to-string entry point is the one used by the backend
    self-test. Expansion and printing here are exact data-flow facts. The
    semantic simulation ends at the input to expansion. -/
theorem compile_csyntax_ok [ExternalCalls] (p : Csyntax.program)
    (atoms : Atoms.Table) (opts : Options) (declAtom : C2C.AtomTable)
    {assembly : String} (h : compile_csyntax p atoms opts declAtom = .ok assembly) :
    ∃ asm expanded,
      Smallstep.BackwardSimulation (Csem.semantics p) (Asm.semantics asm) ∧
      @Asmexpand.expand_program (Clflags.compilerOptions opts.flags)
        (Atoms.Table.toOracle atoms) {} asm = .ok expanded ∧
      PrintAsm.renderProgram (printerConfig (withExpanderAtoms atoms) opts declAtom)
        expanded = assembly := by
  obtain ⟨asm, expanded, htrace, hexpand, hprint⟩ :=
    finish_csyntax_ok (compile_csyntaxTrace p atoms opts declAtom).outcome atoms
      opts declAtom h
  exact ⟨asm, expanded, compile_csyntaxTrace_correct p atoms opts declAtom
    IRC.defaultConfig htrace, hexpand, hprint⟩

/-- Endpoints of the two assembly emission paths. A witness identifies the
    actual input of the renderer. For debug builds it also carries the
    post-expansion collector and the loaded sources. -/
inductive Rendered (frontend : Cfrontend.C2C.State) (opts : Options) (cwd : String)
    (sources : List (String × String)) (asm : Asm.program) (assembly : String) : Prop
  | plain (disabled : opts.flags.option_g = false) (expanded : Asm.program)
      (expand : @Asmexpand.expand_program (Clflags.compilerOptions opts.flags)
        (Atoms.Table.toOracle frontend.atoms) {} asm = .ok expanded)
      (print : PrintAsm.renderProgram
        (printerConfig (withExpanderAtoms frontend.atoms) opts frontend.decl_atom)
        expanded = assembly)
  | debug (enabled : opts.flags.option_g = true) (expanded : Asmexpand.ExpansionResult)
      (expand : @Asmexpand.expand_programWithDebug (Clflags.compilerOptions opts.flags)
        (Atoms.Table.toOracle frontend.atoms) asm frontend.debugState
        frontend.debugImplementation = .ok expanded)
      (print : Debug.Runtime.renderExpandedProgramWithSources
        (Debug.Runtime.generationConfig opts.flags opts.config cwd frontend.debugState)
        (Debug.Runtime.assemblyConfig frontend (withExpanderAtoms frontend.atoms)
          { asm := printerConfig (withExpanderAtoms frontend.atoms) opts frontend.decl_atom })
        expanded.debugState sources expanded.program = .ok assembly)

/-- In particular no failure of compilation, expansion or debug generation
    can yield an assembly string. -/
theorem finish_translation_ok (compiler : Res Asm.program)
    (frontend : Cfrontend.C2C.State) (opts : Options) (cwd : String)
    (sources : List (String × String)) {assembly : String}
    (h : finish_translation compiler frontend opts cwd sources = .ok assembly) :
    ∃ asm, compiler = .ok asm ∧ Rendered frontend opts cwd sources asm assembly := by
  cases hg : opts.flags.option_g with
  | false =>
    simp only [finish_translation, hg, Bool.not_false, if_true] at h
    obtain ⟨asm, expanded, hasm, hexpand, hprint⟩ :=
      finish_csyntax_ok compiler frontend.atoms opts frontend.decl_atom h
    exact ⟨asm, hasm, .plain hg expanded hexpand hprint⟩
  | true =>
    simp only [finish_translation, hg, Bool.not_true, Bool.false_eq_true,
      if_false, Debug.Runtime.expandAndRenderWithSources] at h
    split at h
    · contradiction
    next _ asm =>
      split at h
      · rename_i _ output hr
        cases h
        split at hr
        · contradiction
        next _ expanded hexpand =>
          split at hr
          · contradiction
          next _ _ hrender =>
            cases hr
            exact ⟨asm, rfl, .debug hg expanded hexpand hrender⟩
      · contradiction
      · contradiction

end LCC.Pipeline
