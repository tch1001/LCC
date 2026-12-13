/-
  Normal returns of the actual IO driver. Values read from the host are
  left arbitrary. No model of filesystem contents is assumed.
-/
import LCC.Driver.PipelineProof

namespace LCC.Pipeline

open Driver (Yields Returns)

/-- Profiled compilation uses the pure per-unit options and oracles. The
    ordinary profiling allocator satisfies the oracle contract internally.
    For an optional replacement the caller must establish the same contract. -/
theorem compile_csyntaxProfile_result (profile : CompilerProfile.Config)
    (program : Csyntax.program) (atoms : Atoms.Table) (opts : Options)
    (declAtom : C2C.AtomTable) (allocatorConfig : IRC.Config)
    (h : ∀ oracle, profile.allocationOracle = some oracle →
      ∀ id f, Yields (oracle id f) (Regalloc.regalloc_with_config allocatorConfig f)) :
    Yields (compile_csyntaxProfile profile program atoms opts declAtom allocatorConfig)
      (compile_csyntaxTrace program atoms opts declAtom allocatorConfig) := by
  letI : CompilerOptions := Clflags.compilerOptions opts.flags
  letI : SimplExpr.FreshIdentOracle := freshIdentOracle atoms
  letI : SelectOp.SymbolRelocationOracle := ⟨symbolIsRelocatable opts declAtom⟩
  letI : Selection.IfConversionHeuristic :=
    Backend.Selectionaux.mkIfConversionHeuristic
      { option_fifconversion := opts.flags.option_fifconversion
        option_Obranchless := opts.flags.option_Obranchless }
  letI : Inlining.InliningOracle :=
    Inliningaux.mkInliningOracle { flags := opts.flags, atoms := declAtom }
  letI : SplitLong.HelperFunctions := (SplitLong.mkHelperFunctions atoms).1
  letI : Allocation.RegallocOracle := ⟨Regalloc.regalloc_with_config allocatorConfig⟩
  let detailed :=
    { profile with
      allocationOracle := profile.allocationOracle.orElse (fun _ =>
        some (fun name function => RegallocProfile.run profile name function allocatorConfig)) }
  have hd : CompilerProfile.OracleAgrees detailed := by
    intro oracle ho id f
    dsimp only [detailed] at ho
    cases he : profile.allocationOracle with
    | none =>
      rw [he] at ho
      cases ho
      exact RegallocProfile.run_result profile id f allocatorConfig
    | some callback =>
      rw [he] at ho
      cases ho
      exact h _ he id f
  exact CompilerProfile.transf_c_program_result detailed hd program

theorem traceAllocation_result (handle : IO.FS.Handle) (config : IRC.Config)
    (id : Ident) (f : RTL.Function) :
    Yields (traceAllocation handle config id f) (Regalloc.regalloc_with_config config f) := by
  unfold traceAllocation
  refine Yields.bind (Yields.pure (Regalloc.regalloc_with_trace f true config)) ?_
  refine Returns.after ?_
  intro _
  refine Returns.after ?_
  intro _
  refine Returns.pure ?_
  exact Regalloc.regalloc_with_trace_result f true config

/-- The baseline for all driver paths, including pragma-specific registers. -/
def translationTrace (s : Session) (tr : Driver.FrontendHook.Translation) :
    CompilerTrace.Run Asm.program :=
  compile_csyntaxTrace tr.csyntax tr.c2cState.atoms s.options tr.c2cState.decl_atom
    (allocatorOptions tr)

/-- All actual choices of `-timings`, `LCC_PROFILE_PASSES` and
    `-dalloctrace` produce exactly the ordinary traced compiler result on
    normal return. This includes all earlier typed events on compiler
    errors. No hypotheses on callbacks or instrumentation remain. -/
theorem compileTranslation_result (s : Session) (name : String)
    (tr : Driver.FrontendHook.Translation) :
    Yields (compileTranslation s name tr) (translationTrace s tr) := by
  unfold compileTranslation translationTrace
  split
  · unfold IO.FS.withFile
    refine Returns.after ?_
    intro handle
    refine compile_csyntaxProfile_result _ _ _ _ _ _ ?_
    intro oracle h id f
    cases h
    exact traceAllocation_result handle _ id f
  · split
    · refine compile_csyntaxProfile_result _ _ _ _ _ _ ?_
      intro oracle h
      contradiction
    · exact Yields.pure _

/-- Compiler correctness at the actual command-line selection point. -/
theorem compileTranslation_correct [ExternalCalls] (s : Session) (name : String)
    (tr : Driver.FrontendHook.Translation) :
    Returns (compileTranslation s name tr) (fun trace =>
      ∀ asm, trace.outcome = .ok asm →
        Smallstep.BackwardSimulation (Csem.semantics tr.csyntax) (Asm.semantics asm)) := by
  refine Returns.mono (compileTranslation_result s name tr) ?_
  rintro _ rfl asm h
  exact compile_csyntaxTrace_correct tr.csyntax tr.c2cState.atoms s.options
    tr.c2cState.decl_atom (allocatorOptions tr) h

/-- Even mixed compiler/dump failures keep the precise compiler result. -/
theorem writeRun_preserves (write : CompilerTraceIO.WriteFile)
    (config : CompilerTrace.RenderConfig) (trace : CompilerTrace.Run α) :
    Returns (CompilerTraceIO.writeRunWith write config trace)
      (fun result => result.compiler = trace.outcome) := by
  unfold CompilerTraceIO.writeRunWith
  refine Returns.after ?_
  intro _
  exact Returns.pure rfl

end LCC.Pipeline
