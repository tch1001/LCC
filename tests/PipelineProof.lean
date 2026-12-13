import LCC.Driver.PipelineProof
import LCC.Driver.PipelineIOProof
import LCC.Driver.CompileFileProof
import LCC.Driver.RunPlanProof
import LCC.Driver.ToolProof
import LCC.Driver.FrontendHookProof

#print axioms LCC.Driver.FrontendHook.run_decompose
#print axioms LCC.Pipeline.compile_csyntaxTrace_correct
#print axioms LCC.Pipeline.compile_csyntaxTrace_returns
#print axioms LCC.Pipeline.compile_csyntax_ok
#print axioms LCC.Pipeline.finish_translation_ok
#print axioms LCC.Regalloc.regalloc_with_config_eq
#print axioms LCC.Regalloc.regalloc_with_trace_result
#print axioms LCC.RegallocProfile.run_result
#print axioms LCC.CompilerProfile.transf_c_program_result
#print axioms LCC.Pipeline.compile_csyntaxProfile_result
#print axioms LCC.Pipeline.compileTranslation_result
#print axioms LCC.Pipeline.compileTranslation_correct
#print axioms LCC.Pipeline.writeRun_preserves
#print axioms LCC.Pipeline.timeIO_returns
#print axioms LCC.Pipeline.parse_c_file_result
#print axioms LCC.Pipeline.compileCFile_correct
#print axioms LCC.Pipeline.compileCFile_plain
#print axioms LCC.Driver.compilation_plan_sources
#print axioms LCC.Pipeline.runPlan_actions
#print axioms LCC.Pipeline.runPlan_compiles
#print axioms LCC.Pipeline.planned_compilation_correct
#print axioms LCC.Driveraux.command_exit
#print axioms LCC.Pipeline.preprocess_exit
#print axioms LCC.Pipeline.assemble_exit
#print axioms LCC.Pipeline.link_exit
#print axioms LCC.Pipeline.ActionsRun.receipt
#print axioms LCC.Responsefile.parseGNU_quoted
#print axioms LCC.Driveraux.responseFileContents_gnu

-- Keep the two upstream limitations visible. Quoting is unchanged.
#guard LCC.Responsefile.parseGNU
  (LCC.Driveraux.responseFileContents .Gnu ["cc", "", "two words"]) == ["two words"]
#guard LCC.Responsefile.parseGNU
  (LCC.Driveraux.responseFileContents .Gnu
    ["cc", String.ofList ['a', Char.ofNat 12, 'b']]) == ["a", "b"]
