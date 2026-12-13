import LCC.Driver.PipelineProof
import LCC.Driver.PipelineIOProof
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
