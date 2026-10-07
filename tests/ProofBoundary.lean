import LCC.Driver.Complements
import LCC.Driver.CompilerTrace

/-!
  Kernel receipts for the public compiler-correctness boundary.

  `tools/check-proof-boundary.sh` checks this command's complete output, so an
  added axiom or a changed top-level theorem set fails the gate rather than
  merely appearing in build logs.
-/

#print axioms LCC.Compiler.transf_c_program_correct
#print axioms LCC.Compiler.separate_transf_c_program_correct
#print axioms LCC.Complements.transf_c_program_preservation
#print axioms LCC.Complements.transf_c_program_is_refinement
#print axioms LCC.CompilerTrace.transf_c_program_outcome
