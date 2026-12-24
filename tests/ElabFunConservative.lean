import LCC.Cparser.ElabFunConservative

namespace LCC.Cparser.ElabProof.Functions

#print axioms run_main_ext
#print axioms evalProgram_main
#print axioms Terminates.withoutCalls

/-- A program covered by both source semantics has one value. -/
example {src ss v w} (h : sourceBody src = some ss) (a : Terminates src v)
    (b : Loops.Terminates src w) : v = w :=
  (a.withoutCalls h).unique b

end LCC.Cparser.ElabProof.Functions
