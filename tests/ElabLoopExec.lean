import LCC.Cparser.ElabLoopExec
import LCC.Cparser.ElabLoopGroups

namespace LCC.Cparser.ElabProof.Loops

#print axioms runBlock_expand
#print axioms run_forDecl
#print axioms evalProgram_body

/-- Neither the test nor the increment can block an unconditional break
    from entering the next statement of an infinite for loop. -/
example (ρ : SourceStore) (l : loc) (incr : Option expression) :
    Exec ρ (.FOR none none incr (.BREAK l) l) (.normal ρ) :=
  .forExit (i := none) rfl rfl .breakLoop .broken

/-- A continue in a do loop still needs its test. -/
example {ρ c} (stop : test ρ c = some false) (l : loc) :
    Exec ρ (.DOWHILE c (.CONTINUE l) l) (.normal ρ) :=
  .doFalse .continueLoop .continued stop

end LCC.Cparser.ElabProof.Loops
