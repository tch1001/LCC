import LCC.Cparser.ElabLoopMonotone

namespace LCC.Cparser.ElabProof.Loops.MonotoneTests

#print axioms run_mono
#print axioms runBlock_mono
#print axioms evalProgram_mono
#print axioms evalProgram_unique

example {n m src v} (finite : evalProgram n src = some v)
    (failed : evalProgram m src = none) : m < n := by
  apply Nat.lt_of_not_le
  intro h
  have also := evalProgram_mono finite h
  rw [failed] at also
  contradiction

end LCC.Cparser.ElabProof.Loops.MonotoneTests
