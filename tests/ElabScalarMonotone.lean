import LCC.Cparser.ElabScalarProof
import LCC.Cparser.Parse

namespace LCC.Cparser.ElabProof.Scalars

#print axioms evalProgram_mono
#print axioms Returns.unique
#print axioms returns_iff
#print axioms validate_returns_iff
#print axioms validate_transport

private def source (text : String) : Option (List definition) := (Parse.parse_string "a.c" text).toOption
private def at_ (n : Nat) (text : String) : Option Int32 := do evalProgram n (← source text)

-- One unit for the call of f and one for each test of its loop.
private def sum := "int f(int n) { int s = 0; while (n) s += n--; return s; } int main(void) { return f(4); }"
#guard at_ 5 sum == none
#guard at_ 6 sum == some 10
#guard at_ 60 sum == some 10
-- Nesting of statements and expressions is free.
#guard at_ 0 "int main(void) { { { if (1) { { return ((1 + 2) * (3 + 4)); } } } } }" == some 21
#guard at_ 0 "int main(void) { goto l; l: return 1; }" == none
#guard at_ 1 "int main(void) { goto l; l: return 1; }" == some 1

end LCC.Cparser.ElabProof.Scalars
