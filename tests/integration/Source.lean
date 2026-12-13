import LCC.Driver.Integration.Source

namespace LCC.Integration.Tests

open Cparser

#print axioms capture_iff
#print axioms capture_complete
#print axioms Execution.grammar
#print axioms compileTyped_iff
#print axioms compileTyped_sound
#print axioms compileTyped_behavior
#print axioms compile_iff
#print axioms compile_sound
#print axioms compile_behavior

private def env : Preprocess.Env :=
  { headers := [("\"lib.h\"", "#define INC(x) ((x)+1)\n#define BASE 41\n")] }

private def accepts (source : String) (expected : Int32) : Bool :=
  observe env "main.c" source == some expected &&
    (compile {} 128 env "main.c" source).isSome

private def rejects (body : String) : Bool :=
  (compile {} 128 env "main.c" ("int main(void){" ++ body ++ "}\n")).isNone

#guard accepts "int main(void) { return 42; }\n" 42
#guard accepts "#include \"lib.h\"\nint main(void){return INC(BASE);}\n" 42
#guard accepts "#define N 6\n#if N\nint main(void){ return N * 7; }\n#endif\n" 42
#guard accepts "int main(void){return 1 + -2 * 3;}\n" (I32.repr (-5))
#guard accepts "int main(void){ if (0) return 1/0; return 7; }\n" 7
#guard ! (compile {} 0 env "main.c" "int main(void){ return 42; }\n").isSome
#guard ! (compile {} 128 env "main.c" "#include \"missing.h\"\nint main(void){return 0;}\n").isSome
#guard ! (compile {} 128 env "main.c" "int main(void) { return 42; }").isSome
#guard rejects "return 1 / 0;"
#guard rejects "return 1 << 32;"
#guard rejects "return unknown;"
#guard rejects "return 2u;"
#guard rejects "int x; return x;"
#guard rejects "while (1) {}"
#guard rejects "return ; 123 +"

end LCC.Integration.Tests
