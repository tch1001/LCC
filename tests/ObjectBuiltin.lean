/-
  Builtin functions and functions of math.h in the model of the library.
-/
import LCC.Cparser.ObjectTempDriver
import LCC.Cparser.ObjectConsole
import LCC.Cparser.ObjectBuiltin

namespace LCC.Cparser.CSemantics.Objects.BuiltinTests
open Driver.FrontendHook

#print axioms Library.builtins_known
#print axioms exact_builtin

def model : Model := Console.library.math.builtins.model

def source (src : String) : Option C.program := do
  let .ok ast := Parse.parse_string "builtin.c" src | none
  let (initial, gensym) := initialEnvironment
  let .ok ((p, _), _) := Diagnostics.Diag.run
    (StateT.run (Elab.elab_file ast) {initial, gensym}) | none
  return p

def returns (src : String) (r : Int) : Bool :=
  match source src with
  | some p => (Temp.runLinked model 256 p).map (·.1) == some (I32.repr r)
  | none => false

/-- A unit without a value. -/
def stuck (src : String) : Bool :=
  match source src with
  | some p => (Temp.runLinked model 64 p).isNone
  | none => false

-- CompCert's builtin functions.
#guard returns "int main(void){return __builtin_bswap32(0x01000000)==1;}" 1
#guard returns "int main(void){return __builtin_fabs(-2.5)==2.5;}" 1
-- Functions that count zeros.
#guard returns "int main(void){return __builtin_clz(1)*100+__builtin_ctz(8);}" 3103
#guard returns "int main(void){return __builtin_clzll(1)+__builtin_ctzll(1ull<<40);}" 103
#guard stuck "int main(void){return __builtin_clz(0);}"
#guard stuck "int main(void){return __builtin_ctzl(0);}"
-- Functions of math.h.
#guard returns "double fabs(double); int main(void){return fabs(-2.5)==2.5 && fabs(2.5)==2.5;}" 1
#guard returns "float fabsf(float); int main(void){return fabsf(-0.5f)*4;}" 2
#guard returns "double sqrt(double); int main(void){return sqrt(2.0)==1.4142135623730951 && sqrt(49.0)==7.0;}" 1
#guard returns "float sqrtf(float); int main(void){return sqrtf(81.0f);}" 9
#guard stuck "double sqrt(double); int main(void){return sqrt(-1.0)==0;}"
-- With another type it is another function.
#guard stuck "int fabs(int); int main(void){return fabs(-1);}"
-- A unit may define the function itself.
#guard returns "int fabs(int x){return x+1;} int main(void){return fabs(4);}" 5

end LCC.Cparser.CSemantics.Objects.BuiltinTests
