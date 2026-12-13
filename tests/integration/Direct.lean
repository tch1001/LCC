import LCC.Driver.Integration.Direct
import LCC.Driver.Integration.Frontend
import LCC.Driver.Integration.SysV
open LCC LCC.Integration

#print axioms frontend_success
#print axioms frontend_from_grammar
#print axioms Execution.passes_sound
#print axioms Execution.direct_elab
#print axioms Execution.local_conversion
#print axioms local_compilation
#print axioms direct_compilation
#print axioms prepareByPass_refines
#print axioms prepareByPass_sound
#print axioms compileSysV_sound

private def program (body : String) := "#define K 40\nint main(void) {" ++ body ++ "}\n"
private def test (body : String) (direct : Bool) (flags : Clflags := {}) : Bool :=
  match prepareByPass {flags} 1024 {} "test.c" (program body) with
  | some o => o.result == 42 && Cparser.ElabProof.direct o.trees.parsed == direct
  | _ => false

#guard test "return K+2;" true
#guard test "if (0) return 9; else {return K+2;}" true
#guard test "int x = K; x = x+2; return x;" false
#guard test "int a = 7; {int a = 4; a++;} a *= 6; return a;" false
#guard test "int x = 6; x*=7; ++x; x--; return x;" false
  {option_fpacked_structs := true, option_fstruct_passing := true}
#guard (prepareByPass {} 1024 {} "test.c" (program "return 1 / 0;")).isNone
#guard (prepareByPass {} 1024 {} "test.c" (program "int a; return a;")).isNone
#guard (prepareByPass {} 1024 {} "test.c" (program "while (1) {}")).isNone
#guard (prepareByPass {} 0 {} "test.c" (program "return 42;")).isNone

private def sysTest (sys : X86_64.System) : Bool :=
  match compileSysV sys 1024 {} "a.c" (program "int a=K; a+=2; return a;") with
  | some o => o.result == 42 && !(o.assembly (X86_64.options sys)).isEmpty
  | _ => false

#guard sysTest .linux
#guard sysTest .bsd
#guard sysTest .macos
#guard !sysTest .cygwin

private def preflight (body : String) :=
  match Cparser.Parse.parse_preprocessed_text "direct.i" ("int main(void){" ++ body ++ "}") with
  | .ok ast => Cparser.ElabProof.direct ast && ready {} "direct.i" ast &&
    (Cparser.ElabProof.evalProgram ast).isSome
  | _ => false

#guard preflight "if (1) return 2; return 1/0;"
#guard preflight "return 40+2;"
#guard !preflight "int x=10; return x;"
#guard !preflight "return 1/0;"
