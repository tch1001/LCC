import LCC.Driver.Integration.Scalar

open LCC LCC.Integration

#print axioms Scalar.sound
#print axioms Scalar.ia32
#print axioms Scalar.win64

private def good := "#define BASE 40\nint main(void) { return BASE + 2; }\n"
private def accepts (t : Target) (source : String) :=
  match Scalar.compile t {} "main.c" source with
  | some asm => !asm.isEmpty
  | none => false

#guard accepts (.x86_32 .linux) good
#guard accepts (.x86_32 .bsd) good
#guard accepts (.x86_64 .cygwin) good
#guard !accepts (.x86_64 .linux) good
#guard !accepts .rv32 good
#guard !accepts (.x86_32 .linux) "int main(void){return 1/0;}\n"
#guard !accepts (.x86_64 .cygwin) "int main(void){return 1u;}\n"
