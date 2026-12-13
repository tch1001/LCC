import LCC.X86.ScalarSource

namespace LCC.X86.ScalarSource.Tests

def rejected (t : Target) (s : String) : Bool :=
  match compile t "test.i" s with
  | .error _ => true
  | .ok _ => false

#guard rejected (.x86_32 .linux) "int f(void){return sizeof(long);}"
#guard rejected (.x86_32 .linux) "long f(long x){return x;}"
#guard rejected (.x86_32 .linux) "int *f(int *p){return p;}"
#guard rejected (.x86_32 .linux) "int f(int x){return *(&x);}"
#guard rejected (.x86_32 .linux) "unsigned f(void){return 2147483648;}"
#guard rejected (.x86_32 .linux) "static int f(void){return 1;}"
#guard rejected (.x86_32 .linux) "int f(void){return 1;} int g(int x){return x/2;}"
#guard rejected (.x86_32 .bsd) "int x; int f(void){return 1;}"
#guard rejected (.x86_64 .cygwin) "int f(int x,...){return x;}"
#guard rejected .rv64 "int f(void){return 1;}"
#guard !(rejected (.x86_32 .linux) "int main(void){return 42;}")
#guard !(rejected (.x86_64 .cygwin) "unsigned f(void){return 4294967295u;}")

#guard rejected (.x86_32 .linux) "int f(int x){return (long)x;}"
#guard rejected (.x86_32 .linux) "int f(int x){return (int)(int*)x;}"
#guard rejected (.x86_32 .linux) "int f(double x){return (int)x;}"
#guard rejected (.x86_32 .linux) "int f(int x){return ++x;}"
#guard !(rejected (.x86_32 .linux) "float f(double x) { return (float)x; }")

#guard !(rejected (.x86_32 .bsd) "long long f(long long x, int y){return x-y;}")
#guard !(rejected (.x86_32 .bsd) "long long f(long long x, long long y){return x*y;}")
#guard rejected (.x86_32 .bsd) "long long f(long long x, long long y){return x/y;}"
#guard (X86_32.step { stack := [] } .adcZeroD).isNone
#guard (X86_32.step { stack := [] } .adcD).isNone
#guard (X86_32.step { stack := [] } .sbbD).isNone
#guard (X86_32.exec [.arith .addl, .sub8, .adcD] { stack := [], ax := 0xffffffff, cx := 1 }).isNone
#guard !(rejected (.x86_32 .linux) "int comp(int x, int y){return x < y;}")
#guard !(rejected (.x86_64 .cygwin) "int comp(unsigned x, unsigned y){return x >= y;}")
#guard rejected (.x86_32 .linux) "int comp(double x, double y){return x < y;}"
#guard (X86_32.step { stack := [] } (.setcc .Cond_e)).isNone
#guard (X86_32.exec [.cmpl, .sub8, .setcc .Cond_e] { stack := [] }).isNone
#print axioms X86_32.signed_flags
#print axioms X86_32.unsigned_flags
#print axioms X86_32.decompose_product
#print axioms X86_32.binary_correct
#print axioms X86_32.convert_correct
#print axioms X86_32.lower_correct
#print axioms ScalarLeaf.recover_call
#print axioms ScalarLeaf.ia32_correct
#print axioms ScalarLeaf.win64_correct
#print axioms toCminor_correct
#print axioms emitDefs_coverage
#print axioms emit_ia32
#print axioms emit_win64

def targets : List Target :=
  [.x86_32 .linux, .x86_32 .bsd, .x86_64 .linux, .x86_64 .bsd, .x86_64 .macos, .x86_64 .cygwin]

def run (dir : String) : IO Unit := do
  let source ← IO.FS.readFile (dir ++ "/unit.i")
  for t in targets do
    match compile t "unit.i" source with
    | .ok text => IO.FS.writeFile (dir ++ "/" ++ t.name ++ ".s") text
    | .error msg => throw (IO.userError (t.name ++ " " ++ msg))

end LCC.X86.ScalarSource.Tests

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected a directory")
  LCC.X86.ScalarSource.Tests.run dir
