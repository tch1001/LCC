import LCC.Driver.Integration.CallTyped

namespace LCC.Integration.CallTypedTests

open Cfrontend.C2CProof.Calls (callProgram)

/-- All static checks from Elab to the expanded program, the typed result
    of the elaborated unit, and an independent run of the machine. -/
private def returns (text : String) (steps := 1024) (budget := 8192)
    (opts : Pipeline.Options := {}) : Option Int32 := do
  let c ← capture opts "calls.c" text
  let q ← compileCallUnit opts "calls.c" c budget
  let r ← Cparser.CSemantics.Calls.runProgram steps c.typed
  let s ← AsmexpandProof.start q
  let actual ← AsmexpandProof.targetRun q budget s
  guard (actual == r)
  return r

/-- The unit passes every static check and compiles, but it has no typed
    result. This separates undefined behaviour from unsupported syntax. -/
private def undefined (text : String) (steps := 64) : Bool := Option.isSome do
  let c ← capture {} "calls.c" text
  guard (callPasses {} "calls.c" c && callProgram c.tr.cAst)
  guard (Cparser.CSemantics.Calls.runProgram steps c.typed).isNone
  guard (Cparser.CSemantics.Calls.runProgram steps c.tr.cAst).isNone

/-- Accepted by the compiler, outside the unit language. -/
private def unsupported (text : String) : Bool := Option.isSome do
  let c ← capture {} "calls.c" text
  guard !(callProgram c.tr.cAst)

/-! The unchanged corpus files. 08 needs more machine steps and is in
    CallRecursion.lean. -/

#guard returns (include_str "../c/01_return42.c") == some 42
#guard returns (include_str "../c/02_arith.c") == some 30
#guard returns (include_str "../c/03_if_while.c") == some 83
#guard returns (include_str "../c/04_for_break_continue.c") == some 100
#guard returns (include_str "../c/05_switch.c") == some 83
#guard returns (include_str "../c/07_args.c") == some 82

/-! Calls in all expression positions: both operands, arguments, tests,
    initializers, compound assignment, short circuits and conditionals. -/

private def positions := "
int one(void) { return 1; }
int id(int x) { return x; }
int sub(int a, int b) { return a - b; }
int up(int x) { x += one(); return x; }
int main(void) {
  int a = sub(id(9), id(4)) * sub(up(3), one());
  a += id(a) - sub(2, 5);
  if (one() && !id(0) || id(1 / id(1))) a++;
  while (id(a) > 20) a -= up(2);
  do a = id(a) + 1; while (sub(a, 22) < 0);
  for (int i = id(0); sub(i, 3); i = up(i)) a += i ? id(i) : one();
  switch (sub(a, 20)) { case 5: a = 100; case 6: a += id(7); break; default: a = -a; }
  one();
  return a;
}"
#guard (returns positions).isSome

/-- Functions that change their own parameters, and activations of one
    function that wait for another one of the same function. -/
private def activations := "
int gcd(int a, int b) { int t = b; if (!b) return a; b = a % b; a = t; return gcd(a, b); }
int depth(int n) { int k = n; if (n > 0) k = depth(n - 1) + n; return k + n - k; }
int main(void) { return gcd(1071, 462) + depth(9); }"
#guard returns activations == some 30

/-! Undefined behaviour anywhere in a run leaves the unit without a result. -/

#guard undefined "int f(int x) { return 7 / x; } int main(void) { return f(0); }"
#guard undefined "int f(int x) { return x % -1; } int main(void) { return f(-2147483647 - 1); }"
#guard undefined "int f(int x) { return 1 << x; } int main(void) { return f(32); }"
#guard undefined "int f(int x) { return 1 >> x; } int main(void) { return f(-1); }"
#guard undefined "int f(void) { int x; return x; } int main(void) { return f(); }"
#guard undefined "int id(int x) { return x; } int main(void) { int x; return id(x) - x; }"
#guard undefined "int f(int x) { if (x) return 1; } int main(void) { return f(0); }"
#guard undefined "int f(int x) { return f(x); } int main(void) { return f(0); }"
#guard undefined "int f(int x) { return x ? 0 : 1 / x; } int main(void) { return 1 + 0 * f(0); }"
-- The operand which is not needed has no effect on the result.
#guard returns "int f(int x) { return 1 / x; } int main(void) { return 0 && f(0); }" == some 0
-- Main alone has an implicit result, a value is not required of others.
#guard returns "int f(int x) { if (x) return 1; } int main(void) { f(1); }" == some 0

/-! Exhausted budgets, other options and other languages. -/

#guard (returns activations 4).isNone
#guard (returns activations 1024 64).isNone
#guard (returns activations 1024 8192 {flags := {option_g := true}}).isNone
#guard (returns activations 1024 8192 {flags := {main_function_name := "start"}}).isNone
#guard unsupported "int f(int x); int f(int x) { return x; } int main(void) { return f(0); }"
#guard unsupported "int g; int main(void) { return g; }"
#guard unsupported "long long f(void) { return 1; } int main(void) { return f(); }"
#guard unsupported "int f(int *p) { return *p; } int main(void) { int x = 1; return f(&x); }"
#guard unsupported "int f(int x) { return x; } int main(void) { int (*p)(int) = f; return p(1); }"
#guard unsupported "int printf(const char *, ...); int main(void) { printf(\"\"); return 0; }"

#print axioms Execution.call_installed
#print axioms Execution.call_asm
#print axioms Execution.call_expanded
#print axioms compileCalls_sound
#print axioms compileCallUnit_result
#print axioms compileCallUnit_behaviors
#print axioms CallResult.behaviors
#print axioms CallResult.runs
#print axioms compileCalls_unique

end LCC.Integration.CallTypedTests
