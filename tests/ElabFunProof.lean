import LCC.Cparser.ElabFunComplete
import LCC.Driver.FrontendHook

namespace LCC.Cparser.ElabProof.Functions

#print axioms TypedExpr.eval_eq
#print axioms TypedStmt.preserve
#print axioms TypedFunction.run_eq
#print axioms TypedFuns.calls
#print axioms TypedProgram.eval_eq
#print axioms validate_sound
#print axioms validate_terminates_iff
#print axioms validate_eventually_iff
#print axioms validate_transport
#print axioms checkedElab_sound
#print axioms validate_iff
#print axioms checkedElab_iff
#print axioms checkedElab_terminates_iff

private def parse (path text : String) : IO (List definition) :=
  match Parse.parse_string path text with
  | .ok src => return src
  | .error _ => throw (IO.userError s!"parse failed for {path}")

/-- The program from the real elaborator, without diagnostics or checks. -/
private def elab? (src : List definition) : Option C.program :=
  let (initial, gensym) := Driver.FrontendHook.initialEnvironment
  match Diagnostics.Diag.run (StateT.run (Elab.elab_file src) {initial, gensym}) {} with
  | .ok ((p, _), _) => some p
  | .error _ => none

private def checked (n : Nat) (src : List definition) : Option (C.program × Int32) :=
  let (initial, gensym) := Driver.FrontendHook.initialEnvironment
  checkedElab n src {initial, gensym} {}

private def accept (path text : String) (expected : Int32) : IO Unit := do
  let src ← parse path text
  let some (p, v) := checked 256 src | throw (IO.userError s!"rejected {path}")
  unless v == expected do throw (IO.userError s!"wrong result for {path}: {v}")
  for n in [0, 1, 2, 3, 4, 8, 16, 32, 64, 128] do
    unless evalProgram n src == CSemantics.Calls.runProgram n p do
      throw (IO.userError s!"disagreement for {path} at {n}")
  -- A second tree with other locations is checked against the same program.
  unless validate (← parse "copy.c" ("\n\n" ++ text)) p do
    throw (IO.userError s!"relocated copy of {path} rejected")
  IO.println s!"{path}: {v.toNat}"

private def file (path : String) (expected : Int32) : IO Unit := do
  accept path (← IO.FS.readFile path) expected

#eval file "tests/c/01_return42.c" 42
#eval file "tests/c/02_arith.c" 30
#eval file "tests/c/03_if_while.c" 83
#eval file "tests/c/04_for_break_continue.c" 100
#eval file "tests/c/05_switch.c" 83
#eval file "tests/c/07_args.c" 82
#eval file "tests/c/08_recursion.c" 85

-- Shadowing: a parameter named like another function, a block-local named
-- like a parameter, and a local in main named like a function.
#eval accept "shadow.c" "int f(int x) { return x + 1; }
int g(int f, int x) { int r = f; { int x = 7; r += x; } return r * 10 + x; }
int h(void) { return 3; }
int main(void) { int r = f(1); { int f = 4; r += f; } return g(r, f(h())); }" 134

-- A local of the callee has no value from an earlier activation.
#eval accept "frames.c" "int f(int n) { int s = 0; for (int i = 0; i < n; ++i) { int t = i; s += t; } return s; }
int main(void) { int a = f(5), b = f(4); f(9); return a * 10 + b; }" 106

-- Calls as arguments, in both operands, in a condition and in a loop.
#eval accept "nested.c" "int min(int a, int b) { return a < b ? a : b; }
int gcd(int a, int b) { if (b == 0) return a; return gcd(b, a % b); }
int main(void) { int s = 0; int i = 0;
  while (min(i, 3) < 3) { s -= gcd(min(12, 20), 18) - min(gcd(9, 6), i); i++; }
  do { s += 5; } while (gcd(s, 1) > s); return s; }" 5

#eval accept "switch.c" "int k(int v) { switch (v % 4) { case 0: return 7; case 1: v = v * 2; case 2: v += 1; break; default: v = 0; } return v; }
int main(void) { return k(4) * 1000 + k(5) * 100 + k(6) * 10 + k(7); }" 8170

/-- The real elaborator and checker accept the program, but no budget up
    to 400 gives a value. The typed program has none either. -/
private def undefined (name text : String) : IO Unit := do
  let src ← parse name text
  let some p := elab? src | throw (IO.userError s!"not elaborated: {name}")
  unless validate src p do throw (IO.userError s!"not typed: {name}")
  for n in [8, 40, 400] do
    unless evalProgram n src == none && CSemantics.Calls.runProgram n p == none do
      throw (IO.userError s!"{name} was given a value")
    if (checked n src).isSome then throw (IO.userError s!"accepted {name}")
  IO.println s!"{name}: no value"

#eval undefined "missing-return.c" "int f(int x) { if (x) return 1; } int main(void) { return f(0); }"
#eval undefined "discarded-missing-return.c" "int f(int x) { if (x) return 1; } int main(void) { f(0); return 1; }"
#eval undefined "uninitialized.c" "int f(int x) { int y; if (x) y = 1; return y; } int main(void) { return f(0); }"
#eval undefined "uninitialized-argument.c" "int f(int x) { return 0; } int main(void) { int y; return f(y); }"
#eval undefined "own-initializer.c" "int f(int x) { int y = y; return x; } int main(void) { return f(1); }"
#eval undefined "division.c" "int f(int x) { return 1 / x; } int main(void) { return f(0); }"
#eval undefined "overflowing-division.c" "int f(int x, int y) { return x / y; } int main(void) { return f(-2147483647 - 1, -1); }"
#eval undefined "shift.c" "int f(int x) { return 1 << x; } int main(void) { return f(32); }"
#eval undefined "forever.c" "int f(int x) { return f(x); } int main(void) { return f(1); }"
#eval undefined "loop.c" "int f(int x) { while (x) ; return x; } int main(void) { return f(1); }"

-- The same functions called with other arguments do have values.
#eval accept "return.c" "int f(int x) { if (x) return 1; } int main(void) { return f(2); }" 1
#eval accept "initialized.c" "int f(int x) { int y; if (x) y = 1; return y; } int main(void) { return f(3); }" 1

-- Typed's static check is stricter in one case: it rejects a variable that is
-- read by its own initializer, even in code that is never executed. So the
-- pipeline has to run it as well.
#eval show IO Unit from do
  let text := "int main(void) { if (0) { int y = y; } return 1; }"
  accept "dead-own-initializer.c" text 1
  let some p := elab? (← parse "dead-own-initializer.c" text) | throw (IO.userError "not elaborated")
  if CSemantics.Calls.shape p then throw (IO.userError "shape accepts it now")

/-- No path from this text ends in an accepted translation. The elaborator
    may reject it itself, or leave a program that is not checked. -/
private def reject (name text : String) : IO Unit := do
  let src ← parse name text
  if (checked 400 src).isSome then throw (IO.userError s!"accepted {name}")
  if let some p := elab? src then
    if validate src p then throw (IO.userError s!"typed {name}")
  IO.println s!"{name}: rejected"

#eval reject "too-few.c" "int f(int a, int b) { return a; } int main(void) { return f(1); }"
#eval reject "too-many.c" "int f(int a) { return a; } int main(void) { return f(1, 2); }"
#eval reject "use-before-definition.c" "int main(void) { return f(1); } int f(int a) { return a; }"
#eval reject "call-of-local.c" "int f(int a) { return a; } int main(void) { int f = 1; return f(1); }"
#eval reject "call-of-parameter.c" "int f(int f) { return f(1); } int main(void) { return f(1); }"
#eval reject "redeclared-parameter.c" "int f(int a) { int a = 1; return a; } int main(void) { return f(2); }"
#eval reject "repeated-parameter.c" "int f(int a, int a) { return a; } int main(void) { return f(1, 2); }"
#eval reject "repeated-function.c" "int f(int a) { return a; } int f(int a) { return 2; } int main(void) { return f(1); }"
#eval reject "function-value.c" "int f(int a) { return a; } int main(void) { return f == 0; }"
#eval reject "assigned-function.c" "int f(int a) { return a; } int main(void) { f = 1; return 0; }"
#eval reject "second-main.c" "int main(void) { return 1; } int main(void) { return 2; }"
#eval reject "outer-continue.c" "int f(int a) { continue; return a; } int main(void) { return f(1); }"
#eval reject "undeclared.c" "int f(int a) { return b; } int main(void) { int b = 1; return f(b); }"
#eval reject "void.c" "void f(int a) { } int main(void) { f(1); return 1; }"
#eval reject "unsigned.c" "unsigned f(int a) { return a; } int main(void) { return f(1); }"
#eval reject "old-style.c" "int f(a) int a; { return a; } int main(void) { return f(1); }"

/-- Compare the text with the elaborated tree of an altered text. The two
    must not be accepted as a translation of each other. -/
private def altered (name source other : String) : IO Unit := do
  let src ← parse name source
  let alt ← parse name other
  let some p := elab? src | throw (IO.userError s!"not elaborated: {name}")
  let some q := elab? alt | throw (IO.userError s!"altered text not elaborated: {name}")
  unless validate src p && validate alt q do throw (IO.userError s!"not accepted unaltered: {name}")
  if validate src q || validate alt p then throw (IO.userError s!"alteration accepted: {name}")
  IO.println s!"{name}: alteration rejected"

private def unit (body : String) : String :=
  "int sub(int a, int b) { return a - b; } int dif(int a, int b) { return b - a; }
int main(void) { int x = 5; int y = 3; " ++ body ++ " }"

#eval altered "callee.c" (unit "return sub(x, y);") (unit "return dif(x, y);")
#eval altered "swapped.c" (unit "return sub(x, y);") (unit "return sub(y, x);")
#eval altered "nested-order.c" (unit "return sub(sub(x, y), y);") (unit "return sub(y, sub(x, y));")
#eval altered "constant.c" (unit "return sub(x, 1);") (unit "return sub(x, 2);")
#eval altered "dropped-call.c" (unit "sub(x, y); return 1;") (unit "return 1;")
#eval altered "target.c" (unit "x = sub(x, y); return x;") (unit "y = sub(x, y); return x;")
#eval altered "dead-branch.c" (unit "if (0) return sub(x, y); return 1;") (unit "if (0) return dif(x, y); return 1;")
#eval altered "parameter.c" "int f(int a, int b) { return a; } int main(void) { return f(1, 2); }"
  "int f(int a, int b) { return b; } int main(void) { return f(1, 2); }"
#eval altered "parameter-order.c" "int f(int a, int b) { return a; } int main(void) { return f(1, 2); }"
  "int f(int b, int a) { return a; } int main(void) { return f(1, 2); }"
#eval altered "uncalled.c" "int f(int a) { return a; } int g(int a) { return 1; } int main(void) { return f(1); }"
  "int f(int a) { return a; } int g(int a) { return 2; } int main(void) { return f(1); }"
#eval altered "shadow-target.c" "int f(int a) { { int b = 1; b = 2; } return a; } int main(void) { return f(1); }"
  "int f(int a) { { int b = 1; a = 2; } return a; } int main(void) { return f(1); }"
#eval altered "missing-return.c" "int f(int a) { a = 1; } int main(void) { return f(1); }"
  "int f(int a) { return 1; } int main(void) { return f(1); }"
#eval altered "extra-function.c" "int f(int a) { return a; } int main(void) { return f(1); }"
  "int f(int a) { return a; } int g(int a) { return a; } int main(void) { return f(1); }"

/-- Changes that no source text produces are made in the typed tree. -/
private def tampered (name : String) (change : C.program → C.program) : IO Unit := do
  let src ← parse name (unit "return sub(x, y);")
  let some p := elab? src | throw (IO.userError s!"not elaborated: {name}")
  unless validate src p do throw (IO.userError "not accepted unaltered")
  if validate src (change p) then throw (IO.userError s!"accepted {name}")
  IO.println s!"{name}: rejected"

private def mapFuns (f : C.fundef → C.fundef) : C.program → C.program :=
  List.map fun g => match g with
    | ⟨.Gfundef d, l⟩ => ⟨.Gfundef (f d), l⟩
    | g => g

#eval tampered "one-stamp" (mapFuns fun f => { f with fd_name := { f.fd_name with stamp := 1 } })
#eval tampered "inline" (mapFuns fun f => { f with fd_inline := true })
#eval tampered "static" (mapFuns fun f => { f with fd_storage := .Storage_static })
#eval tampered "variadic" (mapFuns fun f => { f with fd_vararg := true })
#eval tampered "unsigned result" (mapFuns fun f => { f with fd_ret := .TInt .IUInt [] })
#eval tampered "reversed parameters" (mapFuns fun f => { f with fd_params := f.fd_params.reverse })
#eval tampered "dropped parameter" (mapFuns fun f => { f with fd_params := f.fd_params.drop 1 })
#eval tampered "extra local" (mapFuns fun f =>
  { f with fd_locals := [.mk .Storage_auto ⟨"z", 1000⟩ (.TInt .IInt []) none] })
#eval tampered "reversed unit" List.reverse
#eval tampered "dropped function" (List.drop 1)

/-- The value does not depend on the budgets or on the checked tree. -/
example {src₁ src₂ p v w} (a : validate src₁ p = true) (b : validate src₂ p = true)
    (x : Terminates src₁ v) (y : Terminates src₂ w) : v = w :=
  ((validate_termination_transport a b).mp x).unique y

/-- A rejected pair has no derivation. -/
example {src p} (h : validate src p = false) : ¬ TypedProgram src p := by
  simpa [← validate_iff] using h

end LCC.Cparser.ElabProof.Functions
