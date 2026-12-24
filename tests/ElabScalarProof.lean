import LCC.Cparser.ElabScalarComplete
import LCC.Cparser.ScalarShape
import LCC.Driver.FrontendHook

namespace LCC.Cparser.ElabProof.Scalars

#print axioms TypedExpr.sim
#print axioms TypedStmt.run
#print axioms TypedStmt.resume
#print axioms TypedFunction.run_eq
#print axioms calls_eq
#print axioms TypedProgram.eval_eq
#print axioms validate_sound
#print axioms validate_iff

private def parse (path text : String) : IO (List definition) :=
  match Parse.parse_string path text with
  | .ok src => return src
  | .error _ => throw (IO.userError s!"parse failed for {path}")

/-- The program from the real elaborator, and whether it reported errors. -/
private def elab? (src : List definition) : Option (C.program × Bool) :=
  let (initial, gensym) := Driver.FrontendHook.initialEnvironment
  match Diagnostics.Diag.run (StateT.run (Elab.elab_file src) {initial, gensym}) {} with
  | .ok ((p, _), ds) => some (p, !(Diagnostics.Diag.run Diagnostics.check_errors ds).isOk)
  | .error _ => none

private def elaborate (name : String) (src : List definition) : IO C.program :=
  match elab? src with
  | some (p, false) => return p
  | _ => throw (IO.userError s!"not elaborated: {name}")

/-- The unchanged text through the real parser and elaborator. The expected
    value is the one gcc gives for the same text. -/
private def accept (path text : String) (expected : Int) (fuel := 256) : IO Unit := do
  let src ← parse path text
  let p ← elaborate path src
  unless validate src p do throw (IO.userError s!"rejected {path}")
  unless CSemantics.Scalars.shape p do throw (IO.userError s!"shape rejects {path}")
  for n in [0, 1, 2, 3, 5, 9, 17, fuel] do
    unless evalProgram n src == CSemantics.Scalars.runProgram n p do
      throw (IO.userError s!"disagreement for {path} at {n}")
  let some v := evalProgram fuel src | throw (IO.userError s!"no value for {path}")
  unless v.toInt == expected do throw (IO.userError s!"wrong result for {path}: {v.toInt}")
  -- A second tree with other locations is checked against the same program.
  unless validate (← parse "copy.c" ("\n\n" ++ text)) p do
    throw (IO.userError s!"relocated copy of {path} rejected")
  IO.println s!"{path}: {v.toInt}"

private def file (path : String) (expected : Int) : IO Unit := do
  accept path (← IO.FS.readFile path) expected

#eval file "tests/c/01_return42.c" 42
#eval file "tests/c/02_arith.c" 30
#eval file "tests/c/03_if_while.c" 83
#eval file "tests/c/04_for_break_continue.c" 100
#eval file "tests/c/05_switch.c" 83
#eval file "tests/c/06_goto.c" 85
#eval file "tests/c/07_args.c" 82
#eval file "tests/c/08_recursion.c" 85
#eval file "tests/c/16_longlong.c" 34
#eval file "tests/c/17_unsigned.c" 84
#eval file "tests/c/32_shift_promote.c" 71
#eval file "tests/c/34_ternary_comma.c" 72

#eval accept "conversions.c" "int main(void) { unsigned u = 5; long long x = -1; int c = 'a';
  return (u > x) + (c == 97) + (x < 1u) + (1 < 0x80000000); }" 4
#eval accept "narrow.c" "int main(void) { _Bool b = 7; char c = 200; unsigned short h = 65535; h++; b += 3; return b + c + h; }" (-55)
#eval accept "narrow-calls.c" "unsigned char f(unsigned char x, long y) { return x + y; }
int main(void) { short s = 300; return f(s, 1L) + f(-1, 2); }" 46
#eval accept "effects.c" "int main(void) { int x = 5; int r = (x = 3, x) + 1; r += (x += 2) * 2; long z = -5;
  z /= 2; z <<= 3; z >>= 1u; return r + z + (x ? 1 : 2L) + !x + ~x + -x + +x; }" 1

-- Labels in blocks of a switch, a loop entered at a case label, a goto out.
#eval accept "duff.c" "int main(void) { int s = 0; for (int i = 0; i < 9; i++) { switch (i) { int y; case 1: y = 3; s += y;
  case 2: { while (s < 50) { s += 7; if (s % 5 == 0) break; case 5: s++; } } break;
  default: s += 2; case 7: if (i == 8) goto out; } } out: return s; }" 59
#eval accept "goto-scope.c" "int main(void) { int i = 0; { int a = 1; again: a = a + 1; { int b = a * 2; i += b; if (i < 40) goto again; } } return i; }" 40
#eval accept "goto-both-ways.c" "int main(void) { int i = 0; back: ; int y; if (i++ < 3) { y = i; goto fwd; } return i;
  fwd: ; int z = y; i += z; goto back; }" 7
#eval accept "wide-cases.c" "int main(void) { int i = 0; goto in; { int q = 4; in: q = i; i = q + 1; }
  switch (3000000000u) { case 3000000000u: i += 5; break; case -1: i += 100; }
  switch (-1LL) { case 0xffffffffffffffffULL: i += 7; } return i; }" 13

-- Prototypes: mutual recursion, a definition after main, several names in one
-- declaration, extern, repeated declarations, and declarations that Elab drops
-- since nothing refers to them.
#eval accept "mutual.c" "int even(int); int odd(int n) { return n == 0 ? 0 : even(n - 1); }
int even(int n) { return n == 0 ? 1 : odd(n - 1); } int main(void) { return odd(7) * 10 + even(9); }" 10
#eval accept "later.c" "unsigned f(unsigned char, long k), g(void); extern int unused(short x);
int main(void) { return f(257, 2) + g(); } unsigned g(void);
unsigned g(void) { return 40; } unsigned f(unsigned char c, long k) { return c * k; } int main(void);" 42

/-- The real elaborator and checker accept the program, but no budget has a
    value. The typed program has none either. -/
private def undefined (name text : String) : IO Unit := do
  let src ← parse name text
  let p ← elaborate name src
  unless validate src p do throw (IO.userError s!"not typed: {name}")
  for n in [8, 40, 300] do
    unless evalProgram n src == none && CSemantics.Scalars.runProgram n p == none do
      throw (IO.userError s!"{name} was given a value")
  IO.println s!"{name}: no value"

#eval undefined "missing-return.c" "int f(int x) { if (x) return 1; } int main(void) { return f(0); }"
#eval undefined "uninitialized.c" "int main(void) { long y; int x = 0; if (x) y = 1; return y; }"
#eval undefined "read-after-scope.c" "int main(void) { int i = 0; l: ; int y; if (i) return y; y = 3; i = 1; goto l; }"
#eval undefined "jump-over-initializer.c" "int main(void) { goto l; { int y = 1; l: return y; } }"
#eval undefined "conflict.c" "int main(void) { int x = 1; int y = x++ + x; return y; }"
#eval undefined "two-writes.c" "int main(void) { int x = 1; x = x++; return x; }"
#eval undefined "conflicting-arguments.c" "int f(int a, int b) { return a; } int main(void) { int x = 1; return f(x, x = 2); }"
#eval undefined "shift.c" "int main(void) { int x = 32; return 1 << x; }"
#eval undefined "negative-shift.c" "int main(void) { long x = -1; return 1L << x; }"
#eval undefined "division.c" "int main(void) { long x = 0; return 1 / x; }"
#eval undefined "wide-division.c" "int main(void) { long x = -9223372036854775807L - 1; return x / -1; }"
#eval undefined "endless-goto.c" "int main(void) { l: goto l; }"
#eval undefined "not-defined.c" "int f(int); int main(void) { return f(1); }"

/-- No accepted translation starts from this text. -/
private def reject (name text : String) : IO Unit := do
  let src ← parse name text
  if let some (p, errors) := elab? src then
    if !errors && validate src p then throw (IO.userError s!"typed {name}")
  if (evalProgram 300 src).isSome then throw (IO.userError s!"{name} has a value")
  IO.println s!"{name}: rejected"

#eval reject "too-few.c" "int f(int a, int b) { return a; } int main(void) { return f(1); }"
#eval reject "too-many.c" "int f(int a) { return a; } int main(void) { return f(1, 2); }"
#eval reject "undeclared.c" "int main(void) { return f(1); } int f(int a) { return a; }"
#eval reject "other-prototype.c" "int f(long); int f(int a) { return a; } int main(void) { return f(1); }"
#eval reject "missing-label.c" "int main(void) { goto l; return 1; }"
#eval reject "repeated-label.c" "int main(void) { l: ; l: return 1; }"
#eval reject "assigned-constant.c" "int main(void) { 1 = 2; return 1; }"
#eval reject "assigned-sum.c" "int main(void) { int x = 1; (x + 1)++; return x; }"
#eval reject "case-outside.c" "int main(void) { case 1: return 1; }"
#eval reject "break-outside.c" "int main(void) { if (0) break; return 1; }"
#eval reject "continue-in-switch.c" "int main(void) { if (0) switch (1) { case 1: continue; } return 1; }"
#eval reject "dead-goto.c" "int main(void) { if (0) goto l; return 1; }"
#eval reject "float.c" "int main(void) { double d = 1.0; return d; }"
#eval reject "global.c" "int g = 1; int main(void) { return g; }"
#eval reject "pointer.c" "int main(void) { int x = 1; int *p = &x; return *p; }"
#eval reject "sizeof.c" "int main(void) { return sizeof(int); }"

/-- Compare the text with the elaborated tree of an altered text. The two
    must not be accepted as a translation of each other. -/
private def altered (name source other : String) : IO Unit := do
  let src ← parse name source
  let alt ← parse name other
  let p ← elaborate name src
  let q ← elaborate name alt
  unless validate src p && validate alt q do throw (IO.userError s!"not accepted unaltered: {name}")
  if validate src q || validate alt p then throw (IO.userError s!"alteration accepted: {name}")
  IO.println s!"{name}: alteration rejected"

private def body (s : String) : String :=
  "int f(int a, unsigned b) { return a; } int g(int a, unsigned b) { return b; }
int main(void) { int x = 5; unsigned y = 3; long z = 2; " ++ s ++ " }"

#eval altered "callee.c" (body "return f(x, y);") (body "return g(x, y);")
#eval altered "swapped.c" (body "return f(x, y);") (body "return f(y, x);")
#eval altered "prefix.c" (body "return x++;") (body "return ++x;")
#eval altered "direction.c" (body "x++; return x;") (body "x--; return x;")
#eval altered "operator.c" (body "x <<= y; return x;") (body "x >>= y; return x;")
#eval altered "plain-assignment.c" (body "x += y; return x;") (body "x = y; return x;")
#eval altered "comma.c" (body "return x, z;") (body "return z, x;")
#eval altered "branches.c" (body "return x ? y : z;") (body "return x ? z : y;")
#eval altered "suffix.c" (body "return x + 1;") (body "return x + 1u;")
#eval altered "cast.c" (body "return (char) x;") (body "return (short) x;")
#eval altered "declared-type.c" (body "int w = x; return w;") (body "long w = x; return w;")
#eval altered "label.c" (body "goto a; a: x = 1; b: return x;") (body "goto b; a: x = 1; b: return x;")
#eval altered "label-place.c" (body "goto a; x = 1; a: return x;") (body "goto a; a: x = 1; return x;")
#eval altered "case.c" (body "switch (x) { case 5: x = 1; } return x;") (body "switch (x) { case 6: x = 1; } return x;")
#eval altered "fall-through.c" (body "switch (x) { case 5: x = 1; break; default: x = 2; } return x;")
  (body "switch (x) { case 5: x = 1; default: x = 2; break; } return x;")
#eval altered "shadow.c" (body "{ int x = 1; x = 2; } return x;") (body "{ int w = 1; x = 2; } return x;")
#eval altered "initializer.c" (body "int w = 1; return w;") (body "int w; return 1;")
#eval altered "parameter-type.c" "int f(int a) { return a; } int main(void) { return f(300); }"
  "int f(char a) { return a; } int main(void) { return f(300); }"
#eval altered "result-type.c" "int f(int a) { return a; } int main(void) { return f(300); }"
  "char f(int a) { return a; } int main(void) { return f(300); }"
#eval altered "prototype.c" "long f(int); int main(void) { return f(1); } long f(int a) { return a; }"
  "int f(int); int main(void) { return f(1); } int f(int a) { return a; }"

/-- Changes that no source text produces are made in the typed tree. -/
private def tampered (name : String) (change : C.program → C.program) : IO Unit := do
  let src ← parse name ("int h(long); " ++ body "x = f(x, y); return h(x);" ++ "int h(long k) { return k; }")
  let p ← elaborate name src
  unless validate src p do throw (IO.userError "not accepted unaltered")
  if validate src (change p) then throw (IO.userError s!"accepted {name}")
  IO.println s!"{name}: rejected"

private def mapFuns (f : C.fundef → C.fundef) : C.program → C.program :=
  List.map fun g => match g with
    | ⟨.Gfundef d, l⟩ => ⟨.Gfundef (f d), l⟩
    | g => g

#eval tampered "one-stamp" (mapFuns fun f => { f with fd_name := { f.fd_name with stamp := 1 } })
#eval tampered "stamp of h" (mapFuns fun f =>
  if f.fd_name.name == "h" then { f with fd_name := ⟨"h", 1⟩ } else f)
#eval tampered "inline" (mapFuns fun f => { f with fd_inline := true })
#eval tampered "variadic" (mapFuns fun f => { f with fd_vararg := true })
#eval tampered "unsigned result" (mapFuns fun f => { f with fd_ret := .TInt .IUInt [] })
#eval tampered "reversed parameters" (mapFuns fun f => { f with fd_params := f.fd_params.reverse })
#eval tampered "one parameter stamp" (mapFuns fun f =>
  { f with fd_params := f.fd_params.map fun (i, t) => ({ i with stamp := 7 }, t) })
#eval tampered "extra local" (mapFuns fun f =>
  { f with fd_locals := [.mk .Storage_auto ⟨"z", 1000⟩ (.TInt .IInt []) none] })
#eval tampered "reversed unit" List.reverse
#eval tampered "dropped prototype" (List.drop 1)

/-- A rejected pair has no derivation. -/
example {src p} (h : validate src p = false) : ¬ TypedProgram src p := by
  simpa [← validate_iff] using h

end LCC.Cparser.ElabProof.Scalars
