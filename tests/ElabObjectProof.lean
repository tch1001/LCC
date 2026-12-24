import LCC.Cparser.ElabObjectComplete
import LCC.Driver.FrontendHook

namespace LCC.Cparser.ElabProof.Objects

#print axioms TypedExpr.eval
#print axioms TypedStmt.run
#print axioms TypedStmt.resume
#print axioms TypedFunction.run
#print axioms TypedProgram.sound
#print axioms validate_sound
#print axioms validate_iff
#print axioms validate_returns_iff
#print axioms validate_behave
#print axioms validate_behaves_iff
#print axioms behave_mono
#print axioms Behaves.unique
#print axioms CSemantics.Objects.runLinked_atoms
#print axioms evalProgram_mono
#print axioms Returns.unique
#print axioms returns_iff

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

private def typed (n : Nat) (p : C.program) : Option Int32 := CSemantics.Objects.runProgram n p

/-- The unchanged text through the real parser and elaborator. The expected
    value is the one gcc gives for the same text. -/
private def accept (path text : String) (expected : Int) (fuel := 256) : IO Unit := do
  let src ← parse path text
  let p ← elaborate path src
  unless validate src p do throw (IO.userError s!"rejected {path}")
  for n in [0, 1, 2, 3, 5, fuel] do
    unless evalProgram n src == typed n p do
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
#eval file "tests/c/09_arrays.c" 90
#eval file "tests/c/10_pointers.c" 26
#eval file "tests/c/12_struct_ptr.c" 42
#eval file "tests/c/13_globals_init.c" 68
#eval file "tests/c/16_longlong.c" 34
#eval file "tests/c/17_unsigned.c" 84
#eval file "tests/c/18_float.c" 99
#eval file "tests/c/20_sizeof_casts.c" 12
#eval file "tests/c/23_static_extern.c" 52
#eval file "tests/c/24_const_typedef_enum.c" 32
#eval file "tests/c/26_bubblesort.c" 22
#eval file "tests/c/29_nested_struct_union.c" 7
#eval file "tests/c/31_func_ptr_table.c" 35
#eval file "tests/c/32_shift_promote.c" 71
#eval file "tests/c/33_array2d.c" 20
#eval file "tests/c/34_ternary_comma.c" 72
#eval file "tests/c/35_logic_shortcircuit.c" 36

-- Types, initializers and definitions.
#eval file "tests/elab/anonymous.c" 120
#eval file "tests/elab/asserted.c" 18
#eval file "tests/elab/bits.c" 124
#eval file "tests/elab/blank.c" 11
#eval file "tests/elab/blockdecl.c" 44
#eval file "tests/elab/characters.c" 173
#eval file "tests/elab/composite.c" 159
#eval file "tests/elab/designated.c" 78
#eval file "tests/elab/elision.c" 73
#eval file "tests/elab/float.c" 88
#eval file "tests/elab/floatconv.c" 210
#eval file "tests/elab/forward.c" 43
#eval file "tests/elab/generic.c" 157
#eval file "tests/elab/hint.c" 2
#eval file "tests/elab/nested.c" 41
#eval file "tests/elab/offsets.c" 100
#eval file "tests/elab/oldstyle.c" 3
#eval file "tests/elab/promoted.c" 107
#eval file "tests/elab/proto.c" 4
#eval file "tests/elab/sizeconst.c" 98
#eval file "tests/elab/storage.c" 13
#eval file "tests/elab/unions.c" 134
#eval file "tests/elab/unused.c" 18

/-- Checked only. The value needs a call of `write`, or the evaluation takes
    too long. -/
private def valid (path : String) : IO Unit := do
  let src ← parse path (← IO.FS.readFile path)
  unless validate src (← elaborate path src) do throw (IO.userError s!"rejected {path}")
  IO.println s!"{path}: accepted"

#eval valid "tests/c/11_struct_value.c"
#eval valid "tests/c/14_strings_write.c"
#eval valid "tests/c/19_bitfields.c"
#eval valid "tests/c/27_strreverse.c"
#eval valid "tests/c/28_queens.c"
#eval valid "tests/c/30_string_ops.c"

-- Objects and their initializers.
#eval accept "decay.c" "int a[3] = {1, 2}; int *p = a + 1, **q = &p; int main(void) { int *r = &a[2]; *r = 7;
  q[0]++; return *p * 10 + (r - a) + (r == p); }" 73
#eval accept "matrix.c" "int m[2][3] = {{1, 2, 3}, {4, 5, 6}}; int main(void) { int (*r)[3] = m; r++;
  return (*r)[2] * 10 + r[-1][1] + *(*(m + 1) + 1); }" 67
#eval accept "text.c" "char s[] = \"ab\\0c\", t[2] = \"xy\"; const char *u = \"hey\"; int main(void) {
  char v[4] = \"q\"; return s[3] - s[1] + t[1] - t[0] + u[2] - 'a' + v[0] - 'q' + v[3]; }" 26
#eval accept "aggregate.c" "struct p { int x; char c; long y; }; struct p g = {1, 'b'}, h[2] = {{1, 2, 3}, {4, 5, 6}};
  int main(void) { struct p a = {5}, *q = h + 1; a.y = g.c; *q = a; h[0] = *q; return h[0].x * 10 + h->y - 'a' + h[1].c; }" 51
#eval accept "list.c" "struct node { int v; struct node *next; }; struct node c = {3}, b = {2, &c}, a = {1, &b};
  int main(void) { int s = 0; for (struct node *p = &a; p; p = p->next) s = s * 10 + p->v; return s; }" 123
#eval accept "static-local.c" "int next(void) { static int n = 4; return ++n; } int main(void) { next(); next(); return next(); }" 7
#eval accept "enumeration.c" "enum e { A, B = 'c' - 'a', C }; typedef enum e e; int main(void) { e x = C; return x * 10 + A + B; }" 32
#eval accept "swap.c" "void swap(int *a, int *b) { int t = *a; *a = *b; *b = t; } int main(void) { int x = 3, y = 8; swap(&x, &y); return x * 10 + y; }" 83
#eval accept "function-pointers.c" "int one(int x) { return x + 1; } int two(int x) { return x * 2; } int (*t[])(int) = {one, &two};
  int apply(int f(int), int x) { return f(x); } int main(void) { int (*g)(int) = t[1]; return apply(g, 5) + (*t[0])(6) + (g == two); }" 18
#eval accept "null.c" "int *p; int main(void) { int x = 1; p = p ? p : &x; void *v = p; int *q = v; return (q != 0) + !p + *q; }" 2
#eval accept "byte-view.c" "int main(void) { int x = 0x01020304; unsigned char *p = (unsigned char *) &x; p[1] = 9; return (x >> 8 & 255) * 10 + *p; }" 94
#eval accept "difference.c" "long a[5]; int main(void) { long *p = &a[4]; p -= 3; return (&a[4] - p) * 10 + (p > a) + (char *) p - (char *) a; }" 39
#eval accept "text-override.c" "struct { signed char a[3]; } a = {\"xy\", .a[0] = 5}; int main(void) { signed char b[2][3] = {\"x\", [0][2] = 5}; return a.a[1] + b[0][2] - b[0][1]; }" 126
#eval accept "block-objects.c" "int main(void) { int s = 0; for (int i = 0; i < 3; i++) { int a[2]; int *p = a; p[i & 1] = i; s += *(p + (i & 1)); } return s; }" 3

-- Several declarations of one object, arrays without a size, functions without a prototype.
#eval accept "tentative.c" "int x; int x = 3; int x; static int y; static int y = 4; static int z, z; int main(void) { return x * 10 + y + z; }" 34
#eval accept "tentative-array.c" "extern int a[]; int *f(int i) { return &a[i]; } int a[4] = {1, 2, 3, 4}; extern int a[]; int main(void) { return *f(2) * 10 + sizeof a / sizeof a[0]; }" 34
#eval accept "unsized-pointer.c" "int (*p)[]; int a[3] = {1, 2, 3}; int main(void) { p = &a; return (*p)[1]; }" 2
#eval accept "flexible.c" "struct b { int n; char d[]; } *q; union { int a[4]; struct b b; } u; int main(void) { q = &u.b; q->n = 2; q->d[1] = 5; return ((char *) &u)[5] * 10 + sizeof(struct b); }" 54
#eval accept "no-prototype.c" "int f(); int f(void) { return 7; } int (*g)() = 0; int main(void) { g = f; return (g == f) + f(); }" 8
#eval accept "function-name.c" "int f1(int a) { static int n = 2; return sizeof __func__ * 10 + (__func__[a] == '1') + n; } int main(void) { return f1(1); }" 33
#eval accept "function-name-hidden.c" "int main(void) { int s = __func__[0] == 'm'; { static const char __func__[] = \"ab\"; s += __func__[0] == 'a'; } return s; }" 2
#eval accept "alignments.c" "_Alignas(32) char t[3] = {1, 2}; struct B { char c; _Alignas(16) int x; } b; int main(void) { short a[2] __attribute__((aligned(16))) = {5, 6}; return sizeof b + _Alignof(struct B) + t[1] + a[1]; }" 56
#eval accept "aligned-structure.c" "struct __attribute__((aligned(8))) B { int x; char y; }; struct C { char c; struct B b; } v; int main(void) { return sizeof(struct C) * 10 + _Alignof(struct B); }" 168
#eval accept "aligned-type.c" "typedef int T __attribute__((aligned(16))); struct B { char c; T x; } b; int main(void) { return sizeof b; }" 32
#eval accept "alignment-of-type.c" "_Alignas(0) char c; struct B { char a; _Alignas(long) _Alignas(int) char c; } b; int main(void) { return sizeof b; }" 16
#eval accept "aliases.c" "typedef int __attribute__((__may_alias__)) t; struct __attribute__((may_alias)) S { short x; }; int main(void) { float x = 1; int y = 7; return (*(t *)&x == 0x3f800000) * 10 + ((struct S *)&y)->x; }" 17
#eval accept "infinite.c" "double huge = 1e10000; int main(void) { float y = 1e39f; return (huge > 1.7e308) * 4 + (huge == huge + 1) * 2 + (y == huge); }" 7
#eval accept "attributes.c" "__attribute__((noinline, noreturn)) void quit(void); int f(void) __attribute__((const)); int f(void) { return 3; } int main(void) { return f(); }" 3

-- An `inline` function with external linkage is called through its definition in
-- the unit, also by its address. The values are those of gcc with -std=gnu89; under
-- C99 the last two need an external definition, which the first one has.
#eval accept "inline-extern.c" "inline int twice(int x) { return 2 * x; } extern int twice(int x); int (*f)(int) = twice;
  int main(void) { return f(20) + twice(1); }" 42
#eval accept "inline-call.c" "int n = 3; inline int inc(int x) { return x + n; } int main(void) { return inc(inc(5)); }" 11
#eval accept "inline-address.c" "int n = 3; inline int inc(int x) { return x + n; } int (*f)(int) = inc;
  int main(void) { return inc(f(5)); }" 11
-- Arrays of size zero (GNU C, and CompCert C) have no elements and no sizeof.
#eval accept "zero-length.c" "struct s { int n; int tail[0]; }; struct t { struct s s; int more[2]; } v = {{2}, {5, 6}};
  int buf[3] = {1, 2, 3};
  int main(void) { struct s *p = (struct s *) buf; return (int) sizeof(struct s) + v.s.n + v.more[1] + p->tail[1] * 10; }" 42
-- An alignment in GCC's notation after the closing brace of a structure or union
-- is for the type, not for the declared name. The values are those of gcc and ccomp.
#eval accept "brace-typedef.c" "typedef struct x { int a; int b; } __attribute__((aligned(32))) X; X y[2];
  int main(void) { return sizeof(X) + ((char *)&y[1] - (char *)&y[0]); }" 64
#eval accept "brace-object.c" "struct x { int a; int b; } __attribute__((aligned(16))) v; struct x y[2];
  int main(void) { return sizeof(struct x) + ((char *)&y[1] - (char *)&y[0]) + sizeof v; }" 48
#eval accept "brace-local.c" "int main(void) { struct x { int a; int b; } __attribute__((aligned(16))) v;
  union u { char c; int i; } __attribute__((aligned(8))) w; return sizeof v + sizeof(struct x) + sizeof w + sizeof(union u); }" 48
#eval accept "brace-twice.c" "struct x { char a; } __attribute__((aligned(4))) __attribute__((aligned(8))); struct y { char c; struct x x; } w;
  int main(void) { return sizeof(struct x) + sizeof w + (int) ((char *) &w.x - (char *) &w); }" 32
-- A hint after the `*` of a result type.
#eval accept "hint-pointer.c" "char *__attribute__((noinline)) pick(char *p) { return p + 1; }
  static const char * __attribute__((noinline, noclone)) same(const char *p) { return p; }
  int main(void) { char s[] = \"abc\"; return *pick(s) - *same(\"a\"); }" 1

/-- The real elaborator and checker accept the program, but no budget has a
    value. The typed program has none either. -/
private def undefined (name text : String) : IO Unit := do
  let src ← parse name text
  let p ← elaborate name src
  unless validate src p do throw (IO.userError s!"not typed: {name}")
  for n in [8, 40, 100] do
    unless evalProgram n src == none && typed n p == none do
      throw (IO.userError s!"{name} was given a value")
  IO.println s!"{name}: no value"

#eval undefined "missing-return.c" "int f(int *x) { if (*x) return 1; } int main(void) { int z = 0; return f(&z); }"
#eval undefined "uninitialized.c" "int main(void) { int a[2]; a[0] = 1; return a[1]; }"
#eval undefined "uninitialized-field.c" "struct p { int x, y; }; int main(void) { struct p a; a.x = 1; return a.y; }"
#eval undefined "out-of-bounds.c" "int a[3]; int main(void) { int i = 3; return a[i]; }"
#eval undefined "null-read.c" "int main(void) { int *p = 0; return *p; }"
#eval undefined "dangling.c" "int *f(void) { int x = 1; int *p = &x; return p; } int main(void) { return *f(); }"
#eval undefined "dead-block.c" "int main(void) { int *p; { int x = 1; p = &x; } return *p; }"
#eval undefined "string-write.c" "int main(void) { char *s = \"ab\"; s[0] = 'c'; return s[0]; }"
#eval undefined "const-write.c" "const int k = 1; int main(void) { *(int *) &k = 2; return k; }"
#eval undefined "wrong-type.c" "int f(int x) { return x; } int main(void) { long (*g)(long) = (long (*)(long)) f; return g(1); }"
#eval undefined "misaligned.c" "char a[8]; int main(void) { return *(int *) (a + 1); }"
#eval undefined "conflict.c" "int main(void) { int a[2] = {1, 2}, *p = a; return *p++ + p[0]; }"
#eval undefined "aliased-writes.c" "int main(void) { int x = 1, *p = &x; x = (*p = 2) + (x = 3); return x; }"
#eval undefined "other-object.c" "int a[2], b[2]; int main(void) { return &a[0] < &b[0]; }"
#eval undefined "external.c" "int f(int); int main(void) { return f(1); }"
-- Defined in C, but CompCert C asks for the type of the definition.
#eval undefined "unprototyped-call.c" "int f(void) { return 7; } int (*g)() = f; int main(void) { return g(); }"
#eval undefined "unprototyped-argument.c" "int f(); int main(void) { return f(1); }"
-- C defines the next three. CompCert C reads the carrier of a bit-field before
-- it stores into it, and the log counts all bit-fields of a carrier as one.
#eval undefined "fresh-carrier.c" "struct p { int x : 3; }; int main(void) { struct p a; a.x = 1; return a.x; }"
#eval undefined "fresh-initializer.c" "struct p { int x : 3; }; int main(void) { struct p a = {1}; return a.x; }"
#eval undefined "one-carrier.c" "struct p { int x : 3, y : 3; } a; int main(void) { return (a.x = 1) + (a.y = 2); }"

/-- No accepted translation starts from this text. -/
private def reject (name text : String) : IO Unit := do
  let src ← parse name text
  if let some (p, errors) := elab? src then
    if !errors && validate src p then throw (IO.userError s!"typed {name}")
  if (evalProgram 100 src).isSome then throw (IO.userError s!"{name} has a value")
  IO.println s!"{name}: rejected"

#eval reject "too-few.c" "int f(int a, int *b) { return a; } int main(void) { return f(1); }"
#eval reject "too-many.c" "int f(int a) { return a; } int main(void) { return f(1, 2); }"
#eval reject "no-field.c" "struct p { int x; }; int main(void) { struct p a = {1}; return a.y; }"
#eval reject "integer-as-pointer.c" "int main(void) { int x = 1; return *x; }"
#eval reject "missing-label.c" "int main(void) { goto l; return 1; }"
#eval reject "assigned-array.c" "int main(void) { int a[1], b[1] = {1}; a = b; return 1; }"
#eval reject "too-many-initializers.c" "int a[2] = {1, 2, 3}; int main(void) { return a[0]; }"
#eval reject "assertion.c" "_Static_assert(sizeof(int) == 8, \"int\"); int main(void) { return 1; }"
#eval reject "overridden.c" "struct p { int x, y; } a = {1, 2}; int main(void) { struct { struct p p; } b = {.p = a, .p.x = 3}; return b.p.x; }"
#eval reject "array-designator.c" "int a[2] = {[2] = 1}; int main(void) { return a[0]; }"
#eval reject "incomplete.c" "struct p; int main(void) { return sizeof(struct p); }"
#eval reject "void-value.c" "void f(void) { } int main(void) { return f(); }"

#eval reject "unnamed-tagged.c" "struct p { struct q { int x; }; int y; }; int main(void) { struct p a = {1}; return a.y; }"
#eval reject "no-anonymous-field.c" "struct p { struct { int x; }; int y; }; int main(void) { struct p a = {1}; return a.z; }"
#eval reject "narrow-prototype.c" "int f(char x) { return x; } int main(void) { int f(); return f(1); }"
#eval reject "wide-escape.c" "int main(void) { return u'\\x10000'; }"
#eval reject "alignment.c" "_Alignas(3) int x; int main(void) { return x; }"
#eval reject "aligned-parameter.c" "int f(_Alignas(16) int x) { return x; } int main(void) { return f(1); }"
#eval reject "packed.c" "struct __attribute__((packed)) B { char c; int x; } b; int main(void) { return sizeof b; }"
#eval reject "two-definitions.c" "int x = 1; int x = 2; int main(void) { return x; }"
#eval reject "other-type.c" "int x; long x; int main(void) { return x; }"
#eval reject "static-then-extern.c" "static int x; int x; int main(void) { return x; }"
#eval reject "unsized-size.c" "extern int a[]; int main(void) { return sizeof a; }"
#eval reject "two-sizes.c" "extern int a[]; int a[2]; int a[3]; int main(void) { return a[0]; }"
#eval reject "flexible-first.c" "struct b { char d[]; int n; } a; int main(void) { return a.n; }"
#eval reject "flexible-only.c" "struct b { char d[]; } a; int main(void) { return 0; }"

-- Bit-fields.
#eval reject "wide-field.c" "struct p { int x : 33; } a; int main(void) { return a.x; }"
#eval reject "wide-char.c" "struct p { char x : 9; } a; int main(void) { return a.x; }"
#eval reject "long-field.c" "struct p { long x : 3; } a; int main(void) { return a.x; }"
#eval reject "empty-field.c" "struct p { int x : 0; } a; int main(void) { return a.x; }"
#eval reject "negative-field.c" "struct p { int x : -1; } a; int main(void) { return a.x; }"
#eval reject "field-address.c" "struct p { int x : 3; } a; int main(void) { return *&a.x; }"
#eval reject "real-field.c" "struct p { float x : 3; } a; int main(void) { return a.x; }"
#eval reject "unnamed-initializer.c" "struct p { int x : 3; int : 2; } a = {1, 2}; int main(void) { return a.x; }"

-- The types of the semantics do not tell whether these associations fit.
#eval reject "long-or-longer.c" "int main(void) { long x = 1; return _Generic(x, long: 1, long long: 2, default: 3); }"
#eval reject "longer.c" "int main(void) { long long x = 1; return _Generic(x, long: 1, default: 3); }"
#eval reject "signed-char.c" "int main(void) { char x = 1; return _Generic(x, signed char: 1, default: 3); }"
#eval reject "pointer-to-const.c" "int main(void) { const char *x = 0; return _Generic(x, char *: 1, default: 3); }"
#eval reject "other-enumeration.c" "enum a { A }; enum b { B }; int main(void) { enum a x = A; return _Generic(x, enum b: 1, default: 3); }"
#eval reject "alias-of-enumeration.c" "enum a { A }; typedef enum b { B } b; int main(void) { enum a x = A; return _Generic(x, b: 1, default: 3); }"
#eval reject "qualified-association.c" "int main(void) { int x = 1; return _Generic(x, const int: 1, default: 3); }"
-- These violate a constraint.
#eval reject "two-associations.c" "int main(void) { return _Generic(1, int: 1, signed: 3); }"
#eval reject "two-defaults.c" "int main(void) { return _Generic(1, default: 1, default: 3); }"
#eval reject "no-association.c" "int main(void) { return _Generic(1, long: 1); }"
-- The limits of the cases above: only hints after a `*`, no negative size, no
-- size of an array without elements, `inline` on functions only;
-- no alignment in GCC's notation elsewhere among the specifiers that define a
-- structure (gcc gives 16 for both, ccomp 64).
#eval reject "aligned-before.c" "__attribute__((aligned(32))) struct x { int a; int b; } v; int main(void) { return sizeof(struct x) + sizeof v; }"
#eval reject "aligned-apart.c" "struct x { int a; int b; } const __attribute__((aligned(32))) v; int main(void) { return sizeof(struct x) + sizeof v; }"
#eval reject "weak-pointer.c" "char *__attribute__((weak)) f(void) { return 0; } int main(void) { return f() != 0; }"
#eval reject "mode-pointer.c" "char *__attribute__((mode(byte))) f(void) { return 0; } int main(void) { return f() != 0; }"
#eval reject "negative-size.c" "int a[-1]; int main(void) { return 0; }"
#eval reject "zero-sizeof.c" "int a[0]; int main(void) { return sizeof a; }"
#eval reject "zero-address.c" "int a[0]; int main(void) { return &a != 0; }"
#eval reject "inline-object.c" "inline int x; int main(void) { return x; }"

-- Elab reports the violated constraint. The source semantics does not look at
-- `const` in an assignment to a local object and has a value here.
#eval show IO Unit from do
  let src ← parse "a.c" "int main(void) { const int k = 1; k = 2; return k; }"
  unless (elab? src).all (·.2) do throw (IO.userError "no error reported")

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
  "struct p { int x, y; }; struct q { int x, y; } o; int g = 1, h = 2; int a[4] = {1, 2, 3, 4};
int f(int *a, int *b) { return *a; } int k(int *a, int *b) { return *b; }
int main(void) { struct p s = {1, 2}; int x = 5, y = 3; int *u = &x; " ++ s ++ " }"

#eval altered "callee.c" (body "return f(&x, &y);") (body "return k(&x, &y);")
#eval altered "swapped.c" (body "return f(&x, &y);") (body "return f(&y, &x);")
#eval altered "field.c" (body "return s.x;") (body "return s.y;")
#eval altered "global.c" (body "return g;") (body "return h;")
#eval altered "index.c" (body "return a[1];") (body "return a[2];")
#eval altered "step.c" (body "return *u++;") (body "return *++u;")
#eval altered "target.c" (body "return (*u)++;") (body "return *u++;")
#eval altered "text.c" (body "return \"ab\"[1];") (body "return \"ac\"[1];")
#eval altered "cast.c" (body "return *(char *) u;") (body "return *(unsigned char *) u;")
#eval altered "tag.c" (body "return ((struct p *) &s)->x;") (body "return ((struct q *) &s)->x;")
#eval altered "initializer.c" (body "int b[2] = {1, 2}; return b[0];") (body "int b[2] = {2, 1}; return b[0];")
#eval altered "partial.c" (body "int b[2] = {1}; return b[0];") (body "int b[2] = {1, 1}; return b[0];")
#eval altered "static.c" (body "static int n = 1; return n;") (body "int n = 1; return n;")
#eval altered "static-value.c" (body "static int n = 1; return n;") (body "static int n = 2; return n;")
#eval altered "bound.c" "int a[2]; int main(void) { return a[0]; }" "int a[3]; int main(void) { return a[0]; }"
#eval altered "readonly.c" "const int a = 1; int main(void) { return a; }" "int a = 1; int main(void) { return a; }"
#eval altered "global-value.c" "int a[2] = {1}; int main(void) { return a[0]; }" "int a[2] = {1, 5}; int main(void) { return a[0]; }"
#eval altered "address.c" "int a, b, *p = &a; int main(void) { a = b; return *p; }" "int a, b, *p = &b; int main(void) { a = b; return *p; }"
#eval altered "fields.c" "struct p { int x; char c; }; int main(void) { struct p a = {1, 2}; return a.c; }"
  "struct p { int x; short c; }; int main(void) { struct p a = {1, 2}; return a.c; }"
#eval altered "field-order.c" "struct p { int x, y; } a; int main(void) { return a.x; }" "struct p { int y, x; } a; int main(void) { return a.x; }"
#eval altered "table.c" "int f(void) { return 1; } int g(void) { return 2; } int (*t[2])(void) = {f, g}; int main(void) { return t[0](); }"
  "int f(void) { return 1; } int g(void) { return 2; } int (*t[2])(void) = {g, f}; int main(void) { return t[0](); }"
-- Types and initializers.
#eval altered "designator.c" "int a[3] = {[1] = 5}; int main(void) { return a[1]; }" "int a[3] = {[2] = 5}; int main(void) { return a[1]; }"
#eval altered "member.c" "union u { int i; int j; char c[4]; } a = {.i = 5}; int main(void) { return a.i; }"
  "union u { int i; int j; char c[4]; } a = {.c = {5}}; int main(void) { return a.i; }"
#eval altered "elided.c" "int a[2][2] = {1, 2, 3}; int main(void) { return a[1][0]; }" "int a[2][2] = {{1}, 2, 3}; int main(void) { return a[1][0]; }"
#eval altered "enumerator.c" "enum { A = 3 }; int main(void) { return A; }" "enum { A = 4 }; int main(void) { return A; }"
#eval altered "double.c" "double x = 1.5; int main(void) { return x; }" "double x = 1.25; int main(void) { return x; }"
#eval altered "single.c" "int main(void) { return 0.1f == 0.1; }" "int main(void) { return 0.1 == 0.1; }"
#eval altered "sizeof.c" "struct s { int a; char b; } x; int main(void) { return sizeof x; }" "struct s { int a; char b; } x; int main(void) { return sizeof x.a; }"
#eval altered "association.c" "int main(void) { return _Generic(1.0f, float: 1, default: 2); }" "int main(void) { return _Generic(1.0, float: 1, default: 2); }"
#eval altered "old-style.c" "int f(a, b) int a, b; { return a; } int main(void) { return f(1, 2); }" "int f(b, a) int a, b; { return a; } int main(void) { return f(1, 2); }"
#eval altered "old-width.c" "int f(a) char a; { return a; } int main(void) { return f(300); }" "int f(a) short a; { return a; } int main(void) { return f(300); }"
#eval altered "anonymous.c" "struct p { struct { int x; }; struct { int y; }; } a; int main(void) { return a.x; }" "struct p { struct { int y; }; struct { int x; }; } a; int main(void) { return a.x; }"
#eval altered "offset.c" "struct p { int x, y; }; int main(void) { return __builtin_offsetof(struct p, y); }" "struct p { int y, x; }; int main(void) { return __builtin_offsetof(struct p, y); }"
#eval altered "prefix.c" "int main(void) { return -1 < u'a'; }" "int main(void) { return -1 < U'a'; }"
#eval altered "characters.c" "int main(void) { return 'ab'; }" "int main(void) { return 'ba'; }"
#eval altered "hidden.c" "static int a = 1; int b = 2; int main(void) { return b; }" "int a = 1; int b = 2; int main(void) { return b; }"
#eval altered "used.c" "static int a = 1, b = 2; int main(void) { return a; }" "static int a = 1, b = 2; int main(void) { return b; }"
#eval altered "shadowed.c" "struct s { int a; } x; int main(void) { struct s { char a[9]; } y; return sizeof(struct s) + sizeof y; }"
  "struct s { int a; } x; int main(void) { struct s y; return sizeof(struct s) + sizeof y; }"
#eval altered "void.c" "int g; void f(void) { g = 1; } int main(void) { f(); return g; }" "int g; void f(void) { g = 1; return; } int main(void) { f(); return g; }"

-- Bit-fields: width, sign, place, room without a name, initializer and use.
#eval altered "bit-width.c" "struct p { int x : 3; } a; int main(void) { return a.x; }" "struct p { int x : 4; } a; int main(void) { return a.x; }"
#eval altered "bit-sign.c" "struct p { int x : 3; } a; int main(void) { return a.x; }" "struct p { unsigned x : 3; } a; int main(void) { return a.x; }"
#eval altered "bit-carrier.c" "struct p { int x : 3; } a; int main(void) { return a.x; }" "struct p { signed char x : 3; } a; int main(void) { return a.x; }"
#eval altered "bit-order.c" "struct p { int x : 3, y : 3; } a; int main(void) { return a.x; }" "struct p { int y : 3, x : 3; } a; int main(void) { return a.x; }"
#eval altered "bit-room.c" "struct p { int x : 3; int : 0; int y : 3; } a; int main(void) { return a.y; }" "struct p { int x : 3; int : 1; int y : 3; } a; int main(void) { return a.y; }"
#eval altered "bit-full.c" "struct p { int x : 32; } a; int main(void) { return a.x; }" "struct p { int x; } a; int main(void) { return a.x; }"
#eval altered "bit-value.c" "struct p { int x : 3; int : 1; int y : 3; } a = {1, 2}; int main(void) { return a.y; }" "struct p { int x : 3; int : 1; int y : 3; } a = {1, 3}; int main(void) { return a.y; }"
#eval altered "bit-enumeration.c" "enum e { A, B }; struct p { enum e x : 1; } a; int main(void) { return a.x; }" "enum e { A, B = -1 }; struct p { enum e x : 1; } a; int main(void) { return a.x; }"
#eval altered "bit-member.c" "struct p { int x : 3, y : 3; } a; int main(void) { a.x = 1; return 0; }" "struct p { int x : 3, y : 3; } a; int main(void) { a.y = 1; return 0; }"

#eval altered "function-name.c" "static int f1(void) { return __func__[1]; } int main(void) { return f1(); }" "static int f2(void) { return __func__[1]; } int main(void) { return f2(); }"
#eval altered "alignment.c" "_Alignas(32) int x; int main(void) { return x; }" "_Alignas(16) int x; int main(void) { return x; }"
#eval altered "aligned-member.c" "struct B { char c; _Alignas(16) int x; } b; int main(void) { return b.x; }" "struct B { _Alignas(16) char c; int x; } b; int main(void) { return b.x; }"
#eval altered "aligned-tag.c" "struct __attribute__((aligned(16))) B { int x; } b; int main(void) { return b.x; }" "struct B { int x; } b; int main(void) { return b.x; }"
#eval altered "aligned-local.c" "int main(void) { _Alignas(16) int x = 1; return x; }" "int main(void) { int x = 1; return x; }"
#eval altered "tentative-value.c" "int x; int x = 3; int main(void) { return x; }" "int x; int x = 4; int main(void) { return x; }"
#eval altered "tentative-size.c" "extern int a[]; int a[3]; int main(void) { return a[0]; }" "extern int a[]; int a[4]; int main(void) { return a[0]; }"
#eval altered "flexible-size.c" "struct b { int n; char d[]; } a; int main(void) { return a.n; }" "struct b { int n; char d[1]; } a; int main(void) { return a.n; }"
#eval altered "prototype.c" "int f(); int main(void) { return f(); }" "int f(void); int main(void) { return f(); }"

-- Functions of other units.
#eval altered "external.c" "int f(int), g(int); int main(void) { return f(1); }" "int f(int), g(int); int main(void) { return g(1); }"
#eval altered "external-type.c" "int f(int); int main(void) { return f(1); }" "int f(char); int main(void) { return f(1); }"
#eval altered "external-variadic.c" "int f(int); int main(void) { return f(1); }" "int f(int, ...); int main(void) { return f(1); }"
#eval altered "external-order.c" "int f(int), g(int); int main(void) { return f(1) + g(1); }" "int g(int), f(int); int main(void) { return f(1) + g(1); }"
#eval altered "defined.c" "int f(int x) { return x; } int main(void) { return f(1); }" "int f(int x); int main(void) { return f(1); }"

/-- Changes that no source text produces are made in the typed tree. -/
private def tampered (name : String) (change : C.program → C.program) : IO Unit := do
  let src ← parse name (body "static int n = 1; n += f(&x, u); return n;")
  let p ← elaborate name src
  unless validate src p do throw (IO.userError "not accepted unaltered")
  if validate src (change p) then throw (IO.userError s!"accepted {name}")
  IO.println s!"{name}: rejected"

private def mapFuns (f : C.fundef → C.fundef) : C.program → C.program :=
  List.map fun g => match g with
    | ⟨.Gfundef d, l⟩ => ⟨.Gfundef (f d), l⟩
    | g => g

private def mapDecls (f : C.decl → C.decl) : C.program → C.program :=
  List.map fun g => match g with
    | ⟨.Gdecl d, l⟩ => ⟨.Gdecl (f d), l⟩
    | g => g

#eval tampered "one stamp for all functions" (mapFuns fun f => { f with fd_name := { f.fd_name with stamp := 1 } })
#eval tampered "variadic" (mapFuns fun f => { f with fd_vararg := true })
#eval tampered "unsigned result" (mapFuns fun f => { f with fd_ret := .TInt .IUInt [] })
#eval tampered "reversed parameters" (mapFuns fun f => { f with fd_params := f.fd_params.reverse })
#eval tampered "extra local" (mapFuns fun f =>
  { f with fd_locals := [.mk .Storage_auto ⟨"z", 1000⟩ (.TInt .IInt []) none] })
#eval tampered "dropped initializers" (mapDecls fun | .mk s i t _ => .mk s i t none)
#eval tampered "one stamp for all objects" (mapDecls fun | .mk s i t v => .mk s { i with stamp := 1 } t v)
#eval tampered "reversed unit" List.reverse
#eval tampered "dropped tag" (List.filter fun g => match g with
  | ⟨.Gcompositedef .., _⟩ => false
  | _ => true)
#eval tampered "reversed fields" (List.map fun g => match g with
  | ⟨.Gcompositedef su i a fs, l⟩ => ⟨.Gcompositedef su i a fs.reverse, l⟩
  | g => g)

/-- A rejected pair has no derivation. -/
example {src p} (h : validate src p = false) : ¬ TypedProgram src p (numbered src p) := by
  simpa [← validate_iff] using h

end LCC.Cparser.ElabProof.Objects
