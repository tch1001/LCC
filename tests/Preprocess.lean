import LCC.Cparser.Preprocess.Complete
import LCC.Cparser.Preprocess.Boundary

open LCC.Cparser.Preprocess

#print axioms step_sound
#print axioms process_sound
#print axioms run_sound
#print axioms Translates.unique
#print axioms run_fuel_independent
#print axioms Translates.complete
#print axioms translates_iff
#print axioms Translates.ascii_output
#print axioms Translates.single_line
#print axioms Translates.no_splices
#print axioms Preprocesses.ordinary

private def exampleEnv : Env :=
  { headers :=
    [ ("\"c.h\"", "#ifndef C_H\n#define C_H\n#include <lib/x.h>\n#define INC(x) ADD(x, N)\n#endif\n"),
      ("<lib/x.h>", "#if defined(N)\n#define ADD(x,y) ((x)+(y))\n#else\n#error N required\n#endif\n"),
      ("\"bad.h\"", "#endif\n"),
      ("\"open.h\"", "#if 1\n"),
      ("\"loop.h\"", "#include \"loop.h\"\n") ]
    fuel := 64 }

#guard run {} "" == some "\n"
#guard run {} "??=define A 1??/\r\n2\r\nA/**/+3\r\n" == some "12 + 3\n"
#guard run {} "#define F (a)\nF(b)\n" == some "( a ) ( b )\n"
#guard run {} "#define F/**/(a)\nF(b)\n" == some "( a ) ( b )\n"
#guard run {} "#define F(a) a\nF(b)\n" == some "b\n"
#guard run {} "#define F() 1\nF() + + F()\n" == some "1 + + 1\n"
#guard run {} "#define A 42\n\"A\" 'A' A\n#undef A\nA\n" == some "\"A\" 'A' 42 A\n"
#guard run {} "%:define N 2\n#if N\nN\n#elif 1\n#error\n#else\n#error\n#endif\n" == some "2\n"
#guard run {} "#if 0\n#define A\n#if 1\n#error\n#endif\n#elif !defined(A)\n42\n#endif\n" == some "42\n"
#guard run {} "#if UNKNOWN\n#error\n#else\n__STDC_VERSION__\n#endif\n" == some "201112\n"
#guard run exampleEnv
    "#define N 7\n#include \"c.h\"\n#include \"c.h\"\nint main(void){return INC(35);}\n" ==
    some "int main ( void ) { return ( ( 35 ) + ( 7 ) ) ; }\n"
#guard run exampleEnv "#include \"c.h\"\n" == none
#guard run exampleEnv "#include <c.h>\n" == none
#guard run exampleEnv "#include <lib/ x.h>\n" == none
#guard run exampleEnv "#if 1\n#include \"bad.h\"\n" == none
#guard run exampleEnv "#include \"open.h\"\n#endif\n" == none
#guard run exampleEnv "#include \"loop.h\"\n" == none
#guard run {} "#define F(x,x) x\n" == none
#guard run {} "#define F(x,...) x\nF(1)\n" == none
#guard run {} "#define F(x) #x\nF(a + b)\n" == some "\"a + b\"\n"
#guard run {} "#define F(a,b) a##b\nF(1,2)\n" == some "12\n"
#guard run {} "#if 1 + 2\nA\n#endif\n" == some "A\n"
#guard run {} "#if 1\n#else\n#else\n#endif\n" == none
#guard run {} "#if 1\n" == none
#guard run {} "#pragma once\n" == none
#guard run {} "int x = __LINE__;\n" == some "int x = 1 ;\n"
#guard run {} "int x = __DATE__;\n" == none
#guard run {} "#define F(a) a\nF\n(1)\n" == some "1\n"
#guard run {} "x#y\n" == none
#guard run {} "\"?\\\n?=\"\n" == none
#guard run {predefined := [("1x", 2)]} "1x\n" == none

#guard run {aliases := [("TYPE", "int")]} "TYPE value;\n" == some "int value ;\n"
#guard run {aliases := [("TYPE", "long long")]} "TYPE value;\n" == none
#guard run {}
  "#define A\n#if defined A && !defined(B) && defined(__STDC__)\nA good\n#else\n#error\n#endif\n" ==
  some "good\n"
#guard run {} "#if defined(NO) || defined(__STDC__)\n1\n#else\n#error\n#endif\n" == some "1\n"
#guard run {} "#if defined(A) || defined(B)\n#error\n#endif\n" == some "\n"
#guard run {} "#if defined(A) && defined(B) || defined(C)\n#error\n#endif\n" == some "\n"

#guard run {} "#define F(x,...) f(x,__VA_ARGS__)\nF(1,2,(3,4))\n" ==
  some "f ( 1 , 2 , ( 3 , 4 ) )\n"
#guard run {} "#define F(...) f(__VA_ARGS__)\nF() F(1,2)\n" ==
  some "f ( ) f ( 1 , 2 )\n"
#guard run {} "#define F(...,x) x\n" == none
#guard run {} "#define F(x) __VA_ARGS__\n" == none
#guard run {} "#define F(__VA_ARGS__) 0\n" == none
-- GNU C: variable arguments with a name.
#guard run {} "#define F(x,rest...) f(x,rest)\nF(1,2,(3,4))\n" == run {} "#define F(x,...) f(x,__VA_ARGS__)\nF(1,2,(3,4))\n"
#guard (run {} "#define F(x,rest...) f(x,rest)\nF(1,2,(3,4))\n").isSome
#guard run {} "#define T(ret, args...) p (args); if (p (args) != ret) a ();\nT (5, \"%s\", \"hello\")\n" ==
  run {} "#define T(ret, ...) p (__VA_ARGS__); if (p (__VA_ARGS__) != ret) a ();\nT (5, \"%s\", \"hello\")\n"
#guard (run {} "#define T(ret, args...) p (args); if (p (args) != ret) a ();\nT (5, \"%s\", \"hello\")\n").isSome
#guard run {} "#define Q(rest...) #rest\nQ(x,  y,z)\n" == some "\"x, y,z\"\n"
#guard run {} "#define F(x,x...) x\n" == none
#guard run {} "#define F(x,rest...) __VA_ARGS__\n" == none
#guard run {} "#define F(rest...,x) x\n" == none
#guard run {} "#define F(x,rest...) rest\nF(1)\n" == none
#guard run {} "#define F(...) __VA_OPT__(,)\n" == none
#guard run {} "#define S(x) x*x\n#define APPLY(m,x) m(x)\nAPPLY(S,2)\n" ==
  some "2 * 2\n"
#guard run {} "#define S(x) x*x\n#define I(m) m\nI(S);\n" == some "S ;\n"
#guard run {} "#define DECL(name,v) v,\n#define TABLE(M) M(a,1) M(b,2)\nTABLE(DECL)\n" ==
  some "1 , 2 ,\n"

#guard run {} "#define X 2\n#define STR(x) #x\n#define S(x) STR(x)\nSTR(X) S(X)\n" ==
  some "\"X\" \"2\"\n"
#guard run {} "#define X 2\n#define P(a,b) a##b\n#define CAT(a,b) P(a,b)\nP(v,X) CAT(v,X)\n" ==
  some "vX v2\n"
#guard run {} "#define P(x,y) x %:%: y\n#define xy 42\nP(x,y)\n" == some "42\n"
#guard run {} "#define Q(x) %: x\nQ(abc)\n" == some "\"abc\"\n"
#guard run {} "#define P(x,y) x##y\nP(x,+)\n" == none
#guard run {} "#define P(x,y) y##x\nP(a,b)\n" == some "ba\n"
#guard run {} "#define P(x) #x + 1\nP(a)\n" == some "\"a\" + 1\n"
#guard run {} "#define P(x) #x\nP(\"quoted\")\n" == some "\"\\\"quoted\\\"\"\n"

#print axioms stringize_iff
#guard run {} "#define Q(x) # x\nQ  (   a/**/+  b\t )\n" == some "\"a + b\"\n"
#guard run {} "#define Q(x) #x\nQ(a+b) Q ( )\n" == some "\"a+b\" \"\"\n"
#guard run {} "#define Q(...) #__VA_ARGS__\nQ(x,  y,z)\n" == some "\"x, y,z\"\n"
#guard run {} "#define S(x) #x\n#define T(x) S(x)\n#define F(x) ((x) + (x))\nT(F(2))\n" ==
  some "\"((2) + (2))\"\n"
#guard run {} "#define S(x) #x\nS(\"a\\nb\")\n" == some "\"\\\"a\\\\nb\\\"\"\n"

/-! ## Operators inside of a replacement list, and calls that go on after a replacement -/

-- C11 6.10.3.3 p. 4, and the hash_hash of 6.10.3.5 example 4, without white space around tokens.
#guard run {} "#define hash_hash # ## #\n" == none
#guard run {} "#define t(x,y,z) x ## y ## z\nint j[] = { t(1,2,3), t(,4,5), t(6,,7), t(8,9,), t(10,,), t(,11,), t(,,12), t(,,) };\n" ==
  some "int j [ ] = { 123 , 45 , 67 , 89 , 10 , 11 , 12 , } ;\n"
-- C11 6.10.3.5 example 4.
#guard run {}
  "#define str(s) # s\n#define xstr(s) str(s)\n#define debug(s, t) printf(\"x\" # s \"= %d, x\" # t \"= %s\", \\\n x ## s, x ## t)\n#define INCFILE(n) vers ## n\n#define glue(a, b) a ## b\n#define xglue(a, b) glue(a, b)\n#define HIGHLOW \"hello\"\n#define LOW LOW2 \", world\"\n#define LOW2\ndebug(1, 2);\nfputs(str(strncmp(\"abc\\0d\", \"abc\", '\\4') // this goes away\n== 0) str(: @\\n), s);\n" ==
  none -- `@` is no token of this scanner
#guard run {}
  "#define str(s) # s\n#define xstr(s) str(s)\n#define debug(s, t) printf(\"x\" # s \"= %d, x\" # t \"= %s\", \\\n x ## s, x ## t)\n#define INCFILE(n) vers ## n\n#define glue(a, b) a ## b\n#define xglue(a, b) glue(a, b)\n#define HIGHLOW \"hello\"\n#define LOWS \", world\"\ndebug(1, 2);\nfputs(str(strncmp(\"abc\\0d\", \"abc\", '\\4') // this goes away\n== 0) str(: \\n), s);\nxstr(INCFILE(2).h)\nglue(HIGH, LOW);\nxglue(HIGH, LOWS)\n" ==
  none -- xglue would paste HIGH and a string
#guard run {}
  "#define str(s) # s\n#define xstr(s) str(s)\n#define debug(s, t) printf(\"x\" # s \"= %d, x\" # t \"= %s\", \\\n x ## s, x ## t)\n#define INCFILE(n) vers ## n\n#define glue(a, b) a ## b\n#define HIGHLOW \"hello\"\ndebug(1, 2);\nfputs(str(strncmp(\"abc\\0d\", \"abc\", '\\4') // this goes away\n== 0) \"x\", s);\nxstr(INCFILE(2).h)\nglue(HIGH, LOW);\n" ==
  some "printf ( \"x\" \"1\" \"= %d, x\" \"2\" \"= %s\" , x1 , x2 ) ; fputs ( \"strncmp(\\\"abc\\\\0d\\\", \\\"abc\\\", '\\\\4') == 0\" \"x\" , s ) ; \"vers2.h\" \"hello\" ;\n"
-- The operands of `##` are not expanded, and other uses of the same parameter are.
#guard run {} "#define A 1\n#define P(x) x##_ x\nP(A)\n" == some "A_ 1\n"
#guard run {} "#define X 2\n#define L 40L\n#define SUFFIX X ## L\nSUFFIX\n" == some "XL\n"
#guard run {} "#define INT64_C(c) c ## LL\nINT64_C(7) INT64_C(0x7f)\n" == some "7LL 0x7fLL\n"
-- A result of `##` that is not one token.
#guard run {} "#define P(x,y) x##y\nP(.,x)\n" == none
#guard run {} "#define P(x,y) x##y\nP(\"a\",\"b\")\n" == none
#guard run {} "#define P(x,y) x##y\nP(/,/)\n" == none
#guard run {} "#define P(x,y) x##y\nP(<<,=) P(a b,c d) P(-,>)\n" == some "<<= a bc d ->\n"
-- Operators without an operand or parameter.
#guard run {} "#define P(x) ##x\n" == none
#guard run {} "#define P(x) x##\n" == none
#guard run {} "#define P(x) x ## ## x\n" == none
#guard run {} "#define P(x) #y\n" == none
#guard run {} "#define P(x) x #\n" == none
#guard run {} "#define P #x\n" == none
-- The name comes from a replacement, and the call from the text after it.
#guard run {} "#define F(a) (a)\n#define G F\nG(1)\n" == some "( 1 )\n"
#guard run {} "#define ARGS_1(a) [a]\n#define ARGS_2(a,b) [a|b]\n#define N(a,b,n,...) n\n#define S_(n) ARGS_##n\n#define S(n) S_(n)\n#define ALL(...) S(N(__VA_ARGS__,2,1,0))(__VA_ARGS__)\nALL(x) ALL(x,y)\n" ==
  some "[ x ] [ x | y ]\n"
#guard run {} "#define F(a) (a)\n#define G F(\nG 1 )\n" == some "( 1 )\n"
-- C leaves open whether the second f is replaced again (6.10.3.4 p. 4). It is refused.
#guard run {} "#define f(a) a*g\n#define g(a) f(a)\nf(2)(9)\n" == none
-- Here the second f comes from the replacement of the first alone.
#guard run {} "#define f(a) a*g\n#define g f\nf(2)(9)\n" == some "2 * f ( 9 )\n"
-- The name of a macro in its own replacement, and without a call.
#guard run {} "#define stdin stdin\n#define A B\n#define B A\n#define F(x) x\nstdin A B F F;\nF(F)(1) F(A)\n" ==
  some "stdin A B F F ; F ( 1 ) A\n"
#guard run {} "#define EMPTY\n#define F(x) x\nF EMPTY (1) F(F EMPTY (1)) F(F EMPTY)(1)\n" ==
  some "F ( 1 ) F ( 1 ) F ( 1 )\n"
-- A call over several lines, but not over a directive.
#guard run {} "#define F(a,b) a+b\nint x = F(1,\n  2\n) ;\ny\n" == some "int x = 1 + 2 ; y\n"
#guard run {} "#define F(a,b) a+b\nF\n\n\n(1,2)\n" == some "1 + 2\n"
#guard run {} "#define F(a,b) a+b\nF(1,\n#define X\n2)\n" == none
#guard run {} "#define F(a) a\nF\n#\n(1)\n" == none
#guard run {} "#define F(a) a\nF;\n#\n(1) F(F)(1)\n" == some "F ; ( 1 ) F ( 1 )\n"
#guard run {} "#define S(x) #x\nS(a\n   b)\n" == some "\"a b\"\n"
#guard run {} "#if 0\nF(\n#endif\n1\n" == some "1\n"
-- An argument that is not used, or only as an operand, may name anything.
#guard run {} "#define F(a) a\n#define NONE(x) 0\n#define S(x) #x\nNONE(F) S(F) S(#)\n" == some "0 \"F\" \"#\"\n"

/-! ## Headers of the system -/

-- Only the use of an operator without a meaning here is refused.
#guard run {} "#define W(x) _Pragma(#x)\n#define L __TIME__\n1\n" == some "1\n"
#guard run {} "#define L __TIME__\nL\n" == none
-- The line of a token, or of the name whose replacement has it. Comments and
-- lines that go on count. The values are those of gcc.
#guard run {} "#define L __LINE__\nL\n" == some "2\n"
#guard run {} "/* a\n b */ __LINE__ \\\n__LINE__\n\n__LINE__\n" == some "2 3 5\n"
#guard run {} "#define L __LINE__\n#define F(x) __LINE__ x L\nF(\n__LINE__\n)\nF\n(__LINE__\nL\n)\n" ==
  some "3 4 3 6 7 8 6\n"
#guard run {} "#define C(a,b) a##b\nC(__LI,NE__)\n" == some "2\n"
#guard run {} "#define S(x) #x\nS(__LINE__)\n" == some "\"__LINE__\"\n"
#guard run {file := some "a\\b\".c"} "__FILE__\n" == some "\"a\\\\b\\\".c\"\n"
#guard run {} "__FILE__\n" == none
#guard run {file := some "a.c", headers := [("\"b.h\"", "#define F __FILE__ __LINE__\n\nF\n")], paths := [("\"b.h\"", "d/b.h")]}
  "#include \"b.h\"\nF\n" == some "\"d/b.h\" 3 \"a.c\" 2\n"
#guard run {file := some "a.c", headers := [("\"b.h\"", "__FILE__\n")]} "#include \"b.h\"\n" == none
-- They are no macros of a directive.
#guard run {} "#define __LINE__ 1\n" == none
#guard run {} "#undef __LINE__\n" == none
#guard run {} "#if __LINE__ == 1\n#endif\n" == none
-- `#line` changes the places of the tokens after it. The values are those of
-- gcc. A comment or a line that goes on can move the end of the directive, and
-- a skipped `#line` has no effect. Each file has its own numbers.
#guard run {file := some "a.c", paths := [("\"b.h\"", "b.h")], headers := [("\"b.h\"",
    "__LINE__ __FILE__\n#line 50 \"q\"\n__LINE__ __FILE__\n")]}
  ("#line 7\n__LINE__\n\n__LINE__\n#line 010 /* a\n b */ \"x.y\" \\\n\n__LINE__ __FILE__\n" ++
   "#line 3\n__LINE__ __FILE__\n#if 0\n#line 90 \"no\"\n#line\n#endif\n__LINE__\n" ++
   "#include \"b.h\"\n__LINE__ __FILE__\n") ==
  some "7 9 10 \"x.y\" 3 \"x.y\" 8 1 \"b.h\" 50 \"q\" 10 \"x.y\"\n"
#guard run {} "#line 2147483647\n__LINE__\n" == some "2147483647\n"
#guard run {} "#line 7\n__FILE__\n" == none
#guard ["0", "2147483648", "1 a", "x", "\"a\"", "", "1 \"a\" 2", "1 L\"a\"", "-1", "0x1"].all fun s =>
  run {} s!"#line {s}\n" == none
-- Operands from macros, and names with a backslash, are refused.
#guard run {} "#define N 7\n#line N\n" == none
#guard run {} "#line 7 \"a\\\\b\"\n" == none
-- Skipped directives need no meaning, except for the conditional ones.
#guard run {} "#if 0\n#pragma once\n#warning no\n#include X\n#define 1\n#frob\n#else\n1\n#endif\n" == some "1\n"
#guard run {} "#if 0\n#if\n#endif\n#endif\n" == none
#guard run {} "#warning no\n" == none
#guard run {} "#include X\n" == none
-- The same definition again, and another one.
#guard run {} "#define A (  1 )\n#define A ( 1 )\nA\n" == some "( 1 )\n"
#guard run {} "#define A (1)\n#define A ( 1 )\nA\n" == none
#guard run {} "#define F(x) x\n#define F(y) y\n" == none
#guard run {} "#define F(x) x\n#define F(x) x\nF(1)\n" == some "1\n"
#guard run {} "#define F() 1\n#define F 1\n" == none
