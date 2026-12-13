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
#guard run {} "#define F(a,b) a##b\nF(1,2)\n" == none
#guard run {} "#if 1 + 2\nA\n#endif\n" == some "A\n"
#guard run {} "#if 1\n#else\n#else\n#endif\n" == none
#guard run {} "#if 1\n" == none
#guard run {} "#pragma once\n" == none
#guard run {} "int x = __LINE__;\n" == none
#guard run {} "#define F(a) a\nF\n(1)\n" == none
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
#guard run {} "#define F(...) __VA_OPT__(,)\n" == none
#guard run {} "#define S(x) x*x\n#define APPLY(m,x) m(x)\nAPPLY(S,2)\n" ==
  some "2 * 2\n"
#guard run {} "#define S(x) x*x\n#define I(m) m\nI(S)\n" == none
#guard run {} "#define DECL(name,v) v,\n#define TABLE(M) M(a,1) M(b,2)\nTABLE(DECL)\n" ==
  some "1 , 2 ,\n"

#guard run {} "#define X 2\n#define STR(x) #x\n#define S(x) STR(x)\nSTR(X) S(X)\n" ==
  some "\"X\" \"2\"\n"
#guard run {} "#define X 2\n#define P(a,b) a##b\n#define CAT(a,b) P(a,b)\nP(v,X) CAT(v,X)\n" ==
  some "vX v2\n"
#guard run {} "#define P(x,y) x %:%: y\n#define xy 42\nP(x,y)\n" == some "42\n"
#guard run {} "#define Q(x) %: x\nQ(abc)\n" == some "\"abc\"\n"
#guard run {} "#define P(x,y) x##y\nP(x,+)\n" == none
#guard run {} "#define P(x,y) y##x\n" == none
#guard run {} "#define P(x) #x + 1\n" == none
#guard run {} "#define P(x) #x\nP(\"quoted\")\n" == some "\"\\\"quoted\\\"\"\n"

#print axioms stringize_iff
#guard run {} "#define Q(x) # x\nQ  (   a/**/+  b\t )\n" == some "\"a + b\"\n"
#guard run {} "#define Q(x) #x\nQ(a+b) Q ( )\n" == some "\"a+b\" \"\"\n"
#guard run {} "#define Q(...) #__VA_ARGS__\nQ(x,  y,z)\n" == some "\"x, y,z\"\n"
#guard run {} "#define S(x) #x\n#define T(x) S(x)\n#define F(x) ((x) + (x))\nT(F(2))\n" ==
  some "\"((2) + (2))\"\n"
#guard run {} "#define S(x) #x\nS(\"a\\nb\")\n" == some "\"\\\"a\\\\nb\\\"\"\n"
