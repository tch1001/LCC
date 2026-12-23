import LCC.Driver.Integration.ScalarTyped

namespace LCC.Integration.ScalarTypedTests

open Cparser
open Cfrontend.C2CProof.Scalars (scalarProgram)

/-- All static checks from Elab to the expanded program, the typed result
    of the elaborated unit, and an independent run of the machine. -/
private def returns (text : String) (steps := 256) (budget := 8192)
    (opts : Pipeline.Options := {}) : Option Int := do
  let c ← capture opts "scalar.c" text
  let q ← compileScalars opts "scalar.c" c budget
  let r ← CSemantics.Scalars.runProgram steps c.typed
  let s ← AsmexpandProof.start q
  let actual ← AsmexpandProof.targetRun q budget s
  guard (actual == r)
  return I32.signed r

/-- The unit passes every static check, but it has no typed result. This
    separates undefined behaviour from unsupported syntax. -/
private def undefined (text : String) (steps := 256) : Bool := Option.isSome do
  let c ← capture {} "scalar.c" text
  guard (scalarPasses {} "scalar.c" c && scalarProgram c.tr.cAst)
  guard (CSemantics.Scalars.runProgram steps c.typed).isNone
  guard (CSemantics.Scalars.runProgram steps c.tr.cAst).isNone

/-- Accepted by the compiler, outside the fragment. -/
private def unsupported (text : String) : Bool := Option.isSome do
  let c ← capture {} "scalar.c" text
  guard !(scalarPasses {} "scalar.c" c && scalarProgram c.tr.cAst)

private def body (s : String) : String := "int main(void){ " ++ s ++ " }"

/-! The unchanged corpus files. 08 and 32 are in ScalarNative.lean, since
    they need more steps or a larger stack for the interpreter. -/

#guard returns (include_str "../c/01_return42.c") == some 42
#guard returns (include_str "../c/02_arith.c") == some 30
#guard returns (include_str "../c/03_if_while.c") == some 83
#guard returns (include_str "../c/04_for_break_continue.c") == some 100
#guard returns (include_str "../c/05_switch.c") == some 83
#guard returns (include_str "../c/06_goto.c") == some 85
#guard returns (include_str "../c/07_args.c") == some 82
#guard returns (include_str "../c/16_longlong.c") == some 34
#guard returns (include_str "../c/17_unsigned.c") == some 84
#guard returns (include_str "../c/34_ternary_comma.c") == some 72

/-! Side effects in operands. Each expression has several evaluation
    orders in Csem, which all lead to this result. -/

#guard returns (body "int a=1,b=2; int c=a++ + b++ * 10; return c*100+a*10+b;") == some 2123
#guard returns (body "int a=1,b=2,c=3; return (a+=5) * (b=7) - (c--, c);") == some 40
#guard returns (body "int a; int b; int c; a = b = c = 5; return (a = b + 1) + (b, c);") == some 11
#guard returns (body "int x=3; int y = x ? x++ : x--; return x*10+y;") == some 43
#guard returns (body "int x=0, y=0; (x++ && y++) || (y=9); return x*10+y;") == some 19
#guard returns ("int f(int a,int b){ a+=b; return a--; } " ++
  body "int i=1,j=2,k=3; int r = f(i++,j++)*f(++k,3); return r-i;") == some 19
#guard returns ("int fib(int n){ return n<2 ? n : fib(n-1)+fib(n-2); } " ++
  body "return fib(3)*fib(4)+fib(5);") == some 11

/-! Goto and switch. The last case jumps into a loop inside a switch. -/

#guard returns (body "int i=0,s=0; top: if(i<5){ s+=i; i++; goto top; } return s;") == some 10
#guard returns (body "int s=0; goto in; while(s<9){ s+=10; in: s+=3; } return s;") == some 16
#guard returns (body "int s=0; for(int i=0;i<4;i++){ if(i==2) goto next; s+=i; next: ; } return s;") == some 4
#guard returns (body "int s=0,i=3; goto mid; do { s+=1; mid: s+=10; } while(--i); return s;") == some 32
#guard returns (body "int i=0; switch(3){ case 0: in: i+=1; break; case 3: i=5; goto in; } return i;") == some 6
#guard returns (body "int n=0; again: switch(n++){ case 0: goto again; case 1: n+=10; default: n+=5; } return n;") == some 17
#guard returns (body
  "int r=0; for(int i=0;i<6;i++) switch(i%3){ case 0: continue; case 1: r+=1; break; default: r+=i; } return r;") == some 9
#guard returns (body "long long k=1LL<<40; switch(k){ case 1099511627776LL: return 1; case 0: return 2; } return 3;") == some 1
#guard returns (body "unsigned k=0u; switch(k-1){ case 4294967295u: return 1; } return 3;") == some 1

/-! Conversions at assignments, arguments and results. -/

#guard returns ("unsigned char low(int x){ return x; } signed char neg(unsigned char c){ return c; } " ++
  body "return low(0x1ff)-neg(200);") == some 311
#guard returns (body "unsigned char c=250; c+=10; short s=40000; return c+s;") == some (-25532)
#guard returns (body "unsigned u=0; u--; return (int)(u>>28)+(u>0);") == some 16
#guard returns (body "_Bool b=256; int i=!b; return b*2+i;") == some 2
#guard returns ("long long m(long long a,int b){ return a*b; } " ++ body "return (int)(m(1LL<<33,3)>>32);") == some 6

/-! Mutual recursion through prototypes. They may follow the definition. -/

#guard returns ("int odd(int n); int even(int n){ return n==0 ? 1 : odd(n-1); } " ++
  "int odd(int n){ return n==0 ? 0 : even(n-1); } " ++ body "return even(10)*10+odd(7);") == some 11
#guard returns ("int odd(unsigned); int even(unsigned n){ return n ? odd(n-1) : 1; } " ++
  "int odd(unsigned n){ return n ? even(n-1) : 0; } int odd(unsigned); " ++ body "return odd(9);") == some 1
#guard returns ("int unused(int); " ++ body "return 3;") == some 3

/-! Undefined behaviour anywhere in a run leaves the unit without a result. -/

#guard undefined (body "int x; return x;")
#guard undefined (body "int x=1; x/=0; return 1;")
#guard undefined (body "long long x=-9223372036854775807LL-1; return (int)(x/-1);")
#guard undefined (body "long long x=1; return (int)(x<<64);")
#guard undefined (body "int s=0; goto in; { int x=5; in: s=x; } return s;")
#guard undefined ("int f(int n){ if(n) return 1; } " ++ body "return f(0);")
#guard undefined ("int f(int n){ return f(n); } " ++ body "return f(0);")

/-! Unsequenced effects on one variable are undefined in C. In Csem they
    have several behaviors, and the typed rules give them no value. -/

#guard undefined (body "int x=1; x = x++; return x;")
#guard undefined (body "int x=1; return x++ + x;")
#guard undefined (body "int x=1; return (x=2) + (x=3);")
#guard undefined ("int f(int a,int b){ return a-b; } " ++ body "int x=1; return f(x++,x);")
#guard undefined ("int f(int a,int b){ return a-b; } " ++ body "int i=1; return f(1,i++)-i;")
-- C defines this one. The typed rules reject it, as they do not look at
-- the sequence point between the write in the operand and the assignment.
#guard undefined (body "int x=1; x = (x++, x+1); return x;")

/-! Other unsupported forms, budgets and options. -/

#guard unsupported "int g; int main(void){ return g; }"
#guard unsupported "extern int f(void); int f(void){ return 1; } int main(void){ return f(); }"
#guard unsupported "static int f(void){ return 1; } int main(void){ return f(); }"
#guard unsupported "void f(void){} int main(void){ f(); return 1; }"
#guard unsupported (body "int x=1; int *p=&x; return *p;")
#guard unsupported (body "int a[2]={1,2}; return a[1];")
#guard unsupported (body "double d=2.5; return (int)d;")
#guard unsupported (body "static int s; return s;")
#guard unsupported (body "volatile int v=1; return v;")
#guard unsupported "int f(int x){ return x; } int main(void){ int (*p)(int)=f; return p(1); }"
#guard (returns (include_str "../c/06_goto.c") 2).isNone
#guard (returns (include_str "../c/06_goto.c") 256 64).isNone
#guard (returns (include_str "../c/01_return42.c") 256 8192
  {flags := {main_function_name := "start"}}).isNone

/-- The theorems for one file, as a source proof would use them. -/
example [ExternalCalls] {opts : Pipeline.Options} {name text : String} {c : Capture} {fuel : Nat}
    {q : Asm.program} (h : Execution opts name text c)
    (run : CSemantics.Scalars.Returns c.typed (I32.repr 85))
    (compiled : compileScalars opts name c fuel = some q) :
    ∀ b, ProgramBehaves (AsmexpandProof.semantics q) b ↔ b = .Terminates E0 (I32.repr 85) :=
  (compileScalars_levels h run compiled).2.expanded

#print axioms Cfrontend.C2CProof.Scalars.convert_unit
#print axioms Cfrontend.C2CProof.Scalars.convertScalars_correct
#print axioms Execution.scalar_csem
#print axioms levels
#print axioms Levels.runs
#print axioms compileScalars_levels
#print axioms compileScalars_behaviors
#print axioms compileScalars_increase

end LCC.Integration.ScalarTypedTests
