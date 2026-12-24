import LCC.Driver.Integration.ObjectTyped

namespace LCC.Integration.ObjectTypedTests

open Cparser

/-- All static checks from Elab to the expanded program, the typed result
    of the elaborated unit, and an independent run of the machine. -/
private def returns (text : String) (steps := 512) (budget := 8192)
    (opts : Pipeline.Options := {}) : Option Int := do
  let c ← capture opts "object.c" text
  let q ← compileObjects opts "object.c" c budget
  let r ← CSemantics.Objects.runProgram steps c.typed
  let s ← AsmexpandProof.start q
  let actual ← AsmexpandProof.fastRun
    (AsmexpandProof.tick AsmexpandProof.exec (Genv.globalenv q)) AsmexpandProof.exitResult budget s
  guard (actual == r)
  return I32.signed r

/-- The unit passes every static check, but it has no typed result. This
    separates undefined behaviour from unsupported syntax. -/
private def undefined (text : String) (steps := 256) : Bool := Option.isSome do
  let c ← capture {} "object.c" text
  guard (objectPasses {} "object.c" c && objectConversion c)
  guard (CSemantics.Objects.runProgram steps c.typed).isNone
  guard (CSemantics.Objects.runProgram steps c.tr.cAst).isNone

/-- C leaves the elaborated unit undefined, but Unblock has moved the
    declaration of a dead object out, and the later units have a value. -/
private def refined (text : String) (r : Int) (steps := 256) : Bool := Option.isSome do
  let c ← capture {} "object.c" text
  guard (objectPasses {} "object.c" c && objectConversion c)
  guard (CSemantics.Objects.runProgram steps c.typed).isNone
  guard ((CSemantics.Objects.runProgram steps c.tr.cAst).map I32.signed == some r)

/-- Accepted by the compiler, rejected by a static check. -/
private def unsupported (text : String) : Bool := Option.isSome do
  let c ← capture {} "object.c" text
  guard !(objectPasses {} "object.c" c && objectConversion c)

private def body (s : String) : String := "int main(void){ " ++ s ++ " }"

/-! The unchanged corpus files. Those with directives or long runs are in
    check-objects.sh. -/

#guard returns (include_str "../c/01_return42.c") == some 42
#guard returns (include_str "../c/02_arith.c") == some 30
#guard returns (include_str "../c/03_if_while.c") == some 83
#guard returns (include_str "../c/04_for_break_continue.c") == some 100
#guard returns (include_str "../c/05_switch.c") == some 83
#guard returns (include_str "../c/06_goto.c") == some 85
#guard returns (include_str "../c/07_args.c") == some 82
#guard returns (include_str "../c/09_arrays.c") == some 90
#guard returns (include_str "../c/10_pointers.c") == some 26
#guard returns (include_str "../c/12_struct_ptr.c") == some 42
#guard returns (include_str "../c/13_globals_init.c") == some 68
#guard returns (include_str "../c/16_longlong.c") == some 34
#guard returns (include_str "../c/17_unsigned.c") == some 84
#guard returns (include_str "../c/18_float.c") == some 99
#guard returns (include_str "../c/20_sizeof_casts.c") == some 12
#guard returns (include_str "../c/23_static_extern.c") == some 52
#guard returns (include_str "../c/24_const_typedef_enum.c") == some 32
#guard returns (include_str "../c/29_nested_struct_union.c") == some 7
#guard returns (include_str "../c/31_func_ptr_table.c") == some 35
#guard returns (include_str "../c/33_array2d.c") == some 20
#guard returns (include_str "../c/34_ternary_comma.c") == some 72
#guard returns (include_str "../c/35_logic_shortcircuit.c") == some 36

/-! Objects of all storage classes, and pointers into them. -/

#guard returns ("int g=5; static int s; const int c=7; int f(void){ return s++ * c; } " ++
  body "g+=f(); g+=f(); return g*10+s;") == some 122
#guard returns ("int a[3]={1,2}; int *p=a+1; int **pp=&p; " ++ body "**pp=9; ++*pp; **pp=4; return a[0]*100+a[1]*10+a[2];")
  == some 194
#guard returns ("int count(void){ static int n=3; return ++n; } " ++ body "count(); return count();") == some 5
#guard returns ("struct s { char c; struct s *next; double d; }; struct s x={'a',&x,2.5}; " ++
  body "return x.next->next->c + (int)(x.next->d*2);") == some 102
#guard returns (body "struct p { int x,y; } a={1,2}, b; b=a; b.x=5; return a.x*100+b.x*10+b.y;") == some 152
#guard returns ("void swap(int *a,int *b){ int t=*a; *a=*b; *b=t; } " ++ body "int x=1,y=2; swap(&x,&y); return x*10+y;")
  == some 21
#guard returns (body "const char *s=\"hello\"; int n=0; while(*s++) n++; return n;") == some 5
#guard returns ("const char *names[2]={\"ab\",\"cd\"}; " ++ body "return names[1][0]+names[0][2];") == some 99
#guard returns ("int add(int a,int b){ return a+b; } int sub(int a,int b){ return a-b; } " ++
  "int (*ops[])(int,int)={add,sub}; " ++ body "return ops[0](5,3)*10+ops[1](5,3);") == some 82
#guard returns (body "union { unsigned u; unsigned char b[4]; } x; x.u=0x01020304; return x.b[0]*10+x.b[3];")
  == some 41
#guard returns (body "float f=0.5f; double d=1.25; f+=d; return (int)(f*8);") == some 14
#guard returns (body "int a[4]={0,1,2,3}; int *p=a, *q=a+3; int n=0; while(p<q) n+=*p++ * 2; return n*10+(int)(q-a);")
  == some 63

/-! Side effects through memory in operands. Each expression has several
    evaluation orders in Csem, which all lead to this result. -/

#guard returns (body "int a[3]={1,2,3}; int i=0,j=2; a[i++] += a[j--]; return a[0]*100+i*10+j;") == some 411
#guard returns ("int inc(int *p){ return ++*p; } " ++ body "int x=1,y=5; int r=inc(&x)*inc(&y); return r*10+x;")
  == some 122
#guard returns ("int fill(int *p,int n){ return n ? (*p=n, fill(p+1,n-1)+*p) : 0; } " ++
  body "int a[4], b[4]; int r=fill(a,4)*fill(b,3); return r+a[1]+b[2];") == some 64
#guard returns ("int g=2; int rd(void){ return g; } " ++ body "return rd()*rd()+g;") == some 6

/-! The result is not unique if two operands touch the same bytes. The
    typed rules give no value then. `f()-f()` is -1 or 1 in Csem. -/

#guard undefined ("int g; int f(void){ return ++g; } " ++ body "return f()-f();")
-- This one is unique in Csem. The condition is sufficient, not necessary.
#guard undefined ("int g; int f(void){ return ++g; } " ++ body "return f()+f();")
#guard undefined ("int g; int f(void){ return ++g; } " ++ body "return f()+g;")
#guard undefined ("int set(int *p,int v){ return *p=v; } " ++ body "int x=0; return set(&x,1)+set(&x,2);")
#guard undefined (body "int a[2]={0,0}; int i=0; a[i]=i++; return a[0];")
#guard undefined (body "int x=1; int *p=&x; return x++ + *p;")

/-! Undefined behaviour of accesses. -/

#guard undefined (body "int a[2]={1,2}; return a[2];")
#guard undefined (body "int a[2]={1,2}; int i=-1; a[i]=3; return 0;")
#guard undefined (body "int *p=0; return *p;")
#guard refined (body "int *p; { int x=1; p=&x; } return *p;") 1
#guard undefined ("int *f(void){ int x=1; return &x; } " ++ body "return *f();")
#guard undefined (body "int a[2]; a[0]=1; return a[0]+a[1];")
#guard undefined ("const int c=1; " ++ body "*(int*)&c=2; return c;")
#guard undefined (body "char *s=\"ab\"; s[0]='c'; return s[0];")
#guard undefined (body "int a[2]; int b[2]; return a<b;")
#guard undefined ("int f(int x){ return x; } " ++ body "return ((int(*)(void))f)();")
#guard undefined (body "int x=1; float *p=(float*)&x; int *q=(int*)((char*)&x+1); return *q;")

/-! Functions without a definition have no result without a model of them. See ObjectLinked.lean. -/

#guard undefined "int f(void); int main(void){ return f(); }"
#guard undefined "int printf(const char*,...); int main(void){ printf(\"a\"); return 0; }"
-- Csem has no value for more arguments than parameters.
#guard unsupported "int printf(const char*,...); int main(void){ printf(\"%d\",1); return 0; }"

/-! Forms that a check rejects. -/

-- An access to a volatile global is an event in CompCert C, and other ones are not.
#guard unsupported ("volatile int g=1; " ++ body "return g;")
#guard returns (body "volatile int v=1; return v;") == some 1
-- A store into a bit-field reads its carrier, which must have a value.
#guard undefined (body "struct { int a:3; } x; x.a=1; return x.a;")
#guard returns ("struct { int a:3; } x; " ++ body "x.a=1; return x.a;") == some 1
#guard (returns (include_str "../c/09_arrays.c") 2).isNone
#guard (returns (include_str "../c/09_arrays.c") 512 64).isNone

/-- The theorems for one file, as a source proof would use them. -/
example [ExternalCalls] {opts : Pipeline.Options} {name text : String} {c : Capture} {fuel : Nat}
    {q : Asm.program} (h : Execution opts name text c)
    (run : CSemantics.Objects.Returns c.typed (I32.repr 90))
    (compiled : compileObjects opts name c fuel = some q) :
    ∀ b, ProgramBehaves (AsmexpandProof.semantics q) b ↔ b = .Terminates E0 (I32.repr 90) :=
  (compileObjects_levels h run compiled).2.expanded

#print axioms Cfrontend.C2CProof.Objects.expr_runs
#print axioms Cfrontend.C2CProof.Objects.sound
#print axioms Cfrontend.C2CProof.Objects.Linked.calls
#print axioms Cfrontend.C2CProof.Objects.place_sized
#print axioms Cfrontend.C2CProof.Objects.fits_behaviors
#print axioms Cfrontend.C2CProof.Objects.objectUnit_behaviors
#print axioms compileObjects_levels
#print axioms compileObjects_behaviors
#print axioms compileObjects_increase
#print axioms AsmexpandProof.fastCheck_eq

end LCC.Integration.ObjectTypedTests
