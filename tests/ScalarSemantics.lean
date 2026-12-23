/-
  The shared semantics over all integer types, run on trees produced by
  the real parser, elaborator and transformation driver. These are tests
  of a definition. No theorem follows from them.
-/
import LCC.Cparser.ScalarShape
import LCC.Driver.FrontendHook

namespace LCC.Cparser.CSemantics.Scalars.Tests
open Driver.FrontendHook

structure Seen where
  before : Option Int32
  after : Option Int32
  forms : Bool × Bool
  deriving DecidableEq

/-- The elaborated unit and the one that leaves the driver, if any. -/
def trees (src : String) : Option (C.program × Option C.program) := do
  let .ok ast := Parse.parse_string "scalars.c" src | none
  let (initial, gensym) := initialEnvironment
  let .ok ((p, es), ds) := Diagnostics.Diag.run
    (StateT.run (Elab.elab_file ast) {initial, gensym}) | none
  match transformWithDebug {} initial es p ds with
  | .ok (q, _) => return (p, some q.program)
  | .error _ => return (p, none)

def observe (n : Nat) (src : String) : Option Seen := do
  let (p, some q) ← trees src | none
  return ⟨runProgram n p, runProgram n q, (shape p, shape q)⟩

/-- The body of a main function without helpers. -/
def body (s : String) : String := "int main(void){" ++ s ++ "}"

/-- Accepted by the grammar at both ends and equal to the given int. -/
def gives (src : String) (v : Int) (n : Nat := 64) : Bool :=
  match observe n src with
  | some ⟨some x, some y, (true, true)⟩ => x == I32.repr v && y == I32.repr v
  | _ => false

/-- In the grammar, but the source evaluation is undefined or unfinished. -/
def undefined (src : String) (n : Nat := 64) : Bool :=
  match observe n src with
  | some ⟨none, _, (true, _)⟩ => true
  | _ => false

def rejected (src : String) : Bool :=
  match observe 64 src with
  | some ⟨_, _, (false, _)⟩ => true
  | _ => false

/-! ## Types -/

#guard gives (body "unsigned x=0; x-=1; return x==4294967295u;") 1
#guard gives (body "unsigned x=1; return -1<x;") 0
#guard gives (body "long long x=1; return -1<x;") 1
#guard gives (body "unsigned char c=250; c+=10; return c;") 4
#guard gives (body "signed char c=127; c++; return c;") (-128)
#guard gives (body "unsigned char c=0; int r=c--; return r*1000+c;") 255
#guard gives (body "unsigned short s=65535; return ++s;") 0
#guard gives (body "short s=(short)40000; return s;") (-25536)
#guard gives (body "_Bool b=7; b+=3; return b;") 1
#guard gives (body "_Bool b=256; return b==(256==256);") 1
#guard gives (body "long long x=1; x<<=40; x+=3; return (int)(x>>38);") 4
#guard gives (body "unsigned long long x=-1; return x/3==6148914691236517205ull;") 1
#guard gives (body "unsigned x=4000000000u; return (int)(x>>28)-(-16>>2);") 18
#guard gives (body "unsigned char a=200, b=100; return a+b;") 300
#guard gives (body "unsigned char a=200; return ~a;") (-201)
#guard gives (body "long long x=0; return x ? 1 : !x;") 1
#guard gives (body "char c='a'; c-=32; return c;") 65
#guard gives (body "int x=1; long long y=(x?2:3ll)<<33; return y==17179869184ll;") 1
-- Arguments and results are converted.
#guard gives "char f(int x){return x;} int main(void){return f(300);}" 44
#guard gives "long long f(unsigned char a,short b){return a*(long long)b;} int main(void){return f(257,65537);}" 1
#guard gives "unsigned f(void){return -1;} int main(void){return f()>0;}" 1

#guard undefined (body "int x=0; return 1/x;")
#guard undefined (body "int x=-2147483647-1; return x/-1;")
#guard undefined (body "long long x=0; return 5%x;")
#guard undefined (body "int s=32; return 1<<s;")
#guard gives (body "int s=33; return (int)(1ll<<s>>s);") 1

/-! ## Side effects in expressions -/

#guard gives (body "int a,b,c; a=b=c=4; return a+b+c;") 12
#guard gives (body "int x=5; int y=x++; return x*10+y;") 65
#guard gives (body "int x=5; int y=--x; return x*10+y;") 44
#guard gives (body "int x,y=(x=5,x*2); return x+y;") 15
#guard gives (body "int i,s; for(i=0,s=0;i<5;s+=i,i++); return s;") 10
#guard gives (body "int i=9,s=0; while(i--) s+=i; return s;") 36
#guard gives (body "int i=0,n=0; do n+=2; while(++i<4); return n;") 8
#guard gives (body "int x=0; int y=x++||x++; return x*10+y;") 21
#guard gives (body "int x=0; int y=x++&&x++; return x*10+y;") 10
#guard gives (body "int x=1; int y=x++?x*2:x*3; return y;") 4
#guard gives (body "int x=3; if((x-=3)) return 1; return x+2;") 2
#guard gives (body "unsigned char c; int r=(c=300); return r;") 44
#guard gives (body "int i=1,j=2; return i++ + j++ + 10;") 13
#guard gives "int f(int a,int b){return a*10+b;} int main(void){int i=1,j=2; int r=f(i++,--j); return r*100+i*10+j;}" 1121

-- Conflicting unsequenced side effects have no meaning.
#guard undefined (body "int i=1; return i++ + i++;")
#guard undefined (body "int i=1; return (i=2)+i;")
#guard undefined (body "int i=1; return i+(i=2);")
#guard undefined (body "int i=1; i=i++; return i;")
#guard undefined (body "int i=1; i+=i++; return i;")
#guard undefined "int f(int a,int b){return a+b;} int main(void){int i=1; return f(i++,i);}"
#guard gives "int f(int a,int b){return a+b;} int main(void){int i=1; return f((i++,i),3);}" 5

/-! ## Jumps -/

#guard gives (body "int i=0,s=0; l: if(i>=10) goto e; s+=i*i; i++; goto l; e: return s;") 285
#guard gives (body "int i,j,s=0; for(i=0;i<5;i++) for(j=0;j<5;j++){s++; if(i*j==6) goto e;} e: return s*100+i*10+j;") 1423
#guard gives (body "int i=0; goto in; while(i<5){ i+=10; in: i++; } return i;") 12
#guard gives (body "int i=0; goto in; for(;i<5;i+=2){ i+=10; in: i++; if(i<4) continue; break; } return i;") 14
#guard gives (body "int i=3; goto in; do{ i+=10; in: i--; } while(i==2); return i;") 11
#guard gives (body "int x=0; if(x){ a: x+=1; goto b; } goto a; b: return x+5;") 6
#guard gives (body "goto l; int x=3; l: x=4; return x;") 4
-- A label does not interrupt anything.
#guard gives (body "int x=1; a: b: x++; c: ; return x;") 2

-- The variable lives as long as its block is executed.
#guard gives (body "int i=0; { int x; l: if(i==0) x=7; i++; if(i<2) goto l; return x; }") 7
#guard undefined (body "int i=0; l: ; { int x; if(i==0) x=7; i++; if(i<2) goto l; return x; }")
#guard undefined (body "int i=0; l: ; int x; if(i==0) x=7; i++; if(i<2) goto l; return x;")
#guard gives (body "int i=0; l: ; int x=i; i++; if(i<3) goto l; return x;") 2
#guard undefined (body "goto l; { int x=3; l: return x; }")
#guard undefined (body "goto l; int x=3; l: return x;")
#guard undefined (body "int i=0; { int x; in: if(i) return x; x=1; i=1; } goto in;")
#guard undefined (body "l: goto l;") 200

-- A variable is in scope in its own initializer, without a value there.
#guard gives (body "if(0){int y=y;} return 3;") 3
#guard undefined (body "int y=y; return 3;")

/-! ## Switch -/

#guard gives (body "int x=2,s=0; switch(x){case 1: s=1; case 2: for(int i=0;i<4;i++){if(i==1)continue; s+=i;} case 3: s*=10; break; default: s=99;} return s;") 50
#guard gives (body "int s=0; for(int i=0;i<6;i++) switch(i){case 1: continue; case 2: {int t=i*10; s+=t; break;} case 4: if(s) s++; else s=0; break; case 5: while(s<100) s+=7; default: s++;} return s;") 101
#guard gives (body "int x=1,y=2; switch(x){case 1: switch(y){case 1: return 1; case 2: break; default: return 3;} x=20; break; case 2: return 9;} return x;") 20
#guard gives (body "long long x=4294967297ll; switch(x){case 1: return 1; case 4294967297ll: return 2;} return 3;") 2
#guard gives (body "int x=-1; switch(x){case -1: return 1; default: return 2;}") 1
#guard gives (body "unsigned char c=255; switch(c){case -1: return 1; case 255: return 2;} return 3;") 2
#guard gives (body "int x=7; switch(x){case 1: x=0;} return x;") 7
#guard gives (body "int x=0; switch(x++){case 0: x+=5; } return x;") 6
#guard gives (body "int i=0; again: switch(i){case 0: i=2; goto again; case 1: return 1; case 2: goto out;} out: return i+10;") 12
#guard gives (body "int i=0; switch(3){case 0: in: i+=1; break; case 3: i=5; goto in; } return i;") 6

/-- The driver refuses this form without a flag. -/
def duff : String := body
  "int n=7,s=0,i=(n+3)/4; switch(n%4){case 0: do{ s++; case 3: s++; case 2: s++; case 1: s++; }while(--i>0);} return s;"

#guard (trees duff).any fun r => r.2.isNone && shape r.1 && runProgram 64 r.1 == some (I32.repr 7)

/-! ## Prototypes -/

#guard gives "int odd(int n); int even(int n){return n==0?1:odd(n-1);} int odd(int n){return n==0?0:even(n-1);} int main(void){return even(10)*10+odd(7);}" 11
#guard gives "long long g(unsigned char); int main(void); int main(void){return g(300);} long long g(unsigned char c){return c;}" 44
#guard gives "int g(int), h(double); int main(void){return 5;}" 5
#guard rejected "int g(int); int main(void){return g(1);}"
#guard rejected "int main(void); int f(void){return main();}"
#guard gives "int f(void){return 1;} int main(void){int f=2; return f;}" 2

/-! ## Outside the fragment -/

#guard rejected (body "int a[2]; a[0]=1; return a[0];")
#guard rejected (body "int x=1; int *p=&x; return *p;")
#guard rejected (body "double d=1.5; return (int)d;")
#guard rejected "int g; int main(void){return g;}"
#guard rejected "void f(int x){} int main(void){f(1); return 1;}"
#guard rejected (body "const int x=1; return x;")
#guard rejected (body "volatile int x=1; return x;")

end LCC.Cparser.CSemantics.Scalars.Tests

open LCC.Cparser.CSemantics.Scalars.Tests in
def main (args : List String) : IO Unit := do
  for path in args do
    let some r := observe 256 (← IO.FS.readFile path) |
      throw (IO.userError s!"no typed program for {path}")
    unless r.forms == (true, true) do throw (IO.userError s!"unsupported shape in {path}")
    let some x := r.before | throw (IO.userError s!"no result for {path}")
    unless r.after == some x do throw (IO.userError s!"result mismatch for {path}")
    IO.println s!"{path} typed {x.toNat}"
