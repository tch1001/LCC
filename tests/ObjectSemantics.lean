/-
  The semantics of objects in memory, run on trees from the real parser,
  elaborator and transformation driver. These are tests of a definition.
  No theorem follows from them.
-/
import LCC.Cparser.ObjectProgram
import LCC.Driver.FrontendHook

namespace LCC.Cparser.CSemantics.Objects.Tests
open Driver.FrontendHook

/-- The elaborated unit and the one that leaves the driver, if any. -/
def trees (src : String) : Option (C.program × Option C.program) := do
  let .ok ast := Parse.parse_string "objects.c" src | none
  let (initial, gensym) := initialEnvironment
  let .ok ((p, es), ds) := Diagnostics.Diag.run
    (StateT.run (Elab.elab_file ast) {initial, gensym}) | none
  match transformWithDebug {} initial es p ds with
  | .ok (q, _) => return (p, some q.program)
  | .error _ => return (p, none)

def observe (n : Nat) (src : String) : Option (Option Int32 × Option Int32) := do
  let (p, some q) ← trees src | none
  return (runProgram n p, runProgram n q)

/-- The body of a main function without helpers. -/
def body (s : String) : String := "int main(void){" ++ s ++ "}"

/-- Both trees return the given int. -/
def gives (src : String) (v : Int) (n : Nat := 64) : Bool :=
  observe n src == some (some (I32.repr v), some (I32.repr v))

/-- The unit from Elab has names and a layout, but no result. -/
def undefined (src : String) (n : Nat := 64) : Bool :=
  match trees src with
  | some (p, _) => (image p).isSome && (runProgram n p).isNone
  | none => false

/-! ## Pointers and arrays -/

#guard gives (body "int a[3]; int *p=a; *p=5; p[1]=6; *(p+2)=7; return a[0]*100+a[1]*10+a[2];") 567
#guard gives (body "int a[5]={1,2,3}; int s=0; for(int *p=a;p<a+5;p++) s=s*10+*p; return s;") 12300
#guard gives (body "int a[2][3]={{1,2,3},{4,5,6}}; int (*r)[3]=a; return r[1][2]*10+*a[1];") 64
#guard gives (body "int a[4]={1,2,3,4}; int *p=&a[3],*q=a; return (int)(p-q)*10+(q<p)+(p==&a[3]);") 32
#guard gives (body "int x=1; int *p=&x; int **q=&p; **q=7; return x+(*q==&x)+!p;") 8
#guard gives (body "int a[3]={0,0,0}; int i=0; a[i++]=1; a[i++]=2; a[i]=i; return a[0]*100+a[1]*10+a[2]+i;") 124
#guard gives (body "char s[]=\"abc\"; char *t=\"xyz\"; return s[1]+t[2]+s[3]+(int)sizeof s;") 224
#guard gives (body "unsigned int x=0x01020304; unsigned char *p=(unsigned char*)&x; return p[0]*10+p[3];") 41
#guard gives (body "long long x=-1; int *p=(int*)&x; p[0]=0; return x==-4294967296ll;") 1
#guard gives (body "int *p=0; if(p) return 1; return p==0 ? 2 : 3;") 2
#guard gives (body "int a[3]={1,2,3}; int *p=a; int x=*p++; x=x*10+*++p; return x*10+(int)(p-a);") 132
#guard gives (body "const int k=4; const int *p=&k; return *p;") 4

-- Accesses outside an object, or to an object without a value.
#guard undefined (body "int a[3]={1,2,3}; return a[3];")
#guard undefined (body "int a[3]={1,2,3}; a[-1]=0; return 0;")
#guard undefined (body "int a[3]; a[0]=1; return a[1];")
#guard undefined (body "int *p=0; return *p;")
#guard undefined (body "int *p; return p==0;")
#guard undefined (body "char *s=\"abc\"; s[0]=1; return 0;")
#guard undefined (body "int a[3],b[3]; return a<b;")
#guard undefined "const int k=4; int main(void){*(int*)&k=5; return k;}"

/-! ## Lifetimes -/

#guard gives (body "int *p; int s=0; for(int i=0;i<3;i++){int x=i; p=&x; *p+=10; s+=x;} return s;") 33
#guard undefined (body "int *p; {int x=1; p=&x;} return *p;")
#guard undefined (body "int *p; {int x=1; p=&x;} return p==0;")
#guard undefined (body "int *p; {int x=1; p=&x;} *p=2; return 0;")
-- The pointer to the object of the first round does not reach the second one.
#guard undefined (body "int *p; int s=0; for(int i=0;i<2;i++){int x=i+1; if(i==0) p=&x; else s=*p;} return s;")
#guard undefined "int *f(void){int x=1; return &x;} int main(void){return *f();}"
#guard undefined "int *f(void){{int x=1; return &x;}} int main(void){return f()!=0;}"
#guard gives (body "int i=0; {int x; l: if(i==0) x=7; i++; if(i<2) goto l; return x;}") 7
#guard undefined (body "int i=0; l: ; {int x; if(i==0) x=7; i++; if(i<2) goto l; return x;}")
#guard gives (body "int i=0; int *p; {int x; l: if(i==0){x=7; p=&x;} i++; if(i<2) goto l; return *p;}") 7
#guard gives (body "int k=0; goto in; {int x; in: x=5; k+=x;} return k;") 5

/-! ## Structures, globals and functions -/

#guard gives "struct P{int x;char c;int z[2];}; int main(void){struct P p={1,2,{3}}; struct P q=p; q.z[1]=9; p=q; return p.x*1000+p.c*100+p.z[0]*10+p.z[1];}" 1239
#guard gives "struct N{int v; struct N *next;}; int main(void){struct N a={1,0},b={2,&a}; b.next->v=5; return b.v*10+a.v+(b.next->next==0);}" 26
#guard gives "union U{int i; unsigned char c[4];}; int main(void){union U u; u.i=258; return u.c[0]*10+u.c[1];}" 21
#guard gives "int g=3; int *gp=&g; static int t[4]={1,2}; int main(void){*gp+=t[1]; t[3]=g; return t[3]*10+t[2];}" 50
#guard gives "int n; static void inc(int by){n+=by; if(n>5) return; n++;} int main(void){inc(2); inc(4); return n;}" 7
#guard gives "void swap(int *x,int *y){int t=*x; *x=*y; *y=t;} int main(void){int a=1,b=2; swap(&a,&b); return a*10+b;}" 21
#guard gives "typedef int (*op)(int,int); int add(int a,int b){return a+b;} int mul(int a,int b){return a*b;} op t[2]={add,mul}; int ap(op f,int a,int b){return f(a,b)+(*f)(1,1);} int main(void){return ap(t[0],3,4)*100+ap(t[1],3,4);}" 913
#guard gives "typedef unsigned char u8; enum E{A,B=5,C}; u8 f(enum E e){return 250+e;} int main(void){return f(C)+C;}" 6
#guard gives "int f(void){static int n=5; return n++;} int main(void){f(); f(); return f();}" 7
#guard gives "char *s=\"ab\"; char *names[2]={\"x\",\"yz\"}; int main(void){return s[1]+names[1][0];}" 219
#guard gives "int a[3]={3,1,2}; int main(void){for(int i=0;i<3;i++)for(int j=0;j+1<3-i;j++)if(a[j]>a[j+1]){int t=a[j];a[j]=a[j+1];a[j+1]=t;} return a[0]*100+a[1]*10+a[2];}" 123

#guard gives "typedef struct{int a,b;} S; typedef int R[2]; struct T{S s; R r;}; int main(void){S t[3]={{1,2}}; R m[2]={{3}}; struct T u={{4}}; return t[0].b*1000+t[2].b*100+m[0][0]*10+m[1][1]+u.s.a+u.r[1];}" 2034
#guard gives "extern int f(void); int f(void){return 3;} int main(void){return f();}" 3

-- A void function has no value, and a call must have the type of the definition.
#guard undefined "int f(int x){if(x) return 1;} int main(void){f(0); return 2;}"
#guard undefined "int f(int x){return x;} int main(void){return ((int(*)(void))f)();}"
#guard undefined "int main(void){int (*f)(void)=0; return f();}"

/-! ## Storage classes, attributes, floating point -/

#guard gives (body "register int i=2; register int a[2]={3,4}; return a[i-1]*10+i;") 42
#guard gives "int f(c, n) char c; int n; {return c+n;} int main(void){return f(300,1);}" 45
#guard gives "__attribute__((noinline)) static int f(int x){return x+1;} int main(void){return f(2);}" 3
#guard gives "static inline int f(int x){return x+1;} int main(void){return f(2);}" 3
#guard gives (body "double d=1.5; float f=2.25f; return (int)((d+f)*4)+(d<f)+(0x1p-2==0.25);") 17
#guard gives (body "double a[2]={1e3,-0.5}; double *p=a; int n=p[0]*p[1]; return n+600;") 100
#guard gives (body "float x=0.1f; double y=0.1; return (x==y)*2+((float)y==x);") 1
#guard gives "double g=2.5; static double half(double x){return x/2;} int main(void){g=half(g)*8; return g;}" 10

/-! ## Unsequenced accesses -/

#guard undefined (body "int a[2]={0,0}; int i=0; a[i]=i++; return 0;")
#guard undefined (body "int x=1; int *p=&x; return x + (*p=2);")
#guard undefined (body "int x=1; int *p=&x; x=(*p)++; return x;")
#guard undefined "int g; int f(void){return ++g;} int main(void){return f()+f();}"
#guard undefined "int g; int f(void){return ++g;} int main(void){return g+f();}"
#guard gives "int g; int f(void){return ++g;} int main(void){g=f(); g+=1; return g;}" 2
#guard gives "int g; int f(int x){return g+x;} int main(void){g=4; return f(1)*10+f(2);}" 56
#guard gives (body "int a[2]={1,2}; int *p=a,*q=a+1; return (*p=5)+(*q=6);") 11
#guard gives (body "int x=1; x=(x++,x+1); return x;") 3
#guard gives "int g=1; int main(void){int r=(g=2)&&(g+=3); return g*10+r;}" 51

end LCC.Cparser.CSemantics.Objects.Tests

open LCC.Cparser.CSemantics.Objects LCC.Cparser.CSemantics.Objects.Tests in
def main (args : List String) : IO Unit := do
  for path in args do
    let some (r, s) := observe 256 (← IO.FS.readFile path) |
      throw (IO.userError s!"no typed program for {path}")
    let some x := r | throw (IO.userError s!"no result for {path}")
    unless s == some x do throw (IO.userError s!"result mismatch for {path}")
    IO.println s!"{path} objects {x.toNat}"
