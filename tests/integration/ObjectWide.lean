import LCC.Driver.Integration.ObjectStatic

/-!
  Units with calls like `printf("%d", x)`. The checks are those of the
  theorems. The expected texts are those of the files in tests/c, which gcc
  and LCC print as well (see check-wide.sh).
-/

namespace LCC.Integration.ObjectWideTests

open Cparser
open CSemantics.Objects (runLinked)
open CSemantics.Objects.Console (printed)

/-- The result and the text that the theorems give to a unit. -/
private def prints (text : String) (steps := 512) : Option (Int × String) := do
  let c ← capture {} "wide.c" text
  let _ ← compileWide {} "wide.c" c
  let (r, t) ← runLinked console.model steps c.typed
  return (I32.signed r, String.ofList ((printed t).map Char.ofNat))

/-- As above, for the program after the expansion. -/
private def expanded (text : String) (steps := 512) (budget := 8192) : Option (Int × String) := do
  let c ← capture {} "wide.c" text
  let _ ← compileWideExpanded console {} "wide.c" c budget
  let (r, t) ← runLinked console.model steps c.typed
  return (I32.signed r, String.ofList ((printed t).map Char.ofNat))

/-- The unit passes every static check, but it has no typed result. -/
private def undefined (text : String) (steps := 256) : Bool := Option.isSome do
  let c ← capture {} "wide.c" text
  let _ ← compileWide {} "wide.c" c
  guard (runLinked console.model steps c.typed).isNone

private def unsupported (text : String) : Bool := Option.isSome do
  let c ← capture {} "wide.c" text
  guard (compileWide {} "wide.c" c).isNone

private def body (s : String) : String :=
  "int printf(const char *, ...); int main(void){ " ++ s ++ " }"

#guard prints (body "printf(\"%d\\n\", 7); return 0;") == some (0, "7\n")
#guard prints (body "return printf(\"%d %u %c %s\\n\", -1, 2u, 'x', \"abc\");") == some (11, "-1 2 x abc\n")
#guard prints (body "char c = 'a'; short s = 3; float f = 0.5f; printf(\"%c%d%.2f\", c, s, f); return 0;")
  == some (0, "a30.50")
#guard prints (body "printf(\"%lld\\n\", 1LL << 40); printf(\"plain\\n\"); return 0;")
  == some (0, "1099511627776\nplain\n")
#guard prints (body "for(int i=0;i<3;i++) printf(\"%d,\", i*i); return printf(\"%d %d\", 1, 2) + printf;" ) == none
#guard prints (body "int a[3]={1,2,3}; int s=0; for(int i=0;i<3;i++) s += printf(\"%d;\", a[i]); return s;")
  == some (6, "1;2;3;")
-- With seven arguments the last ones are on the stack.
#guard prints (body "printf(\"%d%d%d%d%d%d%d\", 1, 2, 3, 4, 5, 6, 7); return 0;") == some (0, "1234567")
-- The result of a call is an operand, together with work that prints nothing.
#guard prints (body "int x = 3, y = 2; return printf(\"%d\", x) * 10 + y++;") == some (12, "3")

#guard expanded (body "printf(\"%d\\n\", 7); return 0;") == some (0, "7\n")
#guard expanded (body "for(int i=0;i<3;i++) printf(\"%d,%s;\", i*i, \"x\"); return 5;") == some (5, "0,x;1,x;4,x;")
#guard expanded (include_str "../c/14_strings_write.c") == some (0, "hello, world\nsecond line\n")
#guard expanded (include_str "../c/27_strreverse.c") == some (106, "jihgfedcba\n")
#guard expanded (include_str "../c/30_string_ops.c") == some (20, "-12345 0 2147483647\n")

/-! Builtin functions. CompCert's Asm has no semantics for counting zeros, so
    that such units stop before the expansion. -/

#guard prints (body "return __builtin_clz(1u) + __builtin_ctz(0x100u) + (__builtin_bswap32(1u) >> 24);")
  == some (40, "")
#guard prints (body "printf(\"%.3f\\n\", __builtin_fsqrt(2.0)); return (int)__builtin_fabsf(-3.5f);")
  == some (3, "1.414\n")
#guard expanded (body "return (int)__builtin_fsqrt(81.0);") == some (9, "")
#guard undefined (body "return __builtin_clz(0u);")
-- C2C replaces calls of `__builtin_fabs` by an operator.
#guard prints (body "return (int)__builtin_fabs(-12.5) + (int)(2 * __builtin_fabs(1));") == some (14, "")
#guard expanded (body "double x = -2.5; x = __builtin_fabs(x - 1) + __builtin_fabs(x); return (int)x;") == some (6, "")
#guard undefined (body "double x; return (int)__builtin_fabs(x);")
#guard prints ((include_str "../c/67_builtin_ops.c").replace "#include <stdio.h>" "int printf(const char *, ...);") == some (0, "swap 3412 67452301 efcdab8967452301\ncounts 39 63 63\nfloat 12.5 3.5 9.0\n")

/-! The order of two lines is open, also when one call has more arguments. -/

#guard undefined (body "return printf(\"%d\", 1) + printf(\"a\");")
#guard undefined (body "int x = 1; return printf(\"%d\", x++) + x;")
/-! The format asks for another type, or for more arguments. -/
#guard undefined (body "printf(\"%d\", 1.5); return 0;")
#guard undefined (body "printf(\"%d %d\", 1); return 0;")
#guard undefined (body "int x; printf(\"%d\", x); return 0;")

/-! A defined function that takes variable arguments has no meaning. -/
#guard unsupported "int f(int n, ...){ return n; } int main(void){ return f(1, 2); }"

/-! Volatile objects that are not globals. The types of functions and the
    members of structures must be the same with and without `volatile`. -/
#guard expanded (body "volatile int v = 3; v++; printf(\"%d\", v); return v;") == some (4, "4")
#guard undefined "int main(void){ volatile int v; return v; }"
#guard unsupported "volatile int g; int main(void){ return g; }"
#guard unsupported "int f(volatile int x){ return x; } int main(void){ return f(2); }"
#guard unsupported "int f(volatile int *p){ return *p; } int main(void){ int x = 2; return f(&x); }"
#guard unsupported "struct s { volatile int a; }; int main(void){ struct s x; x.a = 5; return x.a; }"

/-! Bit-fields. The values are those of gcc. -/
#guard expanded "struct S{unsigned a:3; int b:5; unsigned c:1; unsigned d:20;} g={5,-7,1,1000};
  int main(void){int s=g.a+g.b+g.c+g.d; g.a=g.a+4; s+=g.a; g.b=20; return (s+g.b)%100;}" == some (88, "")
#guard expanded "struct S{signed char a:6; unsigned b:2; short e:9; _Bool d:1; long l;} g[2]={{1,2,3,1,7},{-32,3,-200,0,9}};
  int f(struct S *p,int z){p->a+=p->b; p->d=z; int r=++p->a; r=r*10+p->a--; r=r*10+(p->b=7); r+=p->b--; r=r*10+(p->e*=3); return r+p->d+p->a+p->b+p->l;}
  int main(void){int r=f(g,2); r=r*3+f(&g[1],0); return r&255;}" == some (8, "")
#guard expanded "enum E{A,B,C,D}; enum F{P=-2,Q,R,T};
  struct S{enum E x:2; enum F y:2; unsigned:3; unsigned z:32; unsigned:0; int w:32;} s;
  int main(void){int r=0; s.x=D; s.y=P; s.z=-1; s.w=-5; r=s.x*10-s.y; if(s.z>0) r+=100; if(-1<s.x) r+=20; struct S t=s; t.x=B; s=t; r+=s.x+s.y+s.w; return r;}"
  == some (146, "")
#guard expanded "struct S{unsigned lo:16; unsigned hi:16;}; union B{unsigned u; struct S h; unsigned char b[4];};
  int main(void){union B v; v.u=0x3f800000u; int r=v.h.lo+v.h.hi; v.h.lo=0xABCD; v.h.hi^=0xFFFF; r+=v.u>>8; for(int i=0;i<4;i++) r+=v.b[i]; return r&255;}"
  == some (226, "")
#guard expanded "int printf(const char *, ...); struct S1 { unsigned f0 : 13; unsigned : 6; unsigned f1 : 5; unsigned : 0; unsigned f2 : 8; };
  struct S1 g = {1,2,3};
  void print(struct S1 * p){ printf(\"f0 = %u, f1 = %u, f2 = %u\\n\", p->f0, p->f1, p->f2); }
  int main(void){ struct S1 x=g; print(&g); x.f0 = 123; x.f1 = 4; x.f2 = 56; print(&x); return x.f1; }"
  == some (4, "f0 = 1, f1 = 2, f2 = 3\nf0 = 123, f1 = 4, f2 = 56\n")
-- A store reads the carrier, which CompCert C does not define in a new object.
#guard undefined "struct S{unsigned a:3; unsigned b:4;}; int main(void){struct S x; x.a=5; return x.a;}"
-- The fields of one carrier count as the same bytes, so this has no order.
#guard undefined "struct S{unsigned a:3; unsigned b:4;} g; int main(void){g.a=g.b=5; return g.a;}"
#guard undefined "struct S{unsigned a:3; unsigned b:4;} g; int main(void){return g.a + g.b++;}"

/-! Unary plus on narrow types, which C2C leaves out. -/
#guard expanded "int printf(const char *, ...);
  long g(long x, double y){ return x + (long)y; }
  int f(unsigned char *p, short s, _Bool b){
    long l = +*p; double d = +p[1]; int a[3] = {1, 2, 3};
    l += +*p; l += (long)+s; d *= +b;
    if (+b) l++;
    switch (+*p) { case 200: l += 5; break; default: l = 0; }
    l += a[+b] + *(a + +b) + (+*p > 100) + (+s < 0) + g(+*p, +p[1]) + (+*p << 2) + -+s + ~+*p + !+b + (d > 3 ? +*p : 1);
    printf(\"%d %d %d %ld %.1f\\n\", +*p, +s, +b, l, d);
    return +s;
  }
  int main(void){ unsigned char c[2] = {200, 7}; int r = f(c, -3, 1); unsigned short u = 65535; long l = +u; l += +(unsigned char)(l + 5);
    printf(\"%ld\\n\", l); return +c[0] + r + (int)(l >> 12); }"
  == some (213, "200 -3 1 1418 7.0\n65539\n")
-- The range of an unsigned value matters. It is known for objects, casts, assignments and calls.
#guard expanded "unsigned char f(void){ return 200; } int main(void){ return +f(); }" == some (200, "")
#guard expanded "int g; unsigned short f(int x){ g = x; return x; }
  int main(void){ unsigned char c = 250, *p = &c; static struct { unsigned char m : 3; unsigned short n; } s = {7, 9};
    long l = +(c += 10); l += +c++; l += +(g, *p); l = l * 100 + +(*p = 255 + 4); l += (g++, +(g++, c)) << 1;
    l += +f(65536 + 7) + +--*p + +(s.n = 65535) + +(s.m = 9); l += (g > 3 ? +c : 1L); l += +(g ? c : *p);
    return (int)(l % 251); }" == some (92, "")

/-! Members of structure values: results of calls, assignments, commas and
    conditionals. Functions that return structures need `temps`. -/
private def passed (text : String) (steps := 512) : Option Int := do
  let opts : Pipeline.Options := {flags := {Clflags.defaultFlags with option_fstruct_passing := true}}
  let c ← capture opts "wide.c" text
  let _ ← compileStaticRaw opts "wide.c" c (temps := true)
  return I32.signed (← unitRun true console.model steps c.typed).1
#guard passed "struct P{int x,y;}; struct P mk(int x,int y){struct P p={x,y}; return p;} struct P add(struct P a,struct P b){return mk(a.x+b.x,a.y+b.y);} int main(void){struct P a=mk(1,2),b=mk(3,4),c; int r=mk(1,2).x*10+add(mk(mk(1,2).y,3),mk(4,mk(5,6).x)).y;
  r+=(c=b).x*100; r+=(a.x?a:b).y*10; r+=(a.x=5,a).x; return (r+c.y)&255;}" == some 91
#guard passed "struct A{int v[3]; char c;}; struct A mk(int n){struct A a={{n,n+1,n+2},7}; return a;}
  union U{int i; float f;}; union U un(float x){union U u; u.f=x; return u;}
  struct Q{struct {int x; union {int i; unsigned u;} w;} s; int *p;}; int g=5; struct Q q(void){static struct Q q={{1,{-2}}}; q.p=&g; return q;}
  int main(void){int i=1; int r=mk(4).v[i]*10+mk(2).v[2]+mk(0).c; r+=un(1.5f).f*4+(un(1).i>>29); r+=q().s.w.u; *q().p=9; q().p[0]++; return r+g+*q().p;}" == some 86
#guard passed "struct B{unsigned a:3; int b:5; unsigned char c;}; struct B f(int n){static struct B s; s.a=n; s.b=-n; s.c=250+n; return s;}
  int main(void){struct B x; x=f(3); int r=f(5).a*20; r+=f(2).b; r+=+f(4).c; r+=(x=f(1)).b; return r-(x.c-250);}" == some 350

/-! Functions without a prototype, calls without arguments. A call with
    arguments has no behavior in CompCert C, and a function of the unit has
    another type than such a declaration. -/
#guard expanded "int getchar(); int f(); int main(void){ int (*p)() = 0; return p == 0; }" == some (1, "")
#guard undefined "int h(); int main(void){ return h(); }"
#guard unsupported "int h(); int main(void){ return h(1); }"

/-! Initializers of bit-fields have the declared type, other assignments the
    type of the values. -/
#guard prints "struct x { unsigned a : 1; unsigned b : 2; int c : 3; unsigned char d : 4; int e; } g;
  int f(int x, int y, int z){ static struct x s; struct x *c = &s; g.a = x; g.b = y; c->c = z; c->c += (g.b - g.a) * c->c; return c->c; }
  int main(void){ g.d = 15; int r = f(1, 2, 1); return r + g.d + (int)sizeof(struct x); }" == some (25, "")
-- The bytes around the first field of a new object have no value, as in CompCert C.
#guard undefined "struct x { unsigned a : 1; unsigned b : 2; }; int main(void){ struct x s = {1, 2}; return s.b; }"

/-! Several declarations of one global, and structures without a definition. -/
#guard expanded "struct hidden; struct s { struct hidden *h; int n; } v; int x; int x = 3; int x; int y, y;
  int main(void){ v.n = x + y; return v.h == 0 ? v.n : 9; }" == some (3, "")
#guard expanded "char f(void){ return 100; } int main(void){ return +f(); }" == some (100, "")

/-- The theorem for one file, as a source proof would use it. -/
example {opts : Pipeline.Options} {name text : String} {c : Capture} {t : Trace} {q' q : Asm.program}
    {fuel : Nat} (h : Execution opts name text c)
    (run : CSemantics.Objects.Behaves console.model c.typed t (I32.repr 0))
    (compiled : compileWideExpanded console opts name c fuel = some (q', q)) :
    ∀ b, ProgramBehaves (AsmexpandProof.Open.semantics (AsmexpandProof.Open.meaning console) q') b ↔
      b = .Terminates t (I32.repr 0) :=
  let ⟨_, _, _, _, hq⟩ := compileWideExpanded_behaviors (temps := false) h (.builtins _) plain_console_builtins run compiled
  hq

#print axioms agrees_console
#print axioms honest_console
#print axioms plain_console_builtins
#print axioms Cfrontend.C2CProof.Objects.widens_run
#print axioms Cfrontend.C2CProof.Objects.wideUnit_behaviors
#print axioms compileWide_behaviors
#print axioms compileWideExpanded_behaviors
#print axioms AsmexpandProof.Open.openCheck_behaviors

end LCC.Integration.ObjectWideTests
