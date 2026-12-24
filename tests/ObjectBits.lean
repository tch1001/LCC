/-
  Bit-fields in the typed semantics: values and texts of both units of the
  driver, which are those of gcc, and what has no value.
-/
import LCC.Cparser.ObjectTempDriver
import LCC.Cparser.ObjectTempAtoms
import LCC.Cparser.ObjectConsole

namespace LCC.Cparser.CSemantics.Objects.BitTests
open Driver.FrontendHook

#print axioms store_sim
#print axioms store_local
#print axioms transformWithDebug_results_local_behaves
#print axioms Temp.runLinked_atoms

structure Run where
  source : C.program
  out : C.program
  checked : Bool

def frontend (src : String) : Option Run := do
  let .ok ast := Parse.parse_string "bits.c" src | none
  let (initial, gensym) := initialEnvironment
  let .ok ((p, es), ds) := Diagnostics.Diag.run
    (StateT.run (Elab.elab_file ast) {initial, gensym}) | none
  let flags : LCC.Clflags := { option_fstruct_passing := true }
  let .ok (q, _) := transformWithDebug flags initial es p ds | none
  return ⟨p, q.program, checkResultTransforms flags initial es p ds {} true⟩

def text (t : Trace) : String := String.ofList ((Console.printed t).map Char.ofNat)

/-- The check accepts, and both units return `r` after printing `s`. -/
def prints (src : String) (r : Int) (s : String := "") : Bool :=
  match frontend src with
  | some u => u.checked &&
      (Temp.runLinked Console.model 64 u.source).map (fun (r, t) => (r, text t)) == some (I32.repr r, s) &&
      (runLinked Console.model 64 u.out).map (fun (r, t) => (r, text t)) == some (I32.repr r, s)
  | none => false

/-- The check accepts, but the source has no value. -/
def stuck (src : String) : Bool :=
  match frontend src with
  | some u => u.checked && (Temp.runLinked Console.model 64 u.source).isNone
  | none => false

-- Fields of both signs, and an assignment that drops bits.
#guard prints "struct S{unsigned a:3; int b:5; unsigned c:1; unsigned d:20;} g={5,-7,1,1000};
  int main(void){int s=g.a+g.b+g.c+g.d; g.a=g.a+4; s+=g.a; g.b=20; return (s+g.b)%100;}" 88
-- Other carriers, the operators that change a field, and the value of an assignment.
#guard prints "struct S{signed char a:6; unsigned b:2; short e:9; _Bool d:1; long l;} g[2]={{1,2,3,1,7},{-32,3,-200,0,9}};
  int f(struct S *p,int z){p->a+=p->b; p->d=z; int r=++p->a; r=r*10+p->a--; r=r*10+(p->b=7); r+=p->b--; r=r*10+(p->e*=3); return r+p->d+p->a+p->b+p->l;}
  int main(void){int r=f(g,2); r=r*3+f(&g[1],0); return r&255;}" 8
-- Enumerations, bits without a name, full width, and a copy of all carriers.
#guard prints "enum E{A,B,C,D}; enum F{P=-2,Q,R,T};
  struct S{enum E x:2; enum F y:2; unsigned:3; unsigned z:32; unsigned:0; int w:32;} s;
  int main(void){int r=0; s.x=D; s.y=P; s.z=-1; s.w=-5; r=s.x*10-s.y; if(s.z>0) r+=100; if(-1<s.x) r+=20; struct S t=s; t.x=B; s=t; r+=s.x+s.y+s.w; return r;}" 146
-- Unions, structures as arguments, and static objects.
#guard prints "struct S{unsigned f0:13; unsigned:6; unsigned f1:5; unsigned:0; unsigned f2:8;}; union U{int u:4; unsigned v:3; unsigned char c;};
  struct T{struct S a; union U b; char c; int n:7;} t={{8191,31,255},{-3},4,-64};
  int sum(struct T x){return x.a.f0+x.a.f1+x.a.f2+x.b.v+x.c+x.n+sizeof(struct S)+sizeof(struct T);}
  int main(void){static struct T u; int r=sum(t); u=t; u.a.f0++; u.b.v=6; u.n+=65; r+=sum(u)+u.b.u+u.b.c; return (r+u.a.f0)&255;}" 75
-- Bytes and bit-fields of one object.
#guard prints "struct S{unsigned lo:16; unsigned hi:16;}; union B{unsigned u; struct S h; unsigned char b[4];};
  int main(void){union B v; v.u=0x3f800000u; int r=v.h.lo+v.h.hi; v.h.lo=0xABCD; v.h.hi^=0xFFFF; r+=v.u>>8; for(int i=0;i<4;i++) r+=v.b[i]; return r&255;}" 226
#guard prints "int printf(const char *, ...);
  struct S1 { unsigned f0 : 13; unsigned : 6; unsigned f1 : 5; unsigned : 0; unsigned f2 : 8; };
  struct S1 g = {1,2,3};
  void print(struct S1 * p){ printf(\"f0 = %u, f1 = %u, f2 = %u\\n\", p->f0, p->f1, p->f2); }
  int main(void){ struct S1 x=g; print(&g); x.f0 = 123; x.f1 = 4; x.f2 = 56; print(&x); return x.f1; }" 4 "f0 = 1, f1 = 2, f2 = 3\nf0 = 123, f1 = 4, f2 = 56\n"
#guard prints "struct S{unsigned a:3; unsigned b:4;}; int main(void){static struct S s={.b=9}; struct S t=s; return t.a*16+t.b;}" 9

-- A store needs the old bits of the carrier. CompCert C has no value for
-- them in an object that was never written.
#guard stuck "struct S{unsigned a:3; unsigned b:4;};
  int main(void){struct S x; x.a=5; return x.a;}"
#guard stuck "struct S{unsigned a:3; unsigned b:4;}; int main(void){struct S s={1,2}; return s.b;}"
-- Accesses to one carrier count as accesses to the same bytes.
#guard stuck "struct S{unsigned a:3; unsigned b:4;} g;
  int main(void){g.a=g.b=5; return g.a;}"
-- The address of a bit-field is an error of Elab.
#guard (frontend "struct S{unsigned a:3;} s; int main(void){unsigned *p=&s.a; return *p;}").isNone

/-- The output for `t` is not accepted for `s`. -/
def differ (s t : String) : Bool :=
  match frontend s, frontend t with
  | some u, some v => u.checked && v.checked && !Temp.validate u.source v.out && !Temp.validate v.source u.out
  | _, _ => false

-- Another width, another sign or other bits without a name are another layout.
#guard differ "struct S{unsigned a:3;} s; int main(void){return s.a;}" "struct S{unsigned a:4;} s; int main(void){return s.a;}"
#guard differ "struct S{unsigned a:3;} s; int main(void){return s.a;}" "struct S{int a:3;} s; int main(void){return s.a;}"
#guard differ "struct S{int a:3; int b:3;} s; int main(void){return s.b;}" "struct S{int a:3; int:1; int b:3;} s; int main(void){return s.b;}"
#guard differ "enum E{A,B}; struct S{enum E a:1;} s; int main(void){return s.a;}" "enum E{A=-1,B}; struct S{enum E a:1;} s; int main(void){return s.a;}"

/-! ## The bits -/

-- The three operations of `Cop`, on the third to fifth bit.
#guard insertBits 2 3 (I32.repr 0xFF) (I32.repr 2) == I32.repr 0xEB
#guard Cop.bitfield_extract .I32 .Unsigned 2 3 (I32.repr 0xEB) == I32.repr 2
#guard Cop.bitfield_extract .I32 .Signed 2 3 (I32.repr 0xF3) == I32.repr (-4)
example (sz sg w x n p) : Ctypes.type_member (.Member_bitfield n sz sg Ctypes.noattr w p) = memberType sz sg w ∧
    memberType sz x w = .Tint sz (if w < Ctypes.bitsize_intsize sz then .Signed else x) Ctypes.noattr := ⟨rfl, rfl⟩

end LCC.Cparser.CSemantics.Objects.BitTests
