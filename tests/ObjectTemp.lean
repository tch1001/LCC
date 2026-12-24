/-
  Functions with structure results and compound literals: the theorems, their
  check on real output of the driver, and the values and texts of both units.
-/
import LCC.Cparser.ObjectTempDriver
import LCC.Cparser.ObjectTempAtoms
import LCC.Cparser.ObjectConsole

namespace LCC.Cparser.CSemantics.Objects.TempTests
open Driver.FrontendHook

#print axioms transformWithDebug_results_linked
#print axioms transformWithDebug_results_behaves
#print axioms transformWithDebug_results_local
#print axioms transformWithDebug_results_local_behaves
#print axioms transformWithDebug_results_exact
#print axioms Temp.validate_runLinked
#print axioms Temp.validateLate_runLinked
#print axioms eval_later
#print axioms Temp.runLinked_atoms

structure Run where
  source : C.program
  out : C.program
  checked : Bool
  /-- Accepted without a premise about external functions. -/
  strict : Bool

def frontend (src : String) : Option Run := do
  let .ok ast := Parse.parse_string "temp.c" src | none
  let (initial, gensym) := initialEnvironment
  let .ok ((p, es), ds) := Diagnostics.Diag.run
    (StateT.run (Elab.elab_file ast) {initial, gensym}) | none
  let flags : LCC.Clflags := { option_fstruct_passing := true }
  let .ok (q, _) := transformWithDebug flags initial es p ds | none
  return ⟨p, q.program, checkResultTransforms flags initial es p ds {} true,
    checkResultTransforms flags initial es p ds⟩

def text (t : Trace) : String := String.ofList ((Console.printed t).map Char.ofNat)

/-- The check accepts, and both units return `r` after printing `s`. -/
def prints (src : String) (r : Int) (s : String := "") : Bool :=
  match frontend src with
  | some u => u.checked &&
      (Temp.runLinked Console.model 256 u.source).map (fun (r, t) => (r, text t)) == some (I32.repr r, s) &&
      (runLinked Console.model 256 u.out).map (fun (r, t) => (r, text t)) == some (I32.repr r, s)
  | none => false

def stuck (src : String) : Bool :=
  match frontend src with
  | some u => u.checked && (Temp.runLinked Console.model 64 u.source).isNone
  | none => false

def refused (src : String) : Bool :=
  match frontend src with
  | some u => !u.checked
  | none => false

#guard prints (include_str "c/11_struct_value.c") 12
#guard prints (include_str "c/29_nested_struct_union.c") 7

def P : String := "struct P{int x,y;}; struct P mk(int x,int y){struct P p={x,y}; return p;}
struct P add(struct P a,struct P b){a.x+=b.x; a.y+=b.y; return a;} int sum(struct P a){return a.x*10+a.y;} "

#guard prints (P ++ "int main(void){struct P p=mk(1,2); p=add(p,p); return sum(p);}") 24
#guard prints (P ++ "int main(void){return sum(add(mk(1,2),add(mk(3,4),mk(5,6))));}") 102
#guard prints (P ++ "int main(void){struct P p,q; p=q=mk(1,2); mk(3,4); p.x=5; return sum(p)*100+sum(q);}") 5212
#guard prints (P ++ "int main(void){struct P p={0,0}; for(int i=0;i<3;i++) p=add(p,mk(i,1)); while(sum(add(p,mk(0,0)))<60) p=add(p,mk(1,0)); return sum(p);}") 63
#guard prints (P ++ "int main(void){struct P p={0,0}; int n=0; l: p=add(p,mk(n,n)); if(++n<3) goto l; return n?sum(n?p:mk(9,9)):0;}") 33
#guard prints (P ++ "struct P rec(int n){if(n==0) return mk(0,1); return add(rec(n-1),mk(1,0));} int main(void){return sum(rec(4));}") 41
#guard prints (P ++ "typedef struct P (*F)(struct P,struct P); struct P sub(struct P a,struct P b){a.x-=b.x; a.y-=b.y; return a;} F t[2]={add,sub}; int main(void){return sum(t[0](mk(3,3),mk(1,2)))+sum((*t[1])(mk(3,3),mk(1,2)));}") 66
#guard prints (P ++ "int main(void){int k=0; switch(sum(mk(0,1))){case 1: k=sum(mk(1,k)); default: k+=sum(mk(0,k)); } return k;}") 20
#guard prints (P ++ "int main(void){struct P a=mk(1,2),b=mk(3,4); return mk(7,7),sum(a),sum(b);}") 34
#guard prints "union U{int i; unsigned char c[4];}; union U f(int i){union U u; u.i=i; return u;} int main(void){union U u; u=f(258); return u.c[0]*10+u.c[1];}" 21
#guard prints "struct S{long v[4];}; struct S up(struct S s){s.v[3]++; return s;} int main(void){struct S s={{1,2,3,4}}; s=up(up(s)); return s.v[3];}" 6
#guard prints (P ++ "int printf(const char *, ...); struct P say(int n){printf(\"%d;\",n); return mk(n,n);} int main(void){struct P p=say(1); p=say(p.x+1); say(3); return sum(p);}") 22 "1;2;3;"

-- Two calls without an order that print. The check does not look at that.
#guard stuck (P ++ "int printf(const char *, ...); struct P say(int n){printf(\"%d;\",n); return mk(n,n);} int main(void){return sum(add(say(1),say(2)));}")
#guard stuck (P ++ "struct P none(void){} int main(void){return sum(none());}")
#guard stuck (P ++ "int main(void){struct P p=mk(1,2); return sum(p)/0;}")

/-! ## Members of values -/

#guard prints (P ++ "int main(void){return mk(1,2).x*10+mk(3,4).y;}") 14
#guard prints (P ++ "int main(void){struct P p; return add(mk(mk(1,2).y,3),mk(4,mk(5,6).x)).x;}") 6
#guard prints (P ++ "int main(void){struct P a=mk(1,2),b=mk(3,4),c; int r=(c=b).x*100; r+=(a.x?a:b).y*10; r+=(a.x=5,a).x; return r+c.y;}") 329
#guard prints "struct A{int v[3]; char c;}; struct A mk(int n){struct A a={{n,n+1,n+2},7}; return a;} int main(void){int i=1; return mk(4).v[i]*10+mk(2).v[2]+mk(0).c;}" 61
#guard prints "struct Q{struct {int x; union {int i; unsigned u;} w;} s; int *p;}; int g=5; struct Q mk(void){static struct Q q={{1,{-2}}}; q.p=&g; return q;}
int main(void){int r=mk().s.w.u; *mk().p=9; mk().p[0]++; return r+g+*mk().p;}" 18
#guard prints "union U{int i; float f;}; union U mk(float x){union U u; u.f=x; return u;} int main(void){return mk(1.5f).f*4+(mk(1).i>>29);}" 7
-- A result that nobody has written, and a division by zero after it.
#guard stuck "struct P{int x,y;}; struct P mk(int x){struct P p; p.x=x; return p;} int main(void){return mk(1).y;}"
#guard prints "struct P{int x,y;}; struct P mk(int x){struct P p; p.x=x; return p;} int main(void){return mk(1).x;}" 1
#guard stuck (P ++ "int main(void){return 1/mk(0,2).x;}")

/-! ## Results that go to a computed place

The driver calls the function first and finds the place after it. This is the
same if the place only reads. It needs calls that depend only on what they
read (`Linkage.Local`), and the check says so with `late`. -/

/-- As `prints`, and the check without the premise refuses. -/
def printsLate (src : String) (r : Int) (s : String := "") : Bool :=
  prints src r s && (frontend src).any (!·.strict)

#guard (frontend (P ++ "int main(void){struct P p; p=mk(1,2); return sum(p);}")).any (·.strict)
#guard printsLate (P ++ "int main(void){struct P a[2]; int i=1; a[i]=mk(1,2); return sum(a[1]);}") 12
#guard printsLate (P ++ "struct P g, *q=&g; struct P get(void){struct P r=g; r.x++; return r;} int main(void){*q=get(); *q=add(*q,get()); return sum(g);}") 30
#guard printsLate (P ++ "struct L{struct L *next; struct P p;}; int main(void){struct L a={0},b={&a},*l=&b; int k[2]={1,0}; l->next->p=mk(3,4); struct P v[3]; v[k[0]+1]=l->next->p=mk(k[1],6); return sum(a.p)*10+sum(v[2]);}") 66
#guard printsLate (P ++ "int main(void){struct P v[3]; int i=0; do v[i]=mk(i,1); while(++i<3); for(i=2;i>0;i--) v[i-1]=add(v[i-1],v[i]); return sum(v[0]);}") 33
#guard printsLate (P ++ "int main(void){struct P v[4]; int i; for(i=0;i<4;i++) v[i]=add((struct P){i,1},mk(1,i)); return sum(v[3])+sum(v[0]);}") 55
-- The call changes the pointer: no value in the source, as the order is open.
#guard stuck (P ++ "struct P g,h,*q=&g; struct P f(void){q=&h; return mk(1,2);} int main(void){*q=f(); return sum(h);}")
#guard stuck (P ++ "struct P v[2]; int i; struct P f(void){i=1; return mk(1,2);} int main(void){v[i]=f(); return sum(v[1]);}")
-- The place itself calls a function or writes.
#guard refused (P ++ "struct P g; struct P *at(void){return &g;} int main(void){*at()=mk(1,2); return sum(g);}")
#guard refused (P ++ "int main(void){struct P v[2]; int i=0; v[i++]=mk(1,2); return sum(v[0]);}")

/-! ## Compound literals -/

#guard prints (P ++ "int main(void){return sum((struct P){1,2});}") 12
#guard prints (P ++ "int main(void){int *v=(int[]){10,20,30}; int s=sum(add((struct P){1,2},(struct P){.y=4})); return s+v[0]+v[2];}") 56
#guard prints (P ++ "int main(void){int k=3; return (&(struct P){k,k+1})->y*10+((int[4]){k,7})[1]+(int){5};}") 52
-- The parts without an initializer are zero in every iteration.
#guard prints (P ++ "int main(void){int r=0; for(int i=0;i<3;i++){struct P *p=&(struct P){i}; r=r*10+p->x+p->y; p->y=7;} return r;}") 12
-- In conditions, branches, right operands of && and ||, and switch.
#guard prints (P ++ "int main(void){struct P p={0,0}; int r=0; while((&(struct P){p.x,3})->x<5) p.x+=(&(struct P){2,1})->x; r=p.x; p=r?(struct P){r,1}:(struct P){9,9}; if(p.x==6&&sum((struct P){0,p.y})==1) r+=10; switch(((int[]){4,5})[1]){case 5: r+=20;} return r+p.y;}") 37
-- Literals in literals, with results and strings.
#guard prints (P ++ "struct Q{struct P a; int z[3]; struct P *p; const char *s;}; int f(struct Q *q){return q->a.x+q->z[1]*2+q->p->y*3+(q->s[1]=='b');} int main(void){int k=1; return f(&(struct Q){{k,2},{5,6},&(struct P){7,sum((struct P){0,k+7})},\"ab\"});}") 38
#guard prints (P ++ "int main(void){struct P p; int n=0; l: p=add((struct P){n,1},mk(n,1)); if(++n<3) goto l; return sum(p);}") 42
#guard prints (P ++ "int printf(const char *, ...); int say(int n){printf(\"%d;\",n); return n;} int main(void){struct P *p=&(struct P){say(1),say(2)}; return say((int[]){3,4}[1])+p->y;}") 6 "1;2;4;"

-- In a declaration: the literals of the arguments are set before the call.
#guard prints (P ++ "int main(void){struct P p=add((struct P){1,2},(struct P){3,4}); struct P q=p, r=add(q,(struct P){1,1}); return sum(r);}") 57

-- The initializers have an order in this semantics as in the output. An
-- assignment does not move over a call.
#guard refused (P ++ "int main(void){return sum(mk(1,2))+sum((struct P){3,4});}")
#guard stuck (P ++ "int main(void){int x=1; return (x=2)+((int[]){x,x})[0];}")
-- Unblock writes the parts of the literal into `p` directly, when `p` is
-- initialized with it: nested structures, arrays, copies, zeros and unions.
#guard prints (P ++ "int main(void){struct P p=(struct P){1,2}; return sum(p);}") 12
#guard prints (P ++ "struct Q{struct P a; int v[3]; struct P b;}; int all(struct Q *q){return q->a.x+10*q->a.y+100*q->v[0]+1000*q->v[2]+q->b.y*10000;} int main(void){int n=3; struct P z={7,8}; struct Q q=(struct Q){{1,n},{4},z}; struct Q r={(struct P){n,2},{5,6,(char)7},(struct P){1,n+1}}; return all(&q)+all(&r)-127900;}") 54
#guard prints (P ++ "union U{struct P p; long l;}; int main(void){int s=0; for(int i=0;i<3;i++){struct P p=(struct P){i,i?i:5}; union U u=(union U){{p.x,p.y}}; struct P a[2]={(struct P){1,i},p}; s+=p.x+p.y+u.p.y+a[1].y+a[0].x;} return s;}") 30
#guard prints (P ++ "int main(void){int r=0; for(int i=0;i<3;i++){struct P p=(struct P){i}; r=r*10+p.x+p.y; p.y=7;} return r;}") 12
-- The semantics builds the literal before `p` changes, the output writes `p`
-- part by part. A literal that can read `p` is not accepted.
#guard refused (P ++ "int main(void){int n=0; l:; struct P p=(struct P){n,n?p.x:5}; if(!n++) goto l; return sum(p);}")
#guard refused (P ++ "int main(void){struct P *q; struct P p=(struct P){(q=&p,1),q->x}; return sum(p);}")

-- The parts of a literal in the initializer of a literal are written into the
-- outer object. The other elements may be calls.
#guard prints (P ++ "struct Q{struct P a; int v[2];}; int main(void){int k=3; struct Q *q=&(struct Q){(struct P){k,k+1},{5,6}}; struct P *v=(struct P[]){mk(1,2),(struct P){k,9},mk(5,(struct P){7,1}.x),{.y=k}}; return sum(q->a)+q->v[1]+sum(v[0])+sum(v[1])+v[2].y+v[3].x+sum(v[3]);}") 101
#guard prints (P ++ "struct R{struct Q{struct P a; int n;} q; struct P b;}; int main(void){struct P z={7,8}; struct R r; r=(struct R){(struct Q){(struct P){1,2},3},z}; return sum(r.q.a)+r.q.n+sum(r.b);}") 93
-- With a call or a pointer in the inner literal the order would matter.
#guard refused (P ++ "struct Q{struct P a; int n;}; int main(void){return (&(struct Q){(struct P){sum(mk(1,2)),1},3})->n;}")
#guard refused (P ++ "struct Q{struct P a; int n;}; int main(void){int x=1,*p=&x; return (&(struct Q){(struct P){*p,1},3})->n;}")

/-! ## Other units are not the normal form -/

/-- The output for `t` is not accepted for `s`. -/
def differ (s t : String) : Bool :=
  match frontend (P ++ s), frontend (P ++ t) with
  | some u, some v => Temp.validate u.source u.out && Temp.validate v.source v.out &&
      !Temp.validate u.source v.out && !Temp.validate v.source u.out
  | _, _ => false

#guard differ "int main(void){return sum(mk(1,2));}" "int main(void){return sum(mk(1,3));}"
#guard differ "int main(void){return sum(add(mk(1,2),mk(3,4)));}" "int main(void){return sum(add(mk(3,4),mk(1,2)));}"
#guard differ "int main(void){struct P p,q; p=mk(1,2); q=p; return 0;}" "int main(void){struct P p,q; q=mk(1,2); q=p; return 0;}"
#guard differ "int main(void){struct P p; p=mk(1,2); return 0;}" "int main(void){struct P p; mk(1,2); return 0;}"
#guard differ "int main(void){return sum((struct P){1,2});}" "int main(void){return sum((struct P){1,3});}"
#guard differ "int main(void){int x=1; return (&(struct P){1,x})->x;}" "int main(void){int x=1; return (&(struct P){x,1})->x;}"
#guard differ "int main(void){int x=1; return x&&(&(struct P){1,2})->x;}" "int main(void){int x=1; return (&(struct P){1,2})->x&&x;}"
#guard differ "int main(void){struct P p=(struct P){1,2}; return p.x;}" "int main(void){struct P p=(struct P){2,1}; return p.x;}"
#guard differ "int main(void){struct P p=(struct P){1}; return p.x;}" "int main(void){struct P p=(struct P){1,1}; return p.x;}"
#guard differ "int main(void){struct P *v=(struct P[]){(struct P){1,2},(struct P){3,4}}; return v->x;}" "int main(void){struct P *v=(struct P[]){(struct P){1,2},(struct P){4,3}}; return v->x;}"
#guard differ "struct P f(void){return mk(1,2);} int main(void){return 0;}" "struct P f(void){mk(1,2);} int main(void){return 0;}"

-- A comma whose last operand is a call, without a use of the result.
#guard prints (P ++ "int main(void){int x=0; ((x=1, mk(1,2)), x++); return x;}") 2
#guard prints (P ++ "int main(void){int x=0; x=1, (x+=2, mk(x,x)); int y=((x++, (x++, mk(x,2))), 1u); return x+y;}") 6
#guard differ "int main(void){int x=0; return ((x=1, mk(1,2)), x);}" "int main(void){int x=0; return ((x=1, mk(1,3)), x);}"

/-- Change the variables of the functions in the output of the driver. -/
partial def rename (i j : Nat) : C.exp → C.exp
  | .mk (.EVar x) t => .mk (.EVar (if x.stamp == i then { x with stamp := j } else x)) t
  | .mk (.EUnop op e) t => .mk (.EUnop op (rename i j e)) t
  | .mk (.EBinop op a b u) t => .mk (.EBinop op (rename i j a) (rename i j b) u) t
  | .mk (.ECall f as) t => .mk (.ECall (rename i j f) (as.map (rename i j))) t
  | e => e

/-- Replace the last object in the returned expression of `main` by the one
    before it, or by itself. -/
def merge (same : Bool) (p : C.program) : Option C.program :=
  match p.reverse with
  | g :: gs => match g.gdesc with
    | .Gfundef f => match f.fd_locals.reverse, f.fd_body with
      | .mk _ i _ none :: .mk _ j _ none :: _, .mk (.Sseq (.mk (.Sreturn (some e)) l) r) k =>
          let e := rename i.stamp (if same then i.stamp else j.stamp) e
          some ({ g with gdesc := .Gfundef { f with fd_body := .mk (.Sseq (.mk (.Sreturn (some e)) l) r) k } } :: gs).reverse
      | _, _ => none
    | _ => none
  | [] => none

-- One object cannot take the results of two calls.
#guard match frontend (P ++ "int main(void){return sum(add(mk(1,2),mk(3,4)));}") with
  | some u => (merge true u.out).map (Temp.validate u.source) == some true &&
      (merge false u.out).map (Temp.validate u.source) == some false
  | none => false

end LCC.Cparser.CSemantics.Objects.TempTests
