import LCC.Cparser.ElabObjectComplete
import LCC.Cparser.ObjectConsole
import LCC.Cparser.ObjectBuiltin
import LCC.Cparser.ObjectTempDriver

/-!
  Units with functions that return structures: the source semantics and its
  validator against `Objects.Temp`. The values and texts are those of gcc's
  code for the same units.
-/

namespace LCC.Cparser.ElabProof.Objects.Results
open CSemantics (Objects.Temp.runLinked)
open CSemantics.Objects.Console (library printed)

#print axioms validateTemps_behave
#print axioms validateTemps_iff
#print axioms validateTemps_behaves_iff
#print axioms Behaves.unique

def model : CSemantics.Objects.Model := library.builtins.model

def parse (text : String) : IO (List definition) :=
  match Parse.parse_string "test.c" text with
  | .ok src => return src
  | .error _ => throw (IO.userError s!"syntax: {text}")

structure Output where
  unit : C.program
  /-- The driver's transformations of this unit pass their check. -/
  passes : Bool

def elaborate (src : List definition) : IO Output := do
  let (initial, gensym) := Driver.FrontendHook.initialEnvironment
  let .ok ((p, es), ds) := Diagnostics.Diag.run (StateT.run (Elab.elab_file src) {initial, gensym}) {}
    | throw (IO.userError "not elaborated")
  unless (Diagnostics.Diag.run Diagnostics.check_errors ds).isOk do throw (IO.userError "not elaborated")
  let flags : LCC.Clflags := { option_fstruct_passing := true }
  return ⟨p, Driver.FrontendHook.checkResultTransforms flags initial es p ds⟩

def shown (o : LCC.Int32 × Trace) : Int × String :=
  (o.1.toInt, String.ofList ((printed o.2).map Char.ofNat))

/-- The unit is accepted, has this value and text, and both semantics agree
    at every budget tried. -/
def accept (text : String) (value : Int) (output : String := "") : IO Unit := do
  let src ← parse text
  let p ← elaborate src
  unless validateTemps src p.unit do throw (IO.userError s!"rejected: {text}")
  unless p.passes do throw (IO.userError s!"the driver's output is rejected: {text}")
  for n in [0, 1, 2, 3, 5, 256] do
    unless behave model n src true == Objects.Temp.runLinked model n p.unit do
      throw (IO.userError s!"disagreement at {n}: {text}")
  let r := (behave model 256 src true).map shown
  unless r == some (value, output) do throw (IO.userError s!"{repr r}: {text}")

/-- The unit is accepted and has no value. -/
def undefined (text : String) : IO Unit := do
  let src ← parse text
  let p ← elaborate src
  unless validateTemps src p.unit do throw (IO.userError s!"rejected: {text}")
  if (behave model 256 src true).isSome || (Objects.Temp.runLinked model 256 p.unit).isSome then
    throw (IO.userError s!"has a value: {text}")

/-- The second text is not accepted for the unit of the first one. -/
def altered (text other : String) : IO Unit := do
  let src ← parse text
  let p ← elaborate src
  unless validateTemps src p.unit do throw (IO.userError s!"rejected: {text}")
  if validateTemps (← parse other) p.unit then throw (IO.userError s!"accepted: {other}")

#eval accept (include_str "c/11_struct_value.c") 12
#eval accept (include_str "c/29_nested_struct_union.c") 7

def P : String := "struct P{int x,y;}; struct P mk(int x,int y){struct P p={x,y}; return p;}
struct P add(struct P a,struct P b){a.x+=b.x; a.y+=b.y; return a;} int sum(struct P a){return a.x*10+a.y;}
int printf(const char *, ...); struct P say(int n){printf(\"%d;\",n); return mk(n,n);} "

#eval accept (P ++ "int main(void){struct P p=mk(1,2); p=add(p,p); return sum(p);}") 24
#eval accept (P ++ "int main(void){return sum(add(mk(1,2),add(mk(3,4),mk(5,6))));}") 102
#eval accept (P ++ "int main(void){struct P p,q; p=q=mk(1,2); mk(3,4); p.x=5; return sum(p)*100+sum(q);}") 5212
#eval accept (P ++ "int main(void){struct P p={0,0}; for(int i=0;i<3;i++) p=add(p,mk(i,1)); while(sum(add(p,mk(0,0)))<60) p=add(p,mk(1,0)); return sum(p);}") 63
#eval accept (P ++ "int main(void){struct P p={0,0}; int n=0; l: p=add(p,mk(n,n)); if(++n<3) goto l; return n?sum(n?p:mk(9,9)):0;}") 33
#eval accept (P ++ "struct P rec(int n){if(n==0) return mk(0,1); return add(rec(n-1),mk(1,0));} int main(void){return sum(rec(4));}") 41
#eval accept (P ++ "typedef struct P (*F)(struct P,struct P); struct P sub(struct P a,struct P b){a.x-=b.x; a.y-=b.y; return a;} F t[2]={add,sub}; int main(void){return sum(t[0](mk(3,3),mk(1,2)))+sum((*t[1])(mk(3,3),mk(1,2)));}") 66
#eval accept (P ++ "int main(void){int k=0; switch(sum(mk(0,1))){case 1: k=sum(mk(1,k)); default: k+=sum(mk(0,k)); } return k;}") 20
#eval accept (P ++ "int main(void){struct P a=mk(1,2),b=mk(3,4); return mk(7,7),sum(a),sum(b);}") 34
#eval accept (P ++ "int main(void){struct P p; int n=0; do {p=mk(n,1);} while(sum(add(p,mk(1,1)))<40&&++n); return sum(p);}") 31
#eval accept (P ++ "int main(void){struct P p=say(1); p=say(p.x+1); say(3); return sum(p);}") 22 "1;2;3;"
#eval accept "union U{int i; unsigned char c[4];}; union U f(int i){union U u; u.i=i; return u;} int main(void){union U u; u=f(258); return u.c[0]*10+u.c[1];}" 21
#eval accept "struct S{long v[4];}; struct S up(struct S s){s.v[3]++; return s;} int main(void){struct S s={{1,2,3,4}}; s=up(up(s)); return s.v[3];}" 6
#eval accept "int main(void){return 3;}" 3

-- Two calls without an order that print, a result without a value, and a
-- member of a result, whose object is gone in C.
#eval undefined (P ++ "int main(void){return sum(add(say(1),say(2)));}")
#eval undefined (P ++ "struct P none(void){} int main(void){return sum(none());}")
#eval undefined (P ++ "int main(void){return mk(1,2).x;}")

#eval altered (P ++ "int main(void){return sum(mk(1,2));}") (P ++ "int main(void){return sum(mk(2,1));}")
#eval altered (P ++ "int main(void){return sum(add(mk(1,2),mk(3,4)));}") (P ++ "int main(void){return sum(add(mk(3,4),mk(1,2)));}")
#eval altered "struct P{int x,y;}; struct P f(void){struct P p={1,2},q={3,4}; return p;} int main(void){struct P p=f(); return p.x;}"
  "struct P{int x,y;}; struct P f(void){struct P p={1,2},q={3,4}; return q;} int main(void){struct P p=f(); return p.x;}"
#eval altered "struct P{int x;}; struct Q{char x;}; struct P f(void){struct P p={1}; return p;} int main(void){f(); return 0;}"
  "struct P{int x;}; struct Q{char x;}; struct Q f(void){struct Q p={1}; return p;} int main(void){f(); return 0;}"

-- Without the option such calls have no value, in the source as in the unit.
#eval do
  let src ← parse (P ++ "int main(void){return sum(mk(1,2));}")
  let p ← elaborate src
  unless validate src p.unit do throw (IO.userError "rejected")
  if (behave model 256 src).isSome || (CSemantics.Objects.runLinked model 256 p.unit).isSome then
    throw (IO.userError "has a value")

/-- The driver gives the objects for results stamps from 1 on, so one of them
    can have the stamp and the name of a variable of the text. Then Rename and
    C2C take the two for one variable, and the compiled program returns 11. The
    source has the value 1, and the check of the driver's output refuses. -/
def clash : String := "struct v { int x, y, z; }; int d0; int d1; struct v _res = { 1, 2, 3 };
struct v f(int i) { struct v r = { i, i, i }; return r; } int main(void) { struct v a; " ++
  String.join ((List.range 32).map fun i => s!"a = f({i + 10}); ") ++ "return _res.x; }"

#eval do
  let src ← parse clash
  let p ← elaborate src
  unless validateTemps src p.unit do throw (IO.userError "rejected")
  unless (behave model 256 src true).map shown == some (1, "") do throw (IO.userError "wrong value")
  if p.passes then throw (IO.userError "the driver's output is accepted")

end LCC.Cparser.ElabProof.Objects.Results
