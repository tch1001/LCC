/-
  Axioms of the independence of the atoms of tags and fields, and two
  choices of names that agree on a unit with structures.
-/
import LCC.Cparser.ObjectAtomsRun
import LCC.Driver.FrontendHook

namespace LCC.Cparser.CSemantics.Objects.Tests
open Driver.FrontendHook

#print axioms runProgram_atoms
#print axioms Returns.atoms
#print axioms Distinct.default
#print axioms NamesRel.runProgram

/-- Another choice: later tags get larger odd atoms, and fields are read from the right. -/
def others : Names where
  tag n := .xI (Pos.ofNat2 (n + 7))
  atom f := Pos.ofNat2 (f.toList.foldr (fun c n => n * 0x110000 + c.toNat) 1)

def unit (src : String) : Option C.program := do
  let .ok ast := Parse.parse_string "atoms.c" src | none
  let (initial, gensym) := initialEnvironment
  let .ok ((p, _), _) := Diagnostics.Diag.run
    (StateT.run (Elab.elab_file ast) {initial, gensym}) | none
  return p

def results (src : String) : Option (Option Int32 × Option Int32) := do
  let p ← unit src
  return (runProgram 64 p, runProgram 64 p others)

#guard results "struct p {int x; char y;}; union u {struct p s; int n[3];};
  int main(void){union u a={{40,2}}; struct p b=a.s, *q=&b; return q->x+b.y+(sizeof a==12);}" ==
  some (some (I32.repr 43), some (I32.repr 43))
-- Floating objects without an initializer in an array, and the type of a variadic function.
#guard results "int printf(const char *, ...); int main(void){double a[3]={1.5}; return a[0]*2+a[2];}" ==
  some (some (I32.repr 3), some (I32.repr 3))

end LCC.Cparser.CSemantics.Objects.Tests
