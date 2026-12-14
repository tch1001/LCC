import LCC.Cparser.ElabScopedFlow
import LCC.Driver.FrontendHook

namespace LCC.Cparser.ElabProof.Loops.Scoped

#print axioms validate_typed
#print axioms restore
#print axioms leaveSeq
#print axioms Declaration.preserve

private def translate (body : String) : Option (List definition × C.program) := do
  let .ok src := Parse.parse_string "local.c" ("int main(void){" ++ body ++ "}") | none
  let (initial, gensym) := Driver.FrontendHook.initialEnvironment
  let .ok ((p, _), ds) := Diagnostics.Diag.run
    (StateT.run (Elab.elab_file src) {initial, gensym}) {} | none
  let .ok _ := Diagnostics.Diag.run Diagnostics.check_errors ds | none
  return (src, p)

private def agree (body : String) (value : Option Int32) : Bool := Id.run do
  let some (src, p) := translate body | return false
  return validate src p && evalProgram 128 src == value &&
    CSemantics.ScopedLoops.runProgram 128 p == value

#guard agree "int i=0,s=0;while(i<4){int x=i; s+=x; i++;}return s;" (some 6)
#guard agree "int i=0;do{int x=i+1; i=x;}while(i<3);return i;" (some 3)
#guard agree "int s=0;for(int i=0;i<4;i++){int x=i,y=2*x;s+=y;}return s;" (some 12)
#guard agree "int s=0;for(int i=0;i<5;i++){int x=i; if(x&1)continue; s+=x;}return s;" (some 6)
#guard agree "int x=7,i=0;while(i<4){int x=i; if(x==2)break; i++;}return x+i;" (some 9)
#guard agree "int s=0;for(int i=0;i<3;i++)for(int j=0;j<4;j++)s+=i;return s;" (some 12)
#guard agree "int i=0;while(i<2){if(i)break;int a=1;i+=a;}return i;" (some 1)
#guard agree "int i=0;while(i<4){int a; if(!i)a=1; i+=a;}return i;" none

private def reject (body alt : String) : Bool := Id.run do
  let some (src, _) := translate body | return false
  let some (_, p) := translate alt | return false
  return !validate src p

#guard reject "while(0){int i=1;}" "while(0){int i=2;}"
#guard reject "int i=0;while(i<5){int j=i;i++;}" "int i=0;while(i<5){int j=i;j++;}"
#guard reject "int i=0;while(i<5){int j=i;break;}" "int i=0;while(i<5){int j=i;continue;}"

end LCC.Cparser.ElabProof.Loops.Scoped
