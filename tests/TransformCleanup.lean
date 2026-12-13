import LCC.Cparser.CleanupSemantics

open LCC.C LCC.Cparser
namespace TransformCleanupTest

private def int : typ := .TInt .IInt []
private def global (id : ident) (init : Option ident := none) : globdecl :=
  { gloc := ("chain.c", id.stamp)
    gdesc := .Gdecl (.mk .Storage_static id int
      (init.map fun i => .Init_single ⟨.EVar i, int⟩)) }
private def dead : ident := ⟨"dead", 4⟩
private def a : ident := ⟨"a", 3⟩
private def b : ident := ⟨"b", 2⟩
private def main : globdecl :=
  { gloc := ("chain.c", 5)
    gdesc := .Gfundef { (default : fundef) with
      fd_storage := .Storage_default
      fd_name := ⟨"main", 5⟩
      fd_ret := int
      fd_body := ⟨.Sreturn (some ⟨.EVar a, int⟩), ("chain.c", 6)⟩ } }

/- Put b before the use in the reverse buffer to exercise an extra sweep. -/
private def buffer : program := [main, global dead, global b, global a (some b)]
#guard Cleanup.program buffer == [global a (some b), global b, main]
#guard (Cleanup.programWithEvents buffer).removalEvents == [.globalDeclaration dead]
#guard (Cleanup.references buffer).contains b

#print axioms Cleanup.programWithEvents_spec
#print axioms Cleanup.exports_eq
#print axioms Cleanup.resolution_eq
#print axioms Cleanup.evalProgram_preserved
#print axioms Cleanup.elaborated_program_preserved
end TransformCleanupTest
