import LCC.Cparser.CleanupBufferProof
import LCC.Cparser.CleanupTraversal
import LCC.Cparser.CleanupReachability
import LCC.Driver.FrontendHook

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

private def elaborate (src : String) : Option (program × program) := do
  let .ok ast := Parse.parse_string "implicit.c" src | none
  let (initial, gensym) := LCC.Driver.FrontendHook.initialEnvironment
  let .ok ((raw, _), _) := Diagnostics.Diag.run
    (StateT.run (Cleanup.bufferFile ast) {initial, gensym}) | none
  let .ok ((p, _), _) := Diagnostics.Diag.run
    (StateT.run (Elab.elab_file ast) {initial, gensym}) | none
  return (raw, p)

-- Even an ordinary main has a static array, outside evalProgram's domain.
#guard match elaborate "int main(void){int x=40; return x+2;}" with
  | some (raw, p) =>
    (raw.filterMap Cleanup.funcArray).length == 1 && Cleanup.arraysUnused raw &&
      (CSemantics.evalProgram raw.reverse).isNone &&
      CSemantics.evalProgram (Cleanup.scalarBuffer raw) == some (LCC.I32.repr 42) &&
      Cleanup.program raw == p && CSemantics.evalProgram p == some (LCC.I32.repr 42)
  | none => false

-- A reference prevents hiding the array. Other unused static objects stay
-- outside the fragment even when Cleanup would drop them.
#guard match elaborate "int main(void){return __func__[0];}" with
  | some (raw, p) => !Cleanup.arraysUnused raw && (p.filterMap Cleanup.funcArray).length == 1
  | none => false
#guard match elaborate "static int y=3; int main(void){return 42;}" with
  | some (raw, _) => (CSemantics.evalProgram (Cleanup.scalarBuffer raw)).isNone
  | none => false

private def cycle : program := [global b (some a), global a (some b)]
#guard Cleanup.program cycle == []
#guard Cleanup.program (cycle ++ [main]) == main :: cycle.reverse
#guard Cleanup.program (Cleanup.program (cycle ++ [main])).reverse == main :: cycle.reverse
#guard Cleanup.program (cycle ++ [global b, main]) == main :: global b :: cycle.reverse

#print axioms Cleanup.references_closed
#print axioms Cleanup.references_iff
#print axioms Cleanup.program_iff_needed
#print axioms Cleanup.dependency_resolution
#print axioms Cleanup.program_idempotent
#print axioms Cleanup.collectGlob_spec
#print axioms Cleanup.mentioned_iff
#print axioms Cleanup.scan_cons
#print axioms Cleanup.initial_cons
#print axioms Cleanup.bufferFile_erase
#print axioms Cleanup.funcArray_elab
#print axioms Cleanup.program_scalarBuffer
#print axioms Cleanup.elab_file_preserved
#print axioms Cleanup.elab_file_buffer
#print axioms Cleanup.programWithEvents_spec
#print axioms Cleanup.exports_eq
#print axioms Cleanup.resolution_eq
#print axioms Cleanup.evalProgram_preserved
#print axioms Cleanup.elaborated_program_preserved
end TransformCleanupTest
