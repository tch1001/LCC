import LCC.Cparser.UnblockProof

namespace LCC.TransformUnblockTest
open Cparser Unblock CSemantics Cutil

private def x : C.ident := ⟨"x", 179⟩
private def y : C.ident := ⟨"y", 180⟩
private def int : C.typ := .TInt .IInt []
private def addTwo : C.exp :=
  ⟨.EBinop .Oadd ⟨.EVar x, int⟩ (intconst 2 .IInt) int, int⟩
private def decl : C.decl :=
  ⟨.Storage_auto, y, int, some (.Init_single addTwo)⟩
private def body : C.stmt :=
  ⟨.Sblock [⟨.Sreturn (some ⟨.EVar y, int⟩), no_loc⟩], no_loc⟩
private def stage := processDecl no_loc Cparser.Env.empty [14] decl body
  {config := {}, currentFunction := 7}

private def evalBefore (σ : Store) :=
  evalStmt σ ⟨.Sseq ⟨.Sdecl decl, no_loc⟩ body, no_loc⟩

private def evalAfter (σ : Store) := do
  let τ ← stage.2.localVariables.foldlM enterLocal σ
  evalStmt τ stage.1

#guard stage.2.debugEvents == [.localDecl 7 y 14]
#guard stage.2.localVariables == [⟨.Storage_auto, y, int, none⟩]
#guard evalBefore [(x.stamp, some (I32.repr 40))] == some (.returned (I32.repr 42))
#guard evalAfter [(x.stamp, some (I32.repr 40))] == some (.returned (I32.repr 42))
#guard evalBefore [] == none && evalAfter [] == none
#guard evalAfter [(x.stamp, some I32.one), (y.stamp, none)] == none

#print axioms Unblock.evalStmt_congr
#print axioms Unblock.processDecl_int
#print axioms Unblock.processDecl_preserves
end LCC.TransformUnblockTest
