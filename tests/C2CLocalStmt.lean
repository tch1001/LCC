import LCC.Cfrontend.C2CLocalStmt

namespace LCC.Cfrontend.C2CProof.Direct
open Cparser

example (x : C.ident) (i : Ident) (loc : C.location) :
    ScopedStmt [(x, i)] (.mk (.Sseq
      (.mk (.Sdo (assignmentNode x (node (.EConst (.CInt 42 .IInt "42"))))) loc)
      (.mk (.Sreturn (some (node (.EVar x)))) loc)) loc) :=
  .seq _ (.assign _ (i := i) (by simp) (.closed (.literal _ _))) (.ret _ (.var (i := i) (by simp)))

#print axioms Effect.assign
#print axioms ScopedStmt.correct
#print axioms ScopedStmt.convert_exits
end LCC.Cfrontend.C2CProof.Direct
