import LCC.Cfrontend.C2CLocalExpr

namespace LCC.Cfrontend.C2CProof.Direct
open Cparser

example (x y : C.ident) (i j : Ident) :
    ScopedInt [(x, i), (y, j)] (node (.EConditional (node (.EVar x))
      (node (.EBinop .Oadd (node (.EVar x)) (node (.EVar y)) intTy))
      (node (.EConst (.CInt 0 .IInt "0"))))) :=
  .cond (.var (i := i) (by simp))
    (.binary (op' := .Oadd) rfl (.var (i := i) (by simp)) (.var (i := j) (by simp)))
    (.closed (.literal _ _))

#print axioms Named.intern
#print axioms LocalExpr.var
#print axioms ScopedInt.correct
#print axioms convertLocalExpr_exits
end LCC.Cfrontend.C2CProof.Direct
