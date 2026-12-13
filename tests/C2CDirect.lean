import LCC.Cfrontend.C2CDirect

namespace LCC.Cfrontend.C2CProof.Direct
open Cparser

-- Exercise the grammar proof on literals with arbitrary machine values.
example (i j : Int) (env : Env.t) :
    ∃ x, C2C.convertExpr env
        (node (.EBinop .Oadd (node (.EConst (.CInt i .IInt "")))
          (node (.EConst (.CInt j .IInt ""))) intTy)) = pure x ∧
      ∀ ge e m, evalPure ge e m x = some (.Vint (I32.add (I32.repr i) (I32.repr j))) := by
  obtain ⟨x, hx, _, he⟩ := convertExpr_correct
    (.binary (op := .Oadd) (op' := .Oadd) rfl (.literal i "") (.literal j "")) env
  refine ⟨x, hx, ?_⟩
  intro ge e m
  rw [he (fun _ => none), CSemantics.evalExp, CSemantics.evalExp, CSemantics.evalExp]
  rfl

#print axioms binary_int
#print axioms ClosedInt.correct
#print axioms convertExpr_correct
#print axioms convertExpr_exits
end LCC.Cfrontend.C2CProof.Direct
