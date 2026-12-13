import LCC.Cparser.ElabPrimaryProof

namespace LCC.Cparser.ElabProof.PrimaryTests

#print axioms Elab.elab_expr_constant
#print axioms Elab.elab_expr_auto
#print axioms Primary.elaborates
#print axioms Primary.run

example (ctx : Elab.elab_context) (l : loc) (env : Env.t) :
    ∃ t, Elab.elab_expr ctx l env (.CONSTANT (.CONST_INT "0xFf")) = pure (t, env) ∧
      IntExpr [] (.CONSTANT (.CONST_INT "0xFf")) t :=
  Primary.elaborates (LocalScope.empty env) (.literal (n := 255) (by decide)) ctx l

example (ctx : Elab.elab_context) (l : loc) (env : Env.t) (i : C.ident) :
    let env' := Env.add_ident env i .Storage_auto intTy
    Elab.elab_expr ctx l env' (.VARIABLE i.name) = pure (.mk (.EVar i) intTy, env') := by
  intro env'
  apply Elab.elab_expr_auto
  simp [env', lookup_add]

end LCC.Cparser.ElabProof.PrimaryTests
