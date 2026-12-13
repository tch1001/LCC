/-
  Signed int effects at statement boundaries. The source semantics
  expands updates on simple variables. The typing relation also checks
  the actual pre/post and compound operator choices before lowering.
-/
import LCC.Cparser.ElabBindings

namespace LCC.Cparser.ElabProof

def updateOp : binary_operator → Option C.binary_operator
  | .ASSIGN => some .Oassign
  | .ADD_ASSIGN => some .Oadd_assign
  | .SUB_ASSIGN => some .Osub_assign
  | .MUL_ASSIGN => some .Omul_assign
  | .DIV_ASSIGN => some .Odiv_assign
  | .MOD_ASSIGN => some .Omod_assign
  | .BAND_ASSIGN => some .Oand_assign
  | .BOR_ASSIGN => some .Oor_assign
  | .XOR_ASSIGN => some .Oxor_assign
  | .SHL_ASSIGN => some .Oshl_assign
  | .SHR_ASSIGN => some .Oshr_assign
  | _ => none

def stepOp : unary_operator → Option C.unary_operator
  | .PREINCR => some .Opreincr
  | .POSINCR => some .Opostincr
  | .PREDECR => some .Opredecr
  | .POSDECR => some .Opostdecr
  | _ => none

def lowerComputation (e : expression) : expression :=
  let update := fun x op rhs => expression.BINARY .ASSIGN x (.BINARY op x rhs)
  let one := expression.CONSTANT (.CONST_INT "1")
  match e with
  | .UNARY .PREINCR x | .UNARY .POSINCR x => update x .ADD one
  | .UNARY .PREDECR x | .UNARY .POSDECR x => update x .SUB one
  | .BINARY .ADD_ASSIGN x y => update x .ADD y
  | .BINARY .SUB_ASSIGN x y => update x .SUB y
  | .BINARY .MUL_ASSIGN x y => update x .MUL y
  | .BINARY .DIV_ASSIGN x y => update x .DIV y
  | .BINARY .MOD_ASSIGN x y => update x .MOD y
  | .BINARY .BAND_ASSIGN x y => update x .BAND y
  | .BINARY .BOR_ASSIGN x y => update x .BOR y
  | .BINARY .XOR_ASSIGN x y => update x .XOR y
  | .BINARY .SHL_ASSIGN x y => update x .SHL y
  | .BINARY .SHR_ASSIGN x y => update x .SHR y
  | _ => e

def evalCore (ρ : SourceStore) : expression → Option SourceStore
  | .BINARY .ASSIGN (.VARIABLE x) rhs => do
      return setName ρ x (some (← evalExpr (sourceEnv ρ) rhs))
  | e => do
      let _ ← evalExpr (sourceEnv ρ) e
      return ρ

def evalComputation (ρ : SourceStore) (e : expression) : Option SourceStore :=
  evalCore ρ (lowerComputation e)

inductive Update (Γ : Scope) : expression → C.exp → Prop where
  | assignment {op op' x i e e'} : updateOp op = some op' →
      resolve Γ x = some i → IntExpr Γ e e' →
      Update Γ (.BINARY op (.VARIABLE x) e)
        (.mk (.EBinop op' (.mk (.EVar i) intTy) e' intTy) intTy)
  | step {op op' x i} : stepOp op = some op' → resolve Γ x = some i →
      Update Γ (.UNARY op (.VARIABLE x)) (.mk (.EUnop op' (.mk (.EVar i) intTy)) intTy)

def checkUpdate (Γ : Scope) (s : expression) (t : C.exp) : Checked (Update Γ s t) :=
  match s, t with
  | .BINARY op (.VARIABLE x) e,
      .mk (.EBinop op' (.mk (.EVar i) (.TInt .IInt [])) e' (.TInt .IInt [])) (.TInt .IInt []) =>
      verify (P := updateOp op = some op') >>= fun hop =>
      verify (P := resolve Γ x = some i) >>= fun bound =>
      checkExpr Γ e e' >>= fun h => some ⟨.assignment hop.down bound.down h.down⟩
  | .UNARY op (.VARIABLE x), .mk (.EUnop op' (.mk (.EVar i) (.TInt .IInt []))) (.TInt .IInt []) =>
      verify (P := stepOp op = some op') >>= fun hop =>
      verify (P := resolve Γ x = some i) >>= fun bound =>
      some ⟨.step hop.down bound.down⟩
  | _, _ => none

/-- Every supported discarded update on int variables reduces to one
    well-typed, correctly bound assignment with a pure int RHS. -/
inductive Assignment (Γ : Scope) : expression → C.exp → Prop where
  | mk {x i e e'} : resolve Γ x = some i → IntExpr Γ e e' →
      Assignment Γ (.BINARY .ASSIGN (.VARIABLE x) e)
        (.mk (.EBinop .Oassign (.mk (.EVar i) intTy) e' intTy) intTy)

theorem Update.lower {Γ s t} (h : Update Γ s t) :
    Assignment Γ (lowerComputation s) (CSemantics.lowerEffect t) := by
  cases h with
  | @assignment op op' _ _ _ _ hop bound he =>
      cases op <;> simp [updateOp] at hop <;> subst op'
      all_goals first
        | exact .mk bound he
        | exact .mk bound (.binary rfl (.var bound) he)
  | @step op op' _ _ hop bound =>
      cases op <;> simp [stepOp] at hop <;> subst op'
      all_goals exact .mk bound (.binary rfl (.var bound) (.const (by decide)))

end LCC.Cparser.ElabProof
