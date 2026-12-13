import LCC.Cparser.ElabComplete

namespace LCC.Cparser.ElabProof.Tests

#print axioms Update.checked
#print axioms TypedArm.checked
#print axioms TypedStmt.checked
#print axioms TypedBlock.checked
#print axioms validate_complete
#print axioms validate_iff
#print axioms checkedElab_iff

/- Build a typing witness without running the checker. The expected
   validation result follows from the structural completeness theorem. -/
private def l : loc := ⟨"checked.c", 1⟩
private def k : C.location := ("checked.c", 1)
private def zero : C.exp := .mk (.EConst (.CInt 0 .IInt "")) intTy
private def source : List definition :=
  [.FUNDEF [.SpecType .Tint] (.Name "main" (.PROTO_OLD .JUSTBASE []) [] l)
    [] (.BLOCK [.RETURN (some (.CONSTANT (.CONST_INT "7"))) l] l) l]
private def target : C.program :=
  [⟨.Gfundef ⟨.Storage_default, false, ⟨"main", 12⟩, [], intTy, [], false, [],
    .mk (.Sseq (.mk (.Sblock [.mk (.Sreturn (some
      (.mk (.EConst (.CInt 7 .IInt "7")) intTy))) k]) k) (.mk (.Sreturn (some zero)) k)) k⟩, k⟩]

example : validate source target = true := by
  apply validate_complete
  apply TypedProgram.main (Γ := .empty) rfl rfl
  · exact .cons (.ret (.const (by decide))) .nil
  · decide

end LCC.Cparser.ElabProof.Tests
