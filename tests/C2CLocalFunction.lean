import LCC.Cfrontend.C2CLocalFunction

namespace LCC.Cfrontend.C2CProof.Direct

private def testBody (x : C.ident) (loc : C.location) : C.stmt :=
  .mk (.Sseq
    (.mk (.Sdo (assignmentNode x (node (.EConst (.CInt 42 .IInt "42"))))) loc)
    (.mk (.Sreturn (some (node (.EVar x)))) loc)) loc

example (x : C.ident) (loc : C.location) : LocalBody [x] (testBody x loc) := by
  refine ⟨by simp, by simp, ?_⟩
  intro Γ he
  obtain ⟨p, hp, he⟩ := List.mem_map.mp (show x ∈ Γ.map Prod.fst by rw [he]; simp)
  obtain ⟨id, i⟩ := p
  change id = x at he
  subst id
  exact .seq _ (.assign _ hp (.closed (.literal _ _))) (.ret _ (.var hp))

#print axioms LocalBody.convert
#print axioms convertLocalMain_correct
end LCC.Cfrontend.C2CProof.Direct
