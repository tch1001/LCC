/- PowerPC floating-point compilation against target-indexed Cminor. -/
import LCC.PowerPC.Floating

namespace LCC.PowerPC.Floating

open Target.Cminor

theorem select_correct (c : Config) (op : Op) (src : Cminor.BinaryOperation)
    (x y : Target.Value c.target) (m : Mem) (h : select src = some op) :
    eval_binop src x y ⟨m⟩ = some (applyOp c.target op x y) := by
  cases src <;> simp only [select, reduceCtorEq, Option.some.injEq] at h
  all_goals first | contradiction | (subst op; cases x <;> cases y <;> rfl)

private theorem read_fpr {t : Target} (x : Target.Value t) :
    readValue t x.toVal = some x := (readValue_iff ..).mpr rfl

/-- With EABI-typed arguments, the generated instruction and final blr
    compute the target Cminor result in F1 and preserve all other FPRs. -/
theorem compile_target (c : Config) (eff : Effects) (ge : Cminor.genv) (m : Mem)
    (f : Cminor.Function) (image : List Byte) (h : compile f = some image)
    (k : Cminor.Cont) (rs : Regs c)
    (ha : acceptArgs c.target [(rs 1).toVal, (rs 2).toVal] f.fn_sig.sig_args = true) :
    ∃ rs', runBytes c image rs = some rs' ∧ (∀ r, r ≠ 1 → rs' r = rs r) ∧
      ∃ m', Stores.SameCaller m m' m ∧ Leaf.steps c.target eff ge (.Callstate (.Internal f)
        [(rs 1).toVal, (rs 2).toVal] k m)
        E0 (.Returnstate (rs' 1).toVal (Cminor.call_cont k) m') := by
  unfold compile at h
  split at h
  next a b src x y hargs hbody =>
    obtain ⟨op, hop, hcode⟩ := Option.bind_eq_some_iff.mp h
    split at hcode
    next hs =>
      obtain ⟨_, hvars, hstack, rfl, rfl, hne⟩ := hs
      cases hcode
      refine ⟨_, runBytes_emit c rs _, ?_, ?_⟩
      · intro r hr
        simp only [List.foldl_cons, List.foldl_nil, exec, if_neg hr]
      · simp only [List.foldl_cons, List.foldl_nil, exec, ↓reduceIte]
        apply Leaf.return_target c.target eff ge f _ k m _ _ hvars hstack ha hbody
        intro block mem
        simp only [hargs, eval, Cminor.set_params, PTree.gss, PTree.gso _ _ _ _ (Ne.symm hne),
          Option.bind_some, read_fpr, bind]
        exact select_correct c op src _ _ mem hop
    next => contradiction
  next => contradiction

end LCC.PowerPC.Floating
