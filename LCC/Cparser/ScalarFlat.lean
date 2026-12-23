/-
  A normal form of statements: the list of steps that remains when blocks
  and sequences are dissolved, declarations become assignments, and labels
  become empty statements. Unblock and SwitchNorm keep it.

  `flat_source` holds for every tree: the list does at least what the tree
  does. The difference is a variable that outlives its block in the list.
  `flat_target` is an equation for trees without blocks, which are the
  trees after Unblock. Both hold at equal budgets.
-/
import LCC.Cparser.ScalarMono

namespace LCC.Cparser.CSemantics.Scalars

/-- Locations are not observed. -/
def here (d : C.stmt_desc) : C.stmt := .mk d ("", 0)

def asBlock (ss : List C.stmt) : C.stmt := here (.Sblock ss)

/-- An unsupported declaration becomes a step without a meaning. -/
def flatDecl : C.decl → List C.stmt
  | .mk .Storage_auto id ty (some (.Init_single e)) =>
      [here (.Sdo (.mk (.EBinop .Oassign (.mk (.EVar id) ty) e ty) ty))]
  | .mk .Storage_auto _ _ none => []
  | _ => [here (.Sreturn none)]

mutual
def flat : C.stmt → List C.stmt
  | .mk .Sskip _ => []
  | .mk (.Sdo e) _ => [here (.Sdo e)]
  | .mk (.Sdecl d) _ => flatDecl d
  | .mk (.Slabeled l s) _ => here (.Slabeled l (here .Sskip)) :: flat s
  | .mk (.Sseq s t) _ => flat s ++ flat t
  | .mk (.Sif a s t) _ => [here (.Sif a (asBlock (flat s)) (asBlock (flat t)))]
  | .mk (.Swhile a b) _ => [here (.Swhile a (asBlock (flat b)))]
  | .mk (.Sdowhile b a) _ => [here (.Sdowhile (asBlock (flat b)) a)]
  | .mk (.Sfor i a j b) _ => [here (.Sfor i a j (asBlock (flat b)))]
  | .mk (.Sswitch e b) _ => [here (.Sswitch e (asBlock (flat b)))]
  | .mk (.Sblock ss) _ => flatList ss
  | .mk d _ => [here d]

def flatList : List C.stmt → List C.stmt
  | [] => []
  | s :: ss => flat s ++ flatList ss
end

/-! ## Lists of steps -/

theorem locals_append (xs ys : List C.stmt) : locals (xs ++ ys) = locals xs ++ locals ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨d, l⟩
    cases d <;> simp [locals, ih]

theorem Store.clear_nil (ρ : Store) : ρ.clear [] = ρ := by
  funext i; simp [Store.clear]

theorem leave_of_locals {ss : List C.stmt} (h : locals ss = []) (o : Flow) : leave ss o = o := by
  cases o <;> simp [leave, h, Store.clear_nil]

variable {φ ψ : Oracle} {R : C.typ} {n m : Nat}

theorem andThen_normal (o : Flow) : andThen o (fun ρ => some (.normal ρ)) = some o := by
  cases o <;> rfl

theorem andThen_assoc (o : Flow) (f g : Store → Option Flow) :
    (andThen o f).bind (andThen · g) = andThen o fun ρ => (f ρ).bind (andThen · g) := by
  cases o <;> rfl

theorem runList_append (ρ : Store) (xs ys : List C.stmt) :
    runList φ R n ρ (xs ++ ys) =
      (runList φ R n ρ xs).bind (andThen · fun σ => runList φ R n σ ys) := by
  induction xs generalizing ρ with
  | nil => simp [runList, andThen]
  | cons x xs ih =>
    simp only [List.cons_append, runList]
    change (run φ R n ρ x).bind _ = ((run φ R n ρ x).bind _).bind _
    rw [Option.bind_assoc]
    congr 1; funext o
    rw [andThen_assoc]
    congr 1; funext σ
    exact ih σ

theorem holdsList_append (t : Target) (xs ys : List C.stmt) :
    holdsList t (xs ++ ys) = (holdsList t xs || holdsList t ys) := by
  induction xs with
  | nil => simp [holdsList]
  | cons x xs ih => simp [holdsList, ih, Bool.or_assoc]

theorem resumeList_append (t : Target) (ρ : Store) (xs ys : List C.stmt) :
    resumeList φ R n t ρ (xs ++ ys) =
      if holdsList t xs then
        (resumeList φ R n t ρ xs).bind (andThen · fun σ => runList φ R n σ ys)
      else resumeList φ R n t ρ ys := by
  induction xs with
  | nil => simp [holdsList]
  | cons x xs ih =>
    simp only [List.cons_append, resumeList, holdsList]
    cases hx : holds t x with
    | true =>
      simp only [Bool.true_or, if_true]
      change (resume φ R n t ρ x).bind _ = ((resume φ R n t ρ x).bind _).bind _
      rw [Option.bind_assoc]
      congr 1; funext o
      rw [andThen_assoc]
      congr 1; funext σ
      exact runList_append σ xs ys
    | false => simp only [Bool.false_or, Bool.false_eq_true, if_false]; exact ih

theorem runList_single (ρ : Store) (s : C.stmt) : runList φ R n ρ [s] = run φ R n ρ s := by
  simp only [runList]
  change (run φ R n ρ s).bind _ = _
  cases run φ R n ρ s with
  | none => rfl
  | some o => exact andThen_normal o

theorem resumeList_single (t : Target) (ρ : Store) (s : C.stmt) (h : holds t s) :
    resumeList φ R n t ρ [s] = resume φ R n t ρ s := by
  simp only [resumeList, h, if_true]
  change (resume φ R n t ρ s).bind _ = _
  cases resume φ R n t ρ s with
  | none => rfl
  | some o => exact andThen_normal o

theorem run_asBlock (ρ : Store) {ss : List C.stmt} (h : locals ss = []) :
    run φ R n ρ (asBlock ss) = runList φ R n ρ ss := by
  simp only [asBlock, here, run, h, Store.clear_nil]
  cases runList φ R n ρ ss with
  | none => rfl
  | some o => exact congrArg some (leave_of_locals h o)

theorem resume_asBlock (t : Target) (ρ : Store) {ss : List C.stmt} (h : locals ss = []) :
    resume φ R n t ρ (asBlock ss) = resumeList φ R n t ρ ss := by
  simp only [asBlock, here, resume]
  cases resumeList φ R n t ρ ss with
  | none => rfl
  | some o => exact congrArg some (leave_of_locals h o)

theorem holds_asBlock (t : Target) (ss : List C.stmt) : holds t (asBlock ss) = holdsList t ss := by
  simp only [asBlock, here, holds]

/-! ## The normal form -/

mutual
theorem flat_locals : ∀ s, locals (flat s) = []
  | .mk .Sskip _ | .mk (.Sdo _) _ | .mk (.Sif _ _ _) _ | .mk (.Swhile _ _) _
  | .mk (.Sdowhile _ _) _ | .mk (.Sfor _ _ _ _) _ | .mk .Sbreak _ | .mk .Scontinue _
  | .mk (.Sswitch _ _) _ | .mk (.Sgoto _) _ | .mk (.Sreturn _) _ | .mk (.Sasm _ _ _ _ _) _ => by
      simp only [flat]; rfl
  | .mk (.Sseq a b) _ => by simp only [flat, locals_append, flat_locals a, flat_locals b]; rfl
  | .mk (.Slabeled l s) _ => by simp only [flat]; exact flat_locals s
  | .mk (.Sblock ss) _ => by simp only [flat]; exact flatList_locals ss
  | .mk (.Sdecl d) _ => by simp only [flat]; unfold flatDecl; split <;> rfl

theorem flatList_locals : ∀ ss, locals (flatList ss) = []
  | [] => rfl
  | s :: ss => by simp only [flatList, locals_append, flat_locals s, flatList_locals ss]; rfl
end

mutual
theorem flat_holds (t : Target) : ∀ s, holdsList t (flat s) = holds t s
  | .mk .Sskip _ | .mk (.Sdo _) _ | .mk .Sbreak _ | .mk .Scontinue _
  | .mk (.Sgoto _) _ | .mk (.Sreturn _) _ | .mk (.Sasm _ _ _ _ _) _ => by
      simp [flat, holdsList, holds, here]
  | .mk (.Sif _ a b) _ => by
      simp [flat, holdsList, here, holds, holds_asBlock, flat_holds t a, flat_holds t b]
  | .mk (.Swhile _ b) _ | .mk (.Sdowhile b _) _ | .mk (.Sfor _ _ _ b) _
  | .mk (.Sswitch _ b) _ => by
      simp [flat, holdsList, here, holds, holds_asBlock, flat_holds t b]
  | .mk (.Sseq a b) _ => by
      simp only [flat, holds, holdsList_append, flat_holds t a, flat_holds t b]
  | .mk (.Slabeled l s) _ => by simp [flat, holdsList, here, holds, flat_holds t s]
  | .mk (.Sblock ss) _ => by simp only [flat, holds]; exact flatList_holds t ss
  | .mk (.Sdecl d) _ => by
      simp only [flat]; unfold flatDecl; split <;> simp [holdsList, here, holds]

theorem flatList_holds (t : Target) : ∀ ss, holdsList t (flatList ss) = holdsList t ss
  | [] => rfl
  | s :: ss => by
      simp only [flatList, holdsList, holdsList_append, flat_holds t s, flatList_holds t ss]
end

theorem select_flat (wide : Bool) (z : Int) (b : C.stmt) :
    select wide z (asBlock (flat b)) = select wide z b := by
  simp only [select, holds_asBlock, flat_holds]

theorem run_flat_block (ρ : Store) (s : C.stmt) :
    run φ R n ρ (asBlock (flat s)) = runList φ R n ρ (flat s) := run_asBlock ρ (flat_locals s)

theorem resume_flat_block (t : Target) (ρ : Store) (s : C.stmt) :
    resume φ R n t ρ (asBlock (flat s)) = resumeList φ R n t ρ (flat s) :=
  resume_asBlock t ρ (flat_locals s)

/-- Entering at a label and going on with the statement it marks. -/
theorem resumeList_label (t : Target) (ρ : Store) (l : C.slabel) (ss : List C.stmt) :
    resumeList φ R n t ρ (here (.Slabeled l (here .Sskip)) :: ss) =
      if t.hits l then runList φ R n ρ ss else resumeList φ R n t ρ ss := by
  simp only [resumeList, here, holds, Bool.or_false]
  split
  · rename_i h
    simp only [resume, h, if_true, run]
    rfl
  · rfl

theorem runList_label (ρ : Store) (l : C.slabel) (ss : List C.stmt) :
    runList φ R n ρ (here (.Slabeled l (here .Sskip)) :: ss) = runList φ R n ρ ss := by
  simp only [runList, here, run]
  rfl

/-! ## Trees without blocks -/

/-- Neither a block nor a declaration occurs. -/
def plain : C.stmt → Bool
  | .mk (.Sseq a b) _ | .mk (.Sif _ a b) _ => plain a && plain b
  | .mk (.Slabeled _ s) _ | .mk (.Swhile _ s) _ | .mk (.Sdowhile s _) _
  | .mk (.Sfor _ _ _ s) _ | .mk (.Sswitch _ s) _ => plain s
  | .mk (.Sblock _) _ | .mk (.Sdecl _) _ => false
  | _ => true

mutual
theorem flat_run : ∀ s, plain s → ∀ ρ, runList φ R n ρ (flat s) = run φ R n ρ s
  | .mk .Sskip _, _, ρ => by simp only [flat, runList, run]
  | .mk (.Sdo _) _, _, ρ | .mk .Sbreak _, _, ρ | .mk .Scontinue _, _, ρ
  | .mk (.Sgoto _) _, _, ρ | .mk (.Sreturn (some _)) _, _, ρ
  | .mk (.Sreturn none) _, _, ρ | .mk (.Sasm _ _ _ _ _) _, _, ρ => by
      simp only [flat, runList_single, here, run]
  | .mk (.Sif _ a b) _, h, ρ => by
      simp only [plain, Bool.and_eq_true] at h
      simp only [flat, runList_single, here, run, run_flat_block, flat_run a h.1, flat_run b h.2]
  | .mk (.Swhile _ b) _, h, ρ | .mk (.Sdowhile b _) _, h, ρ
  | .mk (.Sfor _ _ _ b) _, h, ρ => by
      simp only [plain] at h
      simp only [flat, runList_single, here, run, run_flat_block, flat_run b h]
  | .mk (.Sswitch _ b) _, h, ρ => by
      simp only [plain] at h
      simp only [flat, runList_single, here, run, select_flat]
      congr 1; funext x; rcases x with ⟨v, σ⟩
      congr 1; funext y; rcases y with ⟨wide, z⟩
      dsimp only
      split
      · rfl
      · rename_i t ht
        rw [resume_flat_block, flat_resume b h t (by
          unfold select at ht
          split at ht
          · cases ht; assumption
          · split at ht <;> cases ht; assumption)]
  | .mk (.Sseq a b) _, h, ρ => by
      simp only [plain, Bool.and_eq_true] at h
      simp only [flat, runList_append, run, flat_run a h.1, flat_run b h.2]
      rfl
  | .mk (.Slabeled l s) _, h, ρ => by
      simp only [plain] at h
      simp only [flat, runList_label, run, flat_run s h]
  | .mk (.Sblock _) _, h, _ | .mk (.Sdecl _) _, h, _ => by simp [plain] at h

theorem flat_resume : ∀ s, plain s → ∀ t, holds t s → ∀ ρ,
    resumeList φ R n t ρ (flat s) = resume φ R n t ρ s
  | .mk .Sskip _, _, _, h, _ | .mk (.Sdo _) _, _, _, h, _ | .mk .Sbreak _, _, _, h, _
  | .mk .Scontinue _, _, _, h, _ | .mk (.Sgoto _) _, _, _, h, _
  | .mk (.Sreturn _) _, _, _, h, _ | .mk (.Sasm _ _ _ _ _) _, _, _, h, _ => by
      simp [holds] at h
  | .mk (.Sif _ a b) _, hp, t, h, ρ => by
      simp only [plain, Bool.and_eq_true] at hp
      simp only [holds] at h
      have h' := h
      rw [← flat_holds t a, ← flat_holds t b, ← holds_asBlock t (flat a),
        ← holds_asBlock t (flat b)] at h'
      simp only [flat]
      rw [resumeList_single _ _ _ (by simpa only [here, holds] using h')]
      simp only [here, resume, resume_flat_block, holds_asBlock, flat_holds]
      split
      · rename_i ha; exact flat_resume a hp.1 t ha ρ
      · rename_i ha
        exact flat_resume b hp.2 t (by simpa [ha] using h) ρ
  | .mk (.Swhile _ b) _, hp, t, h, ρ | .mk (.Sdowhile b _) _, hp, t, h, ρ
  | .mk (.Sfor _ _ _ b) _, hp, t, h, ρ => by
      simp only [plain] at hp
      simp only [holds] at h
      simp only [flat]
      rw [resumeList_single _ _ _ (by simpa only [here, holds, holds_asBlock, flat_holds] using h)]
      simp only [here, resume, resume_flat_block, run_flat_block, flat_resume b hp t h,
        flat_run b hp]
  | .mk (.Sswitch _ b) _, hp, t, h, ρ => by
      simp only [plain] at hp
      simp only [flat]
      rw [resumeList_single _ _ _ (by simpa only [here, holds, holds_asBlock, flat_holds] using h)]
      simp only [holds, Bool.and_eq_true] at h
      simp only [here, resume, resume_flat_block, flat_resume b hp t h.2]
  | .mk (.Sseq a b) _, hp, t, h, ρ => by
      simp only [plain, Bool.and_eq_true] at hp
      simp only [holds] at h
      simp only [flat, resumeList_append, resume, flat_holds]
      split
      · rename_i ha
        simp only [flat_resume a hp.1 t ha, flat_run b hp.2]
        rfl
      · rename_i ha
        exact flat_resume b hp.2 t (by simpa [ha] using h) ρ
  | .mk (.Slabeled l s) _, hp, t, h, ρ => by
      simp only [plain] at hp
      simp only [holds] at h
      simp only [flat, resumeList_label, resume]
      split
      · exact flat_run s hp ρ
      · rename_i ha
        exact flat_resume s hp t (by simpa [ha] using h) ρ
  | .mk (.Sblock _) _, h, _, _, _ | .mk (.Sdecl _) _, h, _, _, _ => by simp [plain] at h
end

/-! ## Arbitrary trees -/

mutual
/-- A statement can only be entered at a target it has. -/
theorem resume_none (t : Target) : ∀ s, holds t s = false → ∀ ρ, resume φ R n t ρ s = none
  | .mk .Sskip _, _, _ | .mk (.Sdo _) _, _, _ | .mk .Sbreak _, _, _
  | .mk .Scontinue _, _, _ | .mk (.Sgoto _) _, _, _ | .mk (.Sreturn _) _, _, _
  | .mk (.Sasm _ _ _ _ _) _, _, _ | .mk (.Sdecl _) _, _, _ => by simp only [resume]
  | .mk (.Sif _ a b) _, h, ρ | .mk (.Sseq a b) _, h, ρ => by
      simp only [holds, Bool.or_eq_false_iff] at h
      simp only [resume, h.1]
      exact resume_none t b h.2 ρ
  | .mk (.Swhile _ b) _, h, ρ | .mk (.Sdowhile b _) _, h, ρ | .mk (.Sfor _ _ _ b) _, h, ρ => by
      simp only [holds] at h
      simp only [resume, resume_none t b h ρ]
      rfl
  | .mk (.Sswitch _ b) _, h, ρ => by
      simp only [holds, Bool.and_eq_false_iff] at h
      simp only [resume]
      split
      · rename_i ht
        rw [resume_none t b (by simpa [ht] using h) ρ]
        rfl
      · rfl
  | .mk (.Slabeled l s) _, h, ρ => by
      simp only [holds, Bool.or_eq_false_iff] at h
      simp only [resume, h.1]
      exact resume_none t s h.2 ρ
  | .mk (.Sblock ss) _, h, ρ => by
      simp only [holds] at h
      simp only [resume, resumeList_none t ss h ρ]
      rfl

theorem resumeList_none (t : Target) :
    ∀ ss, holdsList t ss = false → ∀ ρ, resumeList φ R n t ρ ss = none
  | [], _, _ => rfl
  | s :: ss, h, ρ => by
      simp only [holdsList, Bool.or_eq_false_iff] at h
      simp only [resumeList, h.1]
      exact resumeList_none t ss h.2 ρ
end

theorem resume_holds {t : Target} {s : C.stmt} {ρ : Store} {o : Flow}
    (h : resume φ R n t ρ s = some o) : holds t s := by
  cases hs : holds t s with
  | true => rfl
  | false => rw [resume_none t s hs ρ] at h; cases h

theorem select_holds {wide : Bool} {z : Int} {b : C.stmt} {t : Target}
    (h : select wide z b = some t) : holds t b := by
  unfold select at h
  split at h
  · cases h; assumption
  · split at h <;> cases h; assumption

/-- The list keeps what the block forgets. -/
theorem leave_drop {o o' : Flow} (h : Flow.Rel Store.Le o o') (ss : List C.stmt) :
    Flow.Rel Store.Le (leave ss o) o' := by
  cases h with
  | normal h => exact .normal (h.drop _)
  | broken h => exact .broken (h.drop _)
  | continued h => exact .continued (h.drop _)
  | returned v => exact .returned v
  | jumped l h =>
    refine .jumped l ?_
    split
    · exact h
    · exact h.drop _

private theorem fits_map_left {α β γ} {r : α → β → Prop} {s : γ → β → Prop} {x : Option α}
    {y : Option β} {f : α → γ} (h : Fits r x y) (k : ∀ a b, r a b → s (f a) b) :
    Fits s (f <$> x) y := by
  intro c hc
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp hc
  obtain ⟨b, hb, hr⟩ := h a ha
  exact ⟨b, hb, k a b hr⟩

variable (hφ : φ.Le ψ) (hm : n ≤ m)

private theorem skip_fits : ∀ ρ σ : Store, ρ.Le σ → Fits Store.Le (some ρ) (some σ) :=
  fun _ _ h => .some h

include hφ in
theorem flatDecl_fits (d : C.decl) {ρ σ : Store} (h : ρ.Le σ) :
    Fits (Flow.Rel Store.Le) (Flow.normal <$> declare φ ρ d) (runList ψ R m σ (flatDecl d)) := by
  unfold declare flatDecl
  split
  · simp only [runList]; exact .some (.normal (h.drop _))
  · rw [runList_single]
    simp only [here, run]
    intro o ho
    obtain ⟨τ, hτ, rfl⟩ := Option.map_eq_some_iff.mp ho
    obtain ⟨⟨v, τ⟩, hv, rfl⟩ := Option.map_eq_some_iff.mp hτ
    obtain ⟨⟨w, τ'⟩, hw, _, hl⟩ := evalExp_fits hφ respects_le h _ _ hv
    exact ⟨_, Option.bind_eq_some_iff.mpr ⟨_, hw, rfl⟩, .normal hl⟩
  · exact .none

-- The linter does not see uses across the mutual block.
set_option linter.unusedSectionVars false
include hφ hm
mutual
/-- The normal form does what the tree does, at the same budget. -/
theorem run_flat : ∀ s, ∀ ρ σ, ρ.Le σ →
    Fits (Flow.Rel Store.Le) (run φ R n ρ s) (runList ψ R m σ (flat s))
  | .mk .Sskip _, ρ, σ, h => by simp only [run, flat, runList]; exact .some (.normal h)
  | .mk (.Sdo _) _, ρ, σ, h | .mk .Sbreak _, ρ, σ, h | .mk .Scontinue _, ρ, σ, h
  | .mk (.Sgoto _) _, ρ, σ, h | .mk (.Sreturn (some _)) _, ρ, σ, h
  | .mk (.Sreturn none) _, ρ, σ, h | .mk (.Sasm _ _ _ _ _) _, ρ, σ, h => by
      simp only [flat, runList_single]
      exact (statements_fit hφ respects_le hm).1 ρ _ σ h
  | .mk (.Sdecl d) _, ρ, σ, h => by simp only [run, flat]; exact flatDecl_fits hφ d h
  | .mk (.Slabeled l s) _, ρ, σ, h => by
      simp only [run, flat, runList_label]
      exact run_flat s ρ σ h
  | .mk (.Sseq a b) _, ρ, σ, h => by
      simp only [run, flat, runList_append]
      exact (run_flat a ρ σ h).bind fun _ _ ho => andThen_fits ho (run_flat b)
  | .mk (.Sif a s t) _, ρ, σ, h => by
      simp only [run, flat, runList_single, here, run_flat_block]
      refine (test_fits hφ respects_le h a).bind ?_
      rintro ⟨b, ρ'⟩ ⟨_, σ'⟩ ⟨rfl, h'⟩
      cases b
      · exact run_flat t ρ' σ' h'
      · exact run_flat s ρ' σ' h'
  | .mk (.Swhile a b) _, ρ, σ, h => by
      simp only [run, flat, runList_single, here, run_flat_block]
      exact loop_fits (fun _ _ h => test_fits hφ respects_le h a) (run_flat b) skip_fits hm ρ σ h
  | .mk (.Sdowhile b a) _, ρ, σ, h => by
      simp only [run, flat, runList_single, here, run_flat_block]
      exact (run_flat b ρ σ h).bind fun _ _ ho => again_fits ho
        (loop_fits (fun _ _ h => test_fits hφ respects_le h a) (run_flat b) skip_fits hm)
  | .mk (.Sfor i a j b) _, ρ, σ, h => by
      simp only [run, flat, runList_single, here, run_flat_block]
      exact (action_fits hφ respects_le h i).bind
        (loop_fits (fun _ _ h => test_fits hφ respects_le h a) (run_flat b)
          (fun _ _ h => action_fits hφ respects_le h j) hm)
  | .mk (.Sswitch e b) _, ρ, σ, h => by
      simp only [run, flat, runList_single, here, select_flat]
      refine (evalExp_fits hφ respects_le h e).bind ?_
      rintro ⟨v, ρ'⟩ ⟨_, σ'⟩ ⟨rfl, h'⟩
      refine .step fun wz _ => ?_
      rcases wz with ⟨wide, z⟩
      dsimp only
      cases ht : select wide z b with
      | none => exact .some (.normal h')
      | some t =>
        simp only [resume_flat_block]
        exact (resume_flat b t (select_holds ht) ρ' σ' h').map fun _ _ => switched_rel
  | .mk (.Sblock ss) _, ρ, σ, h => by
      simp only [run, flat]
      exact fits_map_left (runList_flat ss _ σ (h.drop _)) fun _ _ ho => leave_drop ho ss

theorem runList_flat : ∀ ss, ∀ ρ σ, ρ.Le σ →
    Fits (Flow.Rel Store.Le) (runList φ R n ρ ss) (runList ψ R m σ (flatList ss))
  | [], ρ, σ, h => .some (.normal h)
  | s :: ss, ρ, σ, h => by
      simp only [runList, flatList, runList_append]
      exact (run_flat s ρ σ h).bind fun _ _ ho => andThen_fits ho (runList_flat ss)

theorem resume_flat : ∀ s t, holds t s → ∀ ρ σ, ρ.Le σ →
    Fits (Flow.Rel Store.Le) (resume φ R n t ρ s) (resumeList ψ R m t σ (flat s))
  | .mk .Sskip _, _, _, _, _, _ | .mk (.Sdo _) _, _, _, _, _, _ | .mk .Sbreak _, _, _, _, _, _
  | .mk .Scontinue _, _, _, _, _, _ | .mk (.Sgoto _) _, _, _, _, _, _
  | .mk (.Sreturn _) _, _, _, _, _, _ | .mk (.Sasm _ _ _ _ _) _, _, _, _, _, _
  | .mk (.Sdecl _) _, _, _, _, _, _ => by simp only [resume]; exact .none
  | .mk (.Slabeled l s) _, t, ht, ρ, σ, h => by
      simp only [holds] at ht
      simp only [resume, flat, resumeList_label]
      split
      · exact run_flat s ρ σ h
      · rename_i hl; exact resume_flat s t (by simpa [hl] using ht) ρ σ h
  | .mk (.Sseq a b) _, t, ht, ρ, σ, h => by
      simp only [holds] at ht
      simp only [resume, flat, resumeList_append, flat_holds]
      split
      · rename_i ha
        exact (resume_flat a t ha ρ σ h).bind fun _ _ ho => andThen_fits ho (run_flat b)
      · rename_i ha; exact resume_flat b t (by simpa [ha] using ht) ρ σ h
  | .mk (.Sif _ a b) _, t, ht, ρ, σ, h => by
      simp only [holds] at ht
      simp only [flat]
      rw [resumeList_single _ _ _ (by simpa only [here, holds, holds_asBlock, flat_holds] using ht)]
      simp only [resume, here, resume_flat_block, holds_asBlock, flat_holds]
      split
      · rename_i ha; exact resume_flat a t ha ρ σ h
      · rename_i ha; exact resume_flat b t (by simpa [ha] using ht) ρ σ h
  | .mk (.Swhile a b) _, t, ht, ρ, σ, h | .mk (.Sdowhile b a) _, t, ht, ρ, σ, h => by
      simp only [holds] at ht
      simp only [flat]
      rw [resumeList_single _ _ _ (by simpa only [here, holds, holds_asBlock, flat_holds] using ht)]
      simp only [resume, here, resume_flat_block, run_flat_block]
      exact (resume_flat b t ht ρ σ h).bind fun _ _ ho => again_fits ho
        (loop_fits (fun _ _ h => test_fits hφ respects_le h a) (run_flat b) skip_fits hm)
  | .mk (.Sfor _ a j b) _, t, ht, ρ, σ, h => by
      simp only [holds] at ht
      simp only [flat]
      rw [resumeList_single _ _ _ (by simpa only [here, holds, holds_asBlock, flat_holds] using ht)]
      simp only [resume, here, resume_flat_block, run_flat_block]
      exact (resume_flat b t ht ρ σ h).bind fun _ _ ho => again_fits ho fun ρ σ h =>
        (action_fits hφ respects_le h j).bind
          (loop_fits (fun _ _ h => test_fits hφ respects_le h a) (run_flat b)
            (fun _ _ h => action_fits hφ respects_le h j) hm)
  | .mk (.Sswitch _ b) _, t, ht, ρ, σ, h => by
      simp only [flat]
      rw [resumeList_single _ _ _ (by simpa only [here, holds, holds_asBlock, flat_holds] using ht)]
      simp only [holds, Bool.and_eq_true] at ht
      simp only [resume, here, resume_flat_block, ht.1, if_true]
      exact (resume_flat b t ht.2 ρ σ h).map fun _ _ => switched_rel
  | .mk (.Sblock ss) _, t, ht, ρ, σ, h => by
      simp only [holds] at ht
      simp only [resume, flat]
      exact fits_map_left (resumeList_flat ss t ht ρ σ h) fun _ _ ho => leave_drop ho ss

theorem resumeList_flat : ∀ ss t, holdsList t ss → ∀ ρ σ, ρ.Le σ →
    Fits (Flow.Rel Store.Le) (resumeList φ R n t ρ ss) (resumeList ψ R m t σ (flatList ss))
  | [], _, _, _, _, _ => .none
  | s :: ss, t, ht, ρ, σ, h => by
      simp only [holdsList] at ht
      simp only [resumeList, flatList, resumeList_append, flat_holds]
      split
      · rename_i ha
        exact (resume_flat s t ha ρ σ h).bind fun _ _ ho => andThen_fits ho (runList_flat ss)
      · rename_i ha; exact resumeList_flat ss t (by simpa [ha] using ht) ρ σ h
end

end LCC.Cparser.CSemantics.Scalars
