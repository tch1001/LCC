/-
  The normal form of statements for the semantics of objects, as in
  ScalarFlat: blocks and sequences are dissolved, initializers become
  assignments, and labels become empty statements.

  `run_flat` relates every tree to its normal form by the simulation of
  ObjectSim. On the left the objects of inner blocks come and go, on the
  right they live as long as the activation. `flat_run` is an equation for
  trees without blocks.
-/
import LCC.Cparser.ObjectSim
import LCC.Cparser.ObjectRun
import LCC.Cparser.ScalarFlat

namespace LCC.Cparser.CSemantics.Objects
open Mem (Renaming perm valid_block)
open Scalars (Fits Target select holds holdsList plain here asBlock holdsList_append holds_asBlock
  resume_holds select_holds)

/-! ## The normal form -/

/-- A step without a meaning. -/
def noStep : C.stmt := here (.Sasm [] "" [] [] [])

def flatDecl (N : Names) : C.decl → List C.stmt
  | .mk s id ty i =>
    if automatic s then
      match i with
      | none => []
      | some i =>
        match steps N true (.mk (.EVar id) ty) i with
        | some es => es.map fun e => here (.Sdo e)
        | none => [noStep]
    else [noStep]

mutual
def flat (N : Names) : C.stmt → List C.stmt
  | .mk .Sskip _ => []
  | .mk (.Sdo e) _ => [here (.Sdo e)]
  | .mk (.Sdecl d) _ => flatDecl N d
  | .mk (.Slabeled l s) _ => here (.Slabeled l (here .Sskip)) :: flat N s
  | .mk (.Sseq s t) _ => flat N s ++ flat N t
  | .mk (.Sif a s t) _ => [here (.Sif a (asBlock (flat N s)) (asBlock (flat N t)))]
  | .mk (.Swhile a b) _ => [here (.Swhile a (asBlock (flat N b)))]
  | .mk (.Sdowhile b a) _ => [here (.Sdowhile (asBlock (flat N b)) a)]
  | .mk (.Sfor i a j b) _ => [here (.Sfor i a j (asBlock (flat N b)))]
  | .mk (.Sswitch e b) _ => [here (.Sswitch e (asBlock (flat N b)))]
  | .mk (.Sblock ss) _ => flatList N ss
  | .mk d _ => [here d]

def flatList (N : Names) : List C.stmt → List C.stmt
  | [] => []
  | s :: ss => flat N s ++ flatList N ss
end

/-! ## Sequences -/

variable {Γ : Ctx} {R : Ctypes.type} {n n' : Nat}

theorem after_after {α} (X Y : Log) (r : Option (Out α)) :
    after X (after Y r) = after (X ++ Y) r := by
  cases r with
  | none => rfl
  | some r => exact congrArg some (by simp)

theorem after_nil {α} (r : Option (Out α)) : after [] r = r := by cases r <;> rfl

theorem after_bind {α β} (X : Log) (r : Option (Out α)) (k : Out α → Option (Out β))
    (hk : ∀ a m Y, k (a, m, X ++ Y) = after X (k (a, m, Y))) :
    (after X r).bind k = after X (r.bind k) := by
  cases r with
  | none => rfl
  | some r => exact hk _ _ _

theorem andThen_after (X : Log) (o : Flow) (m : Mem) (Y : Log) (g : Mem → Option (Out Flow)) :
    andThen (o, m, X ++ Y) g = after X (andThen (o, m, Y) g) := by
  cases o <;> first | rfl | exact (after_after ..).symm

theorem andThen_normal (o : Out Flow) : andThen o (fun m => some (.normal, m, [])) = some o := by
  rcases o with ⟨o, m, X⟩
  cases o <;> simp [andThen, after]

theorem andThen_assoc (o : Out Flow) (f g : Mem → Option (Out Flow)) :
    (andThen o f).bind (andThen · g) = andThen o fun m => (f m).bind (andThen · g) := by
  rcases o with ⟨o, m, X⟩
  cases o <;> first | rfl | exact after_bind _ _ _ fun _ _ _ => andThen_after ..

theorem runList_append (m : Mem) (xs ys : List C.stmt) :
    runList Γ R n m (xs ++ ys) =
      (runList Γ R n m xs).bind (andThen · fun m => runList Γ R n m ys) := by
  induction xs generalizing m with
  | nil => simp [runList, andThen, after_nil]
  | cons x xs ih =>
    simp only [List.cons_append, runList]
    change (run Γ R n m x).bind _ = ((run Γ R n m x).bind _).bind _
    rw [Option.bind_assoc]
    congr 1; funext o
    rw [andThen_assoc]
    congr 1; funext m
    exact ih m

theorem resumeList_append (t : Target) (m : Mem) (xs ys : List C.stmt) :
    resumeList Γ R n t m (xs ++ ys) =
      if holdsList t xs then
        (resumeList Γ R n t m xs).bind (andThen · fun m => runList Γ R n m ys)
      else resumeList Γ R n t m ys := by
  induction xs with
  | nil => simp [holdsList]
  | cons x xs ih =>
    simp only [List.cons_append, resumeList, holdsList]
    cases hx : holds t x with
    | true =>
      simp only [Bool.true_or, if_true]
      change (resume Γ R n t m x).bind _ = ((resume Γ R n t m x).bind _).bind _
      rw [Option.bind_assoc]
      congr 1; funext o
      rw [andThen_assoc]
      congr 1; funext m
      exact runList_append m xs ys
    | false => simp only [Bool.false_or, Bool.false_eq_true, if_false]; exact ih

theorem runList_single (m : Mem) (s : C.stmt) : runList Γ R n m [s] = run Γ R n m s := by
  simp only [runList]
  change (run Γ R n m s).bind _ = _
  cases run Γ R n m s with
  | none => rfl
  | some o => exact andThen_normal o

theorem resumeList_single (t : Target) (m : Mem) (s : C.stmt) (h : holds t s) :
    resumeList Γ R n t m [s] = resume Γ R n t m s := by
  simp only [resumeList, h, if_true]
  change (resume Γ R n t m s).bind _ = _
  cases resume Γ R n t m s with
  | none => rfl
  | some o => exact andThen_normal o

theorem leave_nil (ss : List C.stmt) (o : Out Flow) : leave [] ss o = some o := by
  rcases o with ⟨o, m, X⟩
  cases o with
  | returned v => cases v <;> simp [leave, exit]
  | _ => simp [leave, exit]

theorem run_asBlock (m : Mem) {ss : List C.stmt} (h : locals ss = []) :
    run Γ R n m (asBlock ss) = runList Γ R n m ss := by
  simp only [asBlock, here, run, h, List.mapM_nil]
  change (runList Γ R n m ss).bind _ = _
  cases runList Γ R n m ss with
  | none => rfl
  | some o => exact leave_nil ss o

theorem resume_asBlock (t : Target) (m : Mem) {ss : List C.stmt} (h : locals ss = []) :
    resume Γ R n t m (asBlock ss) = resumeList Γ R n t m ss := by
  simp only [asBlock, here, resume, h, List.mapM_nil]
  change (resumeList Γ R n t m ss).bind _ = _
  cases resumeList Γ R n t m ss with
  | none => rfl
  | some o => exact leave_nil ss o

/-! ## The shape of the normal form -/

variable {N : Names}

theorem locals_append (xs ys : List C.stmt) : locals (xs ++ ys) = locals xs ++ locals ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨d, l⟩
    cases d <;> simp [locals, ih]

theorem flatDecl_locals (d : C.decl) : locals (flatDecl N d) = [] := by
  rcases d with ⟨s, id, ty, i⟩
  simp only [flatDecl]
  split
  · split
    · rfl
    · split
      · rename_i es h; clear h
        induction es with
        | nil => rfl
        | cons e es ih => simpa [locals, here] using ih
      · rfl
  · rfl

theorem flatDecl_holds (t : Target) (d : C.decl) : holdsList t (flatDecl N d) = false := by
  rcases d with ⟨s, id, ty, i⟩
  simp only [flatDecl]
  split
  · split
    · rfl
    · split
      · rename_i es h; clear h
        induction es with
        | nil => rfl
        | cons e es ih => simpa [holdsList, holds, here] using ih
      · simp [holdsList, holds, here, noStep]
  · simp [holdsList, holds, here, noStep]

mutual
theorem flat_locals : ∀ s, locals (flat N s) = []
  | .mk .Sskip _ | .mk (.Sdo _) _ | .mk (.Sif _ _ _) _ | .mk (.Swhile _ _) _
  | .mk (.Sdowhile _ _) _ | .mk (.Sfor _ _ _ _) _ | .mk .Sbreak _ | .mk .Scontinue _
  | .mk (.Sswitch _ _) _ | .mk (.Sgoto _) _ | .mk (.Sreturn _) _ | .mk (.Sasm _ _ _ _ _) _ => by
      simp only [flat]; rfl
  | .mk (.Sseq a b) _ => by simp only [flat, locals_append, flat_locals a, flat_locals b]; rfl
  | .mk (.Slabeled l s) _ => by simp only [flat]; exact flat_locals s
  | .mk (.Sblock ss) _ => by simp only [flat]; exact flatList_locals ss
  | .mk (.Sdecl d) _ => by simp only [flat]; exact flatDecl_locals d

theorem flatList_locals : ∀ ss, locals (flatList N ss) = []
  | [] => rfl
  | s :: ss => by simp only [flatList, locals_append, flat_locals s, flatList_locals ss]; rfl
end

theorem nestedList_append (xs ys : List C.stmt) :
    nestedList (xs ++ ys) = nestedList xs ++ nestedList ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [nestedList, ih]

theorem nested_asBlock (ss : List C.stmt) : nested (asBlock ss) = nestedList ss := by
  simp only [asBlock, here, nested]

theorem flatDecl_nested (d : C.decl) : nestedList (flatDecl N d) = [] := by
  rcases d with ⟨s, id, ty, i⟩
  simp only [flatDecl]
  split
  · split
    · rfl
    · split
      · rename_i es h; clear h
        induction es with
        | nil => rfl
        | cons e es ih => simpa [nestedList, nested, here] using ih
      · simp [nestedList, nested, here, noStep]
  · simp [nestedList, nested, here, noStep]

mutual
/-- The normal form has no declarations. -/
theorem flat_nested : ∀ s, nestedList (flat N s) = []
  | .mk .Sskip _ | .mk (.Sdo _) _ | .mk .Sbreak _ | .mk .Scontinue _
  | .mk (.Sgoto _) _ | .mk (.Sreturn _) _ | .mk (.Sasm _ _ _ _ _) _ => by
      simp [flat, nestedList, nested, here]
  | .mk (.Sif _ a b) _ => by
      simp [flat, nestedList, here, nested, nested_asBlock, flat_nested a, flat_nested b]
  | .mk (.Swhile _ b) _ | .mk (.Sdowhile b _) _ | .mk (.Sfor _ _ _ b) _
  | .mk (.Sswitch _ b) _ => by
      simp [flat, nestedList, here, nested, nested_asBlock, flat_nested b]
  | .mk (.Sseq a b) _ => by simp only [flat, nestedList_append, flat_nested a, flat_nested b]; rfl
  | .mk (.Slabeled l s) _ => by simp [flat, nestedList, here, nested, flat_nested s]
  | .mk (.Sblock ss) _ => by simp only [flat]; exact flatList_nested ss
  | .mk (.Sdecl d) _ => by simp only [flat, flatDecl_nested]

theorem flatList_nested : ∀ ss, nestedList (flatList N ss) = []
  | [] => rfl
  | s :: ss => by simp only [flatList, nestedList_append, flat_nested s, flatList_nested ss]; rfl
end

mutual
theorem flat_holds (t : Target) : ∀ s, holdsList t (flat N s) = holds t s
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
  | .mk (.Sdecl d) _ => by simp only [flat, flatDecl_holds, holds]

theorem flatList_holds (t : Target) : ∀ ss, holdsList t (flatList N ss) = holdsList t ss
  | [] => rfl
  | s :: ss => by
      simp only [flatList, holdsList, holdsList_append, flat_holds t s, flatList_holds t ss]
end

theorem select_flat (wide : Bool) (z : Int) (b : C.stmt) :
    select wide z (asBlock (flat N b)) = select wide z b := by
  simp only [select, holds_asBlock, flat_holds]

theorem run_flat_block (m : Mem) (s : C.stmt) :
    run Γ R n m (asBlock (flat N s)) = runList Γ R n m (flat N s) := run_asBlock m (flat_locals s)

theorem resume_flat_block (t : Target) (m : Mem) (s : C.stmt) :
    resume Γ R n t m (asBlock (flat N s)) = resumeList Γ R n t m (flat N s) :=
  resume_asBlock t m (flat_locals s)

/-- Entering at a label and going on with the statement it marks. -/
theorem resumeList_label (t : Target) (m : Mem) (l : C.slabel) (ss : List C.stmt) :
    resumeList Γ R n t m (here (.Slabeled l (here .Sskip)) :: ss) =
      if t.hits l then runList Γ R n m ss else resumeList Γ R n t m ss := by
  simp only [resumeList, here, holds, Bool.or_false]
  split
  · rename_i h
    simp only [resume, h, if_true, run]
    exact after_nil _
  · rfl

theorem runList_label (m : Mem) (l : C.slabel) (ss : List C.stmt) :
    runList Γ R n m (here (.Slabeled l (here .Sskip)) :: ss) = runList Γ R n m ss := by
  simp only [runList, here, run]
  exact after_nil _

/-! ## Trees without declarations -/

theorem nested_locals {ss : List C.stmt} (h : nestedList ss = []) : locals ss = [] := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    rcases s with ⟨d, l⟩
    simp only [nestedList, List.append_eq_nil_iff] at h
    have hs := ih h.2
    have h := h.1
    clear ih
    cases d <;> first | exact hs | simp [nested] at h

mutual
/-- Without declarations the normal form is another way to write a tree. -/
theorem flat_run : ∀ s, nested s = [] → ∀ m, runList Γ R n m (flat N s) = run Γ R n m s
  | .mk .Sskip _, _, m => by simp only [flat, runList, run]
  | .mk (.Sdo _) _, _, m | .mk .Sbreak _, _, m | .mk .Scontinue _, _, m
  | .mk (.Sgoto _) _, _, m | .mk (.Sreturn (some _)) _, _, m
  | .mk (.Sreturn none) _, _, m | .mk (.Sasm _ _ _ _ _) _, _, m => by
      simp only [flat, runList_single, here, run]
  | .mk (.Sif _ a b) _, h, m => by
      simp only [nested, List.append_eq_nil_iff] at h
      simp only [flat, runList_single, here, run, run_flat_block, flat_run a h.1, flat_run b h.2]
  | .mk (.Swhile _ b) _, h, m | .mk (.Sdowhile b _) _, h, m
  | .mk (.Sfor _ _ _ b) _, h, m => by
      simp only [nested] at h
      simp only [flat, runList_single, here, run, run_flat_block, flat_run b h]
  | .mk (.Sswitch _ b) _, h, m => by
      simp only [nested] at h
      simp only [flat, runList_single, here, run, select_flat]
      congr 1; funext x; rcases x with ⟨v, m, X⟩
      dsimp only
      congr 1; funext u
      congr 1; funext y; rcases y with ⟨wide, z⟩
      dsimp only
      split
      · rfl
      · rename_i t ht
        rw [resume_flat_block, flat_resume b h t (select_holds ht)]
  | .mk (.Sseq a b) _, h, m => by
      simp only [nested, List.append_eq_nil_iff] at h
      simp only [flat, runList_append, run, flat_run a h.1, flat_run b h.2]
      rfl
  | .mk (.Slabeled l s) _, h, m => by
      simp only [nested] at h
      simp only [flat, runList_label, run, flat_run s h]
  | .mk (.Sblock ss) l, h, m => by
      simp only [nested] at h
      rw [show run Γ R n m (.mk (.Sblock ss) l) = run Γ R n m (asBlock ss) by
        simp only [run, asBlock, here], run_asBlock _ (nested_locals h)]
      simp only [flat]
      exact flatList_run ss h m
  | .mk (.Sdecl _) _, h, _ => by simp [nested] at h

theorem flatList_run : ∀ ss, nestedList ss = [] → ∀ m,
    runList Γ R n m (flatList N ss) = runList Γ R n m ss
  | [], _, _ => rfl
  | s :: ss, h, m => by
      simp only [nestedList, List.append_eq_nil_iff] at h
      simp only [flatList, runList_append, runList, flat_run s h.1, flatList_run ss h.2]
      rfl

theorem flat_resume : ∀ s, nested s = [] → ∀ t, holds t s → ∀ m,
    resumeList Γ R n t m (flat N s) = resume Γ R n t m s
  | .mk .Sskip _, _, _, h, _ | .mk (.Sdo _) _, _, _, h, _ | .mk .Sbreak _, _, _, h, _
  | .mk .Scontinue _, _, _, h, _ | .mk (.Sgoto _) _, _, _, h, _
  | .mk (.Sreturn _) _, _, _, h, _ | .mk (.Sasm _ _ _ _ _) _, _, _, h, _ => by
      simp [holds] at h
  | .mk (.Sif _ a b) _, hp, t, h, m => by
      simp only [nested, List.append_eq_nil_iff] at hp
      simp only [holds] at h
      have h' := h
      rw [← flat_holds (N := N) t a, ← flat_holds (N := N) t b, ← holds_asBlock t (flat N a),
        ← holds_asBlock t (flat N b)] at h'
      simp only [flat]
      rw [resumeList_single _ _ _ (by simpa only [here, holds] using h')]
      simp only [here, resume, resume_flat_block, holds_asBlock, flat_holds]
      split
      · rename_i ha; exact flat_resume a hp.1 t ha m
      · rename_i ha
        exact flat_resume b hp.2 t (by simpa [ha] using h) m
  | .mk (.Swhile _ b) _, hp, t, h, m | .mk (.Sdowhile b _) _, hp, t, h, m
  | .mk (.Sfor _ _ _ b) _, hp, t, h, m => by
      simp only [nested] at hp
      simp only [holds] at h
      simp only [flat]
      rw [resumeList_single _ _ _ (by simpa only [here, holds, holds_asBlock, flat_holds] using h)]
      simp only [here, resume, resume_flat_block, run_flat_block, flat_resume b hp t h,
        flat_run b hp]
  | .mk (.Sswitch _ b) _, hp, t, h, m => by
      simp only [nested] at hp
      simp only [flat]
      rw [resumeList_single _ _ _ (by simpa only [here, holds, holds_asBlock, flat_holds] using h)]
      simp only [holds, Bool.and_eq_true] at h
      simp only [here, resume, resume_flat_block, flat_resume b hp t h.2]
  | .mk (.Sseq a b) _, hp, t, h, m => by
      simp only [nested, List.append_eq_nil_iff] at hp
      simp only [holds] at h
      simp only [flat, resumeList_append, resume, flat_holds]
      split
      · rename_i ha
        simp only [flat_resume a hp.1 t ha, flat_run b hp.2]
        rfl
      · rename_i ha
        exact flat_resume b hp.2 t (by simpa [ha] using h) m
  | .mk (.Slabeled l s) _, hp, t, h, m => by
      simp only [nested] at hp
      simp only [holds] at h
      simp only [flat, resumeList_label, resume]
      split
      · exact flat_run s hp m
      · rename_i ha
        exact flat_resume s hp t (by simpa [ha] using h) m
  | .mk (.Sblock ss) l, hp, t, h, m => by
      simp only [nested] at hp
      simp only [holds] at h
      rw [show resume Γ R n t m (.mk (.Sblock ss) l) = resume Γ R n t m (asBlock ss) by
        simp only [resume, asBlock, here], resume_asBlock _ _ (nested_locals hp)]
      simp only [flat]
      exact flatList_resume ss hp t h m
  | .mk (.Sdecl _) _, h, _, _, _ => by simp [nested] at h

theorem flatList_resume : ∀ ss, nestedList ss = [] → ∀ t, holdsList t ss → ∀ m,
    resumeList Γ R n t m (flatList N ss) = resumeList Γ R n t m ss
  | [], _, _, h, _ => by simp [holdsList] at h
  | s :: ss, hp, t, h, m => by
      simp only [nestedList, List.append_eq_nil_iff] at hp
      simp only [holdsList] at h
      simp only [flatList, resumeList_append, resumeList, flat_holds]
      split
      · rename_i ha
        simp only [flat_resume s hp.1 t ha, flatList_run ss hp.2]
        rfl
      · rename_i ha
        exact flatList_resume ss hp.2 t (by simpa [ha] using h) m
end

/-! ## Arbitrary trees -/

mutual
/-- A statement can only be entered at a target it has. -/
theorem resume_none (t : Target) : ∀ s, holds t s = false → ∀ m, resume Γ R n t m s = none
  | .mk .Sskip _, _, _ | .mk (.Sdo _) _, _, _ | .mk .Sbreak _, _, _
  | .mk .Scontinue _, _, _ | .mk (.Sgoto _) _, _, _ | .mk (.Sreturn _) _, _, _
  | .mk (.Sasm _ _ _ _ _) _, _, _ | .mk (.Sdecl _) _, _, _ => by simp only [resume]
  | .mk (.Sif _ a b) _, h, m | .mk (.Sseq a b) _, h, m => by
      simp only [holds, Bool.or_eq_false_iff] at h
      simp only [resume, h.1]
      exact resume_none t b h.2 m
  | .mk (.Swhile _ b) _, h, m | .mk (.Sdowhile b _) _, h, m | .mk (.Sfor _ _ _ b) _, h, m => by
      simp only [holds] at h
      simp only [resume, resume_none t b h m]
      rfl
  | .mk (.Sswitch _ b) _, h, m => by
      simp only [holds, Bool.and_eq_false_iff] at h
      simp only [resume]
      split
      · rename_i ht
        rw [resume_none t b (by simpa [ht] using h) m]
        rfl
      · rfl
  | .mk (.Slabeled l s) _, h, m => by
      simp only [holds, Bool.or_eq_false_iff] at h
      simp only [resume, h.1]
      exact resume_none t s h.2 m
  | .mk (.Sblock ss) _, h, m => by
      simp only [holds] at h
      simp only [resume, resumeList_none t ss h]
      cases (locals ss).mapM fun d => Γ.slots.lookup d.1.stamp <;> rfl

theorem resumeList_none (t : Target) :
    ∀ ss, holdsList t ss = false → ∀ m, resumeList Γ R n t m ss = none
  | [], _, _ => rfl
  | s :: ss, h, m => by
      simp only [holdsList, Bool.or_eq_false_iff] at h
      simp only [resumeList, h.1]
      exact resumeList_none t ss h.2 m
end

theorem resume_has {t : Target} {s : C.stmt} {m : Mem} {o : Out Flow}
    (h : resume Γ R n t m s = some o) : holds t s := by
  cases hs : holds t s with
  | true => rfl
  | false => rw [resume_none t s hs m] at h; cases h

/-! ## Statements in related worlds -/

/-- The same end with renamed results. -/
inductive FlowRel (w : World) : Flow → Flow → Prop
  | normal : FlowRel w .normal .normal
  | broken : FlowRel w .broken .broken
  | continued : FlowRel w .continued .continued
  | returned {v v'} : w.rel v v' → FlowRel w (.returned v) (.returned v')
  | jumped (l) : FlowRel w (.jumped l) (.jumped l)

theorem FlowRel.mono {w u : World} (h : w ≤ u) {o o' : Flow} (k : FlowRel w o o') :
    FlowRel u o o' := by
  cases k <;> constructor
  rename_i h'; exact w.rel_mono h h'

variable {w : World}

theorem after_sim {α β} {P : World → α → β → Prop} {X X' : Log} (hX : LogRel w X X')
    {r : Option (Out α)} {r' : Option (Out β)} (h : Sim w P r r') :
    Sim w P (after X r) (after X' r') := by
  refine h.bind ?_
  rintro ⟨a, _, Y⟩ ⟨b, _, Y'⟩ ⟨u, hu, rfl, rfl, hY, hp⟩
  exact Sim.done hu ((hX.mono hu).append hY) hp

/-- Two results in a known world. -/
theorem Later.done {α β} {w u : World} (h : w ≤ u) {P : World → α → β → Prop} {a : α} {b : β}
    {X Y : Log} (hX : LogRel u X Y) (hp : P u a b) : Later w P (a, u.left, X) (b, u.right, Y) :=
  ⟨u, h, rfl, rfl, hX, hp⟩

theorem andThen_sim {o o' : Out Flow} (h : Later w FlowRel o o')
    {k k' : Mem → Option (Out Flow)} (hk : Next w FlowRel k k') :
    Sim w FlowRel (andThen o k) (andThen o' k') := by
  rcases o with ⟨o, _, X⟩
  rcases o' with ⟨o', _, X'⟩
  obtain ⟨u, hu, rfl, rfl, hX, ho⟩ := h
  cases ho with
  | normal => exact (after_sim hX (hk u hu)).trans hu
  | broken => exact Sim.done hu hX .broken
  | continued => exact Sim.done hu hX .continued
  | returned hv => exact Sim.done hu hX (.returned hv)
  | jumped l => exact Sim.done hu hX (.jumped l)

theorem again_sim {o o' : Out Flow} (h : Later w FlowRel o o')
    {k k' : Mem → Option (Out Flow)} (hk : Next w FlowRel k k') :
    Sim w FlowRel (again o k) (again o' k') := by
  rcases o with ⟨o, _, X⟩
  rcases o' with ⟨o', _, X'⟩
  obtain ⟨u, hu, rfl, rfl, hX, ho⟩ := h
  cases ho with
  | normal => exact (after_sim hX (hk u hu)).trans hu
  | broken => exact Sim.done hu hX .normal
  | continued => exact (after_sim hX (hk u hu)).trans hu
  | returned hv => exact Sim.done hu hX (.returned hv)
  | jumped l => exact Sim.done hu hX (.jumped l)

theorem switched_later {o o' : Out Flow} (h : Later w FlowRel o o') :
    Later w FlowRel (switched o) (switched o') := by
  rcases o with ⟨o, _, X⟩
  rcases o' with ⟨o', _, X'⟩
  obtain ⟨u, hu, rfl, rfl, hX, ho⟩ := h
  cases ho with
  | normal => exact .done hu hX .normal
  | broken => exact .done hu hX .normal
  | continued => exact .done hu hX .continued
  | returned hv => exact .done hu hX (.returned hv)
  | jumped l => exact .done hu hX (.jumped l)

theorem loop_sim {head head' : Mem → Option (Out Bool)} {body body' : Mem → Option (Out Flow)}
    {next next' : Mem → Option (Out Unit)} (hh : Next w Same head head')
    (hb : Next w FlowRel body body') (hn : Next w Same next next') :
    ∀ {n n' : Nat}, n ≤ n' → Next w FlowRel (loop head body next n) (loop head' body' next' n')
  | 0, _, _ => fun _ _ => .none
  | _+1, 0, h => by omega
  | n+1, n'+1, h => by
      intro u hu
      simp only [loop]
      refine (hh u hu).bind ?_
      rintro ⟨b, _, X⟩ ⟨_, _, X'⟩ ⟨u₁, hu₁, rfl, rfl, hX, rfl⟩
      have hw₁ := w.le_trans hu hu₁
      cases b
      · exact Sim.done hu₁ hX .normal
      · refine (after_sim hX ((hb u₁ hw₁).bind fun _ _ ho => again_sim ho ?_)).trans hu₁
        intro u₂ hu₂
        have hw₂ := w.le_trans hw₁ hu₂
        refine (hn u₂ hw₂).bind ?_
        rintro ⟨_, _, Y⟩ ⟨_, _, Y'⟩ ⟨u₃, hu₃, rfl, rfl, hY, _⟩
        exact (after_sim hY (loop_sim hh hb hn (Nat.le_of_succ_le_succ h) u₃
          (w.le_trans hw₂ hu₃))).trans hu₃

/-! ## Lifetimes on the left -/

/-- A change of the left memory that adds and removes no blocks. -/
theorem World.change (w : World) {m : Mem} (h : Mem.inject w.map m w.right)
    (hn : m.nextblock = w.left.nextblock) :
    ∃ u : World, w ≤ u ∧ m = u.left ∧ w.right = u.right :=
  ⟨⟨w.map, m, w.right, w.ren, h⟩, ⟨fun h => h, fun h k => by rw [h] at k; contradiction,
    fun h => by simpa [valid_block, hn] using h, fun h => h, fun _ h => h⟩, rfl, rfl⟩

/-- The right side owns the object that starts on the left. -/
def Room (w : World) (s : Block × Int) : Prop :=
  ∃ b', w.maps s.1 b' ∧ Mem.Owns w.right b' s.2

theorem Room.mono {w u : World} (h : w ≤ u) {s : Block × Int} (k : Room w s) : Room u s :=
  let ⟨b', hb, hp⟩ := k
  ⟨b', hb.mono h, h.keeps (Mem.valid_block_inject_2 hb w.inj) hp⟩

theorem renew_sim {s : Block × Int} (h : Room w s) :
    ∃ u, w ≤ u ∧ Mem.renew w.left s.1 s.2 = u.left ∧ w.right = u.right :=
  let ⟨_, hb, hp⟩ := h
  w.change (Mem.renew_inject w.ren w.inj hb hp.own) (Mem.nextblock_renew ..)

theorem starts_sim {f : Mem → Block × Int → Mem} (hf : ∀ (w : World) s, Room w s →
      ∃ u, w ≤ u ∧ f w.left s = u.left ∧ w.right = u.right) :
    ∀ (bs : List (Block × Int)) (w : World), (∀ s ∈ bs, Room w s) →
      ∃ u, w ≤ u ∧ bs.foldl f w.left = u.left ∧ w.right = u.right
  | [], w, _ => ⟨w, w.le_refl, rfl, rfl⟩
  | s :: bs, w, h => by
      obtain ⟨u, hu, hl, hr⟩ := hf w s (h s (by simp))
      obtain ⟨v, hv, hl', hr'⟩ := starts_sim hf bs u fun s hs => (h s (by simp [hs])).mono hu
      exact ⟨v, w.le_trans hu hv, by rw [List.foldl_cons, hl, hl'], hr.trans hr'⟩

theorem enter_sim {bs : List (Block × Int)} (h : ∀ s ∈ bs, Room w s) :
    ∃ u, w ≤ u ∧ enter bs w.left = u.left ∧ w.right = u.right :=
  starts_sim (fun _ _ => renew_sim) bs w h

theorem join_sim {bs : List (Block × Int)} (h : ∀ s ∈ bs, Room w s) :
    ∃ u, w ≤ u ∧ join bs w.left = u.left ∧ w.right = u.right := by
  refine starts_sim (fun w s hs => ?_) bs w h
  split
  · exact ⟨w, w.le_refl, rfl, rfl⟩
  · exact renew_sim hs

theorem exit_sim : ∀ (bs : List Block) (w : World),
    ∃ u, w ≤ u ∧ exit bs w.left = u.left ∧ w.right = u.right
  | [], w => ⟨w, w.le_refl, rfl, rfl⟩
  | b :: bs, w => by
      obtain ⟨u, hu, hl, hr⟩ := w.change (Mem.retire_inject w.ren w.inj b) (Mem.nextblock_retire ..)
      obtain ⟨v, hv, hl', hr'⟩ := exit_sim bs u
      exact ⟨v, w.le_trans hu hv, by simp only [exit, List.foldl_cons, hl]; exact hl', hr.trans hr'⟩

theorem leave_sim (bs : List Block) (ss : List C.stmt) {o o' : Out Flow}
    (h : Later w FlowRel o o') : Fits (Later w FlowRel) (leave bs ss o) (some o') := by
  rcases o with ⟨o, _, X⟩
  rcases o' with ⟨o', _, X'⟩
  obtain ⟨u, hu, rfl, rfl, hX, ho⟩ := h
  obtain ⟨v, hv, hl, hr⟩ := exit_sim bs u
  have key : ∀ {o o'}, FlowRel u o o' →
      Fits (Later w FlowRel) (some (o, exit bs u.left, X)) (some (o', u.right, X')) := by
    intro o o' ho
    rw [hl, hr]
    exact Sim.done (w.le_trans hu hv) (hX.mono hv) (ho.mono hv)
  cases ho with
  | normal => exact key .normal
  | broken => exact key .broken
  | continued => exact key .continued
  | jumped l =>
    simp only [leave]
    split
    · exact Sim.done hu hX (.jumped l)
    · exact key (.jumped l)
  | returned hv =>
    rename_i x y
    cases x with
    | Vptr b o =>
      simp only [leave]
      split
      · exact .none
      · exact key (.returned hv)
    | _ => exact key (.returned hv)

/-! ## The normal form does what the tree does -/

variable {Γ' : Ctx}

theorem slots_room (h : CtxRel w Γ Γ') : ∀ {ds : List (C.ident × C.typ)} {bs},
    (ds.mapM fun d => Γ.slots.lookup d.1.stamp) = some bs → ∀ s ∈ bs, Room w s
  | [], bs, hm => by cases hm; simp
  | d :: ds, bs, hm => by
      simp only [List.mapM_cons] at hm
      obtain ⟨s, hs, hm⟩ := Option.bind_eq_some_iff.mp hm
      obtain ⟨bs', hbs, hm⟩ := Option.bind_eq_some_iff.mp hm
      cases hm
      intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · rcases h.slots.lookup d.1.stamp with ⟨h₁, _⟩ | ⟨s, s', h₁, _, hr⟩
        · rw [h₁] at hs; contradiction
        · rw [h₁] at hs; cases hs
          exact ⟨_, hr.2.1, hr.2.2.2⟩
      · exact slots_room h hbs t ht

theorem perform_sim : ∀ (es : List C.exp) (w : World), CtxRel w Γ Γ' →
    Sim w Same (perform Γ es w.left) (perform Γ' es w.right)
  | [], w, _ => Sim.done w.le_refl .nil rfl
  | e :: es, w, h => by
      simp only [perform]
      refine (value_sim h e).bind ?_
      rintro ⟨v, _, X⟩ ⟨v', _, X'⟩ ⟨u, hu, rfl, rfl, hX, hv⟩
      exact (after_sim hX (perform_sim es u (h.mono hu))).trans hu

/-- Expression statements in a row. -/
theorem runList_perform (es : List C.exp) (hes : ∀ e ∈ es, counts Γ.names e = false) (m : Mem) :
    runList Γ R n m (es.map fun e => here (.Sdo e)) =
      (perform Γ es m).map fun r => (.normal, r.2) := by
  induction es generalizing m with
  | nil => rfl
  | cons e es ih =>
    simp only [List.map_cons, runList, here, run, perform, discard_value (hes e (.head _))]
    cases value Γ m e with
    | none => rfl
    | some r =>
      rcases r with ⟨v, m₁, X⟩
      change after X (runList Γ R n m₁ (es.map fun e => here (.Sdo e))) = _
      rw [ih fun e he => hes e (.tail _ he)]
      simp only [Option.bind_eq_bind, Option.bind_some]
      cases perform Γ es m₁ <;> rfl

theorem action_sim (h : CtxRel w Γ Γ') (i : C.stmt) :
    Sim w Same (action Γ w.left i) (action Γ' w.right i) := by
  unfold action
  split
  · exact Sim.done w.le_refl .nil rfl
  · exact perform_sim _ w h
  · exact .none

theorem flatDecl_sim (h : CtxRel w Γ Γ') (d : C.decl) :
    Sim w FlowRel (run Γ R n w.left (.mk (.Sdecl d) l))
      (runList Γ' R n' w.right (flatDecl Γ.names d)) := by
  simp only [run]
  rcases d with ⟨s, id, ty, i⟩
  unfold declare flatDecl
  by_cases ha : automatic s = true
  · have g : ∀ {α : Type} (k : PUnit → Option α), (guard (automatic s = true) >>= k) = k ⟨⟩ := by
      intro α k; unfold guard; rw [if_pos ha]; rfl
    simp only [ha, ↓reduceIte]
    cases i with
    | none =>
      simp only [g]
      rcases h.slots.lookup id.stamp with ⟨h₁, _⟩ | ⟨s, s', h₁, _, hs⟩
      · rw [h₁]; exact .none
      · rw [h₁]
        obtain ⟨u, hu, hl, hr⟩ := renew_sim (w := w) (s := s) ⟨_, hs.2.1, hs.2.2.2⟩
        simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, runList]
        rw [hl, hr]
        exact Sim.done hu .nil .normal
    | some i =>
      simp only [g]
      cases hs : steps Γ.names true (.mk (.EVar id) ty) i with
      | none => exact .none
      | some es =>
        simp only []
        by_cases hes : (es.all fun e => !counts Γ.names e) = true
        · have g' : ∀ {α : Type} (k : PUnit → Option α),
              (guard ((es.all fun e => !counts Γ.names e) = true) : Option PUnit).bind k = k ⟨⟩ := by
            intro α k; unfold guard; rw [if_pos hes]; rfl
          simp only [Option.bind_eq_bind, Option.bind_some, g']
          rw [runList_perform _ (fun e he => by
            have := List.all_eq_true.mp hes e he
            rw [← h.names]; simpa using this)]
          intro o ho
          obtain ⟨⟨_, m, X⟩, hp, ho⟩ := Option.bind_eq_some_iff.mp ho
          cases ho
          obtain ⟨⟨_, m', X'⟩, hp', u, hu, h₁, h₂, hX, _⟩ := perform_sim es w h _ hp
          exact ⟨_, by rw [hp']; rfl, u, hu, h₁, h₂, hX, .normal⟩
        · have g' : ∀ {α : Type} (k : PUnit → Option α),
              (guard ((es.all fun e => !counts Γ.names e) = true) : Option PUnit).bind k = none := by
            intro α k; unfold guard; rw [if_neg hes]; rfl
          simp only [Option.bind_eq_bind, Option.bind_some, g', Option.bind_none]
          exact .none
  · have g : ∀ {α : Type} (k : PUnit → Option α), (guard (automatic s = true) >>= k) = none := by
      intro α k; unfold guard; rw [if_neg ha]; rfl
    cases i <;> simp only [g] <;> exact .none

theorem skip_sim : Next w Same (fun m => some ((), m, [])) (fun m => some ((), m, [])) :=
  fun u _ => Sim.done u.le_refl .nil rfl

theorem selector_rel {v v' : Val} (h : w.rel v v') (t : Ctypes.type) (r : Bool × Int)
    (hr : selector v t = some r) : selector v' t = some r := by
  unfold selector Cop.sem_switch_arg at *
  cases h <;> first | exact hr | (cases hc : Cop.classify_switch t <;> simp [hc] at hr)

theorem run_simple (h : CtxRel w Γ Γ') (d : C.stmt_desc) (l l' : C.location)
    (hd : match d with
      | .Sskip | .Sdo _ | .Sreturn _ | .Sbreak | .Scontinue | .Sgoto _ | .Sasm .. => True
      | _ => False) :
    Sim w FlowRel (run Γ R n w.left (.mk d l)) (run Γ' R n' w.right (.mk d l')) := by
  split at hd
  · simp only [run]; exact Sim.done w.le_refl .nil .normal
  · simp only [run]
    refine (discard_sim h _).bind ?_
    rintro ⟨v, _, X⟩ ⟨v', _, X'⟩ ⟨u, hu, rfl, rfl, hX, _⟩
    exact Sim.done hu hX .normal
  · rename_i e
    cases e with
    | none =>
      simp only [run]
      exact guard_fits (p := R == .Tvoid) (fun h => h) fun _ =>
        Sim.done w.le_refl .nil (.returned (.val_inject_undef _))
    | some e =>
      simp only [run]
      refine (valueAt_sim h _ _).bind ?_
      rintro ⟨v, _, X⟩ ⟨v', _, X'⟩ ⟨u, hu, rfl, rfl, hX, hv⟩
      exact Sim.done hu hX (.returned hv)
  · simp only [run]; exact Sim.done w.le_refl .nil .broken
  · simp only [run]; exact Sim.done w.le_refl .nil .continued
  · simp only [run]; exact Sim.done w.le_refl .nil (.jumped _)
  · simp only [run]; exact .none
  · contradiction

/-- Both sides change to a later world first. -/
theorem Sim.at {α β} {P : World → α → β → Prop} {u : World} {m m' : Mem} (hu : w ≤ u)
    (hl : m = u.left) (hr : m' = u.right) {f : Mem → Option (Out α)} {g : Mem → Option (Out β)}
    (h : Sim u P (f u.left) (g u.right)) : Sim w P (f m) (g m') := by
  subst hl hr; exact h.trans hu

mutual
/-- The normal form does what the tree does, with any larger budget. -/
theorem run_flat (hn : n ≤ n') : ∀ s, ∀ w : World, CtxRel w Γ Γ' →
    Sim w FlowRel (run Γ R n w.left s) (runList Γ' R n' w.right (flat Γ.names s))
  | .mk .Sskip _, w, h => by simp only [run, flat, runList]; exact Sim.done w.le_refl .nil .normal
  | .mk (.Sdo _) _, w, h | .mk .Sbreak _, w, h | .mk .Scontinue _, w, h
  | .mk (.Sgoto _) _, w, h | .mk (.Sreturn _) _, w, h | .mk (.Sasm _ _ _ _ _) _, w, h => by
      simp only [flat, runList_single]
      exact run_simple h _ _ _ trivial
  | .mk (.Sdecl d) _, w, h => by simp only [flat]; exact flatDecl_sim h d
  | .mk (.Slabeled l s) _, w, h => by
      simp only [run, flat, runList_label]
      exact run_flat hn s w h
  | .mk (.Sseq a b) _, w, h => by
      simp only [run, flat, runList_append]
      exact (run_flat hn a w h).bind fun _ _ ho =>
        andThen_sim ho fun u hu => run_flat hn b u (h.mono hu)
  | .mk (.Sif a s t) _, w, h => by
      simp only [run, flat, runList_single, here, run_flat_block]
      refine (test_sim h a).bind ?_
      rintro ⟨b, _, X⟩ ⟨_, _, X'⟩ ⟨u, hu, rfl, rfl, hX, rfl⟩
      refine (after_sim hX ?_).trans hu
      cases b
      · exact run_flat hn t u (h.mono hu)
      · exact run_flat hn s u (h.mono hu)
  | .mk (.Swhile a b) _, w, h => by
      simp only [run, flat, runList_single, here, run_flat_block]
      exact loop_sim (fun u hu => test_sim (h.mono hu) a)
        (fun u hu => run_flat hn b u (h.mono hu)) skip_sim hn w w.le_refl
  | .mk (.Sdowhile b a) _, w, h => by
      simp only [run, flat, runList_single, here, run_flat_block]
      exact (run_flat hn b w h).bind fun _ _ ho => again_sim ho
        (loop_sim (fun u hu => test_sim (h.mono hu) a)
          (fun u hu => run_flat hn b u (h.mono hu)) skip_sim hn)
  | .mk (.Sfor i a j b) _, w, h => by
      simp only [run, flat, runList_single, here, run_flat_block]
      refine (action_sim h i).bind ?_
      rintro ⟨_, _, X⟩ ⟨_, _, X'⟩ ⟨u, hu, rfl, rfl, hX, _⟩
      have h := h.mono hu
      exact (after_sim hX (loop_sim (fun u hu => test_sim (h.mono hu) a)
        (fun u hu => run_flat hn b u (h.mono hu)) (fun u hu => action_sim (h.mono hu) j) hn u
        u.le_refl)).trans hu
  | .mk (.Sswitch e b) _, w, h => by
      simp only [run, flat, runList_single, here, select_flat, h.type]
      refine (value_sim h e).bind ?_
      rintro ⟨v, _, X⟩ ⟨v', _, X'⟩ ⟨u, hu, rfl, rfl, hX, hv⟩
      refine Fits.step fun t _ => ?_
      refine Fits.keep (selector_rel hv t) fun wz => ?_
      rcases wz with ⟨wide, z⟩
      dsimp only
      cases ht : select wide z b with
      | none => exact Sim.done hu hX .normal
      | some t =>
        simp only [resume_flat_block]
        exact (after_sim hX ((resume_flat hn b t (select_holds ht) u (h.mono hu)).map
          fun _ _ => switched_later)).trans hu
  | .mk (.Sblock ss) _, w, h => by
      simp only [run, flat]
      intro o ho
      obtain ⟨bs, hbs, ho⟩ := Option.bind_eq_some_iff.mp ho
      obtain ⟨u, hu, hl, hr⟩ := enter_sim (slots_room h hbs)
      rw [hl] at ho
      obtain ⟨p, hp, ho⟩ := Option.bind_eq_some_iff.mp ho
      obtain ⟨p', hp', hr'⟩ := runList_flat hn ss u (h.mono hu) p hp
      obtain ⟨q, hq, hr''⟩ := leave_sim _ ss (hr'.trans hu) o ho
      cases hq
      exact ⟨p', by rw [hr]; exact hp', hr''⟩

theorem runList_flat (hn : n ≤ n') : ∀ ss, ∀ w : World, CtxRel w Γ Γ' →
    Sim w FlowRel (runList Γ R n w.left ss) (runList Γ' R n' w.right (flatList Γ.names ss))
  | [], w, h => by simp only [runList, flatList]; exact Sim.done w.le_refl .nil .normal
  | s :: ss, w, h => by
      simp only [runList, flatList, runList_append]
      exact (run_flat hn s w h).bind fun _ _ ho =>
        andThen_sim ho fun u hu => runList_flat hn ss u (h.mono hu)

theorem resume_flat (hn : n ≤ n') : ∀ s t, holds t s → ∀ w : World, CtxRel w Γ Γ' →
    Sim w FlowRel (resume Γ R n t w.left s) (resumeList Γ' R n' t w.right (flat Γ.names s))
  | .mk .Sskip _, _, _, _, _ | .mk (.Sdo _) _, _, _, _, _ | .mk .Sbreak _, _, _, _, _
  | .mk .Scontinue _, _, _, _, _ | .mk (.Sgoto _) _, _, _, _, _
  | .mk (.Sreturn _) _, _, _, _, _ | .mk (.Sasm _ _ _ _ _) _, _, _, _, _
  | .mk (.Sdecl _) _, _, _, _, _ => by simp only [resume]; exact .none
  | .mk (.Slabeled l s) _, t, ht, w, h => by
      simp only [holds] at ht
      simp only [resume, flat, resumeList_label]
      split
      · exact run_flat hn s w h
      · rename_i hl; exact resume_flat hn s t (by simpa [hl] using ht) w h
  | .mk (.Sseq a b) _, t, ht, w, h => by
      simp only [holds] at ht
      simp only [resume, flat, resumeList_append, flat_holds]
      split
      · rename_i ha
        exact (resume_flat hn a t ha w h).bind fun _ _ ho =>
          andThen_sim ho fun u hu => run_flat hn b u (h.mono hu)
      · rename_i ha; exact resume_flat hn b t (by simpa [ha] using ht) w h
  | .mk (.Sif _ a b) _, t, ht, w, h => by
      simp only [holds] at ht
      simp only [flat]
      rw [resumeList_single _ _ _ (by simpa only [here, holds, holds_asBlock, flat_holds] using ht)]
      simp only [resume, here, resume_flat_block, holds_asBlock, flat_holds]
      split
      · rename_i ha; exact resume_flat hn a t ha w h
      · rename_i ha; exact resume_flat hn b t (by simpa [ha] using ht) w h
  | .mk (.Swhile a b) _, t, ht, w, h | .mk (.Sdowhile b a) _, t, ht, w, h => by
      simp only [holds] at ht
      simp only [flat]
      rw [resumeList_single _ _ _ (by simpa only [here, holds, holds_asBlock, flat_holds] using ht)]
      simp only [resume, here, resume_flat_block, run_flat_block]
      exact (resume_flat hn b t ht w h).bind fun _ _ ho => again_sim ho
        (loop_sim (fun u hu => test_sim (h.mono hu) a)
          (fun u hu => run_flat hn b u (h.mono hu)) skip_sim hn)
  | .mk (.Sfor _ a j b) _, t, ht, w, h => by
      simp only [holds] at ht
      simp only [flat]
      rw [resumeList_single _ _ _ (by simpa only [here, holds, holds_asBlock, flat_holds] using ht)]
      simp only [resume, here, resume_flat_block, run_flat_block]
      refine (resume_flat hn b t ht w h).bind fun _ _ ho => again_sim ho fun u hu => ?_
      have h := h.mono hu
      refine (action_sim h j).bind ?_
      rintro ⟨_, _, X⟩ ⟨_, _, X'⟩ ⟨v, hv, rfl, rfl, hX, _⟩
      have h := h.mono hv
      exact (after_sim hX (loop_sim (fun u hu => test_sim (h.mono hu) a)
        (fun u hu => run_flat hn b u (h.mono hu)) (fun u hu => action_sim (h.mono hu) j) hn v
        v.le_refl)).trans hv
  | .mk (.Sswitch _ b) _, t, ht, w, h => by
      simp only [flat]
      rw [resumeList_single _ _ _ (by simpa only [here, holds, holds_asBlock, flat_holds] using ht)]
      simp only [holds, Bool.and_eq_true] at ht
      simp only [resume, here, resume_flat_block, ht.1, if_true]
      exact (resume_flat hn b t ht.2 w h).map fun _ _ => switched_later
  | .mk (.Sblock ss) _, t, ht, w, h => by
      simp only [holds] at ht
      simp only [resume, flat]
      intro o ho
      obtain ⟨bs, hbs, ho⟩ := Option.bind_eq_some_iff.mp ho
      obtain ⟨u, hu, hl, hr⟩ := join_sim (slots_room h hbs)
      rw [hl] at ho
      obtain ⟨p, hp, ho⟩ := Option.bind_eq_some_iff.mp ho
      obtain ⟨p', hp', hr'⟩ := resumeList_flat hn ss t ht u (h.mono hu) p hp
      obtain ⟨q, hq, hr''⟩ := leave_sim _ ss (hr'.trans hu) o ho
      cases hq
      exact ⟨p', by rw [hr]; exact hp', hr''⟩

theorem resumeList_flat (hn : n ≤ n') : ∀ ss t, holdsList t ss → ∀ w : World, CtxRel w Γ Γ' →
    Sim w FlowRel (resumeList Γ R n t w.left ss) (resumeList Γ' R n' t w.right (flatList Γ.names ss))
  | [], _, _, _, _ => .none
  | s :: ss, t, ht, w, h => by
      simp only [holdsList] at ht
      simp only [resumeList, flatList, resumeList_append, flat_holds]
      split
      · rename_i ha
        exact (resume_flat hn s t ha w h).bind fun _ _ ho =>
          andThen_sim ho fun u hu => runList_flat hn ss u (h.mono hu)
      · rename_i ha; exact resumeList_flat hn ss t (by simpa [ha] using ht) w h
end

end LCC.Cparser.CSemantics.Objects
