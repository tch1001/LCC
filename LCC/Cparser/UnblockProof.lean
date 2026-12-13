/-
  LCC — Lean C Compiler
  Observational correctness of the Unblock scalar local declaration rewrite.
-/
import LCC.Cparser.Unblock
import LCC.Cparser.RenameProof

namespace LCC.Cparser.Unblock

open CSemantics Cutil

/-- The concrete store is a shadowing list. Initialization of a hoisted
    slot leaves an extra hidden entry. Equality of *all* lookups also
    distinguishes uninitialized slots from identifiers not in scope. -/
def SameStore (σ τ : Store) : Prop := ∀ i, σ.lookup i = τ.lookup i

def SameUpdate : Option Store → Option Store → Prop
  | none, none => True
  | some σ, some τ => SameStore σ τ
  | _, _ => False

def SameResult : Option Outcome → Option Outcome → Prop
  | none, none => True
  | some (.normal σ), some (.normal τ) => SameStore σ τ
  | some (.returned v), some (.returned w) => v = w
  | _, _ => False

theorem SameStore.push {σ τ : Store} (h : SameStore σ τ) (i : Nat) (v : Option Int32) :
    SameStore ((i,v) :: σ) ((i,v) :: τ) := by
  intro j
  rw [List.lookup_cons, List.lookup_cons, h]

theorem SameStore.read_eq {σ τ : Store} (h : SameStore σ τ) : read σ = read τ := by
  funext i
  simp only [CSemantics.read, h i]

theorem SameStore.write_eq {σ τ : Store} (h : SameStore σ τ) (i : Nat) (v : Int32) :
    SameUpdate (write σ i v) (write τ i v) := by
  simp only [write, h i]
  split
  · exact h.push i _
  · trivial

theorem SameStore.exec {σ τ : Store} (h : SameStore σ τ) (e : C.exp) :
    SameUpdate (execExp σ e) (execExp τ e) := by
  unfold execExp
  generalize lowerEffect e = a
  unfold execCore
  split
  · rename_i id rhs
    rw [h.read_eq]
    cases evalExp (read τ) rhs
    · trivial
    · exact h.write_eq _ _
  · rw [h.read_eq]
    cases evalExp (read τ) a
    · trivial
    · exact h

theorem SameStore.declaration {σ τ : Store} (h : SameStore σ τ) (d : C.decl) :
    SameUpdate (declare σ d) (declare τ d) := by
  unfold declare
  split
  · rename_i id init
    simp only [h id.stamp, h.read_eq]
    cases τ.lookup id.stamp with
    | some => trivial
    | none =>
      cases init with
      | none => exact h.push _ _
      | some i =>
        cases i with
        | Init_single e =>
          dsimp only
          cases evalExp (read τ) e
          · trivial
          · exact h.push _ _
        | _ => trivial
  · trivial

theorem SameUpdate.normal {s t : Option Store} (h : SameUpdate s t) :
    SameResult (.normal <$> s) (.normal <$> t) := by
  cases s <;> cases t <;> exact h

theorem SameResult.seq {x y : Option Outcome} (h : SameResult x y)
    (a b : Store → Option Outcome)
    (hab : ∀ σ τ, SameStore σ τ → SameResult (a σ) (b τ)) :
    SameResult (CSemantics.seq x a) (CSemantics.seq y b) := by
  match x, y with
  | some (.normal σ), some (.normal τ) => exact hab σ τ h
  | some (.returned _), some (.returned _) => exact h
  | none, none => trivial
  | none, some (.normal _) | none, some (.returned _)
  | some (.normal _), none | some (.returned _), none
  | some (.normal _), some (.returned _)
  | some (.returned _), some (.normal _) => exact False.elim h

theorem SameStore.arm {σ τ : Store} (h : SameStore σ τ) (ops : List SwitchOp) :
    SameResult (runArm σ ops) (runArm τ ops) := by
  induction ops generalizing σ τ with
  | nil => exact h
  | cons op ops ih =>
    cases op with
    | stop => exact h
    | caseOf | fallback => exact ih h
    | ret e =>
      rw [runArm, runArm, h.read_eq]
      cases evalExp (read τ) e <;> simp [SameResult]
    | effect e =>
      have hu := h.exec e
      rw [runArm, runArm]
      cases hs : execExp σ e <;> cases ht : execExp τ e <;>
        simp only [hs, ht, SameUpdate] at hu
      · trivial
      · exact ih hu

theorem SameStore.switch {σ τ : Store} (h : SameStore σ τ) (e : C.exp) (body : C.stmt) :
    SameResult (evalSwitch σ e body) (evalSwitch τ e body) := by
  unfold evalSwitch
  rw [h.read_eq]
  cases evalExp (read τ) e <;> cases switchOps body <;> first | trivial | exact h.arm _

theorem evalStmt_congr (σ : Store) (s : C.stmt) :
    ∀ τ, SameStore σ τ → SameResult (evalStmt σ s) (evalStmt τ s) := by
  induction σ, s using evalStmt.induct (motive2 := fun σ ss =>
    ∀ τ, SameStore σ τ → SameResult (evalBlock σ ss) (evalBlock τ ss)) with
  | case1 => intro τ h; rw [evalStmt, evalStmt]; exact h
  | case2 => intro τ h; rw [evalStmt, evalStmt]; exact (h.exec _).normal
  | case3 => intro τ h; rw [evalStmt, evalStmt]; exact (h.declaration _).normal
  | case4 _ e =>
    intro τ h
    rw [evalStmt, evalStmt, h.read_eq]
    cases evalExp (read τ) e <;> simp [SameResult]
  | case5 _ _ _ _ ha hb =>
    intro τ h
    rw [evalStmt, evalStmt]
    exact (ha τ h).seq _ _ hb
  | case6 _ c _ _ _ hf ht =>
    intro τ h
    rw [evalStmt, evalStmt, h.read_eq]
    cases evalExp (read τ) c with
    | none => trivial
    | some n =>
      simp only [bind, Option.bind]
      split <;> first | exact hf τ h | exact ht τ h
  | case7 _ _ _ ih =>
    intro τ h
    rw [evalStmt, evalStmt]
    exact ih τ h
  | case8 => intro τ h; rw [evalStmt, evalStmt]; exact h.switch _ _
  | case9 => intro τ h; simp_all [evalStmt, SameResult]
  | case10 _ τ h => rw [evalBlock, evalBlock]; exact h
  | case11 _ _ _ hs hss τ h =>
    rw [evalBlock, evalBlock]
    exact (hs τ h).seq _ _ hss


theorem eval_sseq (σ : Store) (loc : C.location) (a b : C.stmt) :
    evalStmt σ (sseq loc a b) = seq (evalStmt σ a) (fun τ => evalStmt τ b) := by
  rcases a with ⟨da, la⟩
  rcases b with ⟨db, lb⟩
  simp only [sseq, C.stmt.sdesc]
  split
  · rw [evalStmt]; rfl
  · simp only [evalStmt.eq_1]
    cases evalStmt σ ⟨da,la⟩ with
    | none => rfl
    | some o => cases o <;> rfl
  · rw [evalStmt.eq_7, evalBlock]
    simp only [evalStmt.eq_7]
  · rw [evalStmt.eq_5]

/-- Scalar expressions do not allocate any hidden compound literal or
    generate pending initializers, including across short-circuit operators. -/
theorem expand_int (fuel : Nat) (env : Env.t) (isLocal : Bool) :
    ∀ {e : C.exp}, Rename.IntExpr e →
      expandInnerFuel fuel isLocal env e = pure (e, []) ∧
      expandExprFuel fuel isLocal env e = pure e := by
  induction fuel with
  | zero =>
    intro e _
    rw [expandInnerFuel, expandExprFuel]
    exact ⟨rfl, rfl⟩
  | succ fuel ih =>
    intro e h
    constructor
    · cases h with
      | literal | var => rw [expandInnerFuel]
      | unop _ ha | cast ha => simp [expandInnerFuel, (ih ha).1]
      | binop op ha hb =>
        rw [expandInnerFuel]
        simp only [(ih ha).1, pure_bind]
        split <;> simp [(ih hb).1, (ih hb).2, combinePending]
      | cond hc ht hf => simp [expandInnerFuel, (ih hc).1, (ih ht).2, (ih hf).2]
    · rw [expandExprFuel]
      simp [(ih h).1, ecommalist]

theorem expand_init_int (env : Env.t) {e : C.exp} (h : Rename.IntExpr e) :
    expandInit true env (.Init_single e) = pure (.Init_single e) := by
  unfold expandInit
  rw [expandInitFuel]
  have he := fun n => (expand_int n env true h).2
  cases h <;> simp [he]

theorem localInitializer_single (env : Env.t) (a b : C.exp) :
    localInitializer env a (.Init_single b) [] = pure [eassign a b] := by
  unfold localInitializer
  rw [localInitializerFuel]

/-- The actual scalar rewrite, including the hoisted declaration and the
    scope callback. The continuation is left in place. -/
theorem processDecl_int (loc : C.location) (env : Env.t) (ctx : List Nat)
    (id : C.ident) {e : C.exp} (h : Rename.IntExpr e) (k : C.stmt) (st : PassState) :
    processDecl loc env ctx
      ⟨.Storage_auto, id, .TInt .IInt [], some (.Init_single e)⟩ k st =
    (sseq loc (sassign loc ⟨.EVar id, .TInt .IInt []⟩ e) k,
      { st with
        localVariables := ⟨.Storage_auto, id, .TInt .IInt [], none⟩ :: st.localVariables
        debugEvents := .localDecl st.currentFunction id (ctx.headD 0) :: st.debugEvents }) := by
  have hr : removeConst env (.TInt .IInt []) = .TInt .IInt [] := by rfl
  simp only [processDecl, C.decl.ty, C.decl.init, C.decl.id, C.decl.sto, hr,
    expand_init_int env h, pure_bind, localInitializer_single]
  rfl


/-- Entering an uninitialized slot for a previously absent stamp leaves
    every readable value unchanged. -/
theorem read_fresh {σ : Store} {i : Nat} (hi : σ.lookup i = none) :
    read ((i, none) :: σ) = read σ := by
  funext j
  by_cases h : j = i
  · subst j
    simp [CSemantics.read, hi]
  · simp only [CSemantics.read, List.lookup_cons, beq_eq_false_iff_ne.mpr h]

theorem shadow_hidden (σ : Store) (i : Nat) (v : Int32) :
    SameStore ((i, some v) :: σ) ((i, some v) :: (i, none) :: σ) := by
  intro j
  simp only [List.lookup_cons]
  cases j == i <;> rfl

theorem eval_assignment (σ : Store) (id : C.ident) (loc : C.location) (e : C.exp) :
    let τ := (id.stamp, none) :: σ
    evalStmt τ (sassign loc ⟨.EVar id, .TInt .IInt []⟩ e) =
      (evalExp (read τ) e).map (fun v => Outcome.normal ((id.stamp, some v) :: τ)) := by
  dsimp only
  let τ := (id.stamp, none) :: σ
  rw [sassign, evalStmt]
  change (Outcome.normal <$> (evalExp (read τ) e).bind (write τ id.stamp)) =
      (evalExp (read τ) e).map _
  cases evalExp (read τ) e with
  | none => rfl
  | some v =>
    simp [write, τ]

/-- Replacing a local declaration by entry of the uninitialized slot and
    assignment at the same point preserves the complete result up to store
    lookup equivalence, for every continuation and initial store. -/
theorem hoist_int (σ : Store) (id : C.ident) (loc : C.location) (e : C.exp) (k : C.stmt) :
    SameResult
      (evalStmt σ ⟨.Sseq ⟨.Sdecl ⟨.Storage_auto, id, .TInt .IInt [],
        some (.Init_single e)⟩, loc⟩ k, loc⟩)
      ((enterLocal σ ⟨.Storage_auto, id, .TInt .IInt [], none⟩).bind
        (fun τ => evalStmt τ (sseq loc (sassign loc ⟨.EVar id, .TInt .IInt []⟩ e) k))) := by
  rw [evalStmt, evalStmt]
  cases hi : σ.lookup id.stamp with
  | some existing =>
    simp only [declare, enterLocal, C.decl.init, Option.isNone_none, if_true, hi]
    trivial
  | none =>
    simp only [declare, enterLocal, C.decl.init, Option.isNone_none, if_true, hi,
      guard, pure_bind, eval_sseq]
    simp only [pure, Option.bind_some]
    rw [eval_assignment, read_fresh hi]
    cases evalExp (read σ) e with
    | none => trivial
    | some v => exact evalStmt_congr _ _ _ (shadow_hidden σ id.stamp v)

/-- Semantic certificate for Unblock.processDecl itself. The only source
    condition is a scalar integer initializer, with no side effects on the
    transformation state from compound literal expansion. -/
theorem processDecl_preserves (loc : C.location) (env : Env.t) (ctx : List Nat)
    (id : C.ident) {e : C.exp} (h : Rename.IntExpr e) (k : C.stmt) (st : PassState) :
    let d : C.decl := ⟨.Storage_auto, id, .TInt .IInt [], some (.Init_single e)⟩
    let result := processDecl loc env ctx d k st
    ∃ localDecl, result.2.localVariables = localDecl :: st.localVariables ∧
      ∀ σ, SameResult (evalStmt σ ⟨.Sseq ⟨.Sdecl d, loc⟩ k, loc⟩)
        ((enterLocal σ localDecl).bind (fun τ => evalStmt τ result.1)) := by
  dsimp only
  rw [processDecl_int _ _ _ _ h]
  exact ⟨_, rfl, fun σ => hoist_int σ id loc e k⟩

end LCC.Cparser.Unblock
