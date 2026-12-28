/-
  Statements with structure results and their normal form, as in ObjectFlat.
  `run_pass` is the simulation. `E` are the blocks of all objects for the
  results in the function. The right side may access them on its own, since
  they lose their partners at the end of each part of a loop.
-/
import LCC.Cparser.ObjectTempPass
import LCC.Cparser.ObjectTempScatter

namespace LCC.Cparser.CSemantics.Objects.Temp
open Mem (perm valid_block)
open Scalars (Fits Target select holds holdsList here asBlock holdsList_append holds_asBlock
  select_holds)

/-! ## The shape of the normal form -/

section Shape
variable {N : Names} {base : Plan}

theorem steps_locals {f : C.exp → C.exp} : ∀ es : List C.exp, locals (es.map fun e => here (.Sdo (f e))) = []
  | [] => rfl
  | e :: es => by simpa [locals, here] using steps_locals es

theorem passDos_locals (x k : Nat) : ∀ es, locals (passDos N base x k es) = []
  | [] => rfl
  | e :: es => by
      simp only [passDos, locals_append, passDos_locals x k es, List.append_nil]
      split
      · exact steps_locals _
      · rfl

theorem passDecl_locals (k : Nat) (d : C.decl) : locals (passDecl N base k d) = [] := by
  rcases d with ⟨s, id, ty, i⟩
  simp only [passDecl]
  split
  · split
    · rfl
    · split
      · exact passDos_locals ..
      · rfl
  · rfl

mutual
theorem passStmt_locals : ∀ k s, locals (passStmt N base k s) = []
  | _, .mk .Sskip _ | _, .mk (.Sdo _) _ | _, .mk (.Sif _ _ _) _ | _, .mk (.Swhile _ _) _
  | _, .mk (.Sdowhile _ _) _ | _, .mk (.Sfor _ _ _ _) _ | _, .mk .Sbreak _ | _, .mk .Scontinue _
  | _, .mk (.Sswitch _ _) _ | _, .mk (.Sgoto _) _ | _, .mk (.Sreturn (some _)) _
  | _, .mk (.Sreturn none) _ | _, .mk (.Sasm _ _ _ _ _) _ => by simp only [passStmt]; rfl
  | k, .mk (.Sseq a b) _ => by
      simp only [passStmt, locals_append, passStmt_locals _ a, passStmt_locals _ b]; rfl
  | k, .mk (.Slabeled l s) _ => by simp only [passStmt]; exact passStmt_locals k s
  | k, .mk (.Sblock ss) _ => by simp only [passStmt]; exact passStmts_locals k ss
  | k, .mk (.Sdecl d) _ => by simp only [passStmt]; exact passDecl_locals k d

theorem passStmts_locals : ∀ k ss, locals (passStmts N base k ss) = []
  | _, [] => rfl
  | k, s :: ss => by
      simp only [passStmts, locals_append, passStmt_locals _ s, passStmts_locals k ss]; rfl
end

theorem steps_nested {f : C.exp → C.exp} : ∀ es : List C.exp, nestedList (es.map fun e => here (.Sdo (f e))) = []
  | [] => rfl
  | e :: es => by simpa [nestedList, nested, here] using steps_nested es

theorem passDos_nested (x k : Nat) : ∀ es, nestedList (passDos N base x k es) = []
  | [] => rfl
  | e :: es => by
      simp only [passDos, nestedList_append, passDos_nested x k es, List.append_nil]
      split
      · exact steps_nested _
      · rfl

theorem passDecl_nested (k : Nat) (d : C.decl) : nestedList (passDecl N base k d) = [] := by
  rcases d with ⟨s, id, ty, i⟩
  simp only [passDecl]
  split
  · split
    · rfl
    · split
      · exact passDos_nested ..
      · simp [nestedList, nested, here, noStep]
  · simp [nestedList, nested, here, noStep]

mutual
theorem passStmt_nested : ∀ k s, nestedList (passStmt N base k s) = []
  | _, .mk .Sskip _ | _, .mk (.Sdo _) _ | _, .mk .Sbreak _ | _, .mk .Scontinue _
  | _, .mk (.Sgoto _) _ | _, .mk (.Sreturn (some _)) _ | _, .mk (.Sreturn none) _
  | _, .mk (.Sasm _ _ _ _ _) _ => by simp [passStmt, passDo, nestedList, nested, here]
  | k, .mk (.Sif _ a b) _ => by
      simp [passStmt, nestedList, here, nested, nested_asBlock, passStmt_nested _ a, passStmt_nested _ b]
  | k, .mk (.Swhile _ b) _ | k, .mk (.Sdowhile b _) _ | k, .mk (.Sfor _ _ _ b) _
  | k, .mk (.Sswitch _ b) _ => by
      simp [passStmt, nestedList, here, nested, nested_asBlock, passStmt_nested _ b]
  | k, .mk (.Sseq a b) _ => by
      simp only [passStmt, nestedList_append, passStmt_nested _ a, passStmt_nested _ b]; rfl
  | k, .mk (.Slabeled l s) _ => by simp [passStmt, nestedList, here, nested, passStmt_nested _ s]
  | k, .mk (.Sblock ss) _ => by simp only [passStmt]; exact passStmts_nested k ss
  | k, .mk (.Sdecl d) _ => by simp only [passStmt, passDecl_nested]

theorem passStmts_nested : ∀ k ss, nestedList (passStmts N base k ss) = []
  | _, [] => rfl
  | k, s :: ss => by
      simp only [passStmts, nestedList_append, passStmt_nested _ s, passStmts_nested k ss]; rfl
end

theorem steps_holds (t : Target) {f : C.exp → C.exp} :
    ∀ es : List C.exp, holdsList t (es.map fun e => here (.Sdo (f e))) = false
  | [] => rfl
  | e :: es => by simpa [holdsList, holds, here] using steps_holds t es

theorem passDos_holds (t : Target) (x k : Nat) : ∀ es, holdsList t (passDos N base x k es) = false
  | [] => rfl
  | e :: es => by
      simp only [passDos, holdsList_append, passDos_holds t x k es, Bool.or_false]
      split
      · exact steps_holds t _
      · rfl

theorem passDecl_holds (t : Target) (k : Nat) (d : C.decl) :
    holdsList t (passDecl N base k d) = false := by
  rcases d with ⟨s, id, ty, i⟩
  simp only [passDecl]
  split
  · split
    · rfl
    · split
      · exact passDos_holds ..
      · simp [holdsList, holds, here, noStep]
  · simp [holdsList, holds, here, noStep]

mutual
theorem passStmt_holds (t : Target) : ∀ k s, holdsList t (passStmt N base k s) = holds t s
  | _, .mk .Sskip _ | _, .mk (.Sdo _) _ | _, .mk .Sbreak _ | _, .mk .Scontinue _
  | _, .mk (.Sgoto _) _ | _, .mk (.Sreturn (some _)) _ | _, .mk (.Sreturn none) _
  | _, .mk (.Sasm _ _ _ _ _) _ => by simp [passStmt, passDo, holdsList, holds, here]
  | k, .mk (.Sif _ a b) _ => by
      simp [passStmt, holdsList, here, holds, holds_asBlock, passStmt_holds t _ a, passStmt_holds t _ b]
  | k, .mk (.Swhile _ b) _ | k, .mk (.Sdowhile b _) _ | k, .mk (.Sfor _ _ _ b) _
  | k, .mk (.Sswitch _ b) _ => by
      simp [passStmt, holdsList, here, holds, holds_asBlock, passStmt_holds t _ b]
  | k, .mk (.Sseq a b) _ => by
      simp only [passStmt, holds, holdsList_append, passStmt_holds t _ a, passStmt_holds t _ b]
  | k, .mk (.Slabeled l s) _ => by simp [passStmt, holdsList, here, holds, passStmt_holds t _ s]
  | k, .mk (.Sblock ss) _ => by simp only [passStmt, holds]; exact passStmts_holds t k ss
  | k, .mk (.Sdecl d) _ => by simp only [passStmt, passDecl_holds, holds]

theorem passStmts_holds (t : Target) : ∀ k ss, holdsList t (passStmts N base k ss) = holdsList t ss
  | _, [] => rfl
  | k, s :: ss => by
      simp only [passStmts, holdsList, holdsList_append, passStmt_holds t _ s, passStmts_holds t k ss]
end

theorem select_pass (wide : Bool) (z : Int) (k : Nat) (b : C.stmt) :
    select wide z (asBlock (passStmt N base k b)) = select wide z b := by
  simp only [select, holds_asBlock, passStmt_holds]

end Shape

variable {E S T U : Block → Prop} {X Y : Log} {w u : World} {Γ Γ' : Ctx} {base : Plan} {k : Nat}
  {R : Ctypes.type} {n n' : Nat} {N : Names}

theorem run_pass_block (m : Mem) (k : Nat) (s : C.stmt) :
    Objects.run Γ R n m (asBlock (passStmt N base k s)) = Objects.runList Γ R n m (passStmt N base k s) :=
  run_asBlock m (passStmt_locals k s)

theorem resume_pass_block (t : Target) (m : Mem) (k : Nat) (s : C.stmt) :
    Objects.resume Γ R n t m (asBlock (passStmt N base k s)) =
      Objects.resumeList Γ R n t m (passStmt N base k s) :=
  resume_asBlock t m (passStmt_locals k s)

/-! ## Control -/

variable {α β : Type} {P : World → α → β → Prop}

/-- From every later world, without new partners at the end. -/
abbrev NextE (E : Block → Prop) (w : World) (P : World → α → β → Prop) (r : Mem → Option (Out α))
    (r' : Mem → Option (Out β)) : Prop := ∀ u, w ≤ u → SimT E no u P (r u.left) (r' u.right)

theorem SimT.first (hu : w ≤ u) {x : Option (Out α)} {y : Option (Out β)} (h : SimT E S u P x y) :
    SimT E S w P x y :=
  h.mono fun _ _ ⟨v, hv, h₁, h₂, hX, hp⟩ => ⟨v, .trans (.of hu) hv, h₁, h₂, hX, hp⟩

/-- More room for new partners. -/
theorem SimT.widen {x : Option (Out α)} {y : Option (Out β)} (h : SimT E no w P x y) : SimT E S w P x y :=
  h.weaken (fun _ h => h) fun _ h => h.elim

theorem _root_.LCC.Cparser.CSemantics.Objects.FlowRel.ext (h : Ext w u) {o o' : Flow}
    (k : FlowRel w o o') : FlowRel u o o' := by
  cases k <;> constructor
  rename_i h'; exact h.rel h'

theorem after_simT {X' : Log} (hu : Into S X w u) (hS : ∀ b, S b → U b) (hT : ∀ b, T b → U b)
    (hX : LogSub E u X X') {r : Option (Out α)} {r' : Option (Out β)} (h : SimT E T u P r r') :
    SimT E U w P (after X r) (after X' r') := by
  refine h.bind ?_
  rintro ⟨a, _, Y⟩ ⟨b, _, Y'⟩ ⟨v, hv, rfl, rfl, hY, hp⟩
  exact SimT.done (hu.then hv hS hT (by marks) (by marks)) ((hX.ext hv.toExt).append hY) hp

theorem andThen_simT {o o' : Out Flow} (h : LaterT E S w FlowRel o o')
    {f g : Mem → Option (Out Flow)} (hk : NextT E S T w FlowRel f g) (hS : ∀ b, S b → U b)
    (hT : ∀ b, T b → U b) : SimT E U w FlowRel (andThen o f) (andThen o' g) := by
  rcases o with ⟨o, _, X⟩
  rcases o' with ⟨o', _, X'⟩
  obtain ⟨u, hu, rfl, rfl, hX, ho⟩ := h
  have hu' := hu.weaken hS (.refl _)
  cases ho with
  | normal => exact after_simT hu hS hT hX (hk u _ hu)
  | broken => exact SimT.done hu' hX .broken
  | continued => exact SimT.done hu' hX .continued
  | returned hv => exact SimT.done hu' hX (.returned hv)
  | jumped l => exact SimT.done hu' hX (.jumped l)

theorem again_simT {o o' : Out Flow} (h : LaterT E no w FlowRel o o')
    {f g : Mem → Option (Out Flow)} (hk : NextE E w FlowRel f g) :
    SimT E no w FlowRel (again o f) (again o' g) := by
  rcases o with ⟨o, _, X⟩
  rcases o' with ⟨o', _, X'⟩
  obtain ⟨u, hu, rfl, rfl, hX, ho⟩ := h
  have id : ∀ b, no b → no b := fun _ h => h
  cases ho with
  | normal => exact after_simT hu id id hX (hk u hu.le)
  | broken => exact SimT.done hu hX .normal
  | continued => exact after_simT hu id id hX (hk u hu.le)
  | returned hv => exact SimT.done hu hX (.returned hv)
  | jumped l => exact SimT.done hu hX (.jumped l)

theorem switched_laterT {o o' : Out Flow} (h : LaterT E S w FlowRel o o') :
    LaterT E S w FlowRel (switched o) (switched o') := by
  rcases o with ⟨o, _, X⟩
  rcases o' with ⟨o', _, X'⟩
  obtain ⟨u, hu, rfl, rfl, hX, ho⟩ := h
  cases ho with
  | normal => exact ⟨u, hu, rfl, rfl, hX, .normal⟩
  | broken => exact ⟨u, hu, rfl, rfl, hX, .normal⟩
  | continued => exact ⟨u, hu, rfl, rfl, hX, .continued⟩
  | returned hv => exact ⟨u, hu, rfl, rfl, hX, .returned hv⟩
  | jumped l => exact ⟨u, hu, rfl, rfl, hX, .jumped l⟩

theorem loop_simT {head head' : Mem → Option (Out Bool)} {body body' : Mem → Option (Out Flow)}
    {next next' : Mem → Option (Out Unit)} (hh : NextE E w Same head head')
    (hb : NextE E w FlowRel body body') (hn : NextE E w Same next next') :
    ∀ {n n' : Nat}, n ≤ n' → NextE E w FlowRel (loop head body next n) (loop head' body' next' n')
  | 0, _, _ => fun _ _ => .none
  | _+1, 0, h => by omega
  | n+1, n'+1, h => by
      intro u hu
      have id : ∀ b, no b → no b := fun _ h => h
      simp only [loop]
      refine (hh u hu).bind ?_
      rintro ⟨b, _, X⟩ ⟨_, _, X'⟩ ⟨u₁, hu₁, rfl, rfl, hX, rfl⟩
      have hw₁ := w.le_trans hu hu₁.le
      cases b
      · exact SimT.done hu₁ hX .normal
      · refine after_simT hu₁ id id hX ((hb u₁ hw₁).bind fun _ _ ho => again_simT ho ?_)
        intro u₂ hu₂
        have hw₂ := w.le_trans hw₁ hu₂
        refine (hn u₂ hw₂).bind ?_
        rintro ⟨_, _, Y⟩ ⟨_, _, Y'⟩ ⟨u₃, hu₃, rfl, rfl, hY, _⟩
        exact after_simT hu₃ id id hY (loop_simT hh hb hn (Nat.le_of_succ_le_succ h) u₃
          (w.le_trans hw₂ hu₃.le))

/-- The objects of a block end. -/
theorem leave_simT (bs : List Block) (ss : List C.stmt) {o o' : Out Flow}
    (h : LaterT E S w FlowRel o o') : Fits (LaterT E S w FlowRel) (leave bs ss o) (some o') := by
  rcases o with ⟨o, _, X⟩
  rcases o' with ⟨o', _, X'⟩
  obtain ⟨u, hu, rfl, rfl, hX, ho⟩ := h
  obtain ⟨v, hv, hl, hr⟩ := exit_sim bs u
  have key : ∀ {o o'}, FlowRel u o o' →
      Fits (LaterT E S w FlowRel) (some (o, exit bs u.left, X)) (some (o', u.right, X')) := by
    intro o o' ho
    rw [hl, hr]
    exact SimT.done (hu.trans (.of hv)) (hX.ext (.of hv)) (ho.mono hv)
  cases ho with
  | normal => exact key .normal
  | broken => exact key .broken
  | continued => exact key .continued
  | jumped l =>
    simp only [leave]
    split
    · exact SimT.done hu hX (.jumped l)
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

/-! ## Full expressions -/

theorem no_sub : ∀ b, no b → S b := fun _ h => h.elim

theorem full_value (hN : N = Γ.names) (e : C.exp) (m : Mem) :
    Ref (Objects.value Γ m e) (Objects.value Γ m (full N e)) := by subst hN; exact full_ref e m

theorem full_convert (hN : N = Γ.names) (e : C.exp) (t : Ctypes.type) (m : Mem) :
    Ref (Objects.valueAt Γ t m e) (Objects.valueAt Γ t m (full N e)) := by subst hN; exact full_valueAt e t m

theorem full_check (hN : N = Γ.names) (e : C.exp) (m : Mem) :
    Ref (Objects.test Γ m e) (Objects.test Γ m (full N e)) := by subst hN; exact full_test e m

/-- A step of an initializer has the same value. -/
theorem step_ref (hN : N = Γ.names) (e : C.exp) (m : Mem) :
    Ref (Objects.value Γ m e) (Objects.value Γ m (step N e)) := by
  subst hN
  unfold step
  split
  · exact edge_spec _ m
  · exact full_ref _ m

theorem value_simT (h : CtxT w Γ Γ') {e : C.exp} (hR : Ready w Γ' base k (temps Γ.names e)) :
    SimT no (Sites Γ' base k (temps Γ.names e).length) w World.rel (value Γ w.left e)
      (Objects.value Γ' w.right (passFull Γ.names base k e)) := by
  refine SimT.ref ?_ (full_value h.names _ _)
  simp only [value, Objects.value, Ctx.type, pass_etyp, ← h.names]
  exact Fits.step fun t ht => load_simT (pass_sim e k w Γ Γ' h hR ⟨t, ht⟩).1

theorem valueAt_simT (h : CtxT w Γ Γ') {e : C.exp} (hR : Ready w Γ' base k (temps Γ.names e))
    (t : Ctypes.type) :
    SimT no (Sites Γ' base k (temps Γ.names e).length) w World.rel (valueAt Γ t w.left e)
      (Objects.valueAt Γ' t w.right (passFull Γ.names base k e)) := by
  refine SimT.ref ?_ (full_convert h.names _ _ _)
  simp only [valueAt, Objects.valueAt, Ctx.type, pass_etyp, ← h.names]
  exact Fits.step fun t ht => converted_simT (pass_sim e k w Γ Γ' h hR ⟨t, ht⟩).1

theorem passFull_type (h : Γ.names = Γ'.names) (e : C.exp) :
    Γ'.names.type (passFull Γ.names base k e).etyp = Γ.names.type e.etyp := by
  have := full_type (Γ := Γ') (pass Γ.names base k e)
  simp only [Ctx.type, pass_etyp, ← h] at this
  rw [passFull, ← h, this]

theorem passFull_same (e : C.exp) :
    Γ.names.type (passFull Γ.names base k e).etyp = Γ.names.type e.etyp := passFull_type (Γ' := Γ) rfl e

theorem test_simT (h : CtxT w Γ Γ') {e : C.exp} (hR : Ready w Γ' base k (temps Γ.names e)) :
    SimT no (Sites Γ' base k (temps Γ.names e).length) w Same (test Γ w.left e)
      (Objects.test Γ' w.right (passFull Γ.names base k e)) := by
  refine SimT.ref ?_ (full_check h.names _ _)
  simp only [test, Objects.test, Ctx.type, pass_etyp, ← h.names]
  refine Fits.step fun t ht => (rvalue_simT (pass_sim e k w Γ Γ' h hR ⟨t, ht⟩).1).bind ?_
  rintro ⟨v, _, X⟩ ⟨v', _, X'⟩ ⟨u, hu, rfl, rfl, hX, hv⟩
  exact (truth_fits hv _).bind fun _ _ hb => SimT.done hu hX hb

theorem effect_value (h : CtxT w Γ Γ') {e : C.exp} (hR : Ready w Γ' base k (temps Γ.names e)) :
    SimT no (Sites Γ' base k (temps Γ.names e).length) w Any (value Γ w.left e)
      (Objects.value Γ' w.right (effect Γ.names e (pass Γ.names base k e))) := by
  simp only [value, Objects.value]
  refine Fits.step' fun t ht => ?_
  obtain ⟨t', ht', hs⟩ := effect_simT (pass_sim e k w Γ Γ' h hR ⟨t, ht⟩) ht
  rw [ht', ← h.names]
  exact hs

/-- A step of an initializer. The assignment may stay apart from a call. -/
theorem passStep_value (h : CtxT w Γ Γ') {e : C.exp} (hR : Ready w Γ' base k (temps Γ.names e)) :
    SimT no (Sites Γ' base k (temps Γ.names e).length) w Any (value Γ w.left e)
      (Objects.value Γ' w.right (passStep Γ.names base k e)) := by
  have key := effect_value h hR
  unfold passStep
  split
  · rename_i a b u t
    unfold setting
    split
    · simp only [temps] at hR ⊢
      simp only [value, Objects.value, Ctx.type, mk_etyp, ← h.names]
      refine Fits.step fun t' _ => (load_simT (plain_sim h hR
        (fun ta hta => (pass_sim a _ w Γ Γ' h hR.snd ⟨ta, hta⟩).1)
        fun tb htb w' hw hR' => (pass_sim b _ w' Γ Γ' (h.mono hw) hR' ⟨tb, htb⟩).1)).mono ?_
      rintro _ _ ⟨u, hu, h₁, h₂, hX, _⟩
      exact ⟨u, hu, h₁, h₂, hX, trivial⟩
    · rw [effect_same rfl] at key; exact key
  · exact key

theorem action_simT (h : CtxT w Γ Γ') : ∀ {j : C.stmt}, Ready w Γ' base k (stmtTemps Γ.names j) →
    SimT no (Sites Γ' base k (stmtTemps Γ.names j).length) w Same (action Γ w.left j)
      (Objects.action Γ' w.right (passAction Γ.names base k j))
  | .mk d l, hR => by
      cases d with
      | Sskip => simp only [action, passAction, Objects.action]; exact SimT.done .refl .nil rfl
      | Sdo e =>
        simp only [stmtTemps] at hR ⊢
        simp only [action, passAction, passDo, here, Objects.action, perform, Objects.perform]
        refine ((effect_value h hR).ref (full_value h.names _ _)).bind ?_
        rintro ⟨v, _, X⟩ ⟨v', _, X'⟩ ⟨u, hu, rfl, rfl, hX, _⟩
        exact after_simT hu (fun _ h => h) (T := no) no_sub hX (SimT.done .refl .nil rfl)
      | _ => simp only [action]; exact .none

/-- The passes leave a counting expression as it is. -/
theorem passDo_counts {N : Names} {e : C.exp} (hc : counts N e = true) (base : Plan) (k : Nat) :
    full N (effect N e (pass N base k e)) = e := by
  obtain ⟨op, x, t, ty, d, first, τ, rfl, hop, -⟩ := Objects.counts_iff.mp hc
  have he : pass N base k (.mk (.EUnop op (.mk (.EVar x) t)) ty) = .mk (.EUnop op (.mk (.EVar x) t)) ty := by
    simp only [pass]
  rw [he, effect_same (by simp [ends, isResult])]
  cases op <;> simp [Scalars.unary] at hop <;> simp [full, out, settled, precede]

/-- The assignments of an initializer as statements. -/
theorem runList_steps (hN : N = Γ.names) : ∀ {es : List C.exp} {m m' : Mem}, Objects.perform Γ es m = some ((), m', X) →
    ∃ Y, Objects.runList Γ R n m (es.map fun e => here (.Sdo (step N e))) = some (.normal, m', Y) ∧ Fewer X Y := by
  intro es
  induction es generalizing X with
  | nil => intro m m' h; cases h; exact ⟨[], rfl, .of_less (.refl _)⟩
  | cons e es ih =>
    intro m m' h
    obtain ⟨v, m₁, A, B, h₁, h₂, rfl⟩ := perform_cons.mp h
    obtain ⟨A', h₁, hA⟩ := step_ref hN e m v m₁ A h₁
    obtain ⟨B', h₂, hB⟩ := ih h₂
    refine ⟨(if counts Γ.names (step N e) && solid m A' then fuse A' else A') ++ B', ?_, ?_⟩
    · simp only [List.map_cons, here, Objects.runList, Objects.run, Objects.discard_run h₁, Option.bind_eq_bind,
        Option.bind_some, Option.pure_def, andThen, after] at h₂ ⊢
      rw [h₂]; rfl
    · refine Fewer.append ?_ hB
      split
      · exact .fused hA
      · exact .of_less hA

/-- Full expressions in a row. The object `x` may be initialized directly. -/
theorem passDos_sim (x : Nat) : ∀ (es : List C.exp) (w : World), CtxT w Γ Γ' →
    Ready w Γ' base k (stepsTemps Γ.names x es) →
    SimT no (Sites Γ' base k (stepsTemps Γ.names x es).length) w FlowRel
      ((perform Γ es w.left).map fun r => (.normal, r.2))
      (Objects.runList Γ' R n' w.right (passDos Γ.names base x k es))
  | [], w, _, _ => by
      simp only [perform, passDos, Objects.runList]; exact SimT.done .refl .nil .normal
  | e :: es, w, h, hR => by
      simp only [stepsTemps] at hR ⊢
      intro o ho
      obtain ⟨⟨_, m, Z⟩, hp, ho⟩ := Option.map_eq_some_iff.mp ho
      cases ho
      simp only [perform] at hp
      obtain ⟨⟨v, m₁, X⟩, hv, hp⟩ := Option.bind_eq_some_iff.mp hp
      change after X (perform Γ es m₁) = _ at hp
      obtain ⟨⟨_, _, Y⟩, hq, ho⟩ := (Option.bind_eq_some_iff (x := perform Γ es m₁)).mp hp
      cases ho
      -- the first step
      obtain ⟨u, X', hu, rfl, hrun, hX⟩ : ∃ (u : World) (X' : Log),
          Into (Sites Γ' base (k + (stepsTemps Γ.names x es).length)
            (if (scatter Γ.names x e).isSome then [] else temps Γ.names e).length) X w u ∧ m₁ = u.left ∧
          Objects.runList Γ' R n' w.right (match scatter Γ.names x e with
            | some es' => es'.map fun e => here (.Sdo (step Γ.names e))
            | none => [here (.Sdo (step Γ.names (passStep Γ.names base (k + (stepsTemps Γ.names x es).length) e)))]) =
              some (.normal, u.right, X') ∧ LogSub no u X X' := by
        cases hs : scatter Γ.names x e with
        | some es' =>
          obtain ⟨_, X', hr, u, hu, _, rfl, rfl, hX⟩ := scatter_world h (fun i c hi hc hx => hi (h.solo i x c hc hx))
            (fun l c hc => h.strings l x c hc) hs hv
          obtain ⟨X'', hr, hl⟩ := runList_steps (R := R) (n := n') h.names hr
          exact ⟨u, X'', .of hu, rfl, hr, hX.fewer hl⟩
        | none =>
          simp only [hs, Option.isSome_none, Bool.false_eq_true, if_false] at hR ⊢
          obtain ⟨⟨v', _, X'⟩, hv', u, hu, rfl, rfl, hX, _⟩ :=
            (passStep_value h hR.snd).ref (step_ref h.names _ _) _ hv
          refine ⟨u, (if counts Γ'.names (step Γ.names (passStep Γ.names base
            (k + (stepsTemps Γ.names x es).length) e)) && solid w.right X' then fuse X' else X'), hu, rfl, ?_, ?_⟩
          · simp only [runList_single, here, Objects.run, Objects.discard_run hv', Option.bind_eq_bind,
              Option.bind_some, Option.pure_def]
          · split
            · exact hX.fused
            · exact hX
      -- the others
      obtain ⟨⟨o', _, Y'⟩, hp', u₂, hu₂, h₁, rfl, hY, ho'⟩ := passDos_sim x es u (h.mono hu.toExt)
        (hR.fst.later h hu (Sites.apart h (.inr (Nat.le_refl _)))) (.normal, _, Y) (by rw [hq]; rfl)
      cases ho'
      refine ⟨(.normal, u₂.right, X' ++ Y'), ?_, u₂,
        hu.then hu₂ snd_sites fst_sites (by marks) (by marks), h₁, rfl, (hX.ext hu₂.toExt).append hY,
        .normal⟩
      rw [passDos, runList_append]
      refine Option.bind_eq_some_iff.mpr ⟨_, hrun, ?_⟩
      simp only [andThen, after, hp', Option.bind_eq_bind, Option.bind_some, Option.pure_def]

theorem passDecl_sim (h : CtxT w Γ Γ') {d : C.decl} {l : C.location}
    (hR : Ready w Γ' base k (stmtTemps Γ.names (.mk (.Sdecl d) l))) :
    SimT no (Sites Γ' base k (stmtTemps Γ.names (.mk (.Sdecl d) l)).length) w FlowRel
      (run Γ R n w.left (.mk (.Sdecl d) l))
      (Objects.runList Γ' R n' w.right (passDecl Γ.names base k d)) := by
  simp only [run]
  rcases d with ⟨s, id, ty, i⟩
  unfold declare passDecl
  by_cases ha : automatic s = true
  · have g : ∀ {α : Type} (k : PUnit → Option α), (guard (automatic s = true) >>= k) = k ⟨⟩ := by
      intro α k; unfold guard; rw [if_pos ha]; rfl
    simp only [ha, ↓reduceIte]
    cases i with
    | none =>
      simp only [g]
      cases hs : Γ.slots.lookup id.stamp with
      | none => exact .none
      | some s =>
        obtain ⟨u, hu, hl, hr⟩ := renew_sim (h.room _ _ hs)
        simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, Objects.runList]
        rw [hl, hr]
        exact SimT.done (.of hu) .nil .normal
    | some i =>
      simp only [g]
      cases hs : steps Γ.names true (.mk (.EVar id) ty) i with
      | none => exact .none
      | some es =>
        simp only [stmtTemps, hs] at hR ⊢
        have key := passDos_sim (R := R) (n' := n') id.stamp es w h hR
        simp only [Option.bind_eq_bind, Option.bind_some]
        by_cases hes : (es.all fun e => !counts Γ.names e) = true
        · have g' : ∀ {α : Type} (k : PUnit → Option α),
              (guard ((es.all fun e => !counts Γ.names e) = true) : Option PUnit).bind k = k ⟨⟩ := by
            intro α k; unfold guard; rw [if_pos hes]; rfl
          simp only [g']
          cases hp : perform Γ es w.left with
          | none => exact .none
          | some r => rw [hp] at key; exact key
        · have g' : ∀ {α : Type} (k : PUnit → Option α),
              (guard ((es.all fun e => !counts Γ.names e) = true) : Option PUnit).bind k = none := by
            intro α k; unfold guard; rw [if_neg hes]; rfl
          simp only [g', Option.bind_none]
          exact .none
  · have g : ∀ {α : Type} (k : PUnit → Option α), (guard (automatic s = true) >>= k) = none := by
      intro α k; unfold guard; rw [if_neg ha]; rfl
    cases i <;> simp only [g] <;> exact .none

theorem skip_simT : NextE E w Same (fun m => some ((), m, [])) (fun m => some ((), m, [])) :=
  fun _ _ => SimT.done .refl .nil rfl

theorem slots_rooms (h : CtxT w Γ Γ') : ∀ {ds : List (C.ident × C.typ)} {bs},
    (ds.mapM fun d => Γ.slots.lookup d.1.stamp) = some bs → ∀ s ∈ bs, Room w s := by
  intro ds bs hm s hs
  obtain ⟨d, _, hd⟩ := mapM_some hm s hs
  exact h.room _ _ hd

/-! ## Statements -/

theorem head_simT (h : CtxT w Γ Γ') {a : C.exp} (hR : Ready w Γ' base k (temps Γ.names a))
    (hE : ∀ b, Sites Γ' base k (temps Γ.names a).length b → E b) :
    NextE E w Same (fun m => confine (test Γ m a))
      (fun m => Objects.test Γ' m (passFull Γ.names base k a)) := fun _ hu =>
  confine_simT ((test_simT (h.mono (.of hu)) (hR.le h hu)).weaken no_sub fun _ h => h)
    (Sites.valid (h.mono (.of hu))) hE fun _ _ _ _ _ h => h

theorem next_simT (h : CtxT w Γ Γ') {j : C.stmt} (hR : Ready w Γ' base k (stmtTemps Γ.names j))
    (hE : ∀ b, Sites Γ' base k (stmtTemps Γ.names j).length b → E b) :
    NextE E w Same (fun m => confine (action Γ m j))
      (fun m => Objects.action Γ' m (passAction Γ.names base k j)) := fun _ hu =>
  confine_simT ((action_simT (h.mono (.of hu)) (hR.le h hu)).weaken no_sub fun _ h => h)
    (Sites.valid (h.mono (.of hu))) hE fun _ _ _ _ _ h => h

mutual
/-- The normal form does what the tree does, with any larger budget. -/
theorem run_pass (hn : n ≤ n') : ∀ s k, ∀ w : World, CtxT w Γ Γ' →
    Ready w Γ' base k (stmtTemps Γ.names s) →
    (∀ b, Sites Γ' base k (stmtTemps Γ.names s).length b → E b) →
    SimT E (Sites Γ' base k (stmtTemps Γ.names s).length) w FlowRel (run Γ R n w.left s)
      (Objects.runList Γ' R n' w.right (passStmt Γ.names base k s))
  | .mk .Sskip _, k, w, h, _, _ => by
      simp only [run, passStmt, Objects.runList]; exact SimT.done .refl .nil .normal
  | .mk .Sbreak _, k, w, h, _, _ => by
      simp only [run, passStmt, runList_single, here, Objects.run]; exact SimT.done .refl .nil .broken
  | .mk .Scontinue _, k, w, h, _, _ => by
      simp only [run, passStmt, runList_single, here, Objects.run]; exact SimT.done .refl .nil .continued
  | .mk (.Sgoto l) _, k, w, h, _, _ => by
      simp only [run, passStmt, runList_single, here, Objects.run]; exact SimT.done .refl .nil (.jumped l)
  | .mk (.Sasm _ _ _ _ _) _, _, _, _, _, _ => by simp only [run]; exact .none
  | .mk (.Sreturn none) _, k, w, h, _, _ => by
      simp only [run, passStmt, runList_single, here, Objects.run]
      exact guard_fits (p := R == .Tvoid) (fun h => h) fun _ =>
        SimT.done .refl .nil (.returned (.val_inject_undef _))
  | .mk (.Sreturn (some e)) _, k, w, h, hR, hE => by
      simp only [stmtTemps] at hR ⊢
      simp only [run, passStmt, runList_single, here, Objects.run]
      refine (valueAt_simT h hR R).bind ?_
      rintro ⟨v, _, X⟩ ⟨v', _, X'⟩ ⟨u, hu, rfl, rfl, hX, hv⟩
      exact SimT.done hu (hX.mono no_sub fun h => h) (.returned hv)
  | .mk (.Sdo e) _, k, w, h, hR, hE => by
      simp only [stmtTemps] at hR ⊢
      simp only [run, passStmt, passDo, runList_single, here, Objects.run]
      refine (discard_simT h.names.symm (fun hc => passDo_counts hc base k)
        ((effect_value h hR).ref (full_value h.names _ _))).bind ?_
      rintro ⟨v, _, X⟩ ⟨v', _, X'⟩ ⟨u, hu, rfl, rfl, hX, _⟩
      exact SimT.done hu (hX.mono no_sub fun h => h) .normal
  | .mk (.Sdecl d) _, k, w, h, hR, _ => by
      simp only [passStmt]
      exact (passDecl_sim h hR).weaken no_sub fun _ h => h
  | .mk (.Slabeled l s) _, k, w, h, hR, hE => by
      simp only [stmtTemps] at hR hE ⊢
      simp only [run, passStmt, runList_label]
      exact run_pass hn s k w h hR hE
  | .mk (.Sseq a b) _, k, w, h, hR, hE => by
      simp only [stmtTemps] at hR hE ⊢
      simp only [run, passStmt, runList_append]
      exact (run_pass hn a _ w h hR.snd fun b hb => hE b (snd_sites b hb)).bind fun _ _ ho =>
        andThen_simT ho (fun u X hu => run_pass hn b _ u (h.mono hu.toExt)
          (hR.fst.later h hu (Sites.apart h (.inr (Nat.le_refl _)))) fun b hb => hE b (fst_sites b hb))
          snd_sites fst_sites
  | .mk (.Sif a s t) _, k, w, h, hR, hE => by
      simp only [stmtTemps] at hR hE ⊢
      simp only [run, passStmt, runList_single, here, Objects.run, run_pass_block]
      refine (test_simT h hR.snd.snd).bind ?_
      rintro ⟨b, _, X⟩ ⟨_, _, X'⟩ ⟨u, hu, rfl, rfl, hX, rfl⟩
      have hX := hX.mono (S := E) no_sub fun h => h
      cases b
      · exact after_simT hu (fun b hb => snd_sites b (snd_sites b hb)) fst_sites hX (run_pass hn t _ u (h.mono hu.toExt)
          (hR.fst.later h hu (Sites.apart h (.inr (by omega)))) fun b hb => hE b (fst_sites b hb))
      · exact after_simT hu (fun b hb => snd_sites b (snd_sites b hb)) (fun b hb => snd_sites b (fst_sites b hb)) hX
          (run_pass hn s _ u (h.mono hu.toExt)
            (hR.snd.fst.later h hu (Sites.apart h (.inr (Nat.le_refl _))))
            fun b hb => hE b (snd_sites b (fst_sites b hb)))
  | .mk (.Swhile a b) _, k, w, h, hR, hE => by
      simp only [stmtTemps] at hR hE ⊢
      simp only [run, passStmt, runList_single, here, Objects.run, run_pass_block]
      exact SimT.widen (loop_simT (head_simT h hR.snd fun b hb => hE b (snd_sites b hb))
        (body_pass hn b k w h hR.fst fun b hb => hE b (fst_sites b hb)) skip_simT hn w w.le_refl)
  | .mk (.Sdowhile b a) _, k, w, h, hR, hE => by
      simp only [stmtTemps] at hR hE ⊢
      simp only [run, passStmt, runList_single, here, Objects.run, run_pass_block]
      have hb := body_pass hn b _ w h hR.snd fun b hb => hE b (snd_sites b hb)
      exact SimT.widen ((hb w w.le_refl).bind fun _ _ ho => again_simT ho
        (loop_simT (head_simT h hR.fst fun b hb => hE b (fst_sites b hb)) hb skip_simT hn))
  | .mk (.Sfor i a j b) _, k, w, h, hR, hE => by
      simp only [stmtTemps] at hR hE ⊢
      simp only [run, passStmt, runList_single, here, Objects.run, run_pass_block]
      refine (action_simT h hR.snd.snd.snd).bind ?_
      rintro ⟨_, _, X⟩ ⟨_, _, X'⟩ ⟨u, hu, rfl, rfl, hX, _⟩
      have h' := h.mono hu.toExt
      have hb := hR.fst.later h hu (Sites.apart h (.inr (by omega)))
      have hj := hR.snd.fst.later h hu (Sites.apart h (.inr (by omega)))
      have ha := hR.snd.snd.fst.later h hu (Sites.apart h (.inr (by omega)))
      exact after_simT hu (fun b hb => snd_sites b (snd_sites b (snd_sites b hb))) (T := no) no_sub
        (hX.mono no_sub fun h => h)
        (loop_simT (head_simT h' ha fun b hb => hE b (snd_sites b (snd_sites b (fst_sites b hb))))
          (body_pass hn b k u h' hb fun b hb => hE b (fst_sites b hb))
          (next_simT h' hj fun b hb => hE b (snd_sites b (fst_sites b hb))) hn u u.le_refl)
  | .mk (.Sswitch e b) _, k, w, h, hR, hE => by
      simp only [stmtTemps] at hR hE ⊢
      simp only [run, passStmt, runList_single, here, Objects.run, select_pass, Ctx.type, ← h.names,
        passFull_same]
      refine (value_simT h hR.snd).bind ?_
      rintro ⟨v, _, X⟩ ⟨v', _, X'⟩ ⟨u, hu, rfl, rfl, hX, hv⟩
      have hX := hX.mono (S := E) no_sub fun h => h
      refine Fits.step fun t _ => ?_
      refine Fits.keep (selector_rel hv t) fun wz => ?_
      rcases wz with ⟨wide, z⟩
      dsimp only
      cases ht : select wide z b with
      | none => exact SimT.done (hu.weaken snd_sites (.refl _)) hX .normal
      | some t =>
        simp only [resume_pass_block]
        exact after_simT hu snd_sites fst_sites hX ((resume_pass hn b t k (select_holds ht) u
          (h.mono hu.toExt) (hR.fst.later h hu (Sites.apart h (.inr (Nat.le_refl _))))
          fun b hb => hE b (fst_sites b hb)).map fun _ _ => switched_laterT)
  | .mk (.Sblock ss) _, k, w, h, hR, hE => by
      simp only [stmtTemps] at hR hE ⊢
      simp only [run, passStmt]
      intro o ho
      obtain ⟨bs, hbs, ho⟩ := Option.bind_eq_some_iff.mp ho
      obtain ⟨u, hu, hl, hr⟩ := enter_sim (slots_rooms h hbs)
      rw [hl] at ho
      obtain ⟨p, hp, ho⟩ := Option.bind_eq_some_iff.mp ho
      obtain ⟨p', hp', hr'⟩ := SimT.first hu
        (runList_pass hn ss k u (h.mono (.of hu)) (hR.le h hu) hE) p hp
      obtain ⟨q, hq, hr''⟩ := leave_simT _ ss hr' o ho
      cases hq
      exact ⟨p', by rw [hr]; exact hp', hr''⟩

/-- One execution of a loop body. -/
theorem body_pass (hn : n ≤ n') : ∀ s k, ∀ w : World, CtxT w Γ Γ' →
    Ready w Γ' base k (stmtTemps Γ.names s) →
    (∀ b, Sites Γ' base k (stmtTemps Γ.names s).length b → E b) →
    NextE E w FlowRel (fun m => enclose (run Γ R n m s))
      (fun m => Objects.runList Γ' R n' m (passStmt Γ.names base k s))
  | s, k, _, h, hR, hE => fun u hu =>
      enclose_simT (run_pass hn s k u (h.mono (.of hu)) (hR.le h hu) hE)
        (Sites.valid (h.mono (.of hu))) hE

theorem runList_pass (hn : n ≤ n') : ∀ ss k, ∀ w : World, CtxT w Γ Γ' →
    Ready w Γ' base k (listTemps Γ.names ss) →
    (∀ b, Sites Γ' base k (listTemps Γ.names ss).length b → E b) →
    SimT E (Sites Γ' base k (listTemps Γ.names ss).length) w FlowRel (runList Γ R n w.left ss)
      (Objects.runList Γ' R n' w.right (passStmts Γ.names base k ss))
  | [], k, w, h, _, _ => by
      simp only [runList, passStmts, Objects.runList]; exact SimT.done .refl .nil .normal
  | s :: ss, k, w, h, hR, hE => by
      simp only [listTemps] at hR hE ⊢
      simp only [runList, passStmts, runList_append]
      exact (run_pass hn s _ w h hR.snd fun b hb => hE b (snd_sites b hb)).bind fun _ _ ho =>
        andThen_simT ho (fun u X hu => runList_pass hn ss _ u (h.mono hu.toExt)
          (hR.fst.later h hu (Sites.apart h (.inr (Nat.le_refl _)))) fun b hb => hE b (fst_sites b hb))
          snd_sites fst_sites

theorem resume_pass (hn : n ≤ n') : ∀ s t k, holds t s → ∀ w : World, CtxT w Γ Γ' →
    Ready w Γ' base k (stmtTemps Γ.names s) →
    (∀ b, Sites Γ' base k (stmtTemps Γ.names s).length b → E b) →
    SimT E (Sites Γ' base k (stmtTemps Γ.names s).length) w FlowRel (resume Γ R n t w.left s)
      (Objects.resumeList Γ' R n' t w.right (passStmt Γ.names base k s))
  | .mk .Sskip _, _, _, _, _, _, _, _ | .mk (.Sdo _) _, _, _, _, _, _, _, _
  | .mk .Sbreak _, _, _, _, _, _, _, _ | .mk .Scontinue _, _, _, _, _, _, _, _
  | .mk (.Sgoto _) _, _, _, _, _, _, _, _ | .mk (.Sreturn (some _)) _, _, _, _, _, _, _, _
  | .mk (.Sreturn none) _, _, _, _, _, _, _, _ | .mk (.Sasm _ _ _ _ _) _, _, _, _, _, _, _, _
  | .mk (.Sdecl _) _, _, _, _, _, _, _, _ => by simp only [resume]; exact .none
  | .mk (.Slabeled l s) _, t, k, ht, w, h, hR, hE => by
      simp only [stmtTemps] at hR hE ⊢
      simp only [holds] at ht
      simp only [resume, passStmt, resumeList_label]
      split
      · exact run_pass hn s k w h hR hE
      · rename_i hl; exact resume_pass hn s t k (by simpa [hl] using ht) w h hR hE
  | .mk (.Sseq a b) _, t, k, ht, w, h, hR, hE => by
      simp only [stmtTemps] at hR hE ⊢
      simp only [holds] at ht
      simp only [resume, passStmt, resumeList_append, passStmt_holds]
      split
      · rename_i ha
        exact (resume_pass hn a t _ ha w h hR.snd fun b hb => hE b (snd_sites b hb)).bind fun _ _ ho =>
          andThen_simT ho (fun u X hu => run_pass hn b _ u (h.mono hu.toExt)
            (hR.fst.later h hu (Sites.apart h (.inr (Nat.le_refl _)))) fun b hb => hE b (fst_sites b hb))
            snd_sites fst_sites
      · rename_i ha
        exact (resume_pass hn b t _ (by simpa [ha] using ht) w h hR.fst
          fun b hb => hE b (fst_sites b hb)).weaken (fun _ h => h) fst_sites
  | .mk (.Sif _ a b) _, t, k, ht, w, h, hR, hE => by
      simp only [stmtTemps] at hR hE ⊢
      simp only [holds] at ht
      simp only [passStmt]
      rw [resumeList_single _ _ _ (by simpa only [here, holds, holds_asBlock, passStmt_holds] using ht)]
      simp only [resume, here, Objects.resume, resume_pass_block, holds_asBlock, passStmt_holds]
      split
      · rename_i ha
        exact (resume_pass hn a t _ ha w h hR.snd.fst
          fun b hb => hE b (snd_sites b (fst_sites b hb))).weaken (fun _ h => h)
            fun b hb => snd_sites b (fst_sites b hb)
      · rename_i ha
        exact (resume_pass hn b t _ (by simpa [ha] using ht) w h hR.fst
          fun b hb => hE b (fst_sites b hb)).weaken (fun _ h => h) fst_sites
  | .mk (.Swhile a b) _, t, k, ht, w, h, hR, hE => by
      simp only [stmtTemps] at hR hE ⊢
      simp only [holds] at ht
      simp only [passStmt]
      rw [resumeList_single _ _ _ (by simpa only [here, holds, holds_asBlock, passStmt_holds] using ht)]
      simp only [resume, here, Objects.resume, resume_pass_block, run_pass_block]
      exact SimT.widen ((enclose_simT (resume_pass hn b t _ ht w h hR.fst fun b hb => hE b (fst_sites b hb))
        (Sites.valid h) fun b hb => hE b (fst_sites b hb)).bind fun _ _ ho => again_simT ho
          (loop_simT (head_simT h hR.snd fun b hb => hE b (snd_sites b hb))
            (body_pass hn b k w h hR.fst fun b hb => hE b (fst_sites b hb)) skip_simT hn))
  | .mk (.Sdowhile b a) _, t, k, ht, w, h, hR, hE => by
      simp only [stmtTemps] at hR hE ⊢
      simp only [holds] at ht
      simp only [passStmt]
      rw [resumeList_single _ _ _ (by simpa only [here, holds, holds_asBlock, passStmt_holds] using ht)]
      simp only [resume, here, Objects.resume, resume_pass_block, run_pass_block]
      exact SimT.widen ((enclose_simT (resume_pass hn b t _ ht w h hR.snd fun b hb => hE b (snd_sites b hb))
        (Sites.valid h) fun b hb => hE b (snd_sites b hb)).bind fun _ _ ho => again_simT ho
          (loop_simT (head_simT h hR.fst fun b hb => hE b (fst_sites b hb))
            (body_pass hn b _ w h hR.snd fun b hb => hE b (snd_sites b hb)) skip_simT hn))
  | .mk (.Sfor _ a j b) _, t, k, ht, w, h, hR, hE => by
      simp only [stmtTemps] at hR hE ⊢
      simp only [holds] at ht
      simp only [passStmt]
      rw [resumeList_single _ _ _ (by simpa only [here, holds, holds_asBlock, passStmt_holds] using ht)]
      simp only [resume, here, Objects.resume, resume_pass_block, run_pass_block]
      have hj := next_simT h hR.snd.fst fun b hb => hE b (snd_sites b (fst_sites b hb))
      refine SimT.widen ((enclose_simT (resume_pass hn b t _ ht w h hR.fst fun b hb => hE b (fst_sites b hb))
        (Sites.valid h) fun b hb => hE b (fst_sites b hb)).bind fun _ _ ho => again_simT ho
          fun u hu => ?_)
      refine (hj u hu).bind ?_
      rintro ⟨_, _, X⟩ ⟨_, _, X'⟩ ⟨v, hv, rfl, rfl, hX, _⟩
      exact after_simT hv (fun _ h => h) (fun _ h => h) hX
        (loop_simT (head_simT h hR.snd.snd.fst fun b hb => hE b (snd_sites b (snd_sites b (fst_sites b hb))))
          (body_pass hn b k w h hR.fst fun b hb => hE b (fst_sites b hb)) hj hn v (w.le_trans hu hv.le))
  | .mk (.Sswitch _ b) _, t, k, ht, w, h, hR, hE => by
      simp only [stmtTemps] at hR hE ⊢
      simp only [passStmt]
      rw [resumeList_single _ _ _ (by simpa only [here, holds, holds_asBlock, passStmt_holds] using ht)]
      simp only [holds, Bool.and_eq_true] at ht
      simp only [resume, here, Objects.resume, resume_pass_block, ht.1, if_true]
      exact SimT.weaken ((resume_pass hn b t _ ht.2 w h hR.fst fun b hb => hE b (fst_sites b hb)).map
        fun _ _ => switched_laterT) (fun _ h => h) fst_sites
  | .mk (.Sblock ss) _, t, k, ht, w, h, hR, hE => by
      simp only [stmtTemps] at hR hE ⊢
      simp only [holds] at ht
      simp only [resume, passStmt]
      intro o ho
      obtain ⟨bs, hbs, ho⟩ := Option.bind_eq_some_iff.mp ho
      obtain ⟨u, hu, hl, hr⟩ := join_sim (slots_rooms h hbs)
      rw [hl] at ho
      obtain ⟨p, hp, ho⟩ := Option.bind_eq_some_iff.mp ho
      obtain ⟨p', hp', hr'⟩ := SimT.first hu
        (resumeList_pass hn ss t k ht u (h.mono (.of hu)) (hR.le h hu) hE) p hp
      obtain ⟨q, hq, hr''⟩ := leave_simT _ ss hr' o ho
      cases hq
      exact ⟨p', by rw [hr]; exact hp', hr''⟩

theorem resumeList_pass (hn : n ≤ n') : ∀ ss t k, holdsList t ss → ∀ w : World, CtxT w Γ Γ' →
    Ready w Γ' base k (listTemps Γ.names ss) →
    (∀ b, Sites Γ' base k (listTemps Γ.names ss).length b → E b) →
    SimT E (Sites Γ' base k (listTemps Γ.names ss).length) w FlowRel (resumeList Γ R n t w.left ss)
      (Objects.resumeList Γ' R n' t w.right (passStmts Γ.names base k ss))
  | [], _, _, _, _, _, _, _ => by simp only [resumeList]; exact .none
  | s :: ss, t, k, ht, w, h, hR, hE => by
      simp only [listTemps] at hR hE ⊢
      simp only [holdsList] at ht
      simp only [resumeList, passStmts, resumeList_append, passStmt_holds]
      split
      · rename_i ha
        exact (resume_pass hn s t _ ha w h hR.snd fun b hb => hE b (snd_sites b hb)).bind fun _ _ ho =>
          andThen_simT ho (fun u X hu => runList_pass hn ss _ u (h.mono hu.toExt)
            (hR.fst.later h hu (Sites.apart h (.inr (Nat.le_refl _)))) fun b hb => hE b (fst_sites b hb))
            snd_sites fst_sites
      · rename_i ha
        exact (resumeList_pass hn ss t _ (by simpa [ha] using ht) w h hR.fst
          fun b hb => hE b (fst_sites b hb)).weaken (fun _ h => h) fst_sites
end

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
  | [], _, _ => by simp only [resumeList]
  | s :: ss, h, m => by
      simp only [holdsList, Bool.or_eq_false_iff] at h
      simp only [resumeList, h.1]
      exact resumeList_none t ss h.2 m
end

end LCC.Cparser.CSemantics.Objects.Temp
