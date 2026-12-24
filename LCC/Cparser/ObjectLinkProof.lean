/-
  Units with external functions: a run does not depend on the budget, and
  the passes keep the value of main and the events. The model of the
  external functions must treat related memories alike (`Natural`).
-/
import LCC.Cparser.ObjectTransform

namespace LCC.Cparser.CSemantics.Objects
open Mem (Renaming perm valid_block)
open Scalars (Fits)

/-- A model gives related results in related memories. Compare
    `ec_mem_inject` in `ExtcallProperties`. -/
def Model.Natural (X : Model) : Prop := ∀ name sg (w : World) vs vs', ListRel w vs vs' →
  Sim w World.rel (X name sg vs w.left) (X name sg vs' w.right)

theorem Model.Natural.none : Model.none.Natural := fun _ _ _ _ _ _ => .none

/-! ## Calls -/

def Callee.lower (N : Names) : Callee → Callee
  | .defined f => .defined (Objects.lower N f)
  | .external name t => .external name t

/-- The functions of the unit on the left are lowered on the right. -/
def CalleeRel (N : Names) (w : World) (code code' : Block → Option Callee) : Prop :=
  ∀ b c, code b = some c → ∃ b', w.maps b b' ∧ code' b' = some (c.lower N)

variable {X : Model} {N N' : Names} {Λ Λ' : Layout} {w : World}

theorem callWith_sim (hX : X.Natural) {code code' : Block → Option Callee}
    (hc : CalleeRel N w code code') (hΛ : LayoutRel w Λ Λ') : ∀ {n n' : Nat}, n ≤ n' →
      OracleRel w (callWith X N Λ code n) (callWith X N Λ' code' n')
  | 0, _, _ => fun _ _ _ _ _ _ _ _ _ => .none
  | _+1, 0, h => by omega
  | n+1, n'+1, h => by
      intro u hu b b' hb t vs vs' hvs
      have hn := Nat.le_of_succ_le_succ h
      simp only [callWith]
      intro r hr
      obtain ⟨c, hc', hr⟩ := Option.bind_eq_some_iff.mp hr
      obtain ⟨b₂, hb₂, hf'⟩ := hc b c hc'
      have := hb.symm.trans (hb₂.mono hu)
      cases this
      rw [hf']
      cases c with
      | defined f =>
        exact guard_fits (fun h => h)
          (fun _ => runFun_sim ((callWith_sim hX hc hΛ hn).mono hu) (hΛ.mono hu) hn hvs) r hr
      | external name v =>
        refine guard_fits (fun h => h) (fun _ => ?_) r hr
        cases t <;> first | exact .none | exact hX _ _ _ _ _ hvs

/-! ## One run -/

theorem lookup_mem {β} : ∀ {gs : List Block} {os : List β} {b : Block} {o : β},
    (gs.zip os).lookup b = some o → b ∈ gs
  | [], _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | c :: gs, o :: os, b, _, h => by
      simp only [List.zip_cons_cons, List.lookup_cons] at h
      split at h
      · rename_i hc; rw [beq_iff_eq] at hc; simp [hc]
      · exact List.mem_cons_of_mem _ (lookup_mem h)

theorem calleeAt_mem {gs : List Block} {os : List Object} {b : Block} {c : Callee}
    (h : calleeAt (gs.zip os) b = some c) : b ∈ gs := by
  unfold calleeAt at h
  split at h
  · rename_i ho; exact lookup_mem ho
  · rename_i ho; exact lookup_mem ho
  · contradiction

/-- The functions of a unit in their lowered form. -/
def Linked.lowered (I : Linked) : Linked :=
  { I with code := fun b => (I.code b).map (Callee.lower I.names) }

theorem link_start {p : C.program} {I : Linked} (h : link p N = some I) :
    ∃ w : World, w.left = I.mem ∧ w.right = I.mem ∧ LayoutRel w I.layout I.layout ∧
      CalleeRel I.names w I.code I.lowered.code := by
  simp only [link] at h
  obtain ⟨N', _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨os, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨gs, Λ, m⟩, hp, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  obtain ⟨bs, ⟨w, hl, hr, hb⟩, hg, hs, hc⟩ := place_steady hp
  refine ⟨w, hl, hr, layout_self (fun i b h => hb b (hs i b h)) (fun c b h => hb b (hc c b h)),
    fun b f hf => ⟨b, hb b (hg b (calleeAt_mem hf)), ?_⟩⟩
  change Option.map _ (calleeAt _ b) = _
  rw [show calleeAt _ b = some f from hf]; rfl

theorem runLinkedMain_iff {n : Nat} {I : Linked} {f : C.fundef} {r : Int32} {t : Trace} :
    runLinkedMain X n I f = some (r, t) ↔
      ∃ m L, runFun I.names I.layout (callWith X I.names I.layout I.code n) n f [] I.mem =
        some (.Vint r, m, L) ∧ events L = t := by
  unfold runLinkedMain
  constructor
  · intro h
    obtain ⟨⟨v, m, L⟩, h₁, hr⟩ := Option.bind_eq_some_iff.mp h
    cases v <;> cases hr
    exact ⟨m, L, h₁, rfl⟩
  · rintro ⟨m, L, h, rfl⟩
    rw [h]; rfl

/-- A lowered unit has the results of the unit, at any larger budget. -/
theorem runLinkedMain_lowered (hX : X.Natural) {p : C.program} {I : Linked} (hI : link p N = some I)
    {n n' : Nat} (hn : n ≤ n') {f : C.fundef} {r : Int32} {t : Trace}
    (h : runLinkedMain X n I f = some (r, t)) :
    runLinkedMain X n' I.lowered (lower I.names f) = some (r, t) := by
  obtain ⟨m, L, h₁, rfl⟩ := runLinkedMain_iff.mp h
  obtain ⟨w, hl, hr, hΛ, hc⟩ := link_start hI
  obtain ⟨⟨v, m', L'⟩, h', u, _, _, _, hL, hv⟩ :=
    runFun_sim (N := I.names) (callWith_sim hX hc hΛ hn) hΛ hn (vs := []) (vs' := []) .nil _ (hl ▸ h₁)
  rw [hr] at h'
  cases hv
  exact runLinkedMain_iff.mpr ⟨m', L', h', hL.events⟩

theorem runLinked_iff {n : Nat} {p : C.program} {r : Int32 × Trace} :
    runLinked X n p N = some r ↔
      ∃ I f, link p N = some I ∧ mains p = [f] ∧ runLinkedMain X n I f = some r := by
  unfold runLinked
  constructor
  · intro h
    obtain ⟨I, hI, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · rename_i f hf; exact ⟨I, f, hI, hf, h⟩
    · contradiction
  · rintro ⟨I, f, hI, hf, h⟩
    rw [hI, hf]; exact h

/-- Two runs of a unit have the same result and events, whatever their
    budgets. -/
theorem runLinked_unique (hX : X.Natural) {n n' : Nat} {p : C.program} {r r' : Int32 × Trace}
    (h : runLinked X n p N = some r) (h' : runLinked X n' p N = some r') : r = r' := by
  obtain ⟨I, f, hI, hf, h⟩ := runLinked_iff.mp h
  obtain ⟨I', f', hI', hf', h'⟩ := runLinked_iff.mp h'
  rw [hI] at hI'; cases hI'
  rw [hf] at hf'; cases hf'
  have h := runLinkedMain_lowered hX hI (Nat.le_max_left n n') h
  have h' := runLinkedMain_lowered hX hI (Nat.le_max_right n n') h'
  rw [h] at h'
  exact Option.some.inj h'

theorem Behaves.unique (hX : X.Natural) {p : C.program} {t t' : Trace} {r r' : Int32}
    (h : Behaves X p t r N) (h' : Behaves X p t' r' N) : t = t' ∧ r = r' := by
  obtain ⟨_, h⟩ := h
  obtain ⟨_, h'⟩ := h'
  cases runLinked_unique hX h h'
  exact ⟨rfl, rfl⟩

/-! ## The passes -/

theorem validateObjects_append : ∀ {as bs xs ys : List Object}, validateObjects N N' as bs →
    validateObjects N N' xs ys → validateObjects N N' (as ++ xs) (bs ++ ys)
  | [], [], _, _, _, k => k
  | a :: as, b :: bs, _, _, h, k => by
      simp only [validateObjects, Bool.and_eq_true] at h
      simp only [List.cons_append, validateObjects, Bool.and_eq_true]
      exact ⟨h.1, validateObjects_append h.2 k⟩
  | [], _ :: _, _, _, h, _ | _ :: _, [], _, _, h, _ => by simp [validateObjects] at h

/-- Corresponding blocks hold corresponding functions. -/
inductive CalleeSame (N N' : Names) : Option Callee → Option Callee → Prop where
  | none : CalleeSame N N' none none
  | defined {f g} : validateFun N N' f g → CalleeSame N N' (some (.defined f)) (some (.defined g))
  | external {name t u} : N'.type u = N.type t →
      CalleeSame N N' (some (.external name t)) (some (.external name u))

theorem calleeAt_same {as bs : List Object} (h : validateObjects N N' as bs) (b : Block) :
    ∀ gs : List Block, CalleeSame N N' (calleeAt (gs.zip as) b) (calleeAt (gs.zip bs) b) := by
  fun_induction validateObjects N N' as bs with
  | case1 => intro gs; simp only [List.zip_nil_right, calleeAt, List.lookup_nil]; exact .none
  | case2 x xs y ys ih =>
    simp only [Bool.and_eq_true] at h
    intro gs
    cases gs with
    | nil => simp only [List.zip_nil_left, calleeAt, List.lookup_nil]; exact .none
    | cons c gs =>
      simp only [List.zip_cons_cons, calleeAt, List.lookup_cons]
      cases hc : b == c
      · exact ih h.2 gs
      · cases x <;> cases y <;>
          simp only [validateObject, Bool.and_eq_true, Bool.false_eq_true, false_and, beq_iff_eq] at h
        · exact .defined h.1.2
        · exact .none
        · dsimp only; rw [h.1.1.2]; exact .external (sameType_eq h.1.2)
  | case3 => contradiction

theorem callWith_same (hK : N'.toComposites = N.toComposites) {code code' : Block → Option Callee}
    (hc : ∀ b, CalleeSame N N' (code b) (code' b)) (n : Nat) :
    callWith X N' Λ code' n = callWith X N Λ (fun b => (code b).map (Callee.lower N)) n := by
  induction n with
  | zero => funext b t vs m; simp only [callWith]
  | succ n ih =>
    funext b t vs m
    simp only [callWith]
    have := hc b
    revert this
    generalize code b = c
    generalize code' b = c'
    intro hc
    cases hc with
    | none => simp only [Option.map_none, Option.bind_eq_bind, Option.bind_none]
    | @defined f g h =>
      change (guard (funType N' g == some t) : Option Unit).bind (fun _ => runFun N' Λ _ n g vs m) =
        (guard (funType N (lower N f) == some t) : Option Unit).bind fun _ =>
          runFun N Λ _ n (lower N f) vs m
      rw [validateFun_type h, lower_type, ih, validateFun_run hK h]
    | external h =>
      simp only [Option.bind_eq_bind, Option.bind_some, Option.map_some, Callee.lower]
      rw [h]

/-- A defined run before the passes is the run after them: the same value
    and the same events, at the same or any larger budget. -/
theorem validate_runLinked (hX : X.Natural) {p q : C.program} {N₀ : Names} (hc : validate p q N₀)
    {n n' : Nat} (hn : n ≤ n') {r : Int32 × Trace} (h : runLinked X n p N₀ = some r) :
    runLinked X n' q N₀ = some r := by
  unfold validate at hc
  split at hc
  · rename_i N N' as bs hp hq ha hb
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨⟨⟨⟨hd, ho⟩, he⟩, hl⟩, hm⟩ := hc
    have hK := names_same hp hq hd
    have ho := validateObjects_append ho he
    have none : ∀ (p : C.program) (os : List Object),
        (externals p os).flatMap objectLiterals = [] := by
      intro p os
      have (us ss : List Nat) : (imported us ss p).flatMap objectLiterals = [] := by
        fun_induction imported us ss p <;> simp_all [objectLiterals]
      simp only [externals, List.flatMap_append, this, List.nil_append]
      simp only [List.flatMap_eq_nil_iff, builtins, List.mem_filterMap, Option.map_eq_some_iff]
      rintro _ ⟨_, _, _, _, rfl⟩
      rfl
    have hl : ((as ++ externals p as).flatMap objectLiterals).eraseDups =
        ((bs ++ externals q bs).flatMap objectLiterals).eraseDups := by
      simp only [List.flatMap_append, none, List.append_nil, hl]
    obtain ⟨I, f, hI, hf, h⟩ := runLinked_iff.mp h
    have hI₀ := hI
    simp only [link, hp, ha, Option.bind_eq_bind, Option.bind_some] at hI
    obtain ⟨⟨gs, Λ, m⟩, hpl, hI⟩ := Option.bind_eq_some_iff.mp hI
    cases hI
    split at hm
    · rename_i f' g hf' hg
      rw [hf] at hf'; cases hf'
      refine runLinked_iff.mpr ⟨⟨N', Λ, calleeAt (gs.zip (bs ++ externals q bs)), m⟩, g, ?_, hg, ?_⟩
      · simp only [link, hq, hb, Option.bind_eq_bind, Option.bind_some, place_same hK ho hl, hpl]
        rfl
      obtain ⟨r, t⟩ := r
      obtain ⟨m, L, h, ht⟩ := runLinkedMain_iff.mp (runLinkedMain_lowered hX hI₀ hn h)
      refine runLinkedMain_iff.mpr ⟨m, L, ?_, ht⟩
      dsimp only
      rw [callWith_same hK (fun b => calleeAt_same ho b gs) n', validateFun_run hK hm]
      exact h
    · contradiction
  · contradiction

theorem validate_behaves (hX : X.Natural) {p q : C.program} {N₀ : Names} (hc : validate p q N₀)
    {t : Trace} {r : Int32} (h : Behaves X p t r N₀) : Behaves X q t r N₀ :=
  let ⟨n, h⟩ := h
  ⟨n, validate_runLinked hX hc (Nat.le_refl n) h⟩

/-! ## Units without external functions -/

theorem definitions_defined : ∀ {p : C.program} {os : List Object}, definitions p = some os →
    ∀ o ∈ os, ∀ id t, o ≠ .external id t := by
  intro p
  fun_induction definitions p with
  | case1 => intro _ h; cases h; intro _ h; cases h
  | case2 f _ gs ih =>
    intro _ h
    obtain ⟨os, hs, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    intro o ho id t
    rcases List.mem_cons.mp ho with rfl | ho
    · intro h; cases h
    · exact ih hs o ho id t
  | case3 => assumption
  | case4 => assumption
  | case5 _ _ _ _ _ _ _ _ ih =>
    intro _ h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨os, hs, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    intro o ho id t
    rcases List.mem_cons.mp ho with rfl | ho
    · intro h; cases h
    · exact ih hs o ho id t
  | case10 => intro _ h; cases h
  | _ => assumption

theorem objects_defined {p : C.program} {os : List Object} (h : objects p = some os) :
    ∀ o ∈ os, ∀ id t, o ≠ .external id t := by
  obtain ⟨_, hd, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  exact fun o ho => definitions_defined hd o (mem_unite ho)

theorem calleeAt_defined {gs : List Block} {os : List Object} (h : ∀ o ∈ os, ∀ id t, o ≠ .external id t) :
    calleeAt (gs.zip os) = fun b => (functionAt (gs.zip os) b).map .defined := by
  funext b
  unfold calleeAt functionAt
  cases hl : (gs.zip os).lookup b with
  | none => rfl
  | some o =>
    cases o with
    | function | «variable» => rfl
    | external id t =>
      have : (b, Object.external id t) ∈ gs.zip os := by
        clear h
        generalize gs.zip os = l at hl
        induction l with
        | nil => cases hl
        | cons x l ih =>
          obtain ⟨c, o⟩ := x
          rw [List.lookup_cons] at hl
          split at hl
          · rename_i hb; cases hl; rw [beq_iff_eq] at hb; rw [hb]; exact .head _
          · exact .tail _ (ih hl)
      exact absurd rfl (h _ (List.of_mem_zip this).2 id t)

/-- A unit that calls only its own functions gives the result of `runProgram`. -/
theorem runLinked_defined (X : Model) (n : Nat) {p : C.program} (N : Names) {os : List Object}
    (ho : objects p = some os) (he : externals p os = []) :
    (runLinked X n p N).map (·.1) = runProgram n p N := by
  simp only [runLinked, runProgram, link, image, ho, he, List.append_nil, Option.bind_eq_bind,
    Option.bind_some, Option.bind_assoc]
  cases names p N with
  | none => rfl
  | some N =>
    simp only [Option.bind_some]
    cases place N os with
    | none => rfl
    | some r =>
      obtain ⟨gs, Λ, m⟩ := r
      simp only [Option.bind_some, Option.pure_def, calleeAt_defined (objects_defined ho)]
      cases mains p with
      | nil => rfl
      | cons f fs =>
        cases fs with
        | cons => rfl
        | nil =>
          simp only [runLinkedMain, runMain, callWith_defined]
          cases runFun N Λ (call N Λ (functionAt (gs.zip os)) n) n f [] m with
          | none => rfl
          | some r => obtain ⟨v, m', L⟩ := r; cases v <;> rfl

end LCC.Cparser.CSemantics.Objects
