/-
  Units with structure results. The normal form behaves like the unit from
  Elab in the semantics `Temp`, and the driver's output like the normal form,
  if the check `Temp.validate` accepts it: `validate_behaves`.
-/
import LCC.Cparser.ObjectTempCall

namespace LCC.Cparser.CSemantics.Objects.Temp
open Mem (perm valid_block)
open Scalars (Fits)

variable {X : Model} {N N₀ : Names} {base : Plan} {p : C.program} {os : List Object}

/-! ## The normal form of a unit -/

theorem lower_names (p : C.program) (N₀ : Names) :
    names (lowerProgram N base p) N₀ = names p N₀ := by
  simp only [names, lowerProgram, List.foldlM_map]
  congr 1
  funext M g
  obtain ⟨d, l⟩ := g
  cases d <;> rfl

theorem lower_definitions (p : C.program) : ∀ {os}, definitions p = some os →
    definitions (lowerProgram N base p) = some (os.map (lowerObject N base)) := by
  fun_induction definitions p with
  | case1 => intro _ h; cases h; rfl
  | case2 f l gs ih =>
    intro _ h
    obtain ⟨os, hs, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    have ih := ih hs
    simp only [lowerProgram, List.map_cons, definitions] at ih ⊢
    rw [ih]; rfl
  | case4 id t l gs h ih =>
    intro _ hs
    have ih := ih hs
    simp only [lowerProgram, List.map_cons] at ih ⊢
    rw [definitions, ih]
    exact h
  | case5 sto id t i l gs h₁ h₂ ih =>
    intro _ h
    obtain ⟨_, hg, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨os, hs, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    have ih := ih hs
    simp only [lowerProgram, List.map_cons] at ih ⊢
    rw [definitions, ih, hg]
    · rfl
    · exact h₁
    · exact h₂
  | case10 => intro _ h; cases h
  | _ => rename_i ih; exact ih

theorem lower_unite (S : List Nat) : ∀ os : List Object,
    unite S (os.map (lowerObject N base)) = (unite S os).map (lowerObject N base)
  | [] => rfl
  | o :: os => by
      have hs : (lowerObject N base o).stamp = o.stamp := by cases o <;> rfl
      have hg : (lowerObject N base o).strong = o.strong := by cases o <;> rfl
      have hm : (os.map (lowerObject N base)).map Object.stamp = os.map Object.stamp := by
        rw [List.map_map]
        exact List.map_congr_left fun o _ => by cases o <;> rfl
      simp only [List.map_cons, unite, hs, hg, hm, lower_unite S os]
      split <;> rfl

theorem lower_objects (p : C.program) {os} (h : objects p = some os) :
    objects (lowerProgram N base p) = some (os.map (lowerObject N base)) := by
  obtain ⟨ds, hd, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  have hS : ((ds.map (lowerObject N base)).filter Object.strong).map Object.stamp =
      (ds.filter Object.strong).map Object.stamp := by
    rw [List.filter_map, List.map_map]
    have : Object.strong ∘ lowerObject N base = Object.strong := by funext o; cases o <;> rfl
    rw [this]
    exact List.map_congr_left fun o _ => by cases o <;> rfl
  simp only [objects, lower_definitions p hd, Option.bind_eq_bind, Option.bind_some, Option.pure_def, hS,
    lower_unite]

theorem lower_mains (p : C.program) : mains (lowerProgram N base p) = (mains p).map (lower N base) := by
  have : functions (lowerProgram N base p) = (functions p).map (lower N base) := by
    induction p with
    | nil => rfl
    | cons g p ih =>
      obtain ⟨d, l⟩ := g
      simp only [functions, lowerProgram, List.map_cons, List.filterMap_cons] at ih ⊢
      cases d <;> simp only [ih, List.map_cons]
  simp only [mains, this, List.filter_map]
  rfl

theorem definitions_functions (p : C.program) : ∀ {os}, definitions p = some os →
    ∀ f, .function f ∈ os → f ∈ functions p := by
  fun_induction definitions p with
  | case1 => intro _ h; cases h; simp
  | case2 f l gs ih =>
    intro _ h g hg
    obtain ⟨os, hs, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    rcases List.mem_cons.mp hg with hg | hg
    · cases hg; simp [functions]
    · have := ih hs g hg
      simp only [functions, List.filterMap_cons] at this ⊢
      exact List.mem_cons_of_mem _ this
  | case5 sto id t i l gs h₁ h₂ ih =>
    intro _ h g hg
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨os, hs, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    rcases List.mem_cons.mp hg with hg | hg
    · cases hg
    · exact ih hs g hg
  | case10 => intro _ h; cases h
  | _ => rename_i ih; exact ih

theorem objects_functions (p : C.program) {os} (h : objects p = some os) (f : C.fundef)
    (hf : .function f ∈ os) : f ∈ functions p := by
  obtain ⟨_, hd, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  exact definitions_functions p hd f (mem_unite hf)

theorem imported_lower {used used' : List Nat} (p : C.program) (seen : List Nat) :
    (∀ i ∈ declarations p, used'.contains i = used.contains i) →
      imported used' seen (lowerProgram N base p) = imported used seen p := by
  fun_induction imported used seen p with
  | case1 => intro _; rfl
  | case2 seen sto id r ps v a l gs hc ih =>
    intro h
    simp only [declarations, List.filterMap_cons, List.mem_cons, forall_eq_or_imp] at h ih
    have ih := ih h.2
    simp only [lowerProgram, List.map_cons, imported] at ih ⊢
    rw [show used'.contains id.stamp = used.contains id.stamp from h.1, if_pos hc, ih]
  | case3 seen sto id r ps v a l gs hc ih =>
    intro h
    simp only [declarations, List.filterMap_cons, List.mem_cons, forall_eq_or_imp] at h ih
    have ih := ih h.2
    simp only [lowerProgram, List.map_cons, imported] at ih ⊢
    rw [show used'.contains id.stamp = used.contains id.stamp from h.1, if_neg hc, ih]
  | case4 seen g gs hg ih =>
    intro h
    have ih := ih fun i hi => h i (by
      simp only [declarations, List.filterMap_cons] at hi ⊢
      split
      · exact hi
      · exact List.mem_cons_of_mem _ hi)
    simp only [lowerProgram, List.map_cons] at ih ⊢
    rw [imported, ih]
    obtain ⟨d, l⟩ := g
    cases d with
    | Gdecl d => exact hg
    | _ => intro _ _ _ _ _ _ _ h; cases h

theorem imported_external (used : List Nat) (p : C.program) (seen : List Nat) :
    ∀ o ∈ imported used seen p, lowerObject N base o = o := by
  fun_induction imported used seen p with
  | case1 => simp
  | case2 _ _ _ _ _ _ _ _ _ _ ih =>
    intro o ho
    rcases List.mem_cons.mp ho with rfl | ho
    · rfl
    · exact ih o ho
  | case3 => assumption
  | case4 => assumption

theorem imported_defined (used : List Nat) (p : C.program) (seen : List Nat) (f : C.fundef) :
    .function f ∉ imported used seen p := by
  fun_induction imported used seen p with
  | case1 => simp
  | case2 _ _ _ _ _ _ _ _ _ _ ih => simp [ih]
  | case3 => assumption
  | case4 => assumption

theorem builtins_uses {used used' : List (C.ident × C.typ)} {seen : List Nat}
    (h : builtinUses used' seen = builtinUses used seen) : builtins used' seen = builtins used seen := by
  unfold builtinUses at h
  rw [List.map_inj_left] at h
  unfold builtins
  generalize builtinNames = xs at h ⊢
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.filterMap_cons, List.filterMap_cons, h x (.head _), ih fun y hy => h y (.tail _ hy)]

theorem builtins_external (used : List (C.ident × C.typ)) (seen : List Nat) :
    ∀ o ∈ builtins used seen, ∃ id t, o = .external id t := by
  intro o ho
  simp only [builtins, List.mem_filterMap, Option.map_eq_some_iff] at ho
  obtain ⟨_, _, ⟨id, t⟩, _, rfl⟩ := ho
  exact ⟨id, t, rfl⟩

theorem lower_externals (h : ∀ i ∈ declarations p,
      (((os.map (lowerObject N base)).flatMap Object.mentions).map (·.1.stamp)).contains i =
        ((os.flatMap Object.mentions).map (·.1.stamp)).contains i)
    (hb : builtinUses ((os.map (lowerObject N base)).flatMap Object.mentions)
        ((os ++ imported ((os.flatMap Object.mentions).map (·.1.stamp)) (os.map Object.stamp) p).map
          Object.stamp) =
      builtinUses (os.flatMap Object.mentions)
        ((os ++ imported ((os.flatMap Object.mentions).map (·.1.stamp)) (os.map Object.stamp) p).map
          Object.stamp)) :
    os.map (lowerObject N base) ++ externals (lowerProgram N base p) (os.map (lowerObject N base)) =
      (os ++ externals p os).map (lowerObject N base) := by
  have hs : (os.map (lowerObject N base)).map Object.stamp = os.map Object.stamp := by
    rw [List.map_map]
    exact List.map_congr_left fun o _ => by cases o <;> rfl
  rw [List.map_append]
  congr 1
  simp only [externals, hs, List.map_append] at hb ⊢
  rw [imported_lower p _ h, builtins_uses hb]
  congr 1
  · exact ((List.map_congr_left (imported_external _ p _)).trans (List.map_id _)).symm
  · refine ((List.map_congr_left fun o ho => ?_).trans (List.map_id _)).symm
    obtain ⟨id, t, rfl⟩ := builtins_external _ _ o ho
    rfl

/-! ## The start -/

theorem place_lower (h : ((os.map (lowerObject N base)).flatMap objectLiterals).eraseDups =
      (os.flatMap objectLiterals).eraseDups) :
    place N (os.map (lowerObject N base)) = place N os := by
  have hs : (os.map (lowerObject N base)).map Object.stamp = os.map Object.stamp := by
    rw [List.map_map]
    exact List.map_congr_left fun o _ => by cases o <;> rfl
  have he : (os.map (lowerObject N base)).mapM (Object.extent N) = os.mapM (Object.extent N) := by
    rw [List.mapM_map]
    congr 1; funext o; cases o <;> rfl
  have hu : ∀ Λ (os : List Object) m, setUp N Λ (os.map (lowerObject N base)) m = setUp N Λ os m := by
    intro Λ os
    induction os with
    | nil => intro m; rfl
    | cons o os ih =>
      intro m
      cases o with
      | function f => simp only [List.map_cons, lowerObject, setUp, ih]
      | external => simp only [List.map_cons, lowerObject, setUp, ih]
      | «variable» id t i => cases i <;> simp only [List.map_cons, lowerObject, setUp, ih]
  simp only [place, hs, he, h, hu, List.length_map]

theorem callee_lower (b : Block) : ∀ (gs : List Block) (os : List Object),
    calleeAt (gs.zip (os.map (lowerObject N base))) b = (calleeAt (gs.zip os) b).map (low N base)
  | [], _ => by simp [calleeAt]
  | _ :: _, [] => by simp [calleeAt]
  | c :: gs, o :: os => by
      simp only [List.map_cons, List.zip_cons_cons, calleeAt, List.lookup_cons]
      cases hc : b == c
      · exact callee_lower b gs os
      · cases o <;> rfl

theorem callee_object {b : Block} {f : C.fundef} : ∀ {gs : List Block} {os : List Object},
    calleeAt (gs.zip os) b = some (.defined f) → .function f ∈ os
  | [], _, h => by simp [calleeAt] at h
  | _ :: _, [], h => by simp [calleeAt] at h
  | c :: gs, o :: os, h => by
      simp only [List.zip_cons_cons, calleeAt, List.lookup_cons] at h
      cases hc : b == c
      · rw [hc] at h; exact List.mem_cons_of_mem _ (callee_object h)
      · rw [hc] at h
        cases o with
        | function g => cases h; simp
        | _ => cases h

theorem place_symbol {gs : List Block} {Λ : Layout} {m : Mem} (h : place N os = some (gs, Λ, m))
    {i : Nat} {b : Block} (hi : Λ.symbol i = some b) : i ∈ os.map Object.stamp := by
  simp only [place] at h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  exact (List.of_mem_zip (mem_of_lookup hi)).1

/-! ## Runs -/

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

/-- The normal form does what the unit does, at any larger budget. -/
theorem lower_runLinked (hX : X.Natural) {calm : Calm} (hl : base.late = true → X.Local calm) (hN : names p N₀ = some N) (ho : objects p = some os)
    (hf : fits N base p os) {n n' : Nat} (hn : n ≤ n') {r : Int32 × Trace}
    (h : runHidden X n p N₀ = some r) : Objects.runLinked X n' (lowerProgram N base p) N₀ = some r := by
  simp only [fits, Bool.and_eq_true, beq_iff_eq] at hf
  obtain ⟨⟨⟨⟨hstamp, hplaced⟩, hlit⟩, hused⟩, huses⟩ := hf
  have hused : ∀ i ∈ declarations p, _ := fun i hi => beq_iff_eq.mp (List.all_eq_true.mp hused i hi)
  obtain ⟨I, hI, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  case h_2 => contradiction
  rename_i f hmain
  simp only [link, hN, ho, Option.bind_eq_bind, Option.bind_some] at hI
  obtain ⟨⟨gs, Λ, m⟩, hpl, hI⟩ := Option.bind_eq_some_iff.mp hI
  cases hI
  obtain ⟨bs, ⟨w, hw, hr, hb⟩, hg, hs, hc⟩ := place_steady hpl
  have hΛ : LayoutRel w Λ Λ := layout_self (fun i b h => hb b (hs i b h)) (fun c b h => hb b (hc c b h))
  have hfun : ∀ f ∈ functions p, placed N base f := List.all_eq_true.mp hplaced
  have hsym : ∀ i b, Λ.symbol i = some b → i < base := fun i b h => by
    obtain ⟨o, ho, rfl⟩ := List.mem_map.mp (place_symbol hpl h)
    exact of_decide_eq_true (List.all_eq_true.mp hstamp o ho)
  have hcode : CodeT N base w (calleeAt (gs.zip (os ++ externals p os)))
      (calleeAt (gs.zip ((os ++ externals p os).map (lowerObject N base)))) := by
    intro b c hc
    refine ⟨⟨b, hb b (hg b (calleeAt_mem hc)), by rw [callee_lower, hc]; rfl⟩, ?_⟩
    rintro f rfl
    refine hfun f (objects_functions p ho f ?_)
    rcases List.mem_append.mp (callee_object hc) with h | h
    · exact h
    · rcases List.mem_append.mp h with h | h
      · exact absurd h (imported_defined _ p _ f)
      · obtain ⟨_, _, h⟩ := builtins_external _ _ _ h
        cases h
  have hflat : ∀ b f, calleeAt (gs.zip ((os ++ externals p os).map (lowerObject N base))) b = some (.defined f) →
      nested f.fd_body = [] := by
    intro b f h
    rw [callee_lower] at h
    obtain ⟨c, _, hc⟩ := Option.map_eq_some_iff.mp h
    cases c with
    | defined g => cases hc; exact lower_nested
    | external => cases hc
  refine runLinked_iff.mpr ⟨⟨N, Λ, calleeAt (gs.zip ((os ++ externals p os).map (lowerObject N base))), m⟩,
    lower N base f, ?_, by rw [lower_mains, hmain]; rfl, ?_⟩
  · simp only [link, lower_names, hN, lower_objects p ho, Option.bind_eq_bind, Option.bind_some,
      lower_externals hused (equalUses_eq huses), place_lower hlit, hpl]
    rfl
  · obtain ⟨r, t⟩ := r
    obtain ⟨m', L, h₁, rfl⟩ := runLinkedMain_iff.mp h
    have hf : f ∈ functions p := (List.mem_filter.mp (show f ∈ mains p by rw [hmain]; simp)).1
    obtain ⟨⟨v, m₂, L'⟩, h', u, _, _, _, hL, hv⟩ := runFun_pass (base := base)
      (callWith_pass hX hl hcode hΛ hsym (place_distinct hpl) hflat hn) (fun h => ⟨calm, callWith_local (hl h) hflat _⟩) hΛ hsym
      (place_distinct hpl) (hfun f hf) hn (vs := []) (vs' := []) .nil _ (hw ▸ h₁)
    rw [hr] at h'
    cases hv
    exact Objects.runLinkedMain_iff.mpr ⟨m₂, L', h', hL.events⟩

/-! ## The check -/

/-- A defined run of the unit from Elab is the run of the unit after the
    passes: the same value and the same events, at the same or any larger
    budget. With `late`, the external functions have to be local. -/
theorem validateLate_runLinked (hX : X.Natural) {late : Bool} {calm : Calm} (hl : late = true → X.Local calm) {p q : C.program}
    {N₀ : Names} (hc : validate p q N₀ late) {n n' : Nat} (hn : n ≤ n') {r : Int32 × Trace} (h : runLinked X n p N₀ = some r) :
    Objects.runLinked X n' q N₀ = some r := by
  unfold validate at hc
  split at hc
  case h_2 => contradiction
  rename_i s hs
  obtain ⟨N, hN, hs⟩ := Option.bind_eq_some_iff.mp hs
  obtain ⟨M, hM, hs⟩ := Option.bind_eq_some_iff.mp hs
  obtain ⟨os, ho, hs⟩ := Option.bind_eq_some_iff.mp hs
  obtain ⟨_, hf, hs⟩ := Option.bind_eq_some_iff.mp hs
  cases hs
  have hf : fits M ⟨top (hide N p), late⟩ (hide N p) os := by
    cases hg : fits M ⟨top (hide N p), late⟩ (hide N p) os with
    | true => rfl
    | false => simp [hg, guard] at hf
  obtain ⟨N', hN', h⟩ := Option.bind_eq_some_iff.mp h
  rw [hN] at hN'; cases hN'
  exact Objects.validate_runLinked hX hc (Nat.le_refl _) (lower_runLinked hX hl hM ho hf hn h)

/-- The same without a condition on the external functions but `Natural`. -/
theorem validate_runLinked (hX : X.Natural) {p q : C.program} {N₀ : Names} (hc : validate p q N₀)
    {n n' : Nat} (hn : n ≤ n') {r : Int32 × Trace} (h : runLinked X n p N₀ = some r) :
    Objects.runLinked X n' q N₀ = some r :=
  validateLate_runLinked (late := false) (calm := {}) hX (fun h => by cases h) hc hn h

theorem validateLate_behaves (hX : X.Natural) {late : Bool} {calm : Calm} (hl : late = true → X.Local calm) {p q : C.program}
    {N₀ : Names} (hc : validate p q N₀ late) {t : Trace} {r : Int32} (h : Behaves X p t r N₀) :
    Objects.Behaves X q t r N₀ :=
  let ⟨n, h⟩ := h
  ⟨n, validateLate_runLinked hX hl hc (Nat.le_refl n) h⟩

theorem validate_behaves (hX : X.Natural) {p q : C.program} {N₀ : Names} (hc : validate p q N₀)
    {t : Trace} {r : Int32} (h : Behaves X p t r N₀) : Objects.Behaves X q t r N₀ :=
  let ⟨n, h⟩ := h
  ⟨n, validate_runLinked hX hc (Nat.le_refl n) h⟩

end LCC.Cparser.CSemantics.Objects.Temp
