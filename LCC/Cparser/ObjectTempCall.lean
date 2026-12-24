/-
  Functions and calls. The normal form of a function has the objects for the
  results of its calls after its own objects. They are allocated and freed
  only on the right.
-/
import LCC.Cparser.ObjectTempStmt
import LCC.Cparser.ObjectLinkProof

namespace LCC.Cparser.CSemantics.Objects.Temp
open Mem (Renaming perm valid_block)
open Scalars (Fits Target holds here asBlock)

variable {N : Names} {base : Nat} {f : C.fundef} {w u : World}

/-! ## The normal form of a function -/

/-- The objects of the function are below `base`, and those for the results
    have a size. -/
def placed (N : Names) (base : Nat) (f : C.fundef) : Bool :=
  (frame f ++ nested f.fd_body).all (fun p => decide (p.1.stamp < base)) &&
    (stmtTemps N f.fd_body).all fun t => (N.type t).isSome

/-- The names and types of the objects for the results. -/
def slotsFor (base k : Nat) : List C.typ → List (C.ident × C.typ)
  | [] => []
  | t :: ts => (site base k, t) :: slotsFor base (k + 1) ts

theorem sites_slots (k : Nat) (ts : List C.typ) :
    (sites base k ts).map (fun d => (d.id, d.ty)) = slotsFor base k ts := by
  induction ts generalizing k with
  | nil => rfl
  | cons t ts ih => simp only [sites, List.map_cons, slotsFor, ih]; rfl

theorem lower_frame : frame (lower N base f) =
    (frame f ++ nested f.fd_body) ++ slotsFor base 0 (stmtTemps N f.fd_body) := by
  simp only [frame, lower, List.map_append, List.map_map, List.append_assoc, sites_slots]
  congr 3
  exact (List.map_congr_left fun d _ => rfl).trans (List.map_id _)

theorem lower_nested : nested (lower N base f).fd_body = [] := by
  simp only [lower, nested_asBlock, passStmt_nested]

/-! ## Entry -/

theorem allocate_append (xs ys : List (Nat × Int × Bool)) (m : Mem) :
    allocate (xs ++ ys) m = ((allocate xs m).1 ++ (allocate ys (allocate xs m).2).1,
      (allocate ys (allocate xs m).2).2) := by
  induction xs generalizing m with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨i, n, live⟩ := x
    simp only [List.cons_append, allocate, ih]

/-- Objects that only the right side has. -/
theorem allocate_right : ∀ (ds : List (Nat × Int × Bool)) (w : World), (∀ d ∈ ds, d.2.2 = true) →
    ∃ u, w ≤ u ∧ w.left = u.left ∧ (allocate ds w.right).2 = u.right ∧ u.map = w.map ∧
      ∀ s ∈ (allocate ds w.right).1, valid_block u.right s.2.1 ∧
        ∀ o, 0 ≤ o → o < s.2.2 → perm u.right s.2.1 o .Cur .Freeable
  | [], w, _ => ⟨w, w.le_refl, rfl, rfl, rfl, by simp [allocate]⟩
  | (i, n, live) :: ds, w, h => by
      have hl : live = true := h (i, n, live) (by simp)
      subst hl
      simp only [allocate, if_true]
      cases ha : Mem.alloc w.right 0 n with
      | mk m b =>
      let u : World := ⟨w.map, w.left, m, w.ren, Mem.alloc_right_inject w.inj ha⟩
      have hu : w ≤ u := ⟨fun h => h, fun h k => by rw [h] at k; contradiction, fun h => h,
        fun h => (valid_alloc ha).mpr (.inr h), fun _ h => Mem.perm_alloc_1 _ _ _ _ _ ha _ _ _ _ h⟩
      obtain ⟨v, hv, h₁, h₂, h₃, h₄⟩ := allocate_right ds u fun d hd => h d (by simp [hd])
      have hb : valid_block u.right b := (valid_alloc ha).mpr (.inl rfl)
      refine ⟨v, w.le_trans hu hv, h₁, h₂, h₃, fun s hs => ?_⟩
      rcases List.mem_cons.mp hs with rfl | hs
      · exact ⟨hv.right hb, fun o h₁ h₂ => hv.keeps hb (Mem.perm_alloc_2 _ _ _ _ _ ha _ _ ⟨h₁, h₂⟩)⟩
      · exact h₄ s hs

theorem mem_of_lookup {β : Type} : ∀ {l : List (Nat × β)} {i : Nat} {s : β},
    l.lookup i = some s → (i, s) ∈ l
  | [], _, _, h => by cases h
  | (j, t) :: l, i, s, h => by
      rw [List.lookup_cons] at h
      split at h
      · rename_i hi; rw [beq_iff_eq] at hi; cases h; simp [hi]
      · exact List.mem_cons_of_mem _ (mem_of_lookup h)

theorem lookup_absent {β : Type} {l : List (Nat × β)} {i : Nat} (h : i ∉ l.map (·.1)) :
    l.lookup i = none := by
  cases hl : l.lookup i with
  | none => rfl
  | some s => exact absurd (List.mem_map.mpr ⟨_, mem_of_lookup hl, rfl⟩) h

theorem nodup_same {α β : Type} {g : α → β} : ∀ {l : List α}, (l.map g).Nodup → ∀ {a b : α},
    a ∈ l → b ∈ l → g a = g b → a = b
  | x :: l, h, a, b, ha, hb, he => by
      simp only [List.map_cons, List.nodup_cons] at h
      rcases List.mem_cons.mp ha with h₁ | h₁ <;> rcases List.mem_cons.mp hb with h₂ | h₂
      · rw [h₁, h₂]
      · exact (h.1 (List.mem_map.mpr ⟨b, h₂, by rw [← he, h₁]⟩)).elim
      · exact (h.1 (List.mem_map.mpr ⟨a, h₁, by rw [he, h₂]⟩)).elim
      · exact nodup_same h.2 h₁ h₂ he

theorem slotsFor_sizes : ∀ {ts : List C.typ} {k : Nat}, ts.all (fun t => (N.type t).isSome) →
    ∃ ss, sizes N true (slotsFor base k ts) = some ss ∧ (∀ d ∈ ss, d.2.2 = true) ∧
      (∀ d ∈ ss, base ≤ d.1)
  | [], _, _ => ⟨[], rfl, by simp, by simp⟩
  | t :: ts, k, h => by
      simp only [List.all_cons, Bool.and_eq_true] at h
      obtain ⟨ct, ht⟩ := Option.isSome_iff_exists.mp h.1
      obtain ⟨ss, hs, h₁, h₂⟩ := slotsFor_sizes (k := k + 1) h.2
      refine ⟨(base + k, N.size ct, true) :: ss, ?_, by simpa using h₁, by simpa using h₂⟩
      simp only [sizes] at hs
      simp only [sizes, slotsFor, List.mapM_cons, hs, ht, site]
      rfl

/-- The new objects are the ones that `pass` expects. -/
theorem sited_slots {Γ' : Ctx} (hN : Γ'.names = N) : ∀ {ts : List C.typ} {k : Nat} {ss} {m : Mem},
    sizes N true (slotsFor base k ts) = some ss →
    (∀ i, k ≤ i → Γ'.slots.lookup (base + i) = (allocate ss m).1.lookup (base + i)) →
    Sited Γ' base k ts
  | [], _, _, _, _, _ => trivial
  | t :: ts, k, ss, m, hs, hl => by
      simp only [sizes, slotsFor, List.mapM_cons, site] at hs
      obtain ⟨d, hd, hs⟩ := Option.bind_eq_some_iff.mp hs
      obtain ⟨ss', hs', hs⟩ := Option.bind_eq_some_iff.mp hs
      obtain ⟨ct, ht, hd⟩ := Option.bind_eq_some_iff.mp hd
      cases hd; cases hs
      simp only [allocate] at hl
      refine ⟨⟨ct, (Mem.alloc m 0 (N.size ct)).2, by rw [hN, ht], ?_⟩, ?_⟩
      · rw [hl k (Nat.le_refl _), List.lookup_cons, hN]; simp
      · refine sited_slots hN hs' (m := (Mem.alloc m 0 (N.size ct)).1) fun i hi => ?_
        rw [hl i (by omega), List.lookup_cons]
        have : (base + i == base + k) = false := by rw [beq_eq_false_iff_ne]; omega
        simp only [this, if_true]

theorem bindParams_more : ∀ {ps : List (C.ident × C.typ)} {E F : List (Nat × Block × Int)}
    {vs : List Val} {m m' : Mem}, bindParams N ps E vs m = some m' →
      bindParams N ps (E ++ F) vs m = some m'
  | [], _, _, [], _, _, h => by simp only [bindParams] at h ⊢; exact h
  | [], _, _, _ :: _, _, _, h => by simp [bindParams] at h
  | _ :: _, [], _, _, _, _, h => by simp [bindParams] at h
  | _ :: _, _ :: _, _, [], _, _, h => by simp [bindParams] at h
  | (_, t) :: ps, (_, b, _) :: E, F, v :: vs, m, m', h => by
      simp only [bindParams, List.cons_append] at h ⊢
      obtain ⟨ct, h₁, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨x, h₂, h⟩ := Option.bind_eq_some_iff.mp h
      exact Option.bind_eq_some_iff.mpr ⟨ct, h₁, Option.bind_eq_some_iff.mpr ⟨x, h₂, bindParams_more h⟩⟩

/-! ## Jumps and exit -/

variable {E : Block → Prop} {R : Ctypes.type}

theorem finish_simT {e e' : String → Mem → Option (Out Flow)} :
    ∀ {n n' : Nat}, n ≤ n' → ∀ (w : World), (∀ l, NextE E w FlowRel (e l) (e' l)) →
      ∀ {o o'}, LaterT E no w FlowRel o o' → SimT E no w World.rel (finish R e n o) (finish R e' n' o')
  | n, n', hn, w, he, (o, _, X), (o', _, X'), ⟨u, hu, h₁, h₂, hX, ho⟩ => by
      dsimp only at h₁ h₂; subst h₁ h₂
      have id : ∀ b, no b → no b := fun _ h => h
      cases ho with
      | normal =>
        simp only [finish]
        split
        · exact SimT.done hu hX (.val_inject_undef _)
        · exact .none
      | returned hv => simp only [finish]; exact SimT.done hu hX hv
      | broken => simp only [finish]; exact .none
      | continued => simp only [finish]; exact .none
      | jumped l =>
        cases n with
        | zero => exact .none
        | succ n =>
          cases n' with
          | zero => omega
          | succ n' =>
            simp only [finish]
            refine (he l u hu.le).bind fun _ _ ho => after_simT hu id id hX ?_
            exact finish_simT (Nat.le_of_succ_le_succ hn) u
              (fun l v hv => he l v (w.le_trans hu.le hv)) ho

theorem vacant_le (hu : w ≤ u) {b : Block} (hb : valid_block w.right b)
    (h : ∀ c d, w.map c ≠ some (b, d)) : ∀ c d, u.map c ≠ some (b, d) := by
  intro c d hc
  cases hw : w.map c with
  | none => exact (hu.fresh hw hc).2 hb
  | some x =>
    have := hu.incr (b := c) (b' := x.1) (d := x.2) hw
    rw [hc] at this; cases this
    exact h _ _ hw

/-- The right side frees the objects of `F` too, for which nothing stands. -/
theorem free_more {F : List (Nat × Block × Int)} (hw : w ≤ u) (hd : (F.map (·.2.1)).Nodup)
    (hp : ∀ s ∈ F, ∀ o, 0 ≤ o → o < s.2.2 → perm u.right s.2.1 o .Cur .Freeable)
    (hv : ∀ s ∈ F, ∀ c d, u.map c ≠ some (s.2.1, d)) (hf : ∀ s ∈ F, ¬ valid_block w.right s.2.1) :
    ∃ v : World, w ≤ v ∧ v.map = u.map ∧ u.left = v.left ∧
      Mem.free_list u.right (F.map whole) = some v.right := by
  obtain ⟨m, hm, hi⟩ := free_right u.inj hd hp fun s hs b d o k p hj => absurd hj (hv s hs b d)
  have facts := free_list_facts _ hm
  refine ⟨⟨u.map, u.left, m, u.ren, hi⟩, ⟨hw.incr, hw.fresh, hw.left, fun h => ?_, fun h hp => ?_⟩,
    rfl, rfl, hm⟩
  · simpa [valid_block, facts.1] using hw.right h
  · refine facts.2.2 _ _ _ _ (fun hb => ?_) (hw.keeps h hp)
    obtain ⟨x, hx, he⟩ := List.mem_map.mp hb
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx
    exact hf s hs (he ▸ h)

/-! ## Activations -/

variable {φ ψ : Oracle} {Λ Λ' : Layout} {n n' : Nat}

/-- A function and its normal form, in related worlds. -/
theorem runFun_pass (hφ : OracleT w φ ψ) (hΛ : LayoutRel w Λ Λ')
    (hs : ∀ i b, Λ.symbol i = some b → i < base) (hf : placed N base f) (hn : n ≤ n')
    {vs vs' : List Val} (hvs : ListRel w vs vs') :
    SimT no no w World.rel (runFun N Λ φ n f vs w.left)
      (Objects.runFun N Λ' ψ n' (lower N base f) vs' w.right) := by
  simp only [placed, Bool.and_eq_true] at hf
  obtain ⟨hstamps, htypes⟩ := hf
  unfold runFun Objects.runFun
  refine guard_fits (fun h => h) fun _ => ?_
  change SimT no no w World.rel (_ >>= _) (N.type f.fd_ret >>= _)
  refine Fits.step fun R _ => ?_
  intro r hr
  obtain ⟨ds, hds, hr⟩ := Option.bind_eq_some_iff.mp hr
  obtain ⟨is, his, hr⟩ := Option.bind_eq_some_iff.mp hr
  obtain ⟨ds', hds', hd⟩ := sizes_rel true hds
  obtain ⟨is', his', hi⟩ := sizes_rel false his
  rw [hds] at hds'; cases hds'
  obtain ⟨ss, hss, hlive, hbase⟩ := slotsFor_sizes (N := N) (base := base) (k := 0) htypes
  have hframe : sizes N true (frame (lower N base f)) = some ((ds ++ is') ++ ss) := by
    rw [lower_frame, sizes_append, sizes_append, hds, his', hss]; rfl
  have hinner : sizes N false (nested (lower N base f).fd_body) = some [] := by rw [lower_nested]; rfl
  rw [hframe, hinner]
  simp only [Option.bind_eq_bind, Option.bind_some, List.append_nil]
  have hpos : ∀ d ∈ ds ++ is, 0 ≤ d.2.1 := fun d h => (List.mem_append.mp h).elim
    (sizes_pos true hds d) (sizes_pos false his d)
  have hlow : ∀ i ∈ (ds ++ is').map (·.1), i < base := by
    intro i hi
    rw [List.map_append, sizes_stamps hds, sizes_stamps his', ← List.map_append] at hi
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hi
    exact of_decide_eq_true (List.all_eq_true.mp hstamps p hp)
  -- the objects of the function, then those for the results
  obtain ⟨u₀, hu₀, hl, hr', hE⟩ := allocate_sim hpos (forall2_append hd hi) w
  obtain ⟨u, hu, hl₁, hr₁, hmap, hF⟩ := allocate_right ss u₀ hlive
  have hfresh := allocate_fresh ((ds ++ is') ++ ss) w.right
  have hfreshE := allocate_fresh (ds ++ is') w.right
  have hfreshF := allocate_fresh ss u₀.right
  have hstampsE := allocate_stamps (ds ++ is') w.right
  have hstampsF := allocate_stamps ss u₀.right
  have hsited := fun Γ' hN h => sited_slots (base := base) (N := N) (Γ' := Γ') hN (m := u₀.right) hss h
  rw [allocate_append, hr'] at hfresh ⊢
  revert hr
  generalize ha : allocate (ds ++ is) w.left = p at *
  generalize ha' : allocate (ds ++ is') w.right = p' at *
  generalize ha'' : allocate ss u₀.right = q at *
  rcases p with ⟨E, m⟩
  rcases p' with ⟨E', m'⟩
  rcases q with ⟨F, m''⟩
  dsimp only at hl hl₁ hr' hr₁ hE hfresh hfreshE hfreshF hstampsE hstampsF hsited hF
  subst hl hr' hr₁
  rw [hl₁]
  dsimp only
  intro hr
  have hE := SlotsRel.mono hu hE
  have hw₁ := w.le_trans hu₀ hu
  have hEF : ∀ i s, (E' ++ F).lookup i = some s → (E'.lookup i = some s ∨ (i, s) ∈ F) := by
    intro i s h
    rw [List.lookup_append] at h
    cases hl : E'.lookup i with
    | some t => rw [hl] at h; cases h; exact .inl rfl
    | none => rw [hl] at h; exact .inr (mem_of_lookup h)
  have hlookE : ∀ i, base ≤ i → E'.lookup i = none := fun i hi => lookup_absent fun hm => by
    have := hlow i (hstampsE ▸ hm); omega
  have hlookF : ∀ i, i < base → F.lookup i = none := fun i hi => lookup_absent fun hm => by
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp (hstampsF ▸ hm)
    have := hbase d hd; omega
  have hE' : ∀ i s', E'.lookup i = some s' → ∃ s, SlotRel u (i, s) (i, s') := by
    intro i s' h
    rcases hE.lookup i with ⟨_, h₂⟩ | ⟨s, t, _, h₂, hs⟩
    · rw [h₂] at h; contradiction
    · rw [h₂] at h; cases h; exact ⟨s, hs⟩
  have hΓ : CtxT u ⟨N, Λ, φ, E⟩ ⟨N, Λ', ψ, E' ++ F⟩ := {
    names := rfl
    literal := (hΛ.mono hw₁).literal
    call := hφ.mono (.of hw₁)
    find := by
      intro i b hb
      simp only [Ctx.find] at hb ⊢
      rcases hE.lookup i with ⟨h₁, h₂⟩ | ⟨s, s', h₁, h₂, hs'⟩
      · rw [h₁] at hb
        rw [List.lookup_append, h₂, hlookF i (hs i b hb)]
        exact (hΛ.mono hw₁).symbol i b hb
      · rw [h₁] at hb
        rw [List.lookup_append, h₂]
        cases hb
        exact ⟨_, rfl, hs'.2.1⟩
    room := by
      intro i s h
      rcases hE.lookup i with ⟨h₁, _⟩ | ⟨t, s', h₁, _, hs'⟩
      · rw [show List.lookup i E = some s from h] at h₁; contradiction
      · rw [show List.lookup i E = some s from h] at h₁; cases h₁
        exact ⟨_, hs'.2.1, hs'.2.2.2⟩
    valid := by
      intro i s h
      rcases hEF i s h with h | h
      · obtain ⟨t, ht⟩ := hE' i s h
        exact Mem.valid_block_inject_2 ht.2.1 u.inj
      · exact (hF _ h).1
    own := by
      intro i s h
      rcases hEF i s h with h | h
      · obtain ⟨t, ht⟩ := hE' i s h
        intro o h₁ h₂
        exact ht.2.2.2 o h₁ (by rw [ht.2.2.1]; exact h₂)
      · exact (hF _ h).2
    once := by
      intro i j s t h₁ h₂ he
      have := nodup_same hfresh.2.1 (mem_of_lookup h₁) (mem_of_lookup h₂) he
      exact congrArg (·.1) this }
  have hvacant : ∀ s ∈ F, ∀ c d, u.map c ≠ some (s.2.1, d) := by
    intro s hs c d hc
    rw [hmap] at hc
    exact hfreshF.1 s hs (Mem.valid_block_inject_2 hc u₀.inj)
  let S := Sites ⟨N, Λ', ψ, E' ++ F⟩ base 0 (stmtTemps N f.fd_body).length
  have hS : ∀ b, S b → ∃ s ∈ F, s.2.1 = b := by
    rintro b ⟨i, s, _, _, h, rfl⟩
    rcases hEF _ _ h with h | h
    · rw [hlookE _ (by omega)] at h; contradiction
    · exact ⟨_, h, rfl⟩
  have hR : Ready u ⟨N, Λ', ψ, E' ++ F⟩ base 0 (stmtTemps N f.fd_body) := by
    refine ⟨hsited _ rfl fun i _ => ?_, fun b hb c d => ?_⟩
    · dsimp only
      rw [List.lookup_append, hlookE _ (by omega)]; rfl
    · obtain ⟨s, hs, rfl⟩ := hS b hb; exact hvacant s hs c d
  -- the parameters
  obtain ⟨m₂, hb, hr⟩ := Option.bind_eq_some_iff.mp hr
  obtain ⟨m₂', hb', u₂, hu₂, rfl, rfl⟩ := bindParams_sim f.fd_params u hE (hvs.mono hw₁) _ hb
  have hw₂ := w.le_trans hw₁ hu₂
  have hR := hR.le hΓ hu₂
  have hΓ := hΓ.mono (.of hu₂)
  -- the body
  obtain ⟨o, ho, hr⟩ := Option.bind_eq_some_iff.mp hr
  obtain ⟨⟨v, m₃, X⟩, hx, hr⟩ := Option.bind_eq_some_iff.mp hr
  obtain ⟨m₄, hf, hr⟩ := Option.bind_eq_some_iff.mp hr
  cases hr
  have hS' : ∀ v, u ≤ v → ∀ b, S b → valid_block v.right b := by
    intro v hv b hb
    obtain ⟨s, hs, rfl⟩ := hS b hb
    exact hv.right (hF s hs).1
  obtain ⟨o', ho', hoo⟩ := enclose_simT (E := S)
    (run_pass (R := R) hn f.fd_body 0 u₂ hΓ hR fun _ h => h) (hS' u₂ hu₂) (fun _ h => h) o ho
  have hj : ∀ l, NextE S u₂ FlowRel
      (fun m => enclose (resume ⟨N, Λ, φ, E⟩ R n (.label l) m f.fd_body))
      (fun m => Objects.resume ⟨N, Λ', ψ, E' ++ F⟩ R n' (.label l) m
        (asBlock (passStmt N base 0 f.fd_body))) := by
    intro l u₃ hu₃
    simp only [resume_pass_block]
    by_cases hh : holds (.label l) f.fd_body
    · exact enclose_simT (resume_pass hn f.fd_body (.label l) 0 hh u₃ (hΓ.mono (.of hu₃))
        (hR.le hΓ hu₃) fun _ h => h) (hS' u₃ (u.le_trans hu₂ hu₃)) fun _ h => h
    · rw [resume_none _ _ (by simpa using hh)]; exact .none
  obtain ⟨⟨v', _, X'⟩, hx', u₄, hu₄, h₁, rfl, hX, hv⟩ := finish_simT hn u₂ hj hoo _ hx
  dsimp only at h₁ hX hv
  subst h₁
  have hu₄ := hu₄.le
  have huu := u.le_trans hu₂ hu₄
  have hw₄ := w.le_trans hw₂ hu₄
  -- the end
  obtain ⟨z, hz, hzmap, rfl, hfree⟩ := leave_function hw₄ (SlotsRel.mono huu hE)
    hfreshE.2.1 hfreshE.1 ds.length hf
  have hnodup := hfresh.2.1
  rw [List.map_append, List.nodup_append] at hnodup
  have facts := free_list_facts _ hfree
  have hFw : ∀ s ∈ F, ¬ valid_block w.right s.2.1 := fun s hs =>
    hfresh.1 s (List.mem_append_right _ hs)
  obtain ⟨z', hz', hzmap', hzl, hfree'⟩ := free_more (F := F) hz hnodup.2.1
    (fun s hs o h₁ h₂ => by
      refine facts.2.2 _ _ _ _ (fun hb => ?_) (huu.keeps (hF s hs).1 ((hF s hs).2 o h₁ h₂))
      obtain ⟨x, hx, he⟩ := List.mem_map.mp hb
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
      exact hnodup.2.2 _ (List.mem_map.mpr ⟨t, ht, rfl⟩) _ (List.mem_map.mpr ⟨s, hs, rfl⟩) he)
    (fun s hs => by rw [hzmap]; exact vacant_le huu (hF s hs).1 (hvacant s hs)) hFw
  have hlen' : (E' ++ F).length = ((ds ++ is') ++ ss).length := hfresh.2.2
  refine ⟨(v', z'.right, settle (before w.right.nextblock X')), ?_, z', .of hz', hzl, rfl, ?_, ?_⟩
  · change (bindParams N f.fd_params (E' ++ F) vs' u.right).bind _ = _
    rw [bindParams_more hb', Option.bind_some]
    refine Option.bind_eq_some_iff.mpr ⟨o', by rw [← ho']; exact run_pass_block .., ?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨_, hx', ?_⟩
    dsimp only
    rw [List.drop_of_length_le (by omega), List.take_of_length_le (by omega)]
    refine Option.bind_eq_some_iff.mpr ⟨z'.right, ?_, rfl⟩
    change Mem.free_list u₄.right ((E' ++ F).map whole) = _
    rw [List.map_append, free_list_append, hfree]
    exact hfree'
  · have := (LogSub.before hw₄ (fun b hb => by obtain ⟨s, hs, rfl⟩ := hS b hb; exact hFw s hs) hX).settle
    exact this.mono (fun _ h => h) fun {_ _} h => by
      simp only [World.maps, hzmap', hzmap]; exact h
  · change Val.inject z'.map v v'
    rw [hzmap', hzmap]; exact hv

/-! ## Calls -/

def low (N : Names) (base : Nat) : Callee → Callee
  | .defined f => .defined (lower N base f)
  | .external name t => .external name t

/-- The functions on the right are the normal forms of those on the left. -/
def CodeT (N : Names) (base : Nat) (w : World) (code code' : Block → Option Callee) : Prop :=
  ∀ b c, code b = some c → (∃ b', w.maps b b' ∧ code' b' = some (low N base c)) ∧
    ∀ f, c = .defined f → placed N base f

theorem lower_type : funType N (lower N base f) = funType N f := rfl

theorem callWith_pass {X : Model} (hX : X.Natural) {code code' : Block → Option Callee}
    (hc : CodeT N base w code code') (hΛ : LayoutRel w Λ Λ')
    (hs : ∀ i b, Λ.symbol i = some b → i < base) : ∀ {n n' : Nat}, n ≤ n' →
      OracleT w (callWith X N Λ code n) (Objects.callWith X N Λ' code' n')
  | 0, _, _ => fun _ _ _ _ _ _ _ _ _ => .none
  | _+1, 0, h => by omega
  | n+1, n'+1, h => by
      intro u hu b b' hb t vs vs' hvs
      have hn := Nat.le_of_succ_le_succ h
      simp only [callWith, Objects.callWith]
      intro r hr
      obtain ⟨c, hc', hr⟩ := Option.bind_eq_some_iff.mp hr
      obtain ⟨⟨b₂, hb₂, hf'⟩, hp⟩ := hc b c hc'
      have := hb.symm.trans (hu.maps hb₂)
      cases this
      rw [hf']
      have hΛ' : LayoutRel u Λ Λ' :=
        ⟨fun i b e => let ⟨b', h', hb⟩ := hΛ.symbol i b e; ⟨b', h', hu.maps hb⟩,
          fun i b e => let ⟨b', h', hb⟩ := hΛ.literal i b e; ⟨b', h', hu.maps hb⟩⟩
      cases c with
      | defined f =>
        exact guard_fits (fun h => h) (fun _ => runFun_pass
          ((callWith_pass hX hc hΛ hs hn).mono hu) hΛ' hs (hp f rfl) hn hvs) r hr
      | external name v =>
        refine guard_fits (fun h => h) (fun _ => ?_) r hr
        cases t <;> first | exact .none | exact SimT.of (hX _ _ _ _ _ hvs)

end LCC.Cparser.CSemantics.Objects.Temp
