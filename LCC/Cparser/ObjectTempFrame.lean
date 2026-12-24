/-
  The objects of a function and of its normal form. The normal form has more
  objects, for literals and results. They may stand between the others. Only
  the right side allocates and frees them.
-/
import LCC.Cparser.ObjectTempStmt
import LCC.Cparser.ObjectLinkProof

namespace LCC.Mem

/-! ## The order of frees -/

theorem unchecked_free_comm {b c : Block} (h : b ≠ c) (m : Mem) (lo hi lo' hi' : Int) :
    unchecked_free (unchecked_free m b lo hi) c lo' hi' = unchecked_free (unchecked_free m c lo' hi') b lo hi := by
  unfold unchecked_free
  apply mkmem_ext <;> try rfl
  dsimp only
  rw [PMap.gso _ _ _ _ h, PMap.gso _ _ _ _ (Ne.symm h)]
  exact (set_comm h ..).symm

theorem free_comm {b c : Block} (h : b ≠ c) {m m₁ m₂ : Mem} {lo hi lo' hi' : Int}
    (h₁ : free m b lo hi = some m₁) (h₂ : free m₁ c lo' hi' = some m₂) :
    ∃ m₃, free m c lo' hi' = some m₃ ∧ free m₃ b lo hi = some m₂ := by
  have e₁ := free_result _ _ _ _ _ h₁
  have e₂ := free_result _ _ _ _ _ h₂
  have hp : range_perm m c lo' hi' .Cur .Freeable := fun o ho =>
    perm_free_3 _ _ _ _ _ h₁ _ _ _ _ (free_range_perm _ _ _ _ _ h₂ o ho)
  have h₃ : free m c lo' hi' = some (unchecked_free m c lo' hi') := if_pos hp
  have hq : range_perm (unchecked_free m c lo' hi') b lo hi .Cur .Freeable := fun o ho =>
    perm_free_1 _ _ _ _ _ h₃ _ _ _ _ (.inl h) (free_range_perm _ _ _ _ _ h₁ o ho)
  refine ⟨_, h₃, (if_pos hq).trans ?_⟩
  rw [e₂, e₁, unchecked_free_comm h]

theorem free_list_perm {xs ys : List (Block × Int × Int)} (h : xs.Perm ys) : (xs.map (·.1)).Nodup →
    ∀ {m m' : Mem}, free_list m xs = some m' → free_list m ys = some m' := by
  induction h with
  | nil => exact fun _ _ _ h => h
  | cons x _ ih =>
    obtain ⟨b, lo, hi⟩ := x
    intro hd m m' h
    simp only [List.map_cons, List.nodup_cons] at hd
    simp only [free_list] at h ⊢
    split at h
    · contradiction
    · exact ih hd.2 h
  | swap x y l =>
    obtain ⟨b, lo, hi⟩ := x
    obtain ⟨c, lo', hi'⟩ := y
    intro hd m m' h
    simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at hd
    simp only [free_list] at h ⊢
    split at h
    · contradiction
    · rename_i m₁ h₁
      split at h
      · contradiction
      · rename_i m₂ h₂
        obtain ⟨m₃, h₃, h₄⟩ := free_comm hd.1.1 h₁ h₂
        simp only [h₃, h₄]; exact h
  | trans h₁ _ ih₁ ih₂ =>
    exact fun hd _ _ h => ih₂ ((h₁.map _).nodup_iff.mp hd) (ih₁ hd h)

end LCC.Mem

namespace LCC.Cparser.CSemantics.Objects.Temp
open Mem (Renaming perm valid_block)
open Scalars (Fits)

variable {N : Names} {base : Plan} {w u : World}

/-! ## Entry -/

/-- An object of the function itself. -/
def early (base : Nat) (i : Nat) : Bool := decide (i < base)

theorem lookup_filter {β : Type} {p : Nat → Bool} : ∀ {l : List (Nat × β)} {i : Nat}, p i →
    (l.filter fun s => p s.1).lookup i = l.lookup i
  | [], _, _ => rfl
  | (j, s) :: l, i, h => by
      simp only [List.filter_cons, List.lookup_cons]
      cases hj : i == j with
      | true => rw [beq_iff_eq] at hj; subst hj; simp [h]
      | false =>
        split
        · rw [List.lookup_cons, hj]; exact lookup_filter h
        · exact lookup_filter h

theorem vacant_le (hu : w ≤ u) {b : Block} (hb : valid_block w.right b)
    (h : ∀ c d, w.map c ≠ some (b, d)) : ∀ c d, u.map c ≠ some (b, d) := by
  intro c d hc
  cases hw : w.map c with
  | none => exact (hu.fresh hw hc).2 hb
  | some x =>
    have := hu.incr (b := c) (b' := x.1) (d := x.2) hw
    rw [hc] at this; cases this
    exact h _ _ hw

/-- What the right side knows about its objects. -/
structure Owned (u : World) (s : Nat × Block × Int) : Prop where
  valid : valid_block u.right s.2.1
  own : ∀ o, 0 ≤ o → o < s.2.2 → perm u.right s.2.1 o .Cur .Freeable

theorem Owned.mono {s : Nat × Block × Int} (h : Owned w s) (hu : w ≤ u) : Owned u s :=
  ⟨hu.right h.valid, fun o h₁ h₂ => hu.keeps h.valid (h.own o h₁ h₂)⟩

theorem allocate_merge {p : Nat → Bool} : ∀ (fs : List (Nat × Int × Bool)) {ds : List (Nat × Int × Bool)} (w : World),
    ListForall2 EntryRel ds (fs.filter fun d => p d.1) → (∀ d ∈ fs, d.2.2 = true) →
    (∀ d : Nat × Int × Bool, d ∈ ds → 0 ≤ d.2.1) →
    ∃ u, w ≤ u ∧ (allocate ds w.left).2 = u.left ∧ (allocate fs w.right).2 = u.right ∧
      SlotsRel u (allocate ds w.left).1 ((allocate fs w.right).1.filter fun s => p s.1) ∧
      (∀ s ∈ (allocate fs w.right).1, Owned u s) ∧
      ∀ s ∈ (allocate fs w.right).1, p s.1 = false → ∀ c d, u.map c ≠ some (s.2.1, d)
  | [], _, w, h, _, _ => by
      cases h
      exact ⟨w, w.le_refl, rfl, rfl, .nil, by simp [allocate], by simp [allocate]⟩
  | (i, n, live) :: fs, ds, w, h, hlive, hpos => by
      have hl : live = true := hlive (i, n, live) (by simp)
      subst hl
      have hlive' : ∀ d ∈ fs, d.2.2 = true := fun d hd => hlive d (List.mem_cons_of_mem _ hd)
      by_cases hi : p i = true
      · simp only [List.filter_cons, hi, if_true] at h
        obtain _ | ⟨hd, h⟩ := h
        rename_i d ds
        rcases d with ⟨i', n', live⟩
        obtain ⟨rfl, rfl, _⟩ := hd
        have hn : 0 ≤ n' := hpos (_, n', live) (List.mem_cons_self ..)
        obtain ⟨u, hu, hl, hr, hb⟩ := alloc_sim w (n := if live then n' else 0) (k := n')
          (by split <;> omega)
        obtain ⟨v, hv, hl', hr', hE, ho, hf⟩ := allocate_merge fs u h hlive'
          (fun d hd => hpos d (by simp [hd]))
        have hs : SlotRel u (i', (Mem.alloc w.left 0 (if live then n' else 0)).2, n')
            (i', (Mem.alloc w.right 0 n').2, n') := by
          refine ⟨rfl, hb, rfl, fun o h₁ h₂ => ?_⟩
          rw [← hr]
          exact Mem.perm_alloc_2 _ _ _ _ _ rfl _ _ ⟨h₁, h₂⟩
        simp only [allocate, hl, hr, if_true, List.filter_cons, hi]
        refine ⟨v, w.le_trans hu hv, hl', hr', .cons (hs.mono hv) hE, fun s hs' => ?_, fun s hs' hp => ?_⟩
        · rcases List.mem_cons.mp hs' with rfl | hs'
          · have hvb : valid_block u.right (Mem.alloc w.right 0 n').2 := Mem.valid_block_inject_2 hb u.inj
            exact Owned.mono (s := (i', (Mem.alloc w.right 0 n').2, n')) ⟨hvb, hs.2.2.2⟩ hv
          · exact ho s hs'
        · rcases List.mem_cons.mp hs' with rfl | hs'
          · simp only [hi] at hp; contradiction
          · exact hf s hs' hp
      · simp only [List.filter_cons, hi, Bool.false_eq_true, if_false] at h
        simp only [allocate, if_true]
        cases ha : Mem.alloc w.right 0 n with
        | mk m b =>
        let u : World := ⟨w.map, w.left, m, w.ren, Mem.alloc_right_inject w.inj ha⟩
        have hu : w ≤ u := ⟨fun h => h, fun h k => by rw [h] at k; contradiction, fun h => h,
          fun h => (valid_alloc ha).mpr (.inr h), fun _ h => Mem.perm_alloc_1 _ _ _ _ _ ha _ _ _ _ h⟩
        obtain ⟨v, hv, hl', hr', hE, ho, hf⟩ := allocate_merge fs u h hlive' hpos
        have hb : valid_block u.right b := (valid_alloc ha).mpr (.inl rfl)
        simp only [List.filter_cons, hi, Bool.false_eq_true, if_false]
        refine ⟨v, w.le_trans hu hv, hl', hr', hE, fun s hs' => ?_, fun s hs' hp => ?_⟩
        · rcases List.mem_cons.mp hs' with rfl | hs'
          · exact (show Owned u _ from ⟨hb, fun o h₁ h₂ => Mem.perm_alloc_2 _ _ _ _ _ ha _ _ ⟨h₁, h₂⟩⟩).mono hv
          · exact ho s hs'
        · rcases List.mem_cons.mp hs' with rfl | hs'
          · exact vacant_le hv hb fun c d hc =>
              Mem.fresh_block_alloc _ _ _ _ _ ha (Mem.valid_block_inject_2 hc w.inj)
          · exact hf s hs' hp

/-- The object for a name and its size. -/
theorem lookup_allocate {i : Nat} {p : C.ident × C.typ} : ∀ {F : List (C.ident × C.typ)} {fs} {m : Mem},
    sizes N true F = some fs → F.find? (fun p => p.1.stamp == i) = some p →
      ∃ ct σ, N.type p.2 = some ct ∧ (allocate fs m).1.lookup i = some (σ, N.size ct)
  | [], _, _, _, h => by simp at h
  | q :: F, fs, m, hs, h => by
      simp only [sizes, List.mapM_cons] at hs
      obtain ⟨d, hd, hs⟩ := Option.bind_eq_some_iff.mp hs
      obtain ⟨fs', hs', hs⟩ := Option.bind_eq_some_iff.mp hs
      obtain ⟨ct, ht, hd⟩ := Option.bind_eq_some_iff.mp hd
      cases hd; cases hs
      simp only [allocate, List.lookup_cons]
      rw [List.find?_cons] at h
      split at h
      · rename_i hq
        cases h
        rw [beq_iff_eq] at hq
        refine ⟨ct, (Mem.alloc m 0 (N.size ct)).2, ht, ?_⟩
        rw [show (i == p.1.stamp) = true by rw [beq_iff_eq, hq]]; rfl
      · rename_i hq
        obtain ⟨ct', σ, h₁, h₂⟩ := lookup_allocate hs' h
        refine ⟨ct', σ, h₁, ?_⟩
        rw [show (i == q.1.stamp) = false by rw [beq_eq_false_iff_ne]; rw [beq_eq_false_iff_ne] at hq; omega]
        exact h₂

/-- The new objects are the ones that `pass` expects. -/
theorem supplied_sited {Γ' : Ctx} (hN : Γ'.names = N) {F : List (C.ident × C.typ)} {fs} {m : Mem}
    (hs : sizes N true F = some fs) (hE : Γ'.slots = (allocate fs m).1) : ∀ {ts : List C.typ} {k : Nat},
      supplied N base F k ts → Sited Γ' base k ts
  | [], _, _ => trivial
  | t :: ts, k, h => by
      simp only [supplied, Bool.and_eq_true] at h
      obtain ⟨h, h'⟩ := h
      split at h
      · rename_i p hp
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨ct, σ, h₁, h₂⟩ := lookup_allocate (m := m) hs hp
        exact ⟨⟨ct, σ, by rw [hN, ← h.2, h₁], by rw [hE, hN]; exact h₂⟩, supplied_sited hN hs hE h'⟩
      · contradiction

theorem sizes_some {F : List (C.ident × C.typ)} (h : F.all fun p => (N.type p.2).isSome) :
    ∃ fs, sizes N true F = some fs ∧ (∀ d ∈ fs, d.2.2 = true) := by
  induction F with
  | nil => exact ⟨[], rfl, by simp⟩
  | cons p F ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨ct, ht⟩ := Option.isSome_iff_exists.mp h.1
    obtain ⟨fs, hs, hl⟩ := ih h.2
    refine ⟨(p.1.stamp, N.size ct, true) :: fs, ?_, by simpa using hl⟩
    simp only [sizes] at hs
    simp only [sizes, List.mapM_cons, hs, ht]; rfl

theorem sizes_filter {p : Nat → Bool} : ∀ {F : List (C.ident × C.typ)} {fs}, sizes N true F = some fs →
    sizes N true (F.filter fun q => p q.1.stamp) = some (fs.filter fun d => p d.1)
  | [], _, h => by cases h; rfl
  | q :: F, _, h => by
      simp only [sizes, List.mapM_cons] at h
      obtain ⟨d, hd, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨fs, hs, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨ct, ht, hd⟩ := Option.bind_eq_some_iff.mp hd
      cases hd; cases h
      have ih := sizes_filter (p := p) hs
      simp only [sizes] at ih
      simp only [List.filter_cons]
      split
      · simp only [sizes, List.mapM_cons, ht, ih]; rfl
      · exact ih

/-! ## Parameters -/

theorem bindParams_filter {p : Nat → Bool} : ∀ {ps : List (C.ident × C.typ)} {E : List (Nat × Block × Int)}
    {rest : List Nat} {vs : List Val} {m m' : Mem}, E.map (·.1) = ps.map (·.1.stamp) ++ rest →
    ps.all (fun q => p q.1.stamp) → bindParams N ps (E.filter fun s => p s.1) vs m = some m' →
      bindParams N ps E vs m = some m'
  | [], E, _, [], _, _, _, _, h => by simp only [bindParams] at h ⊢; exact h
  | [], _, _, _ :: _, _, _, _, _, h => by simp [bindParams] at h
  | _ :: _, [], _, _, _, _, he, _, _ => by simp at he
  | (i, t) :: ps, (j, b, n) :: E, rest, vs, m, m', he, hp, h => by
      simp only [List.map_cons, List.cons_append, List.cons.injEq] at he
      obtain ⟨rfl, he⟩ := he
      simp only [List.all_cons, Bool.and_eq_true] at hp
      simp only [List.filter_cons, hp.1, if_true] at h
      cases vs with
      | nil => simp [bindParams] at h
      | cons v vs =>
        simp only [bindParams] at h ⊢
        obtain ⟨ct, h₁, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨x, h₂, h⟩ := Option.bind_eq_some_iff.mp h
        exact Option.bind_eq_some_iff.mpr ⟨ct, h₁, Option.bind_eq_some_iff.mpr ⟨x, h₂, bindParams_filter he hp.2 h⟩⟩

/-! ## Exit -/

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

/-- As `leave_function`, with more objects on the right. -/
theorem leave_merge {p : Nat → Bool} (hw : w ≤ u) {E E' : List (Nat × Block × Int)}
    (hE : SlotsRel u E (E'.filter fun s => p s.1)) (hd : (E'.map (·.2.1)).Nodup)
    (hf : ∀ s ∈ E', ¬ valid_block w.right s.2.1) (ho : ∀ s ∈ E', Owned u s)
    (hv : ∀ s ∈ E', p s.1 = false → ∀ c d, u.map c ≠ some (s.2.1, d)) (n : Nat) {m : Mem}
    (h : Mem.free_list (exit ((E.drop n).map (·.2.1)) u.left) ((E.take n).map whole) = some m) :
    ∃ v : World, w ≤ v ∧ v.map = u.map ∧ m = v.left ∧
      Mem.free_list u.right (E'.map whole) = some v.right := by
  have hperm := List.filter_append_perm (fun s : Nat × Block × Int => p s.1) E'
  have hd' := (hperm.map (·.2.1)).nodup_iff.mpr hd
  rw [List.map_append, List.nodup_append] at hd'
  obtain ⟨z, hz, hzmap, rfl, hfree⟩ := leave_function hw hE hd'.1
    (fun s hs => hf s (List.mem_filter.mp hs).1) n h
  have facts := free_list_facts _ hfree
  have hF : ∀ s ∈ E'.filter (fun s => !p s.1), s ∈ E' ∧ p s.1 = false := fun s hs => by
    simpa using List.mem_filter.mp hs
  obtain ⟨v, hv', hvmap, hvl, hfree'⟩ := free_more (F := E'.filter fun s => !p s.1) hz hd'.2.1
    (fun s hs o h₁ h₂ => by
      refine facts.2.2 _ _ _ _ (fun hb => ?_) ((ho s (hF s hs).1).own o h₁ h₂)
      obtain ⟨x, hx, he⟩ := List.mem_map.mp hb
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
      exact hd'.2.2 _ (List.mem_map.mpr ⟨t, ht, rfl⟩) _ (List.mem_map.mpr ⟨s, hs, rfl⟩) he)
    (fun s hs => by rw [hzmap]; exact hv s (hF s hs).1 (hF s hs).2) (fun s hs => hf s (hF s hs).1)
  refine ⟨v, hv', hvmap.trans hzmap, hvl, Mem.free_list_perm (hperm.map whole) ?_ ?_⟩
  · rw [List.map_map]
    exact (hperm.map (·.2.1)).nodup_iff.mpr hd
  · rw [List.map_append, free_list_append, hfree]; exact hfree'

end LCC.Cparser.CSemantics.Objects.Temp
