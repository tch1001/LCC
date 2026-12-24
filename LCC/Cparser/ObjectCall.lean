/-
  Functions and calls in related worlds. `lower f` is a function with the
  normal form of the body and all objects in its header. Every function
  is simulated by its lowered form: `call_sim`.
-/
import LCC.Cparser.ObjectFlat

namespace LCC.Cparser.CSemantics.Objects
open Mem (Renaming perm valid_block)
open Scalars (Fits Target holds here asBlock)

def declared (d : C.ident × C.typ) : C.decl := .mk .Storage_auto d.1 d.2 none

def lower (N : Names) (f : C.fundef) : C.fundef :=
  { f with
    fd_locals := f.fd_locals ++ (nested f.fd_body).map declared
    fd_body := asBlock (flat N f.fd_body) }

variable {N : Names} {f : C.fundef} {w : World}

theorem lower_frame : frame (lower N f) = frame f ++ nested f.fd_body := by
  simp only [frame, lower, List.map_append, List.map_map, List.append_assoc]
  congr 2
  exact (List.map_congr_left fun d _ => rfl).trans (List.map_id _)

theorem lower_nested : nested (lower N f).fd_body = [] := by
  simp only [lower, nested_asBlock, flat_nested]

theorem lower_type : funType N (lower N f) = funType N f := rfl

theorem lower_header : header (lower N f) = header f := rfl

/-! ## Entry -/

/-- The same object, which is alive on the right. -/
def EntryRel (d d' : Nat × Int × Bool) : Prop := d.1 = d'.1 ∧ d.2.1 = d'.2.1 ∧ d'.2.2 = true

theorem sizes_append (live : Bool) (xs ys : List (C.ident × C.typ)) :
    sizes N live (xs ++ ys) =
      (sizes N live xs).bind fun a => (sizes N live ys).map fun b => a ++ b := by
  induction xs with
  | nil => simp [sizes]
  | cons x xs ih =>
    simp only [sizes, List.cons_append, List.mapM_cons] at ih ⊢
    cases N.type x.2 with
    | none => rfl
    | some t =>
      simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def] at ih ⊢
      rw [ih]
      simp only [Option.bind_assoc]
      congr 1; funext a
      cases (List.mapM (fun p => (N.type p.2).bind fun t => some (p.1.stamp, N.size t, live)) ys) <;>
        rfl

theorem sizes_rel (live : Bool) : ∀ {ps : List (C.ident × C.typ)} {ds},
    sizes N live ps = some ds → ∃ ds', sizes N true ps = some ds' ∧ ListForall2 EntryRel ds ds'
  | [], ds, h => by cases h; exact ⟨[], rfl, .nil⟩
  | p :: ps, ds, h => by
      simp only [sizes, List.mapM_cons] at h
      obtain ⟨d, hd, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨es, hes, h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      obtain ⟨t, ht, hd⟩ := Option.bind_eq_some_iff.mp hd
      cases hd
      obtain ⟨es', hes', hr⟩ := sizes_rel live hes
      simp only [sizes] at hes'
      refine ⟨(p.1.stamp, N.size t, true) :: es', ?_, .cons ⟨rfl, rfl, rfl⟩ hr⟩
      simp only [sizes, List.mapM_cons, hes', ht]
      rfl

theorem forall2_append {α β} {P : α → β → Prop} {xs ys : List α} {xs' ys' : List β}
    (h : ListForall2 P xs xs') (k : ListForall2 P ys ys') : ListForall2 P (xs ++ ys) (xs' ++ ys') := by
  induction h with
  | nil => exact k
  | cons ha _ ih => exact .cons ha ih

theorem valid_alloc {m m' : Mem} {lo n : Int} {b c : Block} (h : Mem.alloc m lo n = (m', b)) :
    valid_block m' c ↔ c = b ∨ valid_block m c := by
  constructor
  · intro hc
    exact (Mem.valid_block_alloc_inv m lo n m' b h c hc)
  · rintro (rfl | hc)
    · exact Mem.valid_new_block m lo n m' _ h
    · exact Mem.valid_block_alloc m lo n m' b h c hc

/-- New blocks differ from each other and from the old ones. -/
theorem allocate_fresh : ∀ (ds : List (Nat × Int × Bool)) (m : Mem),
    (∀ s ∈ (allocate ds m).1, ¬ valid_block m s.2.1) ∧ ((allocate ds m).1.map (·.2.1)).Nodup ∧
      (allocate ds m).1.length = ds.length
  | [], _ => ⟨by simp [allocate], by simp [allocate], rfl⟩
  | (i, n, live) :: ds, m => by
      cases ha : Mem.alloc m 0 (if live then n else 0) with
      | mk m₁ b =>
      obtain ⟨h₁, h₂, h₃⟩ := allocate_fresh ds m₁
      simp only [allocate, ha]
      refine ⟨?_, ?_, by simp [h₃]⟩
      · intro s hs
        rcases List.mem_cons.mp hs with rfl | hs
        · exact Mem.fresh_block_alloc m _ _ m₁ b ha
        · exact fun hv => h₁ s hs ((valid_alloc ha).mpr (.inr hv))
      · simp only [List.map_cons, List.nodup_cons]
        refine ⟨fun hb => ?_, h₂⟩
        obtain ⟨s, hs, he⟩ := List.mem_map.mp hb
        exact h₁ s hs (he ▸ (valid_alloc ha).mpr (.inl rfl))

theorem alloc_sim (w : World) (lo : Int) {n k : Int} (h : n ≤ k) :
    ∃ u, w ≤ u ∧ (Mem.alloc w.left lo n).1 = u.left ∧ (Mem.alloc w.right lo k).1 = u.right ∧
      u.maps (Mem.alloc w.left lo n).2 (Mem.alloc w.right lo k).2 := by
  cases hl : Mem.alloc w.left lo n with
  | mk m b =>
  cases hr : Mem.alloc w.right lo k with
  | mk m' b' =>
  obtain ⟨j, m₂, b₂, hr₂, hi, hj, hb, ho⟩ :=
    Mem.alloc_parallel_inject w.inj hl (Int.le_refl lo) h
  rw [hr] at hr₂
  cases hr₂
  have hf : ¬ valid_block w.left b := Mem.fresh_block_alloc _ _ _ _ _ hl
  have hf' : ¬ valid_block w.right b' := Mem.fresh_block_alloc _ _ _ _ _ hr
  have hren : Renaming j := by
    constructor
    · intro c c' d hc
      by_cases he : c = b
      · subst he; rw [hb] at hc; cases hc; rfl
      · rw [ho c he] at hc; exact w.ren.delta hc
    · intro c₁ c₂ c' d e h₁ h₂
      have hv : ∀ {c d}, c ≠ b → j c = some (c', d) → valid_block w.right c' := fun hn h =>
        Mem.valid_block_inject_2 (ho _ hn ▸ h) w.inj
      by_cases e₁ : c₁ = b <;> by_cases e₂ : c₂ = b
      · rw [e₁, e₂]
      · subst e₁; rw [hb] at h₁; cases h₁; exact absurd (hv e₂ h₂) hf'
      · subst e₂; rw [hb] at h₂; cases h₂; exact absurd (hv e₁ h₁) hf'
      · rw [ho c₁ e₁] at h₁; rw [ho c₂ e₂] at h₂; exact w.ren.inj h₁ h₂
  refine ⟨⟨j, m, m', hren, hi⟩, ⟨fun h => hj _ _ _ h, ?_, fun h => (valid_alloc hl).mpr (.inr h),
    fun h => (valid_alloc hr).mpr (.inr h), fun hv h => h.alloc hv hr⟩,
    rfl, rfl, hb⟩
  intro c c' d h₁ h₂
  by_cases he : c = b
  · subst he
    simp only at h₂
    rw [hb] at h₂; cases h₂
    exact ⟨hf, hf'⟩
  · simp only [ho c he] at h₂; rw [h₁] at h₂; contradiction

theorem allocate_sim (hs : ∀ d : Nat × Int × Bool, d ∈ ds → 0 ≤ d.2.1)
    (h : ListForall2 EntryRel ds ds') (w : World) :
    ∃ u, w ≤ u ∧ (allocate ds w.left).2 = u.left ∧ (allocate ds' w.right).2 = u.right ∧
      SlotsRel u (allocate ds w.left).1 (allocate ds' w.right).1 := by
  induction h generalizing w with
  | nil => exact ⟨w, w.le_refl, rfl, rfl, .nil⟩
  | cons hd _ ih =>
    rename_i d d' ds ds' _
    rcases d with ⟨i, n, live⟩
    rcases d' with ⟨_, _, _⟩
    obtain ⟨rfl, rfl, rfl⟩ := hd
    have hn : 0 ≤ n := hs (i, n, live) (by simp)
    obtain ⟨u, hu, hl, hr, hb⟩ := alloc_sim w 0 (n := if live then n else 0) (k := n)
      (by split <;> omega)
    obtain ⟨v, hv, hl', hr', hE⟩ := ih (fun d hd => hs d (by simp [hd])) u
    simp only [allocate, hl, hr, if_true]
    have hs : SlotRel u (i, (Mem.alloc w.left 0 (if live then n else 0)).2, n)
        (i, (Mem.alloc w.right 0 n).2, n) := by
      refine ⟨rfl, hb, rfl, ?_⟩
      rw [← hr]
      exact Mem.owns_alloc rfl
    exact ⟨v, w.le_trans hu hv, hl', hr', .cons (hs.mono hv) hE⟩

theorem bindParams_sim : ∀ (ps : List (C.ident × C.typ)) {E E' : List (Nat × Block × Int)}
    {vs vs' : List Val} (w : World), SlotsRel w E E' → ListRel w vs vs' →
    Fits (fun m m' => ∃ u, w ≤ u ∧ m = u.left ∧ m' = u.right)
      (bindParams N ps E vs w.left) (bindParams N ps E' vs' w.right)
  | [], _, _, _, _, w, _, .nil => .some ⟨w, w.le_refl, rfl, rfl⟩
  | [], _, _, _, _, _, _, .cons _ _ => .none
  | _ :: _, _, _, _, _, _, .nil, _ => .none
  | _ :: _, _, _, _, _, _, .cons _ _, .nil => .none
  | (i, t) :: ps, _, _, _, _, w, .cons (a1 := (_, _, _)) (b1 := (_, _, _)) hs hE, .cons hv hvs => by
      simp only [bindParams]
      refine Fits.step fun t _ => (assign_sim hs.2.1 _ hv).bind ?_
      rintro ⟨_, _, _⟩ ⟨_, _, _⟩ ⟨u, hu, rfl, rfl, _, _⟩
      refine (bindParams_sim ps u (SlotsRel.mono hu hE) (ListRel.mono hu hvs)).mono ?_
      rintro _ _ ⟨v, hv, h⟩
      exact ⟨v, w.le_trans hu hv, h⟩

theorem copied_rel {K : Composites} {t : Ctypes.type} {b : Block} {o : Ptrofs} {m : Mem} {v v' : Val}
    {r : Out Unit} (h : assign K t b o v m = some r) (hv : w.rel v v') :
    LogRel w (copied K t v) (copied K t v') := by
  unfold copied
  unfold assign at h
  cases ha : Ctypes.access_mode t with
  | By_copy =>
    simp only [ha] at h
    cases hv with
    | inject_ptr c q c' q' d hc he =>
      obtain ⟨_, h, hc⟩ := w.ptr_rel (.inject_ptr c q c' q' d hc he)
      cases h
      exact .span hc ..
    | _ => cases h
  | _ => exact .nil

/-- The parameters read related bytes, if their initialization has a value. -/
theorem paramReads_rel : ∀ (ps : List (C.ident × C.typ)) {E : List (Nat × Block × Int)}
    {vs vs' : List Val} {m m₁ : Mem}, bindParams N ps E vs m = some m₁ → ListRel w vs vs' →
    LogRel w (paramReads N ps vs) (paramReads N ps vs')
  | [], _, _, _, _, _, _, _ => .nil
  | _ :: _, _, _, _, _, _, _, .nil => .nil
  | _ :: _, [], _, _, _, _, h, .cons _ _ => by cases h
  | (_, t) :: ps, (_, _, _) :: _, _, _, _, _, h, .cons hv hvs => by
      simp only [bindParams] at h
      obtain ⟨t, ht, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨_, _, _⟩, ha, h⟩ := Option.bind_eq_some_iff.mp h
      simp only [paramReads, ht]
      exact .append (copied_rel ha hv) (paramReads_rel ps h hvs)

/-! ## Jumps -/

theorem finish_sim (R : Ctypes.type) {e e' : String → Mem → Option (Out Flow)} :
    ∀ {n n' : Nat}, n ≤ n' → ∀ (w : World), (∀ l, Next w FlowRel (e l) (e' l)) →
      ∀ {o o'}, Later w FlowRel o o' → Sim w World.rel (finish R e n o) (finish R e' n' o')
  | n, n', hn, w, he, (o, _, X), (o', _, X'), ⟨u, hu, h₁, h₂, hX, ho⟩ => by
      dsimp only at h₁ h₂; subst h₁ h₂
      cases ho with
      | normal =>
        simp only [finish]
        split
        · exact Sim.done hu hX (.val_inject_undef _)
        · exact .none
      | returned hv => simp only [finish]; exact Sim.done hu hX hv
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
            refine Sim.trans hu ((he l u hu).bind fun _ _ ho => after_sim hX ?_)
            exact finish_sim R (Nat.le_of_succ_le_succ hn) u (fun l => (he l).mono hu) ho

/-! ## Exit -/

/-- The range of an object for `free_list`. -/
def whole (s : Nat × Block × Int) : Block × Int × Int := (s.2.1, 0, s.2.2)

theorem free_list_append (xs ys : List (Block × Int × Int)) (m : Mem) :
    Mem.free_list m (xs ++ ys) = (Mem.free_list m xs).bind (Mem.free_list · ys) := by
  induction xs generalizing m with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨b, lo, hi⟩
    simp only [List.cons_append, Mem.free_list]
    cases Mem.free m b lo hi with
    | none => rfl
    | some m => exact ih m

theorem free_list_facts : ∀ (xs : List (Block × Int × Int)) {m m' : Mem},
    Mem.free_list m xs = some m' → m'.nextblock = m.nextblock ∧
      (∀ b ofs k p, perm m' b ofs k p → perm m b ofs k p) ∧
      ∀ b ofs k p, b ∉ xs.map (·.1) → perm m b ofs k p → perm m' b ofs k p
  | [], m, m', h => by cases h; exact ⟨rfl, fun _ _ _ _ h => h, fun _ _ _ _ _ h => h⟩
  | (b, lo, hi) :: xs, m, m', h => by
      simp only [Mem.free_list] at h
      cases hf : Mem.free m b lo hi with
      | none => rw [hf] at h; contradiction
      | some m₁ =>
        rw [hf] at h
        obtain ⟨h₁, h₂, h₃⟩ := free_list_facts xs h
        refine ⟨h₁.trans (Mem.nextblock_free _ _ _ _ _ hf), fun c o k p hp =>
          Mem.perm_free_3 _ _ _ _ _ hf _ _ _ _ (h₂ _ _ _ _ hp), fun c o k p hc hp => ?_⟩
        simp only [List.map_cons, List.mem_cons, not_or] at hc
        exact h₃ _ _ _ _ hc.2 (Mem.perm_free_1 _ _ _ _ _ hf _ _ _ _ (.inl hc.1) hp)

/-- Freeing corresponding objects. -/
theorem free_both {j : Val.Meminj} : ∀ {E E' : List (Nat × Block × Int)},
    ListForall2 (fun s s' => j s.2.1 = some (s'.2.1, 0) ∧ s.2.2 = s'.2.2) E E' →
    ∀ {m m₁ m' : Mem}, Mem.inject j m m' → Mem.free_list m (E.map whole) = some m₁ →
      ∃ m₁', Mem.free_list m' (E'.map whole) = some m₁' ∧ Mem.inject j m₁ m₁'
  | _, _, .nil, m, m₁, m', hi, h => by cases h; exact ⟨m', rfl, hi⟩
  | _, _, .cons (a1 := s) (b1 := s') hs hE, m, m₁, m', hi, h => by
      simp only [List.map_cons, whole, Mem.free_list] at h ⊢
      cases hf : Mem.free m s.2.1 0 s.2.2 with
      | none => rw [hf] at h; contradiction
      | some m₂ =>
        rw [hf] at h
        obtain ⟨m₂', hf', hi'⟩ := Mem.free_parallel_inject hi hf hs.1
        simp only [Int.add_zero, hs.2] at hf'
        rw [hf']
        exact free_both hE hi' h

/-- Freeing objects that are gone on the left. -/
theorem free_right {j : Val.Meminj} : ∀ {E' : List (Nat × Block × Int)} {m m' : Mem},
    Mem.inject j m m' → (E'.map (·.2.1)).Nodup →
    (∀ s ∈ E', Mem.Owns m' s.2.1 s.2.2) →
    (∀ s ∈ E', ∀ b d o k p, j b = some (s.2.1, d) → ¬ perm m b o k p) →
      ∃ m₁', Mem.free_list m' (E'.map whole) = some m₁' ∧ Mem.inject j m m₁'
  | [], m, m', hi, _, _, _ => ⟨m', rfl, hi⟩
  | s :: E', m, m', hi, hd, hp, hn => by
      simp only [List.map_cons, List.nodup_cons] at hd
      obtain ⟨m₂, hf⟩ := Mem.range_perm_free m' s.2.1 0 s.2.2 fun o ho =>
        (hp s (by simp)).own o ho.1 ho.2
      have hi' := Mem.free_right_inject hi hf fun b d o k p hj hp _ _ =>
        hn s (by simp) b d o k p hj hp
      simp only [List.map_cons, whole, Mem.free_list, hf]
      refine free_right hi' hd.2 (fun t ht => ⟨fun o ho h => ?_, fun o h₁ h₂ => ?_⟩) fun t ht => hn t (by simp [ht])
      · exact (hp t (by simp [ht])).start o ho (Mem.perm_free_3 _ _ _ _ _ hf _ _ _ _ h)
      refine Mem.perm_free_1 _ _ _ _ _ hf _ _ _ _ (.inl fun he => hd.1 ?_)
        ((hp t (by simp [ht])).own o h₁ h₂)
      exact List.mem_map.mpr ⟨t, ht, he⟩

theorem exit_perm : ∀ (bs : List Block) {m : Mem} {b : Block} {o : Int} {k : PermKind}
    {p : Permission}, perm (exit bs m) b o k p → b ∉ bs ∧ perm m b o k p
  | [], _, _, _, _, _, h => ⟨by simp, h⟩
  | c :: bs, m, b, o, k, p, h => by
      have h := exit_perm bs (m := Mem.retire m c) h
      have h' := Mem.perm_retire.mp h.2
      exact ⟨by simp [h.1, h'.1], h'.2⟩

theorem forall2_take {α β} {P : α → β → Prop} {xs : List α} {ys : List β} (h : ListForall2 P xs ys)
    (n : Nat) : ListForall2 P (xs.take n) (ys.take n) ∧ ListForall2 P (xs.drop n) (ys.drop n) := by
  induction h generalizing n with
  | nil => simp only [List.take_nil, List.drop_nil]; exact ⟨.nil, .nil⟩
  | cons ha hs ih =>
    cases n with
    | zero => exact ⟨.nil, .cons ha hs⟩
    | succ n => exact ⟨.cons ha (ih n).1, (ih n).2⟩

theorem forall2_mono {α β} {P Q : α → β → Prop} {xs : List α} {ys : List β}
    (h : ListForall2 P xs ys) (k : ∀ a b, P a b → Q a b) : ListForall2 Q xs ys := by
  induction h with
  | nil => exact .nil
  | cons ha _ ih => exact .cons (k _ _ ha) ih

theorem forall2_right {α β} {P : α → β → Prop} {xs : List α} {ys : List β}
    (h : ListForall2 P xs ys) : ∀ y ∈ ys, ∃ x ∈ xs, P x y := by
  induction h with
  | nil => simp
  | cons ha _ ih =>
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨_, by simp, ha⟩
    · obtain ⟨x, hx, hp⟩ := ih y hy; exact ⟨x, by simp [hx], hp⟩

/-- The end of an activation that began in the world `w`: on the left the
    first `n` objects are freed and the others retired, on the right all
    are freed. -/
theorem leave_function {w u : World} (hw : w ≤ u) {E E' : List (Nat × Block × Int)}
    (hE : SlotsRel u E E') (hn : (E'.map (·.2.1)).Nodup)
    (hf : ∀ s ∈ E', ¬ valid_block w.right s.2.1) (n : Nat) {m : Mem}
    (h : Mem.free_list (exit ((E.drop n).map (·.2.1)) u.left) ((E.take n).map whole) = some m) :
    ∃ v : World, w ≤ v ∧ v.map = u.map ∧ m = v.left ∧
      Mem.free_list u.right (E'.map whole) = some v.right := by
  have hsplit := forall2_take hE n
  -- the injection after the retirement
  have hi : ∀ (bs : List Block) (m : Mem), Mem.inject u.map m u.right →
      Mem.inject u.map (exit bs m) u.right := by
    intro bs
    induction bs with
    | nil => exact fun _ h => h
    | cons b bs ih => exact fun m h => ih _ (Mem.retire_inject u.ren h b)
  have hi := hi ((E.drop n).map (·.2.1)) u.left u.inj
  obtain ⟨m₁, hf₁, hi₁⟩ := free_both (forall2_mono hsplit.1 fun s s' h => ⟨h.2.1, h.2.2.1⟩) hi h
  have facts := free_list_facts _ h
  have facts₁ := free_list_facts _ hf₁
  have hmem : ∀ {b}, b ∈ (E'.take n).map (·.2.1) ∨ b ∈ (E'.drop n).map (·.2.1) →
      ∃ s ∈ E', s.2.1 = b := by
    rintro b (hb | hb)
    · obtain ⟨s, hs, he⟩ := List.mem_map.mp hb; exact ⟨s, List.mem_of_mem_take hs, he⟩
    · obtain ⟨s, hs, he⟩ := List.mem_map.mp hb; exact ⟨s, List.mem_of_mem_drop hs, he⟩
  have hdis : ∀ s ∈ E'.drop n, s.2.1 ∉ (E'.take n).map (·.2.1) := by
    intro s hs hb
    rw [← List.take_append_drop n E', List.map_append, List.nodup_append] at hn
    exact hn.2.2 _ hb _ (List.mem_map.mpr ⟨s, hs, rfl⟩) rfl
  have hw₁ : ∀ xs : List (Nat × Block × Int), (xs.map whole).map (·.1) = xs.map (·.2.1) := by
    intro xs; simp [whole]
  obtain ⟨m₂, hf₂, hi₂⟩ := free_right hi₁
    (E' := E'.drop n) (List.Nodup.sublist ((List.drop_sublist n E').map _) hn)
    (fun s hs => by
      obtain ⟨t, ht, hr⟩ := forall2_right hsplit.2 s hs
      refine ⟨fun o ho h => hr.2.2.2.start o ho (facts₁.2.1 _ _ _ _ h), fun o h₁ h₂ => ?_⟩
      refine facts₁.2.2 _ _ _ _ (by rw [hw₁]; exact hdis s hs) (hr.2.2.2.own o h₁ ?_)
      rw [hr.2.2.1]; exact h₂)
    (fun s hs b d o k p hj hp => by
      obtain ⟨t, ht, hr⟩ := forall2_right hsplit.2 s hs
      have : b = t.2.1 := u.ren.inj hj hr.2.1
      subst this
      exact (exit_perm _ (facts.2.1 _ _ _ _ hp)).1 (List.mem_map.mpr ⟨t, ht, rfl⟩))
  have facts₂ := free_list_facts _ hf₂
  have hall : Mem.free_list u.right (E'.map whole) = some m₂ := by
    conv => lhs; rw [← List.take_append_drop n E', List.map_append, free_list_append, hf₁]
    exact hf₂
  have factsAll := free_list_facts _ hall
  have hnl : m.nextblock = u.left.nextblock := by
    rw [facts.1]
    have : ∀ (bs : List Block) (m : Mem), (exit bs m).nextblock = m.nextblock := by
      intro bs
      induction bs with
      | nil => exact fun _ => rfl
      | cons b bs ih => exact fun m => ih _
    exact this _ _
  refine ⟨⟨u.map, m, m₂, u.ren, hi₂⟩, ⟨hw.incr, hw.fresh, fun hv => ?_, fun hv => ?_,
    fun hv hp => ?_⟩, rfl, rfl, hall⟩
  · simpa [valid_block, hnl] using hw.left hv
  · simpa [valid_block, factsAll.1] using hw.right hv
  · refine (hw.keeps hv hp).of_iff fun o k p => ⟨factsAll.2.1 _ _ _ _, factsAll.2.2 _ _ _ _ fun hb => ?_⟩
    rw [hw₁] at hb
    obtain ⟨s, hs, he⟩ := List.mem_map.mp hb
    exact hf s hs (he ▸ hv)

/-! ## Activations -/

variable {φ ψ : Oracle} {Λ Λ' : Layout} {n n' : Nat}

theorem sizes_pos (live : Bool) {ps : List (C.ident × C.typ)} {ds} (h : sizes N live ps = some ds) :
    ∀ d ∈ ds, 0 ≤ d.2.1 := by
  induction ps generalizing ds with
  | nil => cases h; simp
  | cons p ps ih =>
    simp only [sizes, List.mapM_cons] at h
    obtain ⟨d, hd, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨es, hes, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    obtain ⟨t, _, hd⟩ := Option.bind_eq_some_iff.mp hd
    cases hd
    intro d hd
    rcases List.mem_cons.mp hd with rfl | hd
    · exact Ctypes.sizeof_pos _ _
    · exact ih hes d hd

/-- A function and its lowered form, in related worlds. -/
theorem runFun_sim (hφ : OracleRel w φ ψ) (hΛ : LayoutRel w Λ Λ') (hn : n ≤ n') {vs vs' : List Val}
    (hvs : ListRel w vs vs') :
    Sim w World.rel (runFun N Λ φ n f vs w.left) (runFun N Λ' ψ n' (lower N f) vs' w.right) := by
  unfold runFun
  refine guard_fits (fun h => h) fun _ => ?_
  change Sim w World.rel (_ >>= _) (N.type f.fd_ret >>= _)
  refine Fits.step fun R _ => ?_
  intro r hr
  obtain ⟨ds, hds, hr⟩ := Option.bind_eq_some_iff.mp hr
  obtain ⟨is, his, hr⟩ := Option.bind_eq_some_iff.mp hr
  obtain ⟨ds', hds', hd⟩ := sizes_rel true hds
  obtain ⟨is', his', hi⟩ := sizes_rel false his
  rw [hds] at hds'; cases hds'
  have hframe : sizes N true (frame (lower N f)) = some (ds ++ is') := by
    rw [lower_frame, sizes_append, hds, his']; rfl
  have hinner : sizes N false (nested (lower N f).fd_body) = some [] := by rw [lower_nested]; rfl
  rw [hframe, hinner]
  simp only [Option.bind_eq_bind, Option.bind_some, List.append_nil]
  have hpos : ∀ d ∈ ds ++ is, 0 ≤ d.2.1 := fun d h => (List.mem_append.mp h).elim
    (sizes_pos true hds d) (sizes_pos false his d)
  obtain ⟨u, hu, hl, hr', hE⟩ := allocate_sim hpos (forall2_append hd hi) w
  have hfresh := allocate_fresh (ds ++ is') w.right
  have hlen := allocate_fresh (ds ++ is) w.left
  revert hr
  generalize ha : allocate (ds ++ is) w.left = p at *
  generalize ha' : allocate (ds ++ is') w.right = p' at *
  rcases p with ⟨E, m⟩
  rcases p' with ⟨E', m'⟩
  dsimp only at hl hr' hE hfresh hlen
  subst hl hr'
  dsimp only
  intro hr
  obtain ⟨m₂, hb, hr⟩ := Option.bind_eq_some_iff.mp hr
  obtain ⟨m₂', hb', u₂, hu₂, rfl, rfl⟩ := bindParams_sim f.fd_params u hE (hvs.mono hu) _ hb
  have hw₂ := w.le_trans hu hu₂
  have hΓ : CtxRel u₂ ⟨N, Λ, φ, E⟩ ⟨N, Λ', ψ, E'⟩ :=
    ⟨rfl, hΛ.mono hw₂, hφ.mono hw₂, SlotsRel.mono hu₂ hE⟩
  obtain ⟨o, ho, hr⟩ := Option.bind_eq_some_iff.mp hr
  obtain ⟨⟨v, m₃, X⟩, hx, hr⟩ := Option.bind_eq_some_iff.mp hr
  obtain ⟨m₄, hf, hr⟩ := Option.bind_eq_some_iff.mp hr
  cases hr
  obtain ⟨o', ho', hoo⟩ := run_flat (R := R) hn f.fd_body u₂ hΓ o ho
  have hj : ∀ l, Next u₂ FlowRel
      (fun m => resume ⟨N, Λ, φ, E⟩ R n (.label l) m f.fd_body)
      (fun m => resume ⟨N, Λ', ψ, E'⟩ R n' (.label l) m (asBlock (flat N f.fd_body))) := by
    intro l u₃ hu₃ q hq
    obtain ⟨q', hq', hqq⟩ := resume_flat hn f.fd_body (.label l) (resume_has hq) u₃ (hΓ.mono hu₃) q hq
    exact ⟨q', by dsimp only; rw [resume_flat_block]; exact hq', hqq⟩
  obtain ⟨⟨v', _, X'⟩, hx', u₄, hu₄, h₁, rfl, hX, hv⟩ := finish_sim R hn u₂ hj hoo _ hx
  dsimp only at h₁ hX hv
  subst h₁
  have hw₄ := w.le_trans hw₂ hu₄
  obtain ⟨z, hz, hmap, rfl, hfree⟩ := leave_function hw₄ (SlotsRel.mono (u.le_trans hu₂ hu₄) hE)
    hfresh.2.1 hfresh.1 ds.length hf
  have hlen' : E'.length = (ds ++ is').length := hfresh.2.2
  refine ⟨(v', z.right, settle (before w.right.nextblock (paramReads N f.fd_params vs' ++ X'))), ?_, z, hz, rfl, rfl, ?_, ?_⟩
  · change (bindParams N f.fd_params E' vs' u.right).bind _ = _
    rw [hb', Option.bind_some]
    refine Option.bind_eq_some_iff.mpr ⟨o', by rw [← ho']; exact run_flat_block .., ?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨_, hx', ?_⟩
    dsimp only
    rw [List.drop_of_length_le (by omega), List.take_of_length_le (by omega)]
    refine Option.bind_eq_some_iff.mpr ⟨_, hfree, rfl⟩
  · have := (((paramReads_rel f.fd_params hb (hvs.mono hw₄)).append hX).before hw₄).settle
    exact forall2_mono this fun a b h => h.mono (by simp only [World.maps, hmap]; exact id)
  · change Val.inject z.map v v'
    rw [hmap]; exact hv

/-- The functions of the unit on the left are lowered on the right. -/
def CodeRel (N : Names) (w : World) (code code' : Block → Option C.fundef) : Prop :=
  ∀ b f, code b = some f → ∃ b', w.maps b b' ∧ code' b' = some (lower N f)

theorem call_sim {code code' : Block → Option C.fundef} (hc : CodeRel N w code code')
    (hΛ : LayoutRel w Λ Λ') : ∀ {n n' : Nat}, n ≤ n' →
      OracleRel w (call N Λ code n) (call N Λ' code' n')
  | 0, _, _ => fun _ _ _ _ _ _ _ _ _ => .none
  | _+1, 0, h => by omega
  | n+1, n'+1, h => by
      intro u hu b b' hb t vs vs' hvs
      have hn := Nat.le_of_succ_le_succ h
      simp only [call]
      intro r hr
      obtain ⟨f, hf, hr⟩ := Option.bind_eq_some_iff.mp hr
      obtain ⟨b₂, hb₂, hf'⟩ := hc b f hf
      have := hb.symm.trans (hb₂.mono hu)
      cases this
      rw [hf']
      exact guard_fits (fun h => h)
        (fun _ => runFun_sim ((call_sim hc hΛ hn).mono hu) (hΛ.mono hu) hn hvs) r hr

/-! ## Functions without inner declarations -/

/-- Lowering does nothing more to a function without declarations. -/
theorem runFun_lower (hf : nested f.fd_body = []) (vs : List Val) (m : Mem) :
    runFun N Λ φ n (lower N f) vs m = runFun N Λ φ n f vs m := by
  have hj : ∀ (Γ : Ctx) (R : Ctypes.type),
      (fun l m => resume Γ R n (.label l) m (asBlock (flat N f.fd_body))) =
        fun l m => resume Γ R n (.label l) m f.fd_body := by
    intro Γ R
    funext l m
    rw [resume_flat_block]
    by_cases h : holds (.label l) f.fd_body
    · exact flat_resume _ hf _ h m
    · rw [resume_none _ _ (by simpa using h),
        resumeList_none _ _ (by rw [flat_holds]; simpa using h)]
  simp only [runFun, lower_header, lower_frame, lower_nested, hf, List.append_nil]
  simp only [lower, run_flat_block, flat_run _ hf, hj]
  rfl

end LCC.Cparser.CSemantics.Objects
