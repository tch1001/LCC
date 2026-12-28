/-
  Two evaluations without an order that update the same integers.

  A description of an evaluation has a footprint: the bytes `X` that it
  touches, the bytes `W` that it modifies, and the slots `R` that it
  updates, that is, whose integer it moves by an amount in a function that
  counts. `W` contains the bytes of the slots. Two descriptions from the
  same cells are apart if neither modifies a byte that the other touches;
  both may update the same slot. The cells after both (`Joins`) are then
  those of one, moved in the common slots by the amounts of the other.

  A description stays valid in cells that differ outside its footprint,
  and whose integers in its slots are moved (`Near`); `Carried` gives the
  cells after it. With these, a step of one operand leaves the description
  of the other valid (`Joins.left`, `Joins.right`), and two evaluations
  in a row that are apart can be described from the same cells
  (`Joins.unseq`).
-/
import LCC.Cfrontend.C2CObjectCells

namespace LCC.Cfrontend.C2CProof.Objects

variable {σ σ' σ₁ σ₂ σ₃ σa σb τ τ' τ₁ τ₂ : Cells} {X W Y V X' X₁ W₁ Y₁ V₁ : Foot}
  {R Q R' R₁ Q₁ : Slots} {r q : Slot} {T U : Trace}

theorem Meets.symm (h : Meets r q) : Meets q r :=
  let ⟨b, o, h₁, h₂⟩ := h; ⟨b, o, h₂, h₁⟩

theorem Clean.mono (h : Clean X R r) (hx : ∀ b o, X' b o → X b o) (hr : ∀ q, R' q → R q) : Clean X' R' r :=
  ⟨fun b o hb hx' => h.1 b o hb (hx b o hx'), fun q hq hm => h.2 q (hr q hq) hm⟩

theorem Compat.mono (h : Compat R Q) (hr : ∀ r, R₁ r → R r) (hq : ∀ r, Q₁ r → Q r) : Compat R₁ Q₁ :=
  fun r q h₁ h₂ hm => h r q (hr r h₁) (hq q h₂) hm

theorem Apart.symm (h : Apart X W R Y V Q T U) : Apart Y V Q X W R U T :=
  ⟨h.2.1, h.1, fun r q h₁ h₂ hm => (h.2.2.1 q r h₂ h₁ hm.symm).symm, h.2.2.2.symm⟩

/-- Without slots on one side this is the former condition. -/
theorem Apart.plain (h₁ : ∀ b o, W b o → ¬ Y b o) (h₂ : ∀ b o, V b o → ¬ X b o) (ht : T = [] ∨ U = []) :
    Apart X W R Y V idle T U := ⟨h₁, h₂, fun _ _ _ h => h.elim, ht⟩

/-- A slot of the second side is one that the first side at most updates. -/
theorem Apart.clean_left (hap : Apart X W R Y V Q T U) (hc : ∀ b o, covers Q b o → V b o) (hq : Q r) :
    Clean X R r :=
  ⟨fun b o hb => hap.2.1 b o (hc b o ⟨r, hq, hb⟩), fun q hr hm => hap.2.2.1 q r hr hq hm.symm⟩

theorem Apart.clean_right (hap : Apart X W R Y V Q T U) (hc : ∀ b o, covers R b o → W b o) (hr : R r) :
    Clean Y Q r :=
  ⟨fun b o hb => hap.1 b o (hc b o ⟨r, hr, hb⟩), fun q hq hm => (hap.2.2.1 r q hr hq hm).symm⟩

/-- A byte that both sides modify is in a slot of both. -/
theorem Apart.shared (hap : Apart X W R Y V Q T U) (h₁ : ∀ b o, W b o → X b o ∨ covers R b o)
    (h₂ : ∀ b o, V b o → Y b o ∨ covers Q b o) {b : Block} {o : Int} (hw : W b o) (hv : V b o) :
    ∃ r, R r ∧ Q r ∧ r.has b o := by
  rcases h₁ b o hw with hx | ⟨r, hr, hx⟩
  · exact absurd hx (hap.2.1 b o hv)
  · rcases h₂ b o hv with hy | ⟨q, hq, hy⟩
    · exact absurd hy (hap.1 b o hw)
    · have := hap.2.2.1 r q hr hq ⟨b, o, hx, hy⟩
      exact ⟨r, hr, this ▸ hq, hx⟩

/-! ## What a description says about the cells -/

/-- The cells before and after an evaluation with the footprint `X`, `W`, `R`:
    what is modified is touched or in a slot, nothing else changes, and a
    slot that is only updated as a whole is moved by an amount. -/
structure Fact (σ σ' : Cells) (X W : Foot) (R : Slots) : Prop where
  sub : ∀ b o, W b o → X b o ∨ covers R b o
  cov : ∀ b o, covers R b o → W b o
  frame : ∀ b o, ¬ W b o → σ' b o = σ b o
  move : ∀ r, Clean X R r → ∃ d, On r σ' (bump r d σ)

/-- No slots. -/
theorem Fact.plain (hs : ∀ b o, W b o → X b o) (hf : ∀ b o, ¬ W b o → σ' b o = σ b o) : Fact σ σ' X W idle :=
  ⟨fun b o h => .inl (hs b o h), fun _ _ ⟨_, h, _⟩ => h.elim, hf,
    fun r hc => ⟨0, by rw [bump_zero]; exact fun b o hb => hf b o fun hw => hc.1 b o hb (hs b o hw)⟩⟩

theorem Fact.still (σ : Cells) : Fact σ σ no no idle := Fact.plain (fun _ _ h => h) fun _ _ _ => rfl

/-- The description modifies no byte of a slot that it does not touch or update. -/
theorem Fact.out (F : Fact σ σ' X W R) (h₁ : ∀ b o, q.has b o → ¬ X b o) (h₂ : ∀ r, R r → ¬ Meets q r) :
    ∀ b o, q.has b o → ¬ W b o := fun b o hb hw =>
  (F.sub b o hw).elim (h₁ b o hb) fun ⟨r, hr, hx⟩ => h₂ r hr ⟨b, o, hb, hx⟩

/-- More bytes looked at. -/
theorem Fact.look (F : Fact σ σ' X W R) (L : Foot) : Fact σ σ' (join X L) W R :=
  ⟨fun b o h => (F.sub b o h).imp_left .inl, F.cov, F.frame,
    fun r hc => F.move r (hc.mono (fun _ _ => .inl) fun _ h => h)⟩

/-- One evaluation after the other. -/
theorem Fact.seq (F₁ : Fact σ σ₁ X W R) (F₂ : Fact σ₁ σ₂ Y V Q) :
    Fact σ σ₂ (join X Y) (join W V) (also R Q) := by
  refine ⟨fun b o h => ?_, fun b o ⟨r, hr, hx⟩ => ?_, fun b o h => ?_, fun r hc => ?_⟩
  · rcases h with h | h
    · exact (F₁.sub b o h).imp .inl fun ⟨r, hr, hx⟩ => ⟨r, .inl hr, hx⟩
    · exact (F₂.sub b o h).imp .inr fun ⟨r, hr, hx⟩ => ⟨r, .inr hr, hx⟩
  · exact hr.imp (fun hr => F₁.cov b o ⟨r, hr, hx⟩) fun hr => F₂.cov b o ⟨r, hr, hx⟩
  · rw [F₂.frame b o fun hv => h (.inr hv), F₁.frame b o fun hw => h (.inl hw)]
  · obtain ⟨d, hd⟩ := F₁.move r (hc.mono (fun _ _ => .inl) fun _ => .inl)
    obtain ⟨e, he⟩ := F₂.move r (hc.mono (fun _ _ => .inr) fun _ => .inr)
    exact ⟨d + e, hd.next he⟩

/-- An access to an object after an evaluation. -/
theorem Fact.access (F : Fact σ σ₁ X W R) (hs : ∀ b o, V b o → Y b o)
    (hf : ∀ b o, ¬ V b o → σ₂ b o = σ₁ b o) : Fact σ σ₂ (join X Y) (join W V) R := by
  refine ⟨fun b o h => ?_, fun b o h => .inl (F.cov b o h), fun b o h => ?_, fun r hc => ?_⟩
  · rcases h with h | h
    · exact (F.sub b o h).imp_left .inl
    · exact .inl (.inr (hs b o h))
  · rw [hf b o fun hv => h (.inr hv), F.frame b o fun hw => h (.inl hw)]
  · obtain ⟨d, hd⟩ := F.move r (hc.mono (fun _ _ => .inl) fun _ h => h)
    exact ⟨d, fun b o hb => (hf b o fun hv => hc.1 b o hb (.inr (hs b o hv))).trans (hd b o hb)⟩

/-! ## Two evaluations from the same cells -/

/-- The cells `σ₃` after two evaluations from `σ` that are apart: the first
    modifies `W`, updates `R` and gives `σ₁`, the second updates `Q` and
    gives `σ₂`. A slot of both is moved by both amounts. -/
structure Joins (σ σ₁ σ₂ σ₃ : Cells) (W : Foot) (R Q : Slots) : Prop where
  plain : ∀ b o, ¬ (∃ r, R r ∧ Q r ∧ r.has b o) → σ₃ b o = merge W σ₁ σ₂ b o
  moved : ∀ r, R r → Q r → ∃ d, On r σ₁ (bump r d σ) ∧ On r σ₃ (bump r d σ₂)

theorem Joins.plainly (σ σ₁ σ₂ : Cells) (W : Foot) (R : Slots) : Joins σ σ₁ σ₂ (merge W σ₁ σ₂) W R idle :=
  ⟨fun _ _ _ => rfl, fun _ _ h => h.elim⟩

theorem Joins.plainly' (σ σ₁ σ₂ : Cells) (W : Foot) (Q : Slots) : Joins σ σ₁ σ₂ (merge W σ₁ σ₂) W idle Q :=
  ⟨fun _ _ _ => rfl, fun _ h => h.elim⟩

theorem Joins.eq (h : Joins σ σ₁ σ₂ σ₃ W R idle) : σ₃ = merge W σ₁ σ₂ :=
  funext fun b => funext fun o => h.plain b o fun ⟨_, _, h, _⟩ => h

theorem Joins.eq' (h : Joins σ σ₁ σ₂ σ₃ W idle Q) : σ₃ = merge W σ₁ σ₂ :=
  funext fun b => funext fun o => h.plain b o fun ⟨_, h, _, _⟩ => h

theorem Fact.both (F₁ : Fact σ σ₁ X W R) (F₂ : Fact σ σ₂ Y V Q) (hap : Apart X W R Y V Q T U)
    (hj : Joins σ σ₁ σ₂ σ₃ W R Q) : Fact σ σ₃ (join X Y) (join W V) (also R Q) := by
  refine ⟨fun b o h => ?_, fun b o ⟨r, hr, hx⟩ => ?_, fun b o h => ?_, fun r hc => ?_⟩
  · rcases h with h | h
    · exact (F₁.sub b o h).imp .inl fun ⟨r, hr, hx⟩ => ⟨r, .inl hr, hx⟩
    · exact (F₂.sub b o h).imp .inr fun ⟨r, hr, hx⟩ => ⟨r, .inr hr, hx⟩
  · exact hr.imp (fun hr => F₁.cov b o ⟨r, hr, hx⟩) fun hr => F₂.cov b o ⟨r, hr, hx⟩
  · have hw : ¬ W b o := fun hw => h (.inl hw)
    rw [hj.plain b o fun ⟨r, hr, _, hx⟩ => hw (F₁.cov b o ⟨r, hr, hx⟩)]
    simp only [merge, if_neg hw]
    exact F₂.frame b o fun hv => h (.inr hv)
  · by_cases hR : R r
    · by_cases hQ : Q r
      · obtain ⟨d, _, h₃⟩ := hj.moved r hR hQ
        obtain ⟨e, he⟩ := F₂.move r (hc.mono (fun _ _ => .inr) fun _ => .inr)
        exact ⟨e + d, he.next h₃⟩
      · obtain ⟨d, hd⟩ := F₁.move r (hc.mono (fun _ _ => .inl) fun _ => .inl)
        refine ⟨d, fun b o hb => ?_⟩
        rw [hj.plain b o fun ⟨q, hq, hq', hx⟩ => hQ ((hc.2 q (.inl hq) ⟨b, o, hb, hx⟩) ▸ hq')]
        simp only [merge, if_pos (F₁.cov b o ⟨r, hR, hb⟩)]
        exact hd b o hb
    · obtain ⟨e, he⟩ := F₂.move r (hc.mono (fun _ _ => .inr) fun _ => .inr)
      refine ⟨e, fun b o hb => ?_⟩
      have hw : ¬ W b o := F₁.out (fun b o hb h => hc.1 b o hb (.inl h))
        (fun q hq hm => hR ((hc.2 q (.inl hq) hm) ▸ hq)) b o hb
      rw [hj.plain b o fun ⟨q, hq, _, hx⟩ => hR ((hc.2 q (.inl hq) ⟨b, o, hb, hx⟩) ▸ hq)]
      simp only [merge, if_neg hw]
      exact he b o hb

/-- The cells after both exist. -/
theorem Joins.exists (F₁ : Fact τ τ₁ X W R) (F₂ : Fact τ τ₂ Y V Q) (hap : Apart X W R Y V Q T U) :
    ∃ τ₃, Joins τ τ₁ τ₂ τ₃ W R Q := by
  have key : ∀ b o, ∃ c : Cell, (¬ (∃ r, R r ∧ Q r ∧ r.has b o) → c = merge W τ₁ τ₂ b o) ∧
      ∀ r d, R r → Q r → r.has b o → On r τ₁ (bump r d τ) → c = bump r d τ₂ b o := by
    intro b o
    by_cases hs : ∃ r, R r ∧ Q r ∧ r.has b o
    · obtain ⟨r, hr, hq, hx⟩ := hs
      obtain ⟨d, hd⟩ := F₁.move r (hap.clean_left F₂.cov hq)
      refine ⟨bump r d τ₂ b o, fun h => absurd ⟨r, hr, hq, hx⟩ h, fun r' d' hr' hq' hx' hd' => ?_⟩
      have : r = r' := hap.2.2.1 r r' hr hq' ⟨b, o, hx, hx'⟩
      subst this
      obtain ⟨f, hf⟩ := F₂.move r (hap.clean_right F₁.cov hr)
      exact (On.alike (hd.symm.trans hd') hf) b o hx
    · exact ⟨merge W τ₁ τ₂ b o, fun _ => rfl, fun r d hr hq hx _ => absurd ⟨r, hr, hq, hx⟩ hs⟩
  refine ⟨fun b o => Classical.choose (key b o), fun b o h => (Classical.choose_spec (key b o)).1 h,
    fun r hr hq => ?_⟩
  obtain ⟨d, hd⟩ := F₁.move r (hap.clean_left F₂.cov hq)
  exact ⟨d, hd, fun b o hb => (Classical.choose_spec (key b o)).2 r d hr hq hb hd⟩

/-! ## Other cells -/

/-- `τ` agrees with `σ` on what a description touches, and the integers in
    the slots that it updates are moved, in those that it only updates as a
    whole by any amount. -/
structure Near (σ τ : Cells) (X : Foot) (R : Slots) : Prop where
  same : ∀ b o, X b o → τ b o = σ b o
  moved : ∀ r, R r → ∃ d, On r τ (bump r d σ) ∧ (d = 0 ∨ Clean X R r)

/-- The cells `τ'` after the evaluation from `τ`, if it gives `σ'` from `σ`:
    the same where it writes, moved alike in the slots. -/
structure Carried (σ σ' τ τ' : Cells) (X W : Foot) (R : Slots) : Prop where
  frame : ∀ b o, ¬ W b o → τ' b o = τ b o
  same : ∀ b o, W b o → ¬ covers R b o → τ' b o = σ' b o
  moved : ∀ r d, R r → On r τ (bump r d σ) → (d = 0 ∨ Clean X R r) → On r τ' (bump r d σ')

theorem Near.refl (σ : Cells) (X : Foot) (R : Slots) : Near σ σ X R :=
  ⟨fun _ _ _ => rfl, fun r _ => ⟨0, by rw [bump_zero]; exact On.refl _ _, .inl rfl⟩⟩

theorem Near.mono (hn : Near σ τ X' R') (hx : ∀ b o, X b o → X' b o) (hr : ∀ r, R r → R' r) : Near σ τ X R :=
  ⟨fun b o h => hn.same b o (hx b o h),
    fun r h => (hn.moved r (hr r h)).imp fun _ h => ⟨h.1, h.2.imp id fun c => c.mono hx hr⟩⟩

/-- Without slots: agreement on the bytes touched. -/
theorem Near.plain (h : ∀ b o, X b o → τ b o = σ b o) : Near σ τ X idle := ⟨h, fun _ h => h.elim⟩

theorem Carried.still (σ τ : Cells) (X : Foot) : Carried σ σ τ τ X no idle :=
  ⟨fun _ _ _ => rfl, fun _ _ h => h.elim, fun _ _ h => h.elim⟩

theorem Carried.plain (σ σ' τ : Cells) (X W : Foot) : Carried σ σ' τ (merge W σ' τ) X W idle :=
  ⟨fun b o h => by simp only [merge, if_neg h], fun b o h _ => by simp only [merge, if_pos h],
    fun _ _ h => h.elim⟩

/-- Without slots the cells after are the former ones. -/
theorem Carried.eq (C : Carried σ σ' τ τ' X W idle) : τ' = merge W σ' τ := by
  funext b o
  by_cases h : W b o
  · simp only [merge, if_pos h]; exact C.same b o h fun ⟨_, h, _⟩ => h
  · simp only [merge, if_neg h]; exact C.frame b o h

theorem Carried.look (C : Carried σ σ' τ τ' X W R) (L : Foot) : Carried σ σ' τ τ' (join X L) W R :=
  ⟨C.frame, C.same, fun r d hr hd hc =>
    C.moved r d hr hd (hc.imp id fun h => h.mono (fun _ _ => .inl) fun _ h => h)⟩

/-- The cells after, where the integers of the slots have not moved. -/
theorem Carried.merged (hcov : ∀ b o, covers R b o → W b o)
    (hm : ∀ r, R r → Clean X R r → ∃ f, On r σ' (bump r f σ)) (hτ : ∀ r, R r → On r τ σ) :
    Carried σ σ' τ (merge W σ' τ) X W R := by
  refine ⟨fun b o h => by simp only [merge, if_neg h], fun b o h _ => by simp only [merge, if_pos h],
    fun r d hr hd hc b o hb => ?_⟩
  simp only [merge, if_pos (hcov b o ⟨r, hr, hb⟩)]
  have key : On r (bump r 0 σ) (bump r d σ) := by rw [bump_zero]; exact (hτ r hr).symm.trans hd
  rcases hc with rfl | hc
  · rw [bump_zero]
  · obtain ⟨f, hf⟩ := hm r hr hc
    have := On.alike key hf b o hb
    rwa [bump_zero] at this

open Classical in
/-- There are cells after, whatever the amounts in the slots are. -/
theorem Carried.exists (hcov : ∀ b o, covers R b o → W b o)
    (hm : ∀ r, R r → Clean X R r → ∃ f, On r σ' (bump r f σ)) (τ : Cells) :
    ∃ τ', Carried σ σ' τ τ' X W R := by
  let P : Block → Int → Slot × Int → Prop := fun b o x =>
    R x.1 ∧ x.1.has b o ∧ On x.1 τ (bump x.1 x.2 σ) ∧ (x.2 = 0 ∨ Clean X R x.1)
  let τ' : Cells := fun b o =>
    if W b o then (if h : ∃ x, P b o x then bump (choose h).1 (choose h).2 σ' b o else σ' b o) else τ b o
  refine ⟨τ', fun b o h => if_neg h, fun b o h hc => ?_, fun r d hr hd hc b o hb => ?_⟩
  · show (if W b o then _ else _) = _
    rw [if_pos h, dif_neg fun ⟨x, hx⟩ => hc ⟨x.1, hx.1, hx.2.1⟩]
  · have hw := hcov b o ⟨r, hr, hb⟩
    have hx : ∃ x, P b o x := ⟨(r, d), hr, hb, hd, hc⟩
    show (if W b o then _ else _) = _
    rw [if_pos hw, dif_pos hx]
    obtain ⟨hq, hqb, hqd, hqc⟩ := choose_spec hx
    generalize choose hx = x at hq hqb hqd hqc
    obtain ⟨q, e⟩ := x
    by_cases he : q = r
    · subst he
      have key : On q (bump q e σ) (bump q d σ) := hqd.symm.trans hd
      by_cases hcl : Clean X R q
      · obtain ⟨f, hf⟩ := hm q hr hcl
        exact On.alike key hf b o hb
      · cases hc.resolve_right hcl
        cases hqc.resolve_right hcl
        rfl
    · cases hc.resolve_right fun c => he (c.2 q hq ⟨b, o, hb, hqb⟩)
      cases hqc.resolve_right fun c => he (c.2 r hr ⟨b, o, hqb, hb⟩).symm
      show bump q 0 σ' b o = bump r 0 σ' b o
      rw [bump_zero, bump_zero]

/-- The same evaluation from cells that are near the first ones. -/
theorem Carried.rebase {σ₀ σ₀' : Cells} (C₁ : Carried σ₀ σ₀' σ σ' X W R) (C₂ : Carried σ₀ σ₀' τ τ' X W R)
    (hn : ∀ r, R r → ∃ d, On r σ (bump r d σ₀) ∧ (d = 0 ∨ Clean X R r)) : Carried σ σ' τ τ' X W R := by
  refine ⟨C₂.frame, fun b o h hc => (C₂.same b o h hc).trans (C₁.same b o h hc).symm, fun r d hr hd hc => ?_⟩
  obtain ⟨d₀, h₀, c₀⟩ := hn r hr
  have h₁ := C₂.moved r (d₀ + d) hr (h₀.next hd) (by
    rcases c₀ with rfl | c₀
    · rcases hc with rfl | hc
      · exact .inl rfl
      · exact .inr hc
    · exact .inr c₀)
  have h₂ := (C₁.moved r d₀ hr h₀ c₀).shift d
  rw [bump_add] at h₂
  exact h₁.trans h₂.symm

/-- A byte with the same contents in both, in no slot that is moved, has the
    same contents after. -/
theorem Carried.keep (C : Carried σ σ' τ τ' X W R) (F : Fact σ σ' X W R) {b : Block} {o : Int}
    (h₁ : τ b o = σ b o) (h₂ : ∀ r, R r → r.has b o → On r τ σ) : τ' b o = σ' b o := by
  by_cases hw : W b o
  · by_cases hc : covers R b o
    · obtain ⟨r, hr, hx⟩ := hc
      have := C.moved r 0 hr (by rw [bump_zero]; exact h₂ r hr hx) (.inl rfl)
      rw [bump_zero] at this
      exact this b o hx
    · exact C.same b o hw hc
  · rw [C.frame b o hw, F.frame b o hw, h₁]

/-- A slot of a larger description, moved before, is moved alike after a part of it. -/
theorem Carried.push (C : Carried σ σ₁ τ τ₁ X W R) (F : Fact σ σ₁ X W R) (hn : Near σ τ X' R')
    (hx : ∀ b o, X b o → X' b o) (hr : ∀ r, R r → R' r) {q : Slot} {d : Int} (hq : R' q)
    (hd : On q τ (bump q d σ)) (hc : d = 0 ∨ Clean X' R' q) : On q τ₁ (bump q d σ₁) := by
  by_cases hR : R q
  · exact C.moved q d hR hd (hc.imp id fun h => h.mono hx hr)
  · rcases hc with rfl | hc
    · rw [bump_zero] at hd ⊢
      intro b o hb
      refine C.keep F (hd b o hb) fun r hr' hrx => ?_
      obtain ⟨d', hd', hc'⟩ := hn.moved r (hr r hr')
      rcases hc' with rfl | hc'
      · rwa [bump_zero] at hd'
      · have : q = r := hc'.2 q hq ⟨b, o, hrx, hb⟩
        exact absurd (this ▸ hr') hR
    · have out := F.out (fun b o hb h => hc.1 b o hb (hx b o h))
        fun r hr' hm => hR ((hc.2 r (hr r hr') hm) ▸ hr')
      have e₁ : On q τ₁ τ := fun b o hb => C.frame b o (out b o hb)
      have e₂ : On q σ₁ σ := fun b o hb => F.frame b o (out b o hb)
      exact e₁.trans (hd.trans (e₂.shift d).symm)

/-- After a part of a description, the cells are near again. -/
theorem Carried.near (C : Carried σ σ₁ τ τ₁ X W R) (F : Fact σ σ₁ X W R) (hn : Near σ τ X' R')
    (hx : ∀ b o, X b o → X' b o) (hr : ∀ r, R r → R' r) : Near σ₁ τ₁ X' R' := by
  refine ⟨fun b o hb => C.keep F (hn.same b o hb) fun r hr' hrx => ?_, fun q hq => ?_⟩
  · obtain ⟨d', hd', hc'⟩ := hn.moved r (hr r hr')
    rcases hc' with rfl | hc'
    · rwa [bump_zero] at hd'
    · exact absurd hb (hc'.1 b o hrx)
  · obtain ⟨d, hd, hc⟩ := hn.moved q hq
    exact ⟨d, C.push F hn hx hr hq hd hc, hc⟩

/-- The bytes that the description touches are the same after. -/
theorem Carried.on (C : Carried σ σ' τ τ' X W R) (F : Fact σ σ' X W R) (hn : Near σ τ X' R')
    (hx : ∀ b o, X b o → X' b o) (hr : ∀ r, R r → R' r) : ∀ b o, X' b o → τ' b o = σ' b o :=
  (C.near F hn hx hr).same

/-- The description from the other cells has the same properties. -/
theorem Carried.fact (C : Carried σ σ' τ τ' X W R) (F : Fact σ σ' X W R) (hn : Near σ τ X R) :
    Fact τ τ' X W R := by
  refine ⟨F.sub, F.cov, C.frame, fun r hc => ?_⟩
  by_cases hR : R r
  · obtain ⟨d, hd, hk⟩ := hn.moved r hR
    obtain ⟨e, he⟩ := F.move r hc
    have h₁ := C.moved r d hR hd hk
    have a := he.shift d
    have b := hd.shift e
    rw [bump_add] at a b
    rw [Int.add_comm e d] at a
    exact ⟨e, h₁.trans (a.trans b.symm)⟩
  · have out := F.out hc.1 fun q hq hm => hR ((hc.2 q hq hm) ▸ hq)
    exact ⟨0, by rw [bump_zero]; exact fun b o hb => C.frame b o (out b o hb)⟩

/-- One evaluation after the other, from other cells. -/
theorem Carried.seq (C₁ : Carried σ σ₁ τ τ₁ X W R) (F₁ : Fact σ σ₁ X W R)
    (C₂ : Carried σ₁ σ₂ τ₁ τ₂ Y V Q) (F₂ : Fact σ₁ σ₂ Y V Q) (hn : Near σ τ (join X Y) (also R Q)) :
    Carried σ σ₂ τ τ₂ (join X Y) (join W V) (also R Q) := by
  have n₁ := C₁.near F₁ hn (fun _ _ => .inl) fun _ => .inl
  refine ⟨fun b o h => ?_, fun b o h hc => ?_, fun r d hr hd hc => ?_⟩
  · rw [C₂.frame b o fun hv => h (.inr hv), C₁.frame b o fun hw => h (.inl hw)]
  · by_cases hv : V b o
    · exact C₂.same b o hv fun ⟨r, hr, hx⟩ => hc ⟨r, .inr hr, hx⟩
    · rw [C₂.frame b o hv, F₂.frame b o hv]
      exact C₁.same b o (h.resolve_right hv) fun ⟨r, hr, hx⟩ => hc ⟨r, .inl hr, hx⟩
  · exact C₂.push F₂ n₁ (fun _ _ => .inr) (fun _ => .inr) hr
      (C₁.push F₁ hn (fun _ _ => .inl) (fun _ => .inl) hr hd hc) hc

/-- An access to an object after an evaluation, from other cells. -/
theorem Carried.access (C₁ : Carried σ σ₁ τ τ₁ X W R) (F₁ : Fact σ σ₁ X W R)
    (hs : ∀ b o, V b o → Y b o) (hf : ∀ b o, ¬ V b o → σ₂ b o = σ₁ b o)
    (hn : Near σ τ (join X Y) R) : Carried σ σ₂ τ (merge V σ₂ τ₁) (join X Y) (join W V) R := by
  refine ⟨fun b o h => ?_, fun b o h hc => ?_, fun r d hr hd hc => ?_⟩
  · simp only [merge, if_neg fun hv => h (.inr hv)]
    exact C₁.frame b o fun hw => h (.inl hw)
  · by_cases hv : V b o
    · simp only [merge, if_pos hv]
    · simp only [merge, if_neg hv]
      rw [hf b o hv]
      exact C₁.same b o (h.resolve_right hv) hc
  · have h₁ := C₁.push F₁ hn (fun _ _ => .inl) (fun _ h => h) hr hd hc
    rcases hc with rfl | hc
    · rw [bump_zero] at h₁ hd ⊢
      intro b o hb
      by_cases hv : V b o
      · simp only [merge, if_pos hv]
      · simp only [merge, if_neg hv]
        rw [hf b o hv]
        exact h₁ b o hb
    · have out : ∀ b o, r.has b o → ¬ V b o := fun b o hb hv => hc.1 b o hb (.inr (hs b o hv))
      have e₁ : On r (merge V σ₂ τ₁) τ₁ := fun b o hb => by simp only [merge, if_neg (out b o hb)]
      have e₂ : On r σ₂ σ₁ := fun b o hb => hf b o (out b o hb)
      exact e₁.trans (h₁.trans (e₂.shift d).symm)

/-- Two evaluations from the same cells, from other cells. -/
theorem Carried.both (C₁ : Carried σ σ₁ τ τ₁ X W R) (F₁ : Fact σ σ₁ X W R)
    (C₂ : Carried σ σ₂ τ τ₂ Y V Q) (F₂ : Fact σ σ₂ Y V Q) (hap : Apart X W R Y V Q T U)
    (hj : Joins σ σ₁ σ₂ σ₃ W R Q) (hn : Near σ τ (join X Y) (also R Q)) :
    ∃ τ₃, Joins τ τ₁ τ₂ τ₃ W R Q ∧ Carried σ σ₃ τ τ₃ (join X Y) (join W V) (also R Q) := by
  have G₁ := C₁.fact F₁ (hn.mono (fun _ _ => .inl) fun _ => .inl)
  have G₂ := C₂.fact F₂ (hn.mono (fun _ _ => .inr) fun _ => .inr)
  obtain ⟨τ₃, hk⟩ := Joins.exists G₁ G₂ hap
  refine ⟨τ₃, hk, (G₁.both G₂ hap hk).frame, fun b o h hc => ?_, fun r d hr hd hc => ?_⟩
  · have hs : ¬ ∃ r, R r ∧ Q r ∧ r.has b o := fun ⟨r, hr, _, hx⟩ => hc ⟨r, .inl hr, hx⟩
    rw [hk.plain b o hs, hj.plain b o hs]
    by_cases hw : W b o
    · simp only [merge, if_pos hw]
      exact C₁.same b o hw fun ⟨r, hr, hx⟩ => hc ⟨r, .inl hr, hx⟩
    · simp only [merge, if_neg hw]
      exact C₂.same b o (h.resolve_left hw) fun ⟨r, hr, hx⟩ => hc ⟨r, .inr hr, hx⟩
  · have A₁ := C₁.push F₁ hn (fun _ _ => .inl) (fun _ => .inl) hr hd hc
    have A₂ := C₂.push F₂ hn (fun _ _ => .inr) (fun _ => .inr) hr hd hc
    by_cases hb : R r ∧ Q r
    · obtain ⟨e, h₁, h₃⟩ := hj.moved r hb.1 hb.2
      obtain ⟨e', h₁', h₃'⟩ := hk.moved r hb.1 hb.2
      obtain ⟨f, hf⟩ := F₂.move r (hap.clean_right F₁.cov hb.1)
      have a₁ : On r τ₁ (bump r (d + e') σ) := hd.next h₁'
      have a₂ : On r τ₁ (bump r (e + d) σ) := h₁.next A₁
      have key := On.alike (a₁.symm.trans a₂) hf
      have b₁ : On r τ₃ (bump r (d + e') σ₂) := A₂.next h₃'
      have b₂ : On r (bump r d σ₃) (bump r (e + d) σ₂) := by
        have := h₃.shift d
        rwa [bump_add] at this
      exact (b₁.trans key).trans b₂.symm
    · have hs : ∀ b o, r.has b o → ¬ ∃ q, R q ∧ Q q ∧ q.has b o := by
        rintro b o hx ⟨q, hq, hq', hx'⟩
        rcases hr with hr | hr
        · have := hap.2.2.1 r q hr hq' ⟨b, o, hx, hx'⟩
          exact hb ⟨hr, this ▸ hq'⟩
        · have := hap.2.2.1 q r hq hr ⟨b, o, hx', hx⟩
          exact hb ⟨this ▸ hq, hr⟩
      rcases hr with hr | hr
      · have e₁ : On r τ₃ τ₁ := fun b o hx => by
          rw [hk.plain b o (hs b o hx)]; simp only [merge, if_pos (F₁.cov b o ⟨r, hr, hx⟩)]
        have e₂ : On r σ₃ σ₁ := fun b o hx => by
          rw [hj.plain b o (hs b o hx)]; simp only [merge, if_pos (F₁.cov b o ⟨r, hr, hx⟩)]
        exact e₁.trans (A₁.trans (e₂.shift d).symm)
      · have hw : ∀ b o, r.has b o → ¬ W b o :=
          F₁.out (fun b o hx => hap.2.1 b o (F₂.cov b o ⟨r, hr, hx⟩))
            fun q hq hm => hb ⟨(hap.2.2.1 q r hq hr hm.symm) ▸ hq, hr⟩
        have e₁ : On r τ₃ τ₂ := fun b o hx => by
          rw [hk.plain b o (hs b o hx)]; simp only [merge, if_neg (hw b o hx)]
        have e₂ : On r σ₃ σ₂ := fun b o hx => by
          rw [hj.plain b o (hs b o hx)]; simp only [merge, if_neg (hw b o hx)]
        exact e₁.trans (A₂.trans (e₂.shift d).symm)

/-! ## A change by the other side -/

/-- The cells `τ` after a change of `σ` by a description that is apart from
    the one with `Y`, `Q` are near for it. -/
theorem Near.other (hap : Apart X W R Y V Q T U) (hsub : ∀ b o, W b o → X b o ∨ covers R b o)
    (hc₁ : ∀ b o, covers R b o → W b o) (hc₂ : ∀ b o, covers Q b o → V b o)
    (hs : ∀ b o, ¬ W b o → τ b o = σ b o) (hm : ∀ r, Clean X R r → ∃ d, On r τ (bump r d σ)) :
    Near σ τ Y Q := by
  refine ⟨fun b o hy => hs b o fun hw => hap.1 b o hw hy, fun q hq => ?_⟩
  by_cases hc : Clean Y Q q
  · obtain ⟨d, hd⟩ := hm q (hap.clean_left hc₂ hq)
    exact ⟨d, hd, .inr hc⟩
  · refine ⟨0, ?_, .inl rfl⟩
    rw [bump_zero]
    intro b o hb
    refine hs b o fun hw => ?_
    rcases hsub b o hw with hx | ⟨r, hr, hx⟩
    · exact hap.2.1 b o (hc₂ b o ⟨q, hq, hb⟩) hx
    · have := hap.2.2.1 r q hr hq ⟨b, o, hx, hb⟩
      exact hc (hap.clean_right hc₁ (this ▸ hr))

/-- After a step of the first of two evaluations that are apart, the cells
    after both are still those of the original evaluations. The first one
    has the footprint `X₁`, `W₁`, `R₁` left and the same cells `σa` at its
    end; the second one, carried to the new cells, ends in `σb'`. -/
theorem Joins.left (hj : Joins σ σa σb σ₃ W R Q) (F₁ : Fact σ σa X W R) (F₂ : Fact σ σb Y V Q)
    (hap : Apart X W R Y V Q T U) (hs : ∀ b o, ¬ W b o → σ' b o = σ b o)
    (hm : ∀ r, Clean X R r → ∃ d, On r σ' (bump r d σ)) (F₁' : Fact σ' σa X₁ W₁ R₁)
    (hx : ∀ b o, X₁ b o → X b o) (hw : ∀ b o, W₁ b o → W b o) (hr : ∀ r, R₁ r → R r)
    {σb' : Cells} (C : Carried σ σb σ' σb' Y V Q) : Joins σ' σa σb' σ₃ W₁ R₁ Q := by
  refine ⟨fun b o hn => ?_, fun r hr₁ hq => ?_⟩
  · by_cases hsh : ∃ r, R r ∧ Q r ∧ r.has b o
    · obtain ⟨r, hR, hQ, hx'⟩ := hsh
      have hR₁ : ¬ R₁ r := fun h => hn ⟨r, h, hQ, hx'⟩
      have cl := hap.clean_left F₂.cov hQ
      have cr := hap.clean_right F₁.cov hR
      have out : ∀ b o, r.has b o → ¬ W₁ b o := F₁'.out (fun b o hb h => cl.1 b o hb (hx b o h))
        fun q hq hm' => hR₁ ((cl.2 q (hr q hq) hm') ▸ hq)
      obtain ⟨d, h₁, h₃⟩ := hj.moved r hR hQ
      obtain ⟨e, he⟩ := hm r cl
      obtain ⟨f, hf⟩ := F₂.move r cr
      have c := C.moved r e hQ he (.inr cr)
      have a : On r σa σ' := fun b o hb => F₁'.frame b o (out b o hb)
      have key := On.alike ((h₁.symm.trans a).trans he) hf
      simp only [merge, if_neg (out b o hx')]
      exact ((h₃.trans key).trans c.symm) b o hx'
    · rw [hj.plain b o hsh]
      by_cases hw₁ : W₁ b o
      · simp only [merge, if_pos hw₁, if_pos (hw b o hw₁)]
      · simp only [merge, if_neg hw₁]
        by_cases hW : W b o
        · simp only [if_pos hW]
          have hv : ¬ V b o := fun hv => hsh (hap.shared F₁.sub F₂.sub hW hv)
          rw [F₁'.frame b o hw₁, C.frame b o hv]
        · simp only [if_neg hW]
          refine (C.keep F₂ (hs b o hW) fun q hq hx' => fun b' o' hb' => hs b' o' fun hW' => ?_).symm
          rcases F₁.sub b' o' hW' with h | ⟨r, hR, hx''⟩
          · exact hap.2.1 b' o' (F₂.cov b' o' ⟨q, hq, hb'⟩) h
          · have := hap.2.2.1 r q hR hq ⟨b', o', hx'', hb'⟩
            exact hsh ⟨q, this ▸ hR, hq, hx'⟩
  · have hR := hr r hr₁
    have cl := hap.clean_left F₂.cov hq
    have cr := hap.clean_right F₁.cov hR
    obtain ⟨d, h₁, h₃⟩ := hj.moved r hR hq
    obtain ⟨e, he⟩ := hm r cl
    have c := C.moved r e hq he (.inr cr)
    refine ⟨d - e, ?_, ?_⟩
    · have := he.shift (d - e)
      rw [bump_add, show e + (d - e) = d by omega] at this
      exact h₁.trans this.symm
    · have := c.shift (d - e)
      rw [bump_add, show e + (d - e) = d by omega] at this
      exact h₃.trans this.symm

/-- The same after a step of the second evaluation. -/
theorem Joins.right (hj : Joins σ σa σb σ₃ W R Q) (F₁ : Fact σ σa X W R) (F₂ : Fact σ σb Y V Q)
    (hap : Apart X W R Y V Q T U) (hs : ∀ b o, ¬ V b o → σ' b o = σ b o)
    (hm : ∀ r, Clean Y Q r → ∃ d, On r σ' (bump r d σ)) (F₂' : Fact σ' σb Y₁ V₁ Q₁)
    (hy : ∀ b o, Y₁ b o → Y b o) (hq : ∀ r, Q₁ r → Q r)
    {σa' : Cells} (C : Carried σ σa σ' σa' X W R) : Joins σ' σa' σb σ₃ W R Q₁ := by
  refine ⟨fun b o hn => ?_, fun r hR hq₁ => ?_⟩
  · by_cases hsh : ∃ r, R r ∧ Q r ∧ r.has b o
    · obtain ⟨r, hR, hQ, hx'⟩ := hsh
      have hQ₁ : ¬ Q₁ r := fun h => hn ⟨r, hR, h, hx'⟩
      have cl := hap.clean_left F₂.cov hQ
      have cr := hap.clean_right F₁.cov hR
      have out : ∀ b o, r.has b o → ¬ V₁ b o := F₂'.out (fun b o hb h => cr.1 b o hb (hy b o h))
        fun q hq' hm' => hQ₁ ((cr.2 q (hq q hq') hm') ▸ hq')
      obtain ⟨d, h₁, h₃⟩ := hj.moved r hR hQ
      obtain ⟨e, he⟩ := hm r cr
      have c := C.moved r e hR he (.inr cl)
      have a : On r σb σ' := fun b o hb => F₂'.frame b o (out b o hb)
      have s₁ : On r σ₃ (bump r (e + d) σ) := he.next (h₃.trans (a.shift d))
      have s₂ : On r σa' (bump r (d + e) σ) := h₁.next c
      simp only [merge, if_pos (F₁.cov b o ⟨r, hR, hx'⟩)]
      rw [Int.add_comm] at s₂
      exact (s₁.trans s₂.symm) b o hx'
    · rw [hj.plain b o hsh]
      by_cases hW : W b o
      · simp only [merge, if_pos hW]
        have hv : ¬ V b o := fun hv => hsh (hap.shared F₁.sub F₂.sub hW hv)
        refine (C.keep F₁ (hs b o hv) fun r hR hx' => fun b' o' hb' => hs b' o' fun hV' => ?_).symm
        rcases F₂.sub b' o' hV' with h | ⟨q, hQ, hx''⟩
        · exact hap.1 b' o' (F₁.cov b' o' ⟨r, hR, hb'⟩) h
        · have := hap.2.2.1 r q hR hQ ⟨b', o', hb', hx''⟩
          exact hsh ⟨r, hR, this ▸ hQ, hx'⟩
      · simp only [merge, if_neg hW]
  · have hQ := hq r hq₁
    have cl := hap.clean_left F₂.cov hQ
    have cr := hap.clean_right F₁.cov hR
    obtain ⟨d, h₁, h₃⟩ := hj.moved r hR hQ
    obtain ⟨e, he⟩ := hm r cr
    have c := C.moved r e hR he (.inr cl)
    refine ⟨d, ?_, h₃⟩
    have s₂ : On r σa' (bump r (d + e) σ) := h₁.next c
    have := he.shift d
    rw [bump_add, Int.add_comm] at this
    exact s₂.trans this.symm

/-- The second of two evaluations in a row that are apart, described from
    the cells of the first: the cells before the first one are near for it,
    and the cells after both are joined. -/
theorem Near.unseq (F₁ : Fact σ σ₁ X W R) (hc₂ : ∀ b o, covers Q b o → V b o)
    (hap : Apart X W R Y V Q T U) : Near σ₁ σ Y Q :=
  Near.other hap F₁.sub F₁.cov hc₂ (fun b o h => (F₁.frame b o h).symm) fun r hc =>
    let ⟨d, hd⟩ := F₁.move r hc; ⟨-d, hd.back⟩

theorem Joins.unseq (F₁ : Fact σ σ₁ X W R) (F₂ : Fact σ₁ σ₂ Y V Q) (hap : Apart X W R Y V Q T U)
    {σ₂' : Cells} (C : Carried σ₁ σ₂ σ σ₂' Y V Q) : Joins σ σ₁ σ₂' σ₂ W R Q := by
  refine ⟨fun b o hsh => ?_, fun r hR hQ => ?_⟩
  · by_cases hW : W b o
    · simp only [merge, if_pos hW]
      exact F₂.frame b o fun hv => hsh (hap.shared F₁.sub F₂.sub hW hv)
    · simp only [merge, if_neg hW]
      refine (C.keep F₂ (F₁.frame b o hW).symm fun q hq hx' => fun b' o' hb' =>
        (F₁.frame b' o' fun hW' => ?_).symm).symm
      rcases F₁.sub b' o' hW' with h | ⟨r, hR, hx''⟩
      · exact hap.2.1 b' o' (F₂.cov b' o' ⟨q, hq, hb'⟩) h
      · have := hap.2.2.1 r q hR hq ⟨b', o', hx'', hb'⟩
        exact hsh ⟨q, this ▸ hR, hq, hx'⟩
  · obtain ⟨d, hd⟩ := F₁.move r (hap.clean_left F₂.cov hQ)
    have := (C.moved r (-d) hQ hd.back (.inr (hap.clean_right F₁.cov hR))).back
    rw [Int.neg_neg] at this
    exact ⟨d, hd, this⟩

end LCC.Cfrontend.C2CProof.Objects
