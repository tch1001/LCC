/-
  New partners for old blocks. When a call makes an object for its result,
  the new block gets the partner `σ` that nothing else has at the time
  (`partner`). At the end of the part of the program that made it, the
  object is retired and loses its partner (`parting`).
-/
import LCC.Cparser.ObjectTempSim
import LCC.Cparser.ObjectCall

namespace LCC.Cparser.CSemantics.Objects.Temp
open Mem (Renaming perm valid_block)
open Scalars (Fits)

variable {E S T : Block → Prop} {X Y : Log} {w u v : World}

theorem Into.le (h : Into no X w u) : w ≤ u :=
  ⟨h.incr, fun e k => ⟨(h.fresh e k).1, fun hv => ((h.fresh e k).2 hv).1.elim⟩, h.left, h.right,
    h.keeps⟩

/-! ## A new object -/

/-- Nothing stands for these blocks. -/
def Vacant (w : World) (S : Block → Prop) : Prop := ∀ b, S b → ∀ c d, w.map c ≠ some (b, d)

theorem partner {n : Int} {σ : Block} (hv : ∀ c d, w.map c ≠ some (σ, d))
    (hs : valid_block w.right σ) (hp : ∀ o, 0 ≤ o → o < n → perm w.right σ o .Cur .Freeable)
    (hS : S σ) :
    ∃ u : World, Into S (mark (Mem.alloc w.left 0 n).2 :: X) w u ∧ (Mem.alloc w.left 0 n).1 = u.left ∧
      w.right = u.right ∧ u.maps (Mem.alloc w.left 0 n).2 σ := by
  cases ha : Mem.alloc w.left 0 n with
  | mk m c =>
  obtain ⟨j, hi, hj, hc, ho⟩ := Mem.alloc_left_mapped_inject (delta := 0) w.inj ha hs
    ⟨Int.le_refl 0, by simp [POfs.max_unsigned, I64.max_unsigned]⟩ (fun _ _ _ _ => .inl rfl)
    (fun o k p h₁ h₂ => by
      rw [Int.add_zero]
      refine Mem.perm_implies _ _ _ _ _ _ ?_ (.perm_F_any p)
      cases k with
      | Cur => exact hp o h₁ h₂
      | Max => exact Mem.perm_cur_max _ _ _ _ (hp o h₁ h₂))
    (Int.dvd_zero _) (fun b d _ _ _ hb => absurd hb (hv b d))
  have hf : ¬ valid_block w.left c := Mem.fresh_block_alloc _ _ _ _ _ ha
  have hr : Renaming j := by
    constructor
    · intro b b' d hb
      by_cases he : b = c
      · subst he; rw [hc] at hb; cases hb; rfl
      · rw [ho b he] at hb; exact w.ren.delta hb
    · intro b₁ b₂ b' d e h₁ h₂
      by_cases e₁ : b₁ = c <;> by_cases e₂ : b₂ = c
      · rw [e₁, e₂]
      · subst e₁; rw [hc] at h₁; cases h₁; rw [ho b₂ e₂] at h₂; exact absurd h₂ (hv _ _)
      · subst e₂; rw [hc] at h₂; cases h₂; rw [ho b₁ e₁] at h₁; exact absurd h₁ (hv _ _)
      · rw [ho b₁ e₁] at h₁; rw [ho b₂ e₂] at h₂; exact w.ren.inj h₁ h₂
  refine ⟨⟨j, m, w.right, hr, hi⟩, ⟨⟨fun h => hj _ _ _ h,
    fun h => (valid_alloc ha).mpr (.inr h), fun h => h, fun _ h => h⟩, ?_⟩, rfl, rfl, hc⟩
  intro b b' d h₁ h₂
  by_cases he : b = c
  · subst he
    simp only at h₂
    rw [hc] at h₂; cases h₂
    exact ⟨hf, fun _ => ⟨hS, mem_made.mpr (.head _)⟩⟩
  · simp only [ho b he] at h₂; rw [h₁] at h₂; contradiction

/-! ## The end of new objects -/

/-- The memory has no pointer to the block. -/
def Unknown (m : Mem) (b : Block) : Prop := ∀ c ofs o q n,
  ZMap.get ofs (PMap.get c m.mem_contents) ≠ .Fragment (.Vptr b o) q n

theorem forget_unknown (b c : Block) (o : Ptrofs) (q : Quantity) (n : Nat) (x : Memval) :
    Mem.forget b x ≠ .Fragment (.Vptr b o) q n ∧
      (x ≠ .Fragment (.Vptr c o) q n → Mem.forget b x ≠ .Fragment (.Vptr c o) q n) := by
  unfold Mem.forget
  split
  · split
    · simp
    · rename_i h; exact ⟨fun e => by cases e; exact h rfl, fun h => h⟩
  · rename_i h; exact ⟨fun e => h _ _ _ _ e, fun h => h⟩

theorem exit_unknown : ∀ (bs : List Block) {m : Mem} {b : Block}, b ∈ bs ∨ Unknown m b →
    Unknown (exit bs m) b
  | [], _, _, h => h.elim (fun h => nomatch h) fun h => h
  | c :: bs, m, b, h => by
      refine exit_unknown bs (m := Mem.retire m c) ?_
      by_cases hb : b ∈ bs
      · exact .inl hb
      · refine .inr fun d ofs o q n => ?_
        simp only [Mem.retire, PMap.gmap, ZMap.gmap]
        rcases h with h | h
        · rcases List.mem_cons.mp h with rfl | h
          · exact (forget_unknown b b o q n _).1
          · exact absurd h hb
        · exact (forget_unknown c b o q n _).2 (h d ofs o q n)

theorem exit_nextblock (bs : List Block) (m : Mem) : (exit bs m).nextblock = m.nextblock := by
  induction bs generalizing m with
  | nil => rfl
  | cons b bs ih => exact ih _

theorem exit_inject {j : Val.Meminj} (hr : Renaming j) {m' : Mem} : ∀ (bs : List Block) (m : Mem),
    Mem.inject j m m' → Mem.inject j (exit bs m) m'
  | [], _, h => h
  | b :: bs, _, h => exit_inject hr bs _ (Mem.retire_inject hr h b)

open Classical in
/-- Without the partners of the blocks in `D`. -/
noncomputable def part (D : Block → Prop) (j : Val.Meminj) : Val.Meminj := fun b =>
  if D b then none else j b

theorem part_some {D : Block → Prop} {j : Val.Meminj} {b b' : Block} {d : Int} :
    part D j b = some (b', d) ↔ ¬ D b ∧ j b = some (b', d) := by
  unfold part; split <;> simp_all

theorem part_inject {D : Block → Prop} {j : Val.Meminj} (hr : Renaming j) {m m' : Mem}
    (h : Mem.inject j m m') (hD : ∀ b, D b → Unknown m b) :
    Renaming (part D j) ∧ Mem.inject (part D j) m m' := by
  have hr' : Renaming (part D j) :=
    ⟨fun h => hr.delta (part_some.mp h).2, fun h₁ h₂ => hr.inj (part_some.mp h₁).2 (part_some.mp h₂).2⟩
  refine ⟨hr', hr'.inject ?_ ?_ ?_ ?_ ?_⟩
  · intro b b' ofs k p hb hp
    simpa using Mem.perm_inject (part_some.mp hb).2 h hp
  · intro b b' ofs hb hp
    have := h.mi_inj.mi_memval b ofs b' 0 (part_some.mp hb).2 hp
    rw [Int.add_zero] at this
    revert this
    generalize hx : ZMap.get ofs (PMap.get b m.mem_contents) = x
    generalize ZMap.get ofs (PMap.get b' m'.mem_contents) = y
    intro hv
    cases hv with
    | byte => exact .byte _
    | undef => exact .undef _
    | frag v₁ v₂ q n hv =>
      refine .frag _ _ _ _ ?_
      cases hv with
      | inject_ptr c o c' o' d hc he =>
        exact .inject_ptr c o c' o' d (part_some.mpr ⟨fun hd => hD c hd _ _ _ _ _ hx, hc⟩) he
      | _ => constructor
  · intro b hb
    unfold part
    split
    · rfl
    · exact h.mi_freeblocks b hb
  · exact fun b b' d hb => h.mi_mappedblocks b b' d (part_some.mp hb).2
  · intro b b' ofs k p hb hp
    exact h.mi_perm_inv b ofs b' 0 k p (part_some.mp hb).2 (by simpa using hp)

/-- The objects made since `w` are gone, and their partners are free again. -/
theorem parting (h : Into S X w u) (hS : ∀ b, S b → valid_block w.right b) (hE : ∀ b, S b → E b) :
    ∃ v : World, w ≤ v ∧ exit (made X) u.left = v.left ∧ u.right = v.right ∧
      (∀ {Z Z'}, LogSub E u Z Z' → LogSub E v Z Z') ∧
      ∀ b b', b ∉ made X → u.maps b b' → v.maps b b' := by
  let D : Block → Prop := fun b => w.map b = none ∧ ∃ b' d, u.map b = some (b', d) ∧ S b'
  have hD : ∀ b, D b → b ∈ made X := fun b ⟨h₁, b', d, h₂, h₃⟩ => ((h.fresh h₁ h₂).2 (hS b' h₃)).2
  obtain ⟨hr, hi⟩ := part_inject u.ren (exit_inject u.ren (made X) u.left u.inj)
    fun b hb => exit_unknown (made X) (.inl (hD b hb))
  refine ⟨⟨part D u.map, exit (made X) u.left, u.right, hr, hi⟩, ⟨?_, ?_, ?_, h.right, h.keeps⟩,
    rfl, rfl, ?_, ?_⟩
  · intro b b' d hb
    exact part_some.mpr ⟨fun hd => (by rw [hd.1] at hb; contradiction), h.incr hb⟩
  · intro b b' d hb hu
    obtain ⟨hd, hu⟩ := part_some.mp hu
    refine ⟨(h.fresh hb hu).1, fun hv => hd ⟨hb, b', d, hu, ((h.fresh hb hu).2 hv).1⟩⟩
  · intro b hb
    simpa [valid_block, exit_nextblock] using h.left hb
  · intro Z Z' hZ
    induction hZ with
    | nil => exact .nil
    | left _ ih => exact .left ih
    | right hb _ ih => exact .right hb ih
    | both ha _ ih =>
      have key : ∀ {b b'}, u.maps b b' → (∃ hb : part D u.map b = some (b', 0), True) ∨ S b' := by
        intro b b' hb
        by_cases hd : D b
        · obtain ⟨_, c, d, hc, hs⟩ := hd
          have := hb.symm.trans hc; cases this
          exact .inr hs
        · exact .inl ⟨part_some.mpr ⟨hd, hb⟩, trivial⟩
      cases ha with
      | done hb => rcases key hb with ⟨hb, _⟩ | hs
                   · exact .both (.done hb) ih
                   · exact .left (.right (hE _ hs) ih)
      | same ha => cases ha with
        | event => exact .both (.same .event) ih
        | bytes hb => rcases key hb with ⟨hb, _⟩ | hs
                      · exact .both (.same (.bytes hb)) ih
                      · exact .left (.right (hE _ hs) ih)
  · exact fun b b' hb hu => part_some.mpr ⟨fun hd => hb (hD b hd), hu⟩

/-! ## The end of a part of the program -/

variable {α β : Type} {P : World → α → β → Prop}

theorem confine_simT {x : Option (Out α)} {y : Option (Out β)} (h : SimT E S w P x y)
    (hS : ∀ b, S b → valid_block w.right b) (hE : ∀ b, S b → E b)
    (hP : ∀ u v : World, u.right = v.right → ∀ a b, P u a b → P v a b) :
    SimT E no w P (confine x) y := by
  rintro ⟨a, m, X⟩ ha
  cases x with
  | none => cases ha
  | some x =>
    obtain ⟨a, _, X⟩ := x
    cases ha
    obtain ⟨⟨b, _, X'⟩, rfl, u, hu, rfl, rfl, hX, hp⟩ := h _ rfl
    obtain ⟨v, hv, h₁, h₂, h₃, _⟩ := parting hu hS hE
    exact ⟨_, rfl, v, .of hv, h₁, h₂, h₃ hX, hP u v h₂ _ _ hp⟩

theorem enclose_simT {x : Option (Out Flow)} {y : Option (Out Flow)} (h : SimT E S w FlowRel x y)
    (hS : ∀ b, S b → valid_block w.right b) (hE : ∀ b, S b → E b) :
    SimT E no w FlowRel (enclose x) y := by
  intro o ho
  obtain ⟨⟨o, _, X⟩, rfl, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨⟨o', _, X'⟩, rfl, u, hu, rfl, rfl, hX, hp⟩ := h _ rfl
  obtain ⟨v, hv, h₁, h₂, h₃, h₄⟩ := parting hu hS hE
  refine ⟨_, rfl, v, ?_⟩
  dsimp only at ho hp h₁ h₂ h₃ hX
  cases hp with
  | normal =>
    have ho : some (Flow.normal, exit (made X) u.left, X) = some o := ho
    cases ho; exact ⟨.of hv, h₁, h₂, h₃ hX, .normal⟩
  | broken =>
    have ho : some (Flow.broken, exit (made X) u.left, X) = some o := ho
    cases ho; exact ⟨.of hv, h₁, h₂, h₃ hX, .broken⟩
  | continued =>
    have ho : some (Flow.continued, exit (made X) u.left, X) = some o := ho
    cases ho; exact ⟨.of hv, h₁, h₂, h₃ hX, .continued⟩
  | jumped l =>
    have ho : some (Flow.jumped l, exit (made X) u.left, X) = some o := ho
    cases ho
    exact ⟨.of hv, h₁, h₂, h₃ hX, .jumped l⟩
  | @returned x x' hr =>
    cases x with
    | Vptr b q =>
      obtain ⟨b', rfl, hb⟩ := u.ptr_rel hr
      have ho : (if b ∈ made X then none else
        some (Flow.returned (.Vptr b q), exit (made X) u.left, X)) = some o := ho
      split at ho
      · cases ho
      · rename_i hn
        cases ho
        exact ⟨.of hv, h₁, h₂, h₃ hX, .returned (v.rel_ptr (h₄ b b' hn hb) q)⟩
    | _ =>
      have ho : some (Flow.returned _, exit (made X) u.left, X) = some o := ho
      cases ho
      exact ⟨.of hv, h₁, h₂, h₃ hX, .returned (by cases hr <;> constructor)⟩

end LCC.Cparser.CSemantics.Objects.Temp
