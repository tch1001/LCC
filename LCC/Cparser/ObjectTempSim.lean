/-
  The simulation between the two semantics. On the left a call makes a new
  object for its structure result, on the right the same call always uses
  the same local object. So a new block on the left may stand for an old
  block on the right, and it stops to do so when it dies.

  `Into S X w u`: from `w` to `u` only blocks in `S` got a new partner, and
  the log `X` has their marks. The log on the right may miss accesses of the
  left one. In a statement it may also have more accesses, to blocks in `E`.
-/
import LCC.Cparser.ObjectPass
import LCC.Cparser.ObjectCount

namespace LCC.Cparser.CSemantics.Objects.Temp
open Mem (Renaming perm valid_block)
open Ctypes (access_mode type_is_volatile)
open Scalars (Fits)

/-! ## Worlds -/

/-- Everything of `w` is still there. -/
structure Ext (w u : World) : Prop where
  incr : ∀ {b b' d}, w.map b = some (b', d) → u.map b = some (b', d)
  left : ∀ {b}, valid_block w.left b → valid_block u.left b
  right : ∀ {b}, valid_block w.right b → valid_block u.right b
  keeps : ∀ {b n}, valid_block w.right b → Mem.Owns w.right b n → Mem.Owns u.right b n

theorem Ext.refl (w : World) : Ext w w := ⟨fun h => h, fun h => h, fun h => h, fun _ h => h⟩

theorem Ext.trans {w u v : World} (h : Ext w u) (k : Ext u v) : Ext w v :=
  ⟨fun e => k.incr (h.incr e), fun e => k.left (h.left e), fun e => k.right (h.right e),
    fun hv hp => k.keeps (h.right hv) (h.keeps hv hp)⟩

theorem Ext.of {w u : World} (h : w ≤ u) : Ext w u := ⟨h.incr, h.left, h.right, h.keeps⟩

theorem Ext.maps {w u : World} (h : Ext w u) {b b' : Block} (k : w.maps b b') : u.maps b b' := h.incr k

theorem Ext.rel {w u : World} (h : Ext w u) {v v' : Val} (hv : w.rel v v') : u.rel v v' := by
  cases hv with
  | inject_ptr b o b' o' d hj he => exact .inject_ptr b o b' o' d (h.incr hj) he
  | _ => constructor

theorem Ext.item {w u : World} (h : Ext w u) {i i' : Item} (hi : ItemRel w i i') : ItemRel u i i' := by
  cases hi with
  | place hb => exact .place (h.maps hb)
  | bits hb => exact .bits (h.maps hb)
  | value hv => exact .value (h.rel hv)

theorem Ext.list {w u : World} (h : Ext w u) {vs vs' : List Val} (hv : ListRel w vs vs') :
    ListRel u vs vs' := by
  induction hv with
  | nil => exact .nil
  | cons hv _ ih => exact .cons (h.rel hv) ih

/-! ## Marks -/

theorem made_append (X Y : Log) : made (X ++ Y) = made X ++ made Y := List.filterMap_append

theorem mem_made {X : Log} {b : Block} : b ∈ made X ↔ mark b ∈ X := by
  simp only [made, List.mem_filterMap, mark]
  constructor
  · rintro ⟨a, ha, h⟩
    split at h
    · split at h
      · rename_i hc
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        cases h
        obtain ⟨rfl, rfl⟩ := hc
        exact ha
      · contradiction
    · contradiction
  · exact fun h => ⟨_, h, by simp⟩

/-- The marks of one log are in another one. -/
def Marks (X Y : Log) : Prop := ∀ b, b ∈ made X → b ∈ made Y

theorem Marks.refl (X : Log) : Marks X X := fun _ h => h
theorem Marks.inl {X Y Z : Log} (h : Marks X Y) : Marks X (Y ++ Z) := fun b hb => by
  rw [made_append]; exact List.mem_append_left _ (h b hb)
theorem Marks.inr {X Y Z : Log} (h : Marks X Z) : Marks X (Y ++ Z) := fun b hb => by
  rw [made_append]; exact List.mem_append_right _ (h b hb)
theorem Marks.settle {X Y : Log} (h : Marks X Y) : Marks X (settle Y) := fun b hb => by
  have := mem_made.mp (h b hb)
  exact mem_made.mpr (List.mem_map.mpr ⟨_, this, rfl⟩)
theorem Marks.cons {X Y : Log} {a : Access} (h : Marks X Y) : Marks X (a :: Y) := h.inr (Y := [a])

/-- Find the part of a log with the marks. -/
syntax "marks" : tactic
macro_rules | `(tactic| marks) => `(tactic| first
  | exact Marks.refl _
  | (refine Marks.inl ?_; marks; done)
  | (refine Marks.inr ?_; marks; done)
  | (refine Marks.settle ?_; marks; done)
  | (refine Marks.cons ?_; marks; done))

/-! ## New partners -/

structure Into (S : Block → Prop) (X : Log) (w u : World) : Prop extends Ext w u where
  fresh : ∀ {b b' d}, w.map b = none → u.map b = some (b', d) →
    ¬ valid_block w.left b ∧ (valid_block w.right b' → S b' ∧ b ∈ made X)

/-- No block. -/
def no (_ : Block) : Prop := False

variable {E S T U : Block → Prop} {X Y Z : Log} {w u v : World}

theorem Into.of (h : w ≤ u) : Into S X w u :=
  { Ext.of h with fresh := fun e k => ⟨(h.fresh e k).1, fun hv => absurd hv (h.fresh e k).2⟩ }

theorem Into.refl : Into S X w w := .of w.le_refl

theorem Into.weaken (h : Into S X w u) (hS : ∀ b, S b → T b) (hX : Marks X Y) : Into T Y w u :=
  { h with fresh := fun e k => ⟨(h.fresh e k).1, fun hv => ⟨hS _ ((h.fresh e k).2 hv).1,
      hX _ ((h.fresh e k).2 hv).2⟩⟩ }

theorem Into.trans (h : Into S X w u) (k : Into S X u v) : Into S X w v where
  toExt := h.toExt.trans k.toExt
  fresh {b b' d} e f := by
      cases hu : u.map b with
      | none =>
        have := k.fresh hu f
        exact ⟨fun hv => this.1 (h.left hv), fun hv => this.2 (h.right hv)⟩
      | some x =>
        obtain ⟨c, d'⟩ := x
        have := k.incr hu
        rw [f] at this
        cases this
        exact h.fresh e hu

/-- One computation after another. -/
theorem Into.then (h : Into S X w u) (k : Into T Y u v) (hS : ∀ b, S b → U b) (hT : ∀ b, T b → U b)
    (hX : Marks X Z) (hY : Marks Y Z) : Into U Z w v := (h.weaken hS hX).trans (k.weaken hT hY)

/-! ## Logs -/

/-- A write that may already count as complete, or that is an update on the right. -/
inductive Under : Touch → Touch → Prop
  | same (k : Touch) : Under k k
  | done : Under .pending .write
  | fused : Under .pending .update
  | added : Under .write .update

/-- The same access. The right side may already count a write as complete,
    and it may have only a part of the access. An update stays whole, since
    two updates only go together on the same bytes. -/
inductive AccessSub (w : World) : Access → Access → Prop
  | event {e} : AccessSub w (.event e) (.event e)
  | bytes {k k' b b' lo hi lo' hi'} : w.maps b b' → Under k k' → lo ≤ lo' → hi' ≤ hi →
      (k = .update → lo' = lo ∧ hi' = hi) → AccessSub w (.bytes k b lo hi) (.bytes k' b' lo' hi')

theorem AccessSub.same {a a' : Access} (h : AccessRel w a a') : AccessSub w a a' := by
  cases h with
  | event => exact .event
  | bytes hb => exact .bytes hb (.same _) (Int.le_refl _) (Int.le_refl _) fun _ => ⟨rfl, rfl⟩

theorem AccessSub.mono (h : ∀ {b b'}, w.maps b b' → u.maps b b') {a a' : Access}
    (k : AccessSub w a a') : AccessSub u a a' := by
  cases k with
  | event => exact .event
  | bytes hb hk h₁ h₂ h₅ => exact .bytes (h hb) hk h₁ h₂ h₅

theorem AccessSub.clash {a a' b b' : Access} (h : AccessSub w a a') (k : AccessSub w b b')
    (hc : a'.clash b') : a.clash b := by
  cases h with
  | event => cases k with
    | event => rfl
    | bytes => exact hc
  | @bytes k₁ k₁' c c' lo hi lo' hi' h hk h₁ h₂ h₅ => cases k with
    | event => exact hc
    | @bytes k₂ k₂' d d' lo₂ hi₂ lo₂' hi₂' k hk' h₃ h₄ h₆ =>
      simp only [Access.clash, World.maps_beq h k, Bool.and_eq_true, decide_eq_true_eq] at hc ⊢
      obtain ⟨⟨⟨⟨hb, h₇⟩, h₈⟩, hr⟩, hu⟩ := hc
      refine ⟨⟨⟨⟨hb, by omega⟩, by omega⟩, ?_⟩, ?_⟩
      · cases hk <;> cases hk' <;> first | exact hr | rfl
      · by_cases hk₁ : k₁ = .update
        · by_cases hk₂ : k₂ = .update
          · subst hk₁ hk₂
            obtain ⟨rfl, rfl⟩ := h₅ rfl
            obtain ⟨rfl, rfl⟩ := h₆ rfl
            cases hk; cases hk'
            exact hu
          · cases k₂ <;> first | exact absurd rfl hk₂ | (cases k₁ <;> rfl)
        · cases k₁ <;> first | exact absurd rfl hk₁ | rfl

/-- Every access on the right is one of the left side or goes to a block in
    `E`. The order of the accesses does not matter, that of the events does. -/
structure LogSub (E : Block → Prop) (w : World) (X X' : Log) : Prop where
  cover : ∀ a' ∈ X', (∃ a ∈ X, AccessSub w a a') ∨ ∃ k b lo hi, a' = .bytes k b lo hi ∧ E b
  events : events X' = events X

theorem events_append (X Y : Log) : events (X ++ Y) = events X ++ events Y := List.filterMap_append

theorem events_settle (X : Log) : events (Objects.settle X) = events X := by
  simp only [Objects.settle, Objects.events, List.filterMap_map]
  congr 1; funext a
  cases a with
  | event => rfl
  | bytes k => cases k <;> rfl

theorem events_effects (X : Log) : events (effects X) = [] := by
  simp only [Objects.events, List.filterMap_eq_nil_iff, effects, List.mem_filter]
  rintro a ⟨_, h⟩
  cases a with
  | bytes => rfl
  | event => cases h

/-- An access that the caller could know. -/
def seen (n : Block) : Access → Bool
  | .bytes _ b _ _ => decide (Pos.lt b n)
  | .event _ => true

theorem before_eq (n : Block) (X : Log) : before n X = X.filter (seen n) := by
  unfold before; congr 1

theorem events_before (n : Block) (X : Log) : events (before n X) = events X := by
  rw [before_eq]
  induction X with
  | nil => rfl
  | cons a X ih =>
    cases a with
    | event => simpa [seen, Objects.events, List.filter_cons] using ih
    | bytes => rw [List.filter_cons]; split <;> simpa [Objects.events] using ih

namespace LogSub
variable {X' Y' : Log}

theorem nil : LogSub E w [] [] := ⟨by simp, rfl⟩

theorem both {a a' : Access} (ha : AccessSub w a a') (h : LogSub E w X X') : LogSub E w (a :: X) (a' :: X') where
  cover c hc := by
    rcases List.mem_cons.mp hc with rfl | hc
    · exact .inl ⟨a, .head _, ha⟩
    · exact (h.cover c hc).imp (fun ⟨b, hb, hr⟩ => ⟨b, .tail _ hb, hr⟩) id
  events := by
    have := h.events
    cases ha <;> simpa [Objects.events] using this

theorem left {k : Touch} {b : Block} {lo hi : Int} (h : LogSub E w X X') :
    LogSub E w (.bytes k b lo hi :: X) X' where
  cover c hc := (h.cover c hc).imp (fun ⟨b, hb, hr⟩ => ⟨b, .tail _ hb, hr⟩) id
  events := h.events

theorem right {k : Touch} {b : Block} {lo hi : Int} (hb : E b) (h : LogSub E w X X') :
    LogSub E w X (.bytes k b lo hi :: X') where
  cover c hc := by
    rcases List.mem_cons.mp hc with rfl | hc
    · exact .inr ⟨_, _, _, _, rfl, hb⟩
    · exact h.cover c hc
  events := h.events

theorem of (h : LogRel w X X') : LogSub E w X X' := by
  induction h with
  | nil => exact .nil
  | cons ha _ ih => exact .both (.same ha) ih

theorem mono (h : LogSub E w X X') (hE : ∀ b, E b → S b) (hw : ∀ {b b'}, w.maps b b' → u.maps b b') :
    LogSub S u X X' where
  cover c hc := (h.cover c hc).imp (fun ⟨b, hb, hr⟩ => ⟨b, hb, hr.mono hw⟩)
    fun ⟨k, b, lo, hi, he, hb⟩ => ⟨k, b, lo, hi, he, hE b hb⟩
  events := h.events

theorem ext (h : LogSub E w X X') (hw : Ext w u) : LogSub E u X X' := h.mono (fun _ h => h) hw.maps

theorem append (h : LogSub E w X X') (k : LogSub E w Y Y') : LogSub E w (X ++ Y) (X' ++ Y') where
  cover c hc := by
    rcases List.mem_append.mp hc with hc | hc
    · exact (h.cover c hc).imp (fun ⟨b, hb, hr⟩ => ⟨b, List.mem_append_left _ hb, hr⟩) id
    · exact (k.cover c hc).imp (fun ⟨b, hb, hr⟩ => ⟨b, List.mem_append_right _ hb, hr⟩) id
  events := by rw [events_append, events_append, h.events, k.events]

/-- One more access on the left. -/
theorem more (h : LogSub E w X X') (k : Touch) (b : Block) (o : Ptrofs) (n : Int) :
    LogSub E w (X ++ span k b o n) X' := by
  have := h.append (Y := span k b o n) (Y' := []) (.left .nil)
  rwa [List.append_nil] at this

/-- The accesses of the right side in another order. -/
theorem order {X'' : Log} (h : LogSub E w X X') (hm : ∀ a ∈ X'', a ∈ X') (he : Objects.events X'' = Objects.events X') :
    LogSub E w X X'' :=
  ⟨fun c hc => h.cover c (hm c hc), he.trans h.events⟩

theorem settle (h : LogSub E w X X') : LogSub E w (settle X) (settle X') where
  cover c hc := by
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
    rcases h.cover d hd with ⟨a, ha, hr⟩ | ⟨k, b, lo, hi, rfl, hb⟩
    · refine .inl ⟨_, List.mem_map.mpr ⟨a, ha, rfl⟩, ?_⟩
      cases hr with
      | event => exact .event
      | @bytes k k' b b' lo hi lo' hi' hb hk h₁ h₂ h₅ => cases hk with
        | done => exact .bytes hb (.same _) h₁ h₂ fun h => nomatch h
        | fused => exact .bytes hb .added h₁ h₂ fun h => nomatch h
        | added => exact .bytes hb .added h₁ h₂ fun h => nomatch h
        | same => cases k <;> exact .bytes hb (.same _) h₁ h₂ (by first | exact h₅ | exact fun h => nomatch h)
    · refine .inr ?_
      cases k <;> exact ⟨_, _, _, _, rfl, hb⟩
  events := by rw [events_settle, events_settle, h.events]

/-- The right side passes a sequence point. -/
theorem complete (h : LogSub E w X X') : LogSub E w X (Objects.settle X') where
  cover c hc := by
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
    rcases h.cover d hd with ⟨a, ha, hr⟩ | ⟨k, b, lo, hi, rfl, hb⟩
    · refine .inl ⟨a, ha, ?_⟩
      cases hr with
      | event => exact .event
      | @bytes k k' b b' lo hi lo' hi' hb hk h₁ h₂ h₅ => cases hk with
        | done => exact .bytes hb .done h₁ h₂ h₅
        | fused => exact .bytes hb .fused h₁ h₂ h₅
        | added => exact .bytes hb .added h₁ h₂ h₅
        | same =>
          cases k
          · exact .bytes hb (.same _) h₁ h₂ h₅
          · exact .bytes hb (.same _) h₁ h₂ h₅
          · exact .bytes hb .done h₁ h₂ h₅
          · exact .bytes hb (.same _) h₁ h₂ h₅
    · refine .inr ?_
      cases k <;> exact ⟨_, _, _, _, rfl, hb⟩
  events := by rw [events_settle, h.events]

theorem effects (h : LogSub E w X X') : LogSub E w (effects X) (effects X') where
  cover c hc := by
    obtain ⟨hc, hp⟩ := List.mem_filter.mp hc
    rcases h.cover c hc with ⟨a, ha, hr⟩ | h
    · refine .inl ⟨a, List.mem_filter.mpr ⟨ha, ?_⟩, hr⟩
      cases hr with
      | event => cases hp
      | @bytes k _ _ _ _ _ _ _ _ hk => cases hk with
        | done => cases hp
        | fused => cases hp
        | added => cases hp
        | same => cases k <;> first | exact hp | cases hp
    · exact .inr h
  events := by rw [events_effects, events_effects]

theorem span {b b' : Block} (h : w.maps b b') (k : Touch) (o : Ptrofs) (n : Int) :
    LogSub E w (span k b o n) (span k b' o n) := .both (.same (.bytes h)) .nil

end LogSub

/-- Every access of the second log is one of the first. -/
def Covers (w : World) (X X' : Log) : Prop := ∀ a' ∈ X', ∃ a ∈ X, AccessSub w a a'

variable {X' Y' : Log}

theorem LogSub.covers (h : LogSub no w X X') : Covers w X X' := fun a' ha' =>
  (h.cover a' ha').elim id fun ⟨_, _, _, _, _, h⟩ => h.elim

theorem Covers.apart (h : Covers w X X') (k : Covers w Y Y') (ha : apart X Y) : Objects.apart X' Y' := by
  simp only [Objects.apart, List.all_eq_true, Bool.not_eq_true'] at ha ⊢
  intro a' ha' b' hb'
  obtain ⟨a, ha₁, hr⟩ := h a' ha'
  obtain ⟨b, hb₁, hs⟩ := k b' hb'
  exact Bool.eq_false_iff.mpr fun hc => Bool.eq_false_iff.mp (ha a ha₁ b hb₁) (hr.clash hs hc)

theorem LogSub.apart (h : LogSub no w X X') (k : LogSub no w Y Y') (ha : apart X Y) :
    Objects.apart X' Y' := h.covers.apart k.covers ha

theorem seen_maps (hw : w ≤ u) {b b' : Block} (hb : u.maps b b') :
    decide (Pos.lt b' w.right.nextblock) = decide (Pos.lt b w.left.nextblock) := by
  cases hm : w.map b with
  | none =>
    have := hw.fresh hm hb
    simp only [valid_block] at this
    simp [this.1, this.2]
  | some x =>
    obtain ⟨c, d⟩ := x
    have he := hw.incr hm
    rw [hb] at he
    cases he
    have h₁ : Pos.lt b w.left.nextblock := Mem.valid_block_inject_1 hm w.inj
    have h₂ : Pos.lt b' w.right.nextblock := Mem.valid_block_inject_2 hm w.inj
    simp [h₁, h₂]

/-- What the caller sees of a function. The function's own objects were not
    there before. -/
theorem LogSub.before (hw : w ≤ u) (hE : ∀ b, E b → ¬ valid_block w.right b) (h : LogSub E u X X') :
    LogSub no u (before w.left.nextblock X) (before w.right.nextblock X') where
  cover c hc := by
    rw [before_eq, List.mem_filter] at hc
    obtain ⟨hc, hs⟩ := hc
    rcases h.cover c hc with ⟨a, ha, hr⟩ | ⟨k, b, lo, hi, rfl, hb⟩
    · refine .inl ⟨a, ?_, hr⟩
      rw [before_eq, List.mem_filter]
      refine ⟨ha, ?_⟩
      cases hr with
      | event => rfl
      | bytes hb => exact (seen_maps hw hb).symm.trans hs
    · exact absurd (of_decide_eq_true hs) (hE b hb)
  events := by rw [events_before, events_before, h.events]

/-! ## Related results -/

def LaterT {α β} (E S : Block → Prop) (w : World) (P : World → α → β → Prop) (x : Out α)
    (y : Out β) : Prop :=
  ∃ u, Into S x.2.2 w u ∧ x.2.1 = u.left ∧ y.2.1 = u.right ∧ LogSub E u x.2.2 y.2.2 ∧ P u x.1 y.1

abbrev SimT {α β} (E S : Block → Prop) (w : World) (P : World → α → β → Prop) (x : Option (Out α))
    (y : Option (Out β)) : Prop := Fits (LaterT E S w P) x y

variable {α β : Type} {P : World → α → β → Prop}

theorem SimT.done {a : α} {b : β} {X' : Log} (h : Into S X w u) (hX : LogSub E u X X') (hp : P u a b) :
    SimT E S w P (some (a, u.left, X)) (some (b, u.right, X')) := .some ⟨u, h, rfl, rfl, hX, hp⟩

/-- Steps that are alike on both sides. -/
theorem SimT.of {x : Option (Out α)} {y : Option (Out β)} (h : Sim w P x y) : SimT E S w P x y :=
  h.mono fun _ _ ⟨u, hu, h₁, h₂, hX, hp⟩ => ⟨u, .of hu, h₁, h₂, .of hX, hp⟩

theorem SimT.weaken {F : Block → Prop} {x : Option (Out α)} {y : Option (Out β)} (h : SimT E S w P x y)
    (hE : ∀ b, E b → F b) (hS : ∀ b, S b → T b) : SimT F T w P x y :=
  h.mono fun _ _ ⟨u, hu, h₁, h₂, hX, hp⟩ => ⟨u, hu.weaken hS (.refl _), h₁, h₂,
    hX.mono hE fun h => h, hp⟩

/-- The right side may do less. -/
theorem LogSub.less {X' X'' : Log} (h : LogSub E w X X') (k : Less X' X'') : LogSub E w X X'' where
  cover c hc := by
    rcases k.cover c hc with hc | ⟨b, lo, hi, rfl, hp⟩
    · exact h.cover c hc
    · refine (h.cover _ hp).imp (fun ⟨a, ha, hr⟩ => ⟨a, ha, ?_⟩) fun ⟨_, _, _, _, e, he⟩ => ⟨_, _, _, _, rfl, ?_⟩
      · cases hr with
        | bytes hb _ h₁ h₂ h₅ => rename_i k _ hk; cases hk; exact .bytes hb .done h₁ h₂ h₅
      · cases e; exact he
  events := k.events.trans h.events

/-- The right side may have an update for a read and a write. -/
theorem LogSub.fused {X' : Log} (h : LogSub E w X X') : LogSub E w X (fuse X') := by
  rcases fuse_cases X' with e | ⟨Y, b, lo, hi, hX, e⟩
  · rw [e]; exact h
  · rw [e]
    refine ⟨fun c hc => ?_, by rw [← e, events_fuse]; exact h.events⟩
    rcases List.mem_append.mp hc with hc | hc
    · exact h.cover c (by rw [hX]; exact List.mem_append_left _ hc)
    · cases List.mem_singleton.mp hc
      refine (h.cover (.bytes .pending b lo hi) (by rw [hX]; simp)).imp (fun ⟨a, ha, hr⟩ => ⟨a, ha, ?_⟩)
        fun ⟨_, _, _, _, e, he⟩ => ⟨_, _, _, _, rfl, ?_⟩
      · cases hr with
        | bytes hb _ h₁ h₂ h₅ => rename_i k _ hk; cases hk; exact .bytes hb .fused h₁ h₂ h₅
      · cases e; exact he

/-- `Less`, and the second log may have an update for a write in progress. -/
structure Fewer (X X' : Log) : Prop where
  cover : ∀ a ∈ X', a ∈ X ∨ Finished X a ∨
    ∃ b lo hi, a = .bytes .update b lo hi ∧ .bytes .pending b lo hi ∈ X
  events : Objects.events X' = Objects.events X

theorem Fewer.of_less {X' : Log} (h : Less X X') : Fewer X X' :=
  ⟨fun a ha => (h.cover a ha).imp id .inl, h.events⟩

theorem Fewer.append {X' Y' : Log} (h : Fewer X X') (k : Fewer Y Y') : Fewer (X ++ Y) (X' ++ Y') where
  cover a ha := (List.mem_append.mp ha).elim
    (fun ha => (h.cover a ha).imp (List.mem_append_left _) fun h => h.imp .inl
      fun ⟨b, lo, hi, e, hm⟩ => ⟨b, lo, hi, e, List.mem_append_left _ hm⟩)
    (fun ha => (k.cover a ha).imp (List.mem_append_right _) fun h => h.imp .inr
      fun ⟨b, lo, hi, e, hm⟩ => ⟨b, lo, hi, e, List.mem_append_right _ hm⟩)
  events := by rw [events_append, events_append, h.events, k.events]

/-- The second log with an update for its last read and write. -/
theorem Fewer.fused {X' : Log} (h : Less X X') : Fewer X (fuse X') := by
  rcases fuse_cases X' with e | ⟨Y, b, lo, hi, hX, e⟩
  · rw [e]; exact .of_less h
  · rw [e]
    refine ⟨fun c hc => ?_, by rw [← e, events_fuse]; exact h.events⟩
    rcases List.mem_append.mp hc with hc | hc
    · exact (h.cover c (by rw [hX]; exact List.mem_append_left _ hc)).imp id .inl
    · cases List.mem_singleton.mp hc
      rcases h.cover (.bytes .pending b lo hi) (by rw [hX]; simp) with hp | ⟨_, _, _, hp, _⟩
      · exact .inr (.inr ⟨b, lo, hi, rfl, hp⟩)
      · cases hp

theorem LogSub.fewer {X' X'' : Log} (h : LogSub E w X X') (k : Fewer X' X'') : LogSub E w X X'' where
  cover c hc := by
    rcases k.cover c hc with hc | ⟨b, lo, hi, rfl, hp⟩ | ⟨b, lo, hi, rfl, hp⟩
    · exact h.cover c hc
    · refine (h.cover _ hp).imp (fun ⟨a, ha, hr⟩ => ⟨a, ha, ?_⟩) fun ⟨_, _, _, _, e, he⟩ => ⟨_, _, _, _, rfl, ?_⟩
      · cases hr with
        | bytes hb _ h₁ h₂ h₅ => rename_i k _ hk; cases hk; exact .bytes hb .done h₁ h₂ h₅
      · cases e; exact he
    · refine (h.cover _ hp).imp (fun ⟨a, ha, hr⟩ => ⟨a, ha, ?_⟩) fun ⟨_, _, _, _, e, he⟩ => ⟨_, _, _, _, rfl, ?_⟩
      · cases hr with
        | bytes hb _ h₁ h₂ h₅ => rename_i k _ hk; cases hk; exact .bytes hb .fused h₁ h₂ h₅
      · cases e; exact he
  events := k.events.trans h.events

/-- The marks stay. -/
theorem Marks.fuse (X : Log) : Marks X (fuse X) := fun b hb => by
  rcases fuse_cases X with e | ⟨Y, c, lo, hi, hX, e⟩
  · rw [e]; exact hb
  · have := mem_made.mp hb
    rw [hX] at this
    rw [e]
    refine mem_made.mpr ?_
    rcases List.mem_append.mp this with h | h
    · exact List.mem_append_left _ h
    · simp [mark] at h

/-- A counting expression is the same in both semantics. -/
theorem value_counts_eq {Γ : Ctx} {e : C.exp} (hc : counts Γ.names e = true) (m : Mem) :
    value Γ m e = Objects.value Γ m e := by
  obtain ⟨op, x, t, ty, d, first, τ, rfl, -⟩ := counts_iff.mp hc
  simp only [value, eval, Objects.value, Objects.eval]

theorem discard_iff {Γ : Ctx} {e : C.exp} {m m₁ : Mem} {v : Val} {L : Log} :
    discard Γ m e = some (v, m₁, L) ↔
      ∃ X, value Γ m e = some (v, m₁, X) ∧ L = if counts Γ.names e && solid m X then fuse X else X := by
  constructor
  · intro h
    obtain ⟨⟨v', m', X⟩, h₁, h₂⟩ := Option.bind_eq_some_iff.mp h
    cases h₂
    exact ⟨X, h₁, rfl⟩
  · rintro ⟨X, h, rfl⟩
    simp only [discard, h, Option.bind_eq_bind, Option.bind_some, Option.pure_def]

/-- An expression statement, when the expression is related to the one on the
    right. A counting expression must be the same there. -/
theorem discard_simT {Γ Γ' : Ctx} {P : World → Val → Val → Prop} (hN : Γ'.names = Γ.names) {e e' : C.exp}
    (hc : counts Γ.names e = true → e' = e)
    (hV : SimT E S w P (value Γ w.left e) (Objects.value Γ' w.right e')) :
    SimT E S w P (discard Γ w.left e) (Objects.discard Γ' w.right e') := by
  rintro ⟨v, m₁, L⟩ ho
  obtain ⟨X, hv, rfl⟩ := discard_iff.mp ho
  obtain ⟨⟨v', m', X'⟩, hv', u, hu, h₁, h₂, hX, hp⟩ := hV _ hv
  dsimp only at h₁ h₂ hX hp hu
  subst h₁ h₂
  by_cases hce : counts Γ.names e = true
  · cases hc hce
    have hce' : counts Γ'.names e = true := by rw [hN]; exact hce
    obtain ⟨b, rfl⟩ := Objects.counts_log (Γ := Γ) hce (by rw [← value_counts_eq hce]; exact hv)
    obtain ⟨b', rfl⟩ := Objects.counts_log hce' hv'
    have hw : Objects.width Γ'.names e = Objects.width Γ.names e := by rw [hN]
    rw [hw] at hX
    have hpos := Objects.width_pos (Γ := Γ) hce
    -- the bytes of an integer on the left are the same bytes in the partner block
    have hsol : u.maps b b' →
        solid w.left (Objects.span .read b POfs.zero (Objects.width Γ.names e) ++
          Objects.span .pending b POfs.zero (Objects.width Γ.names e)) = true →
        solid w.right (Objects.span .read b' POfs.zero (Objects.width Γ.names e) ++
          Objects.span .pending b' POfs.zero (Objects.width Γ.names e)) = true := by
      intro hb hs
      simp only [Objects.span, List.cons_append, List.nil_append] at hs ⊢
      have hvb : valid_block w.left b :=
        Mem.perm_valid_block _ _ _ _ _ ((solid_iff.mp hs).1 (POfs.unsigned POfs.zero)
          ⟨Int.le_refl _, by omega⟩)
      have hwb : w.maps b b' := by
        cases hm : w.map b with
        | none => exact absurd hvb (hu.fresh hm hb).1
        | some x =>
          obtain ⟨c₀, d₀⟩ := x
          have := hu.incr hm
          rw [World.maps] at hb
          rw [hb] at this
          cases this
          exact hm
      exact solid_inject w.inj hwb hs
    refine ⟨_, Objects.discard_run hv', u, hu.weaken (fun _ h => h) (by split; exact Marks.fuse _; exact .refl _),
      rfl, rfl, ?_, hp⟩
    simp only [hce, hce', Bool.true_and, hw]
    by_cases hsl : solid w.left (Objects.span .read b POfs.zero (Objects.width Γ.names e) ++
        Objects.span .pending b POfs.zero (Objects.width Γ.names e)) = true
    · by_cases hsr : solid w.right (Objects.span .read b' POfs.zero (Objects.width Γ.names e) ++
          Objects.span .pending b' POfs.zero (Objects.width Γ.names e)) = true
      · simp only [hsl, hsr, if_true, Objects.fuse_spans]
        rcases hX.cover (.bytes .pending b' (POfs.unsigned POfs.zero)
            (POfs.unsigned POfs.zero + Objects.width Γ.names e)) (by simp [Objects.span]) with
          ⟨a, ha, hr⟩ | ⟨_, _, _, _, e, he⟩
        · have hb : u.maps b b' := by
            simp only [Objects.span, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at ha
            rcases ha with rfl | rfl <;> cases hr <;> assumption
          exact .both (.bytes hb (.same _) (Int.le_refl _) (Int.le_refl _) fun _ => ⟨rfl, rfl⟩) .nil
        · cases e
          exact .right he (.left .nil)
      · rcases hX.cover (.bytes .read b' (POfs.unsigned POfs.zero)
            (POfs.unsigned POfs.zero + Objects.width Γ.names e)) (by simp [Objects.span]) with
          ⟨a, ha, hr⟩ | ⟨_, _, _, _, e, he⟩
        · have hb : u.maps b b' := by
            simp only [Objects.span, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at ha
            rcases ha with rfl | rfl <;> cases hr <;> assumption
          exact absurd (hsol hb hsl) hsr
        · cases e
          rw [if_pos hsl, if_neg hsr, Objects.fuse_spans]
          simp only [Objects.span, List.cons_append, List.nil_append]
          exact .right he (.right he (.left .nil))
    · rw [if_neg hsl]
      split
      · exact hX.fused
      · exact hX
  · have hf : (counts Γ.names e && solid w.left X) = false := by simp [hce]
    refine ⟨_, Objects.discard_run hv', u, hu.weaken (fun _ h => h) (by
        simp only [hf, Bool.false_eq_true, ↓reduceIte]; exact .refl _),
      rfl, rfl, ?_, hp⟩
    dsimp only
    simp only [hf, Bool.false_eq_true, ↓reduceIte]
    split
    · exact hX.fused
    · exact hX

theorem SimT.ref {x : Option (Out α)} {y z : Option (Out β)} (h : SimT E S w P x y) (k : Ref y z) :
    SimT E S w P x z := by
  intro o ho
  obtain ⟨⟨b, m, X'⟩, hy, u, hu, h₁, h₂, hX, hp⟩ := h o ho
  obtain ⟨X'', hz, hl⟩ := k b m X' hy
  exact ⟨_, hz, u, hu, h₁, h₂, hX.less hl, hp⟩

/-- An operand that is evaluated in a later world. -/
abbrev NextT (E S T : Block → Prop) (w : World) (P : World → α → β → Prop) (r : Mem → Option (Out α))
    (r' : Mem → Option (Out β)) : Prop := ∀ u X, Into S X w u → SimT E T u P (r u.left) (r' u.right)

/-! ## Operators -/

variable {K : Composites} {t : Ctypes.type}

/-- The end of a computation whose log contains the marks. -/
theorem SimT.finish {a : α} {b : β} {X' : Log} (h : Into S Y w u) (hS : ∀ b, S b → T b)
    (hY : Marks Y X) (hX : LogSub E u X X') (hp : P u a b) :
    SimT E T w P (some (a, u.left, X)) (some (b, u.right, X')) := SimT.done (h.weaken hS hY) hX hp

theorem SimT.trans {x : Option (Out α)} {y : Option (Out β)} (h : Into S X w u) (hS : ∀ b, S b → U b)
    (hT : ∀ b, T b → U b) (k : SimT E T u P x y) (hX : ∀ o, x = some o → Marks X o.2.2) :
    SimT E U w P x y := fun o ho => by
  obtain ⟨o', h', v, hv, h₁, h₂, hl, hp⟩ := k o ho
  exact ⟨o', h', v, h.then hv hS hT (hX o ho) (.refl _), h₁, h₂, hl, hp⟩

theorem load_simT {r r' : Option (Out Item)} (h : SimT E S w ItemRel r r') :
    SimT E S w World.rel (load K t r) (load K t r') := by
  refine h.bind ?_
  rintro ⟨i, _, X⟩ ⟨i', _, X'⟩ ⟨u, hu, rfl, rfl, hX, hi⟩
  refine (fetch_fits hi).bind ?_
  rintro ⟨v, Y⟩ ⟨v', Y'⟩ ⟨hv, hY⟩
  exact SimT.finish hu (fun _ h => h) (by marks) (hX.append (.of hY)) hv

theorem rvalue_simT {r r' : Option (Out Item)} (h : SimT E S w ItemRel r r') :
    SimT E S w World.rel (rvalue K t r) (rvalue K t r') := by
  refine (load_simT h).bind ?_
  rintro ⟨v, _, X⟩ ⟨v', _, X'⟩ ⟨u, hu, rfl, rfl, hX, hv⟩
  unfold use
  rw [Option.map_eq_bind, Option.map_eq_bind]
  exact (look_fits hv).bind fun Z Z' hZ => SimT.finish hu (fun _ h => h) (by marks) (hX.append (.of hZ)) hv

theorem evalUnary_simT (op : C.unary_operator) {r r' : Option (Out Item)}
    (h : SimT no S w ItemRel r r') :
    SimT no S w ItemRel (evalUnary K op t r) (evalUnary K op t r') := by
  have id : ∀ b, S b → S b := fun _ h => h
  unfold evalUnary
  split
  · refine (load_simT h).bind ?_
    rintro ⟨v, _, X⟩ ⟨v', _, X'⟩ ⟨u, hu, rfl, rfl, hX, hv⟩
    exact (pointer_fits hv).bind fun _ _ hi => SimT.done hu hX hi
  · refine h.bind ?_
    rintro ⟨i, _, X⟩ ⟨i', _, X'⟩ ⟨u, hu, rfl, rfl, hX, hi⟩
    cases hi with
    | place hb => exact SimT.done hu hX (.value (u.rel_ptr hb _))
    | bits | value => exact .none
  · refine h.bind ?_
    rintro ⟨i, _, X⟩ ⟨i', _, X'⟩ ⟨u, hu, rfl, rfl, hX, hi⟩
    refine (base_fits hi).bind ?_
    rintro ⟨b, o⟩ ⟨b', _⟩ ⟨hb, rfl⟩
    exact (member_fits hb _ _ _).bind fun _ _ hi => SimT.done hu hX hi
  · refine (load_simT h).bind ?_
    rintro ⟨v, _, X⟩ ⟨v', _, X'⟩ ⟨u, hu, rfl, rfl, hX, hv⟩
    cases v with
    | Vptr b o =>
      obtain ⟨b', rfl, hb⟩ := u.ptr_rel hv
      dsimp only
      split
      · exact (member_fits hb _ _ _).bind fun _ _ hi => SimT.done hu hX hi
      · exact .none
    | _ => exact .none
  · split
    · refine (rvalue_simT h).bind ?_
      rintro ⟨v, _, X⟩ ⟨v', _, X'⟩ ⟨u, hu, rfl, rfl, hX, hv⟩
      refine keep_fits (r := u.rel)
        (fun _ hr => Cop.sem_unary_operation_inject _ _ _ _ _ _ _ _ hr hv u.inj) ?_
      exact fun _ _ hr => SimT.done hu hX (.value hr)
    · refine (load_simT h).bind ?_
      rintro ⟨v, _, X⟩ ⟨v', _, X'⟩ ⟨u, hu, rfl, rfl, hX, hv⟩
      exact SimT.done hu hX (.value hv)
    · refine h.bind ?_
      rintro ⟨i, _, X⟩ ⟨i', _, X'⟩ ⟨u, hu, rfl, rfl, hX, hi⟩
      refine (fetch_fits hi).bind ?_
      rintro ⟨old, Y⟩ ⟨old', Y'⟩ ⟨ho, hY⟩
      refine (stepped_fits ho _ _).bind fun new new' hn => ?_
      refine (store_sim hi hn).bind ?_
      rintro ⟨_, _, Z⟩ ⟨_, _, Z'⟩ ⟨u₂, hu₂, rfl, rfl, hZ, hz⟩
      have hu₃ := Ext.of hu₂
      refine guard_fits (fun h => (hX.ext hu₃).effects.apart (.of hZ) h) fun _ => ?_
      refine SimT.done (hu.then (.of hu₂) id id (by marks) (by marks))
        (((hX.append (.of hY)).ext hu₃).append (.of hZ)) (.value ?_)
      split
      · exact hz
      · exact u.rel_mono hu₂ ho
    · exact .none

theorem evalSecond_simT {X' : Log} (hu : Into S X w u) (hS : ∀ b, S b → U b) (hT : ∀ b, T b → U b)
    (hX : LogSub no u X X') {r r' : Option (Out Item)} (h : SimT no T u ItemRel r r') :
    SimT no U w ItemRel (evalSecond K t X r) (evalSecond K t X' r') := by
  refine (rvalue_simT h).bind ?_
  rintro ⟨v, _, Y⟩ ⟨v', _, Y'⟩ ⟨u₂, hu₂, rfl, rfl, hY, hv⟩
  refine (truth_fits hv t).bind ?_
  rintro b _ rfl
  refine SimT.done (hu.then hu₂ hS hT (by marks) (by marks)) ((hX.ext hu₂.toExt).settle.append hY) (.value ?_)
  cases b <;> constructor

theorem operand_simT {s t : Ctypes.type} {r r' : Option (Out Item)} (h : SimT E S w ItemRel r r') :
    SimT E S w World.rel (operand K s t r) (operand K s t r') := by
  unfold operand
  split
  · exact rvalue_simT h
  · exact load_simT h

theorem converted_simT {s t : Ctypes.type} {r r' : Option (Out Item)} (h : SimT E S w ItemRel r r') :
    SimT E S w World.rel (converted K s t r) (converted K s t r') := by
  refine (operand_simT h).bind ?_
  rintro ⟨v, _, X⟩ ⟨v', _, X'⟩ ⟨u, hu, rfl, rfl, hX, hv⟩
  exact (cast_fits hv _ _).bind fun _ _ hr => SimT.done hu hX hr

theorem evalBinary_simT (op : C.binary_operator) {s t : Ctypes.type} {q : Option Ctypes.type}
    {l l' : Option (Out Item)} {r r' : Mem → Option (Out Item)} (hl : SimT no S w ItemRel l l')
    (hr : NextT no S T w ItemRel r r') (hS : ∀ b, S b → U b) (hT : ∀ b, T b → U b) :
    SimT no U w ItemRel (evalBinary K op s t q l r) (evalBinary K op s t q l' r') := by
  unfold evalBinary
  split
  · refine (load_simT hl).bind ?_
    rintro ⟨v, _, X⟩ ⟨v', _, X'⟩ ⟨u, hu, rfl, rfl, hX, hv⟩
    refine (rvalue_simT (hr u _ hu)).bind ?_
    rintro ⟨x, _, Y⟩ ⟨x', _, Y'⟩ ⟨u₂, hu₂, rfl, rfl, hY, hx⟩
    refine guard_fits (fun h => (hX.ext hu₂.toExt).apart hY h) fun _ => ?_
    refine (binary_fits (hu₂.toExt.rel hv) hx _ _ _ _).bind fun _ _ hr => ?_
    exact (pointer_fits hr).bind fun _ _ hi =>
      SimT.done (hu.then hu₂ hS hT (by marks) (by marks)) ((hX.ext hu₂.toExt).append hY) hi
  · split
    · refine (rvalue_simT hl).bind ?_
      rintro ⟨v, _, X⟩ ⟨v', _, X'⟩ ⟨u, hu, rfl, rfl, hX, hv⟩
      refine (rvalue_simT (hr u _ hu)).bind ?_
      rintro ⟨x, _, Y⟩ ⟨x', _, Y'⟩ ⟨u₂, hu₂, rfl, rfl, hY, hx⟩
      refine guard_fits (fun h => (hX.ext hu₂.toExt).apart hY h) fun _ => ?_
      exact (binary_fits (hu₂.toExt.rel hv) hx _ _ _ _).bind fun _ _ hr =>
        SimT.done (hu.then hu₂ hS hT (by marks) (by marks)) ((hX.ext hu₂.toExt).append hY) (.value hr)
    · refine (load_simT hl).bind ?_
      rintro ⟨v, _, X⟩ ⟨v', _, X'⟩ ⟨u, hu, rfl, rfl, hX, hv⟩
      refine (load_simT (hr u _ hu)).bind ?_
      rintro ⟨x, _, Y⟩ ⟨x', _, Y'⟩ ⟨u₂, hu₂, rfl, rfl, hY, hx⟩
      exact SimT.done (hu.then hu₂ hS hT (by marks) (by marks)) ((hX.ext hu₂.toExt).settle.append hY)
        (.value hx)
    · refine (rvalue_simT hl).bind ?_
      rintro ⟨v, _, X⟩ ⟨v', _, X'⟩ ⟨u, hu, rfl, rfl, hX, hv⟩
      refine (truth_fits hv s).bind ?_
      rintro b _ rfl
      cases b
      · exact SimT.finish hu hS (by marks) hX.settle (.value (.inject_int _))
      · exact evalSecond_simT hu hS hT hX (hr u _ hu)
    · refine (rvalue_simT hl).bind ?_
      rintro ⟨v, _, X⟩ ⟨v', _, X'⟩ ⟨u, hu, rfl, rfl, hX, hv⟩
      refine (truth_fits hv s).bind ?_
      rintro b _ rfl
      cases b
      · exact evalSecond_simT hu hS hT hX (hr u _ hu)
      · exact SimT.finish hu hS (by marks) hX.settle (.value (.inject_int _))
    · refine hl.bind ?_
      rintro ⟨i, _, X⟩ ⟨i', _, X'⟩ ⟨u, hu, rfl, rfl, hX, hi⟩
      refine (rvalue_simT (hr u _ hu)).bind ?_
      rintro ⟨x, _, Y⟩ ⟨x', _, Y'⟩ ⟨u₂, hu₂, rfl, rfl, hY, hx⟩
      have hX := hX.ext hu₂.toExt
      refine guard_fits (fun h => hX.apart hY h) fun _ => ?_
      dsimp only
      rw [hi.type]
      refine (cast_fits hx _ _).bind fun z z' hz => ?_
      refine (store_sim (hu₂.toExt.item hi) hz).bind ?_
      rintro ⟨_, _, Z⟩ ⟨_, _, Z'⟩ ⟨u₃, hu₃, rfl, rfl, hZ, hz⟩
      have hXY := (hX.append hY).ext (.of hu₃)
      refine guard_fits (fun h => hXY.effects.apart (.of hZ) h) fun _ => ?_
      exact SimT.done ((hu.then hu₂ hS hT (by marks) (by marks)).then (.of hu₃) (fun _ h => h)
        (T := U) (fun _ h => h) (Marks.refl _) (by marks)) (hXY.append (.of hZ))
        (.value hz)
    · refine hl.bind ?_
      rintro ⟨i, _, X⟩ ⟨i', _, X'⟩ ⟨u, hu, rfl, rfl, hX, hi⟩
      refine (rvalue_simT (hr u _ hu)).bind ?_
      rintro ⟨x, _, Y⟩ ⟨x', _, Y'⟩ ⟨u₂, hu₂, rfl, rfl, hY, hx⟩
      have hX := hX.ext hu₂.toExt
      have hi := hu₂.toExt.item hi
      refine (fetch_fits hi).bind ?_
      rintro ⟨old, R⟩ ⟨old', R'⟩ ⟨ho, hR⟩
      refine guard_fits (fun h => (hX.append (.of hR)).apart hY h) fun _ => ?_
      refine (binary_fits ho hx _ _ _ _).bind fun a a' ha => ?_
      refine Fits.step fun q _ => ?_
      refine (cast_fits ha _ _).bind fun z z' hz => ?_
      refine (store_sim hi hz).bind ?_
      rintro ⟨_, _, Z⟩ ⟨_, _, Z'⟩ ⟨u₃, hu₃, rfl, rfl, hZ, hz⟩
      refine guard_fits (fun h => ((hX.append hY).ext (.of hu₃)).effects.apart (.of hZ) h) fun _ => ?_
      exact SimT.done ((hu.then hu₂ hS hT (Z := X ++ R ++ Y) (by marks) (by marks)).then (.of hu₃)
        (fun _ h => h) (T := U) (fun _ h => h) (by marks) (by marks))
        ((((hX.append (.of hR)).append hY).ext (.of hu₃)).append (.of hZ))
        (.value hz)
    · exact .none

theorem evalConditional_simT {V : Block → Prop} {q s t u : Ctypes.type} {c c' : Option (Out Item)}
    {a a' b b' : Mem → Option (Out Item)} (hc : SimT no S w ItemRel c c')
    (ha : NextT no S T w ItemRel a a') (hb : NextT no S V w ItemRel b b')
    (hS : ∀ b, S b → U b) (hT : ∀ b, T b → U b) (hV : ∀ b, V b → U b) :
    SimT no U w ItemRel (evalConditional K q s t u c a b) (evalConditional K q s t u c' a' b') := by
  refine (rvalue_simT hc).bind ?_
  rintro ⟨v, _, X⟩ ⟨v', _, X'⟩ ⟨w₁, hw, rfl, rfl, hX, hv⟩
  refine (truth_fits hv q).bind ?_
  rintro z _ rfl
  have hk : ∀ {T : Block → Prop} (_ : ∀ b, T b → U b) {r r' : Option (Out Val)},
      SimT no T w₁ World.rel r r' →
      SimT no U w ItemRel (do let (x, m, Y) ← r; return (.value x, m, settle X ++ Y))
        (do let (x, m, Y) ← r'; return (.value x, m, settle X' ++ Y)) := by
    intro T hT r r' h
    refine h.bind ?_
    rintro ⟨x, _, Y⟩ ⟨x', _, Y'⟩ ⟨w₂, hw₂, rfl, rfl, hY, hx⟩
    exact SimT.done (hw.then hw₂ hS hT (by marks) (by marks)) ((hX.ext hw₂.toExt).settle.append hY)
      (.value hx)
  cases z
  · exact hk hV (converted_simT (hb w₁ _ hw))
  · exact hk hT (converted_simT (ha w₁ _ hw))

/-! ## Calls -/

/-- Corresponding functions give corresponding results from now on. -/
def OracleT (w : World) (φ ψ : Oracle) : Prop := ∀ u, Ext w u → ∀ b b', u.maps b b' → ∀ t vs vs',
  ListRel u vs vs' → SimT no no u World.rel (φ b t vs u.left) (ψ b' t vs' u.right)

theorem OracleT.mono (h : Ext w u) {φ ψ : Oracle} (k : OracleT w φ ψ) : OracleT u φ ψ :=
  fun v hv => k v (h.trans hv)

theorem evalCall_simT {φ ψ : Oracle} (hφ : OracleT w φ ψ) {t : Ctypes.type}
    {f f' : Option (Out Item)} {as as' : Mem → List Ctypes.type → Option (Out (List Val))}
    (hf : SimT no S w ItemRel f f') (ha : ∀ ts, NextT no S T w ListRel (as · ts) (as' · ts))
    (hS : ∀ b, S b → U b) (hT : ∀ b, T b → U b) :
    SimT no U w ItemRel (evalCall K φ t f as) (evalCall K ψ t f' as') := by
  refine (load_simT hf).bind ?_
  rintro ⟨v, _, X⟩ ⟨v', _, X'⟩ ⟨u, hu, rfl, rfl, hX, hv⟩
  cases v with
  | Vptr b o =>
    obtain ⟨b', rfl, hb⟩ := u.ptr_rel hv
    refine guard_fits (fun h => h) fun _ => ?_
    split
    · refine (ha _ u _ hu).bind ?_
      rintro ⟨vs, _, Y⟩ ⟨vs', _, Y'⟩ ⟨u₂, hu₂, rfl, rfl, hY, hvs⟩
      have hX := hX.ext hu₂.toExt
      refine guard_fits (fun h => hX.apart hY h) fun _ => ?_
      refine (hφ u₂ (hu.toExt.trans hu₂.toExt) b b' (hu₂.toExt.maps hb) _ vs vs' hvs).bind ?_
      rintro ⟨x, _, Z⟩ ⟨x', _, Z'⟩ ⟨u₃, hu₃, rfl, rfl, hZ, hx⟩
      exact SimT.done ((hu.then hu₂ hS hT (Z := settle (X ++ Y)) (by marks) (by marks)).then hu₃
        (fun _ h => h) (fun _ h => h.elim) (by marks) (by marks))
        (((hX.append hY).ext hu₃.toExt).settle.append hZ) (.value hx)
    · exact .none
  | _ => exact .none

theorem evalMore_simT {r r' : Option (Out Val)} {rs rs' : Mem → Option (Out (List Val))}
    (h : SimT no S w World.rel r r') (hs : NextT no S T w ListRel rs rs') (hS : ∀ b, S b → U b)
    (hT : ∀ b, T b → U b) : SimT no U w ListRel (evalMore r rs) (evalMore r' rs') := by
  refine h.bind ?_
  rintro ⟨v, _, X⟩ ⟨v', _, X'⟩ ⟨u, hu, rfl, rfl, hX, hv⟩
  refine (hs u _ hu).bind ?_
  rintro ⟨vs, _, Y⟩ ⟨vs', _, Y'⟩ ⟨u₂, hu₂, rfl, rfl, hY, hvs⟩
  refine guard_fits (fun h => (hX.ext hu₂.toExt).apart hY h) fun _ => ?_
  exact SimT.done (hu.then hu₂ hS hT (by marks) (by marks)) ((hX.ext hu₂.toExt).append hY)
    (.cons (hu₂.toExt.rel hv) hvs)

end LCC.Cparser.CSemantics.Objects.Temp
