/-
  Computations that differ in the order of independent parts. The second one
  has the same result and memory, and a log with no more accesses (`Less`).
  A sequence point may come earlier.

  `RefAt L r r'`: where `r` is defined, `r'` is what is left of it after a
  computation with the log `L` that is complete.
-/
import LCC.Cparser.ObjectMoves

namespace LCC.Cparser.CSemantics.Objects

variable {α β γ : Type} {X Y Z X' Y' Z' L : Log}

/-! ## Logs -/

/-- The other access of a write in progress. -/
def Finished (X : Log) (a : Access) : Prop :=
  ∃ b lo hi, a = .bytes .write b lo hi ∧ .bytes .pending b lo hi ∈ X

/-- Every access of `X'` is in `X`, perhaps still in progress there. -/
structure Less (X X' : Log) : Prop where
  cover : ∀ a ∈ X', a ∈ X ∨ Finished X a
  events : events X' = events X

theorem Finished.mono (h : ∀ a ∈ X, a ∈ Y ∨ Finished Y a) {a : Access} (k : Finished X a) : Finished Y a := by
  obtain ⟨b, lo, hi, rfl, hm⟩ := k
  rcases h _ hm with h | ⟨_, _, _, h, _⟩
  · exact ⟨_, _, _, rfl, h⟩
  · cases h

theorem Finished.inl {a : Access} (h : Finished X a) : Finished (X ++ Y) a :=
  h.mono fun _ h => .inl (List.mem_append_left _ h)
theorem Finished.inr {a : Access} (h : Finished Y a) : Finished (X ++ Y) a :=
  h.mono fun _ h => .inl (List.mem_append_right _ h)

namespace Less

theorem refl (X : Log) : Less X X := ⟨fun _ h => .inl h, rfl⟩

theorem trans (h : Less X Y) (k : Less Y Z) : Less X Z :=
  ⟨fun a ha => (k.cover a ha).elim (h.cover a) fun hf => .inr (hf.mono h.cover), k.events.trans h.events⟩

theorem append (h : Less X X') (k : Less Y Y') : Less (X ++ Y) (X' ++ Y') where
  cover a ha := (List.mem_append.mp ha).elim
    (fun ha => (h.cover a ha).imp (List.mem_append_left _) .inl)
    (fun ha => (k.cover a ha).imp (List.mem_append_right _) .inr)
  events := by rw [events_append, events_append, h.events, k.events]

theorem mem_settle_iff {a : Access} : a ∈ settle X ↔ (a ∈ X ∧ ∀ b lo hi, a ≠ .bytes .pending b lo hi) ∨
    Finished X a := by
  constructor
  · intro h
    cases a with
    | event e =>
      obtain ⟨c, hc, he⟩ := List.mem_map.mp h
      left
      split at he
      · cases he
      · subst he; exact ⟨hc, by intros; simp⟩
    | bytes k b lo hi =>
      rcases mem_settle.mp h with ⟨hk, h⟩ | ⟨rfl, hp⟩
      · exact .inl ⟨h, by rintro _ _ _ ⟨⟩; exact hk rfl⟩
      · exact .inr ⟨_, _, _, rfl, hp⟩
  · rintro (⟨h, hn⟩ | ⟨b, lo, hi, rfl, h⟩)
    · refine List.mem_map.mpr ⟨a, h, ?_⟩
      split
      · exact absurd rfl (hn _ _ _)
      · rfl
    · exact mem_settle.mpr (.inr ⟨rfl, h⟩)

/-- A sequence point. -/
theorem complete (X : Log) : Less X (settle X) :=
  ⟨fun _ ha => (mem_settle_iff.mp ha).imp (·.1) id, events_settle X⟩

theorem settle (h : Less X X') : Less (settle X) (settle X') where
  cover a ha := by
    left
    rcases mem_settle_iff.mp ha with ⟨ha, hn⟩ | hf
    · exact mem_settle_iff.mpr ((h.cover a ha).imp (⟨·, hn⟩) id)
    · exact mem_settle_iff.mpr (.inr (hf.mono h.cover))
  events := by rw [events_settle, events_settle, h.events]

theorem effects (h : Less X X') : Less (effects X) (effects X') where
  cover a ha := by
    obtain ⟨ha, hp⟩ := List.mem_filter.mp ha
    rcases h.cover a ha with h | ⟨_, _, _, rfl, _⟩
    · exact .inl (List.mem_filter.mpr ⟨h, hp⟩)
    · cases hp
  events := by
    have : ∀ X, Objects.events (Objects.effects X) = [] := by
      intro X
      simp only [Objects.events, List.filterMap_eq_nil_iff, Objects.effects, List.mem_filter]
      rintro a ⟨_, h⟩
      cases a with
      | bytes => rfl
      | event => cases h
    rw [this, this]

/-- The first part of a log. -/
theorem drop (h : Less X (L ++ X')) : ∀ a ∈ X', a ∈ X ∨ Finished X a :=
  fun a ha => h.cover a (List.mem_append_right _ ha)

end Less

/-- More reads of the same bytes. -/
theorem Less.again {Z : Log} (h : Less X X') (hc : ∀ a ∈ Z, a ∈ X) (he : Objects.events Z = []) : Less X (X' ++ Z) where
  cover a ha := (List.mem_append.mp ha).elim (h.cover a) fun ha => .inl (hc a ha)
  events := by rw [events_append, he, List.append_nil, h.events]

/-- Reads that are not there any more. -/
theorem Less.extra {Z : Log} (h : Less X X') (he : Objects.events Z = []) : Less (X ++ Z) X' where
  cover a ha := (h.cover a ha).imp (List.mem_append_left _) .inl
  events := by rw [events_append, he, List.append_nil, h.events]

theorem finished_clash {a c : Access} (h : Finished X a) (ha : ∀ x ∈ X, x.clash c = false) :
    a.clash c = false := by
  obtain ⟨b, lo, hi, rfl, hm⟩ := h
  exact (show Access.clash _ c = Access.clash (.bytes .pending b lo hi) c by cases c <;> rfl).trans (ha _ hm)

theorem finished_clash' {a c : Access} (h : Finished X a) (ha : ∀ x ∈ X, c.clash x = false) :
    c.clash a = false := by
  obtain ⟨b, lo, hi, rfl, hm⟩ := h
  refine (show Access.clash c _ = Access.clash c (.bytes .pending b lo hi) by
    cases c with
    | event => rfl
    | bytes k => cases k <;> rfl).trans (ha _ hm)

theorem apart_iff : apart X Y ↔ ∀ a ∈ X, ∀ b ∈ Y, a.clash b = false := by
  simp only [apart, List.all_eq_true, Bool.not_eq_true']

theorem apart_less (h : ∀ a ∈ X', a ∈ X ∨ Finished X a) (k : ∀ a ∈ Y', a ∈ Y ∨ Finished Y a)
    (ha : apart X Y) : apart X' Y' := by
  rw [apart_iff] at ha ⊢
  have h₁ : ∀ a ∈ X', ∀ b ∈ Y, a.clash b = false := fun a h₁ b h₂ =>
    (h a h₁).elim (fun h => ha a h b h₂) fun h => finished_clash h fun x hx => ha x hx b h₂
  exact fun a h₁' b h₂ => (k b h₂).elim (h₁ a h₁' b) fun h => finished_clash' h (h₁ a h₁')

theorem settle_append (X Y : Log) : settle (X ++ Y) = settle X ++ settle Y := List.map_append

theorem effects_append (X Y : Log) : effects (X ++ Y) = effects X ++ effects Y := List.filter_append ..

theorem settle_settle (X : Log) : settle (settle X) = settle X := by
  simp only [settle, List.map_map]
  congr 1; funext a
  cases a with
  | event => rfl
  | bytes k => cases k <;> rfl

/-! ## Results -/

/-- `r'` is `r` without the complete log `L`, and it has no more accesses. -/
def RefAt (L : Log) (r r' : Option (Out α)) : Prop := ∀ a m X, r = some (a, m, X) →
  ∃ X', r' = some (a, m, X') ∧ Less X (settle L ++ X')

abbrev Ref (r r' : Option (Out α)) : Prop := RefAt [] r r'

theorem RefAt.none {r : Option (Out α)} : RefAt L none r := fun _ _ _ h => nomatch h

theorem RefAt.refl (r : Option (Out α)) : Ref r r := fun _ _ X h => ⟨X, h, .refl _⟩

theorem RefAt.done {a : α} {m : Mem} (h : Less X (settle L ++ X')) :
    RefAt L (some (a, m, X)) (some (a, m, X')) := by
  intro _ _ _ h'; cases h'; exact ⟨_, rfl, h⟩

theorem RefAt.trans {r r₁ r₂ : Option (Out α)} (h : RefAt L r r₁) (k : Ref r₁ r₂) : RefAt L r r₂ := by
  intro a m X e
  obtain ⟨X₁, e₁, h₁⟩ := h a m X e
  obtain ⟨X₂, e₂, h₂⟩ := k a m X₁ e₁
  exact ⟨X₂, e₂, h₁.trans ((Less.refl _).append h₂)⟩

theorem Ref.trans' {r r₁ r₂ : Option (Out α)} (h : Ref r r₁) (k : RefAt L r₁ r₂) : RefAt L r r₂ := by
  intro a m X e
  obtain ⟨X₁, e₁, h₁⟩ := h a m X e
  obtain ⟨X₂, e₂, h₂⟩ := k a m X₁ e₁
  exact ⟨X₂, e₂, h₁.trans h₂⟩

theorem RefAt.bind {r r' : Option (Out α)} (h : RefAt L r r') {k k' : Out α → Option (Out β)}
    (hk : ∀ a m X X', Less X (settle L ++ X') → RefAt L (k (a, m, X)) (k' (a, m, X'))) :
    RefAt L (r.bind k) (r'.bind k') := by
  intro b m₂ Z e
  obtain ⟨⟨a, m, X⟩, e₁, e₂⟩ := Option.bind_eq_some_iff.mp e
  obtain ⟨X', e₁', hX⟩ := h a m X e₁
  obtain ⟨Z', e₂', hZ⟩ := hk a m X X' hX b m₂ Z e₂
  exact ⟨Z', Option.bind_eq_some_iff.mpr ⟨_, e₁', e₂'⟩, hZ⟩

theorem RefAt.step {x : Option γ} {k k' : γ → Option (Out β)} (hk : ∀ a, RefAt L (k a) (k' a)) :
    RefAt L (x.bind k) (x.bind k') := by
  cases x with
  | none => exact .none
  | some a => exact hk a

theorem RefAt.step' {x : Option γ} {k k' : γ → Option (Out β)} (hk : ∀ a, x = some a → RefAt L (k a) (k' a)) :
    RefAt L (x.bind k) (x.bind k') := by
  cases x with
  | none => exact .none
  | some a => exact hk a rfl

theorem RefAt.guard {p q : Prop} [Decidable p] [Decidable q] (h : p → q) {k k' : Unit → Option (Out β)}
    (hk : RefAt L (k ()) (k' ())) : RefAt L ((guard p : Option Unit).bind k) ((guard q : Option Unit).bind k') := by
  by_cases hp : p
  · simp only [_root_.guard, if_pos hp, if_pos (h hp)]; exact hk
  · simp only [_root_.guard, if_neg hp]; exact .none

/-! ## Operators -/

variable {K : Composites} {r r' : Option (Out Item)} {t : Ctypes.type}

theorem less_left (h : Less X (settle L ++ X')) (k : Less Y Y') : Less (X ++ Y) (settle L ++ (X' ++ Y')) := by
  rw [← List.append_assoc]; exact h.append k

theorem less_settle (h : Less X (settle L ++ X')) (k : Less Y Y') :
    Less (settle X ++ Y) (settle L ++ (settle X' ++ Y')) := by
  have := h.settle
  rw [settle_append, settle_settle] at this
  exact less_left this k

theorem load_ref (h : RefAt L r r') : RefAt L (load K t r) (load K t r') :=
  h.bind fun _ _ _ _ hX => RefAt.step fun _ => .done (less_left hX (.refl _))

theorem rvalue_ref (h : RefAt L r r') : RefAt L (rvalue K t r) (rvalue K t r') := by
  refine (load_ref h).bind fun _ _ _ _ hX => ?_
  simp only [use_bind]
  exact RefAt.step fun _ => .done (less_left hX (.refl _))

theorem evalUnary_ref {op : C.unary_operator} (h : RefAt L r r') :
    RefAt L (evalUnary K op t r) (evalUnary K op t r') := by
  unfold evalUnary
  split
  · exact (load_ref h).bind fun _ _ _ _ hX => RefAt.step fun _ => .done hX
  · refine h.bind fun i _ _ _ hX => ?_
    cases i with
    | place => exact .done hX
    | _ => exact .none
  · refine h.bind fun i _ _ _ hX => ?_
    cases i with
    | place => exact RefAt.step fun _ => .done hX
    | _ => exact .none
  · refine (load_ref h).bind fun v _ _ _ hX => ?_
    cases v with
    | Vptr b o =>
      dsimp only
      split
      · exact RefAt.step fun _ => .done hX
      · exact .none
    | _ => exact .none
  · split
    · exact (rvalue_ref h).bind fun _ _ _ _ hX => RefAt.step fun _ => .done hX
    · exact (rvalue_ref h).bind fun _ _ _ _ hX => .done hX
    · refine h.bind fun i _ X X' hX => ?_
      refine RefAt.step fun ⟨_, _⟩ => RefAt.step fun _ => RefAt.step fun ⟨_, _, _⟩ => ?_
      refine RefAt.guard (fun h => apart_less ?_ (fun _ h => .inl h) h) ?_
      · exact (show Less _ (effects (settle L) ++ effects X') from effects_append .. ▸ hX.effects).drop
      · exact .done (less_left (less_left hX (.refl _)) (.refl _))
    · exact .none

theorem operand_ref {s : Ctypes.type} (h : RefAt L r r') :
    RefAt L (operand K s t r) (operand K s t r') := by
  unfold operand
  split
  · exact rvalue_ref h
  · exact load_ref h

theorem converted_ref {s : Ctypes.type} (h : RefAt L r r') : RefAt L (converted K s t r) (converted K s t r') :=
  (operand_ref h).bind fun _ _ _ _ hX => RefAt.step fun _ => .done hX

/-- Operands that are used for their values only. -/
abbrev RefNext (K : Composites) (t : Ctypes.type) (r r' : Mem → Option (Out Item)) : Prop :=
  ∀ m, Ref (load K t (r m)) (load K t (r' m))

theorem used_ref {r r' : Option (Out Item)} (h : Ref (load K t r) (load K t r')) :
    Ref (rvalue K t r) (rvalue K t r') := by
  refine RefAt.bind h fun _ _ _ _ hX => ?_
  simp only [use_bind]
  exact RefAt.step fun _ => .done (less_left hX (.refl _))

theorem converted_none (s t : Ctypes.type) : converted K s t none = none := by
  unfold converted operand; split <;> rfl

theorem converted_next {s t : Ctypes.type} {r r' : Option (Out Item)}
    (h : Ref (load K s r) (load K s r')) : Ref (converted K s t r) (converted K s t r') := by
  refine RefAt.bind (L := []) (r := operand K s t r) (r' := operand K s t r') ?_ fun _ _ _ _ hX =>
    RefAt.step fun _ => .done hX
  unfold operand
  split
  · exact used_ref h
  · exact h

theorem evalSecond_ref {q q' : Mem → Option (Out Item)} (hX : Less X (settle L ++ X')) (h : RefNext K t q q')
    (m : Mem) : RefAt L (evalSecond K t X (q m)) (evalSecond K t X' (q' m)) := by
  intro a m₂ Z e
  obtain ⟨⟨v, m₁, Y⟩, e₁, e₂⟩ := Option.bind_eq_some_iff.mp e
  obtain ⟨Y', e₁', hY⟩ := used_ref (h m) _ _ _ e₁
  obtain ⟨b, e₃, e₂⟩ := Option.bind_eq_some_iff.mp e₂
  cases e₂
  exact ⟨_, Option.bind_eq_some_iff.mpr ⟨_, e₁', Option.bind_eq_some_iff.mpr ⟨_, e₃, rfl⟩⟩,
    less_settle hX hY⟩

/-- A second operand. -/
theorem RefAt.next {q q' : Option (Out α)} (h : Ref q q') {k k' : Out α → Option (Out β)}
    (hk : ∀ a m Y Y', Less Y Y' → RefAt L (k (a, m, Y)) (k' (a, m, Y'))) :
    RefAt L (q.bind k) (q'.bind k') := by
  intro b m₂ Z e
  obtain ⟨⟨a, m, Y⟩, e₁, e₂⟩ := Option.bind_eq_some_iff.mp e
  obtain ⟨Y', e₁', hY⟩ := h a m Y e₁
  obtain ⟨Z', e₂', hZ⟩ := hk a m Y Y' hY b m₂ Z e₂
  exact ⟨Z', Option.bind_eq_some_iff.mpr ⟨_, e₁', e₂'⟩, hZ⟩

theorem less_effects (hX : Less X (settle L ++ X')) (hY : Less Y Y') :
    ∀ a ∈ effects (X' ++ Y'), a ∈ effects (X ++ Y) ∨ Finished (effects (X ++ Y)) a := by
  have := (hX.append hY).effects
  rw [List.append_assoc, effects_append (settle L)] at this
  exact this.drop

theorem evalBinary_ref {op : C.binary_operator} {s : Ctypes.type} {u : Option Ctypes.type}
    {q q' : Mem → Option (Out Item)} (h : RefAt L r r') (k : RefNext K t q q') :
    RefAt L (evalBinary K op s t u r q) (evalBinary K op s t u r' q') := by
  unfold evalBinary
  split
  · refine (load_ref h).bind fun _ _ _ _ hX => RefAt.next (used_ref (k _)) fun _ _ _ _ hY => ?_
    refine RefAt.guard (apart_less hX.drop hY.cover) ?_
    exact RefAt.step fun _ => RefAt.step fun _ => .done (less_left hX hY)
  · split
    · refine (rvalue_ref h).bind fun _ _ _ _ hX => RefAt.next (used_ref (k _)) fun _ _ _ _ hY => ?_
      refine RefAt.guard (apart_less hX.drop hY.cover) ?_
      exact RefAt.step fun _ => .done (less_left hX hY)
    · refine (load_ref h).bind fun _ _ _ _ hX => RefAt.next (k _) fun _ _ _ _ hY => ?_
      exact .done (less_settle hX hY)
    · refine (rvalue_ref h).bind fun _ _ _ _ hX => RefAt.step fun b => ?_
      cases b
      · have := less_settle hX (.refl []); simp only [List.append_nil] at this; exact .done this
      · exact evalSecond_ref hX k _
    · refine (rvalue_ref h).bind fun _ _ _ _ hX => RefAt.step fun b => ?_
      cases b
      · exact evalSecond_ref hX k _
      · have := less_settle hX (.refl []); simp only [List.append_nil] at this; exact .done this
    · refine h.bind fun i _ _ _ hX => ?_
      refine RefAt.next (used_ref (k _)) fun _ _ _ _ hY => ?_
      refine RefAt.guard (apart_less hX.drop hY.cover) ?_
      refine RefAt.step fun _ => RefAt.step fun ⟨_, _, _⟩ => ?_
      exact RefAt.guard (apart_less (less_effects hX hY) fun _ h => .inl h)
        (.done (less_left (less_left hX hY) (.refl _)))
    · refine h.bind fun i _ _ _ hX => ?_
      refine RefAt.next (used_ref (k _)) fun _ _ _ _ hY => RefAt.step fun ⟨_, R⟩ => ?_
      refine RefAt.guard (apart_less (less_left hX (.refl R)).drop hY.cover) ?_
      refine RefAt.step fun _ => RefAt.step fun _ => RefAt.step fun _ => RefAt.step fun ⟨_, _, _⟩ => ?_
      exact RefAt.guard (apart_less (less_effects hX hY) fun _ h => .inl h)
        (.done (less_left (less_left (less_left hX (.refl _)) hY) (.refl _)))
    · exact .none

theorem evalConditional_ref {q s t' u : Ctypes.type} {a a' b b' : Mem → Option (Out Item)}
    (h : RefAt L r r') (ha : RefNext K s a a') (hb : RefNext K t' b b') :
    RefAt L (evalConditional K q s t' u r a b) (evalConditional K q s t' u r' a' b') := by
  unfold evalConditional
  refine (rvalue_ref h).bind fun _ _ _ _ hX => RefAt.step fun c => ?_
  cases c
  · exact RefAt.next (converted_next (hb _)) fun _ _ _ _ hY => .done (less_settle hX hY)
  · exact RefAt.next (converted_next (ha _)) fun _ _ _ _ hY => .done (less_settle hX hY)

theorem evalCall_ref {φ : Oracle} {as as' : Mem → List Ctypes.type → Option (Out (List Val))}
    (h : RefAt L r r') (ha : ∀ m ts, Ref (as m ts) (as' m ts)) :
    RefAt L (evalCall K φ t r as) (evalCall K φ t r' as') := by
  unfold evalCall
  refine (load_ref h).bind fun v _ _ _ hX => ?_
  cases v with
  | Vptr b o =>
    refine RefAt.guard id ?_
    split
    · refine RefAt.next (ha _ _) fun _ _ _ _ hY => ?_
      refine RefAt.guard (apart_less hX.drop hY.cover) ?_
      refine RefAt.step fun ⟨_, _, _⟩ => .done ?_
      have := (less_left hX hY).settle
      rw [settle_append (settle L), settle_settle] at this
      exact less_left this (.refl _)
    · exact .none
  | _ => exact .none

theorem evalMore_ref {q q' : Option (Out Val)} {rs rs' : Mem → Option (Out (List Val))}
    (h : RefAt L q q') (hs : ∀ m, Ref (rs m) (rs' m)) : RefAt L (evalMore q rs) (evalMore q' rs') := by
  unfold evalMore
  refine h.bind fun _ _ _ _ hX => RefAt.next (hs _) fun _ _ _ _ hY => ?_
  exact RefAt.guard (apart_less hX.drop hY.cover) (.done (less_left hX hY))

end LCC.Cparser.CSemantics.Objects
