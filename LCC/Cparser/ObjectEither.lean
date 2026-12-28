/-
  Two operands in either order, when both may count in the same variables.

  The operands are computations of the typed semantics that are local (calls
  are) and that make no new block. If their logs have no conflict, the second
  one has the same value and log when it runs first, and the first one has the
  same value and log after it (`After.either`). The logs may have updates of
  the same integers: the memories in between then differ in these integers
  by the amounts that the other operand adds, which is what `Near` says.

  This is about values and logs. It does not say that the memories at the end
  of the two orders are equal, and it does not cover operands that make new
  blocks; for those the order proof of lane c2c renames blocks.
-/
import LCC.Cparser.ObjectUpdate
import LCC.Cparser.ObjectMove

namespace LCC.Mem

/-- `Near` in the other direction: the amounts change their sign. -/
theorem Near.symm {F : Block → Int → Prop} {P : Block → Int → Int → Int → Prop} {m m' : Mem}
    (h : Near F P m m') : Near F (fun b lo hi d => P b lo hi (-d)) m' m where
  next := h.next.symm
  byte b o hF := (h.byte b o hF).symm
  block b hF := (h.block b hF).symm
  contents b o hp hF hw := by
    have hp' : perm m b o .Max .Nonempty := by
      unfold perm at hp ⊢
      rw [h.byte b o hF] at hp
      exact hp
    refine (h.contents b o hp' hF fun ⟨lo, hi, d, hP, h₁, h₂⟩ => hw ⟨lo, hi, -d, ?_, h₁, h₂⟩).symm
    show P b lo hi (- -d)
    rw [Int.neg_neg]; exact hP
  moved b lo hi d hP := by
    obtain ⟨h₀, hp, x, hx, hx'⟩ := h.moved b lo hi (-d) hP
    refine ⟨h₀, fun o h₁ h₂ => (hp o h₁ h₂).symm, x + -d, hx', ?_⟩
    rw [show x + -d + d = x by omega]; exact hx

end LCC.Mem

namespace LCC.Cparser.CSemantics.Objects
open Mem (Near Holds Stored Counted valid_block getN)

theorem apart_symm {X Y : Log} (h : apart X Y) : apart Y X := by
  unfold apart at h ⊢
  rw [List.all_eq_true] at h ⊢
  intro b hb
  rw [List.all_eq_true]
  intro a ha
  have := List.all_eq_true.mp (h a ha) b hb
  rwa [Access.clash_comm] at this

/-- The ranges that both logs update, with the amount by which the integer is greater in `m'`. -/
def Shared (X Y : Log) (m m' : Mem) (b : Block) (lo hi d : Int) : Prop :=
  .bytes .update b lo hi ∈ X ∧ .bytes .update b lo hi ∈ Y ∧ ∃ x, Holds m b lo hi x ∧ Holds m' b lo hi (x + d)

/-- A run that makes no new block, seen from a log that has no conflict with its own: on the bytes
    that the other log uses, the memory after the run is the memory before it, except for the
    integers that both logs update. -/
theorem After.seen {α : Type} {calm : Calm} {c : Mem → Option (Out α)} (hc : Local c calm) {m m₁ : Mem}
    {a : α} {X Y : Log} (h : c m = some (a, m₁, X)) (hn : m₁.nextblock = m.nextblock) (hp : apart X Y) :
    Near (Uses Y) (Shared X Y m m₁) m m₁ := by
  have r := (hc m a m₁ X h).2.2.1 _ (Pos.le_refl _)
  -- a byte that the run writes and the other log uses is in a range that both update
  have key : ∀ b o, valid_block m b → Reads Y b o ∨ Writes Y b o → Writes X b o →
      ∃ lo hi, lo ≤ o ∧ o < hi ∧ .bytes .update b lo hi ∈ X ∧ .bytes .update b lo hi ∈ Y ∧
        Counted m m₁ b lo hi := by
    rintro b o hv hu ⟨k, lo, hi, hk, hx, h₁, h₂⟩
    obtain ⟨hr, hw⟩ := apart_writes hp hx hk h₁ h₂
    rcases hu with hu | ⟨k', l, u, hk', hy, h₃, h₄⟩
    · exact absurd hu hr
    · obtain ⟨e₁, e₂, e₃, e₄⟩ := hw k' l u hk' hy h₃ h₄
      subst e₁ e₂ e₃ e₄
      exact ⟨_, _, h₁, h₂, hx, hy, After.updated hc h hx ((apart_free hp).1 hy) hv (by omega)⟩
  refine ⟨hn, fun b o hF => ?_, fun b hF => ?_, fun b o hq hF hw => ?_, fun b lo hi d hP => ?_⟩
  · by_cases hv : valid_block m b
    · by_cases hW : Writes X b o
      · obtain ⟨lo, hi, h₁, h₂, -, -, -, hq, -⟩ := key b o hv hF hW
        exact hq o h₁ h₂
      · exact r.byte b o hv hW
    · rw [Mem.noaccess hv, Mem.noaccess (by unfold valid_block at *; rwa [hn])]
  · by_cases hv : valid_block m b
    · by_cases hW : Writes X b (-margin)
      · obtain ⟨lo, hi, h₁, h₂, -, -, h₀, -⟩ := key b _ hv hF hW
        have : (0 : Int) < margin := size_chunk_pos _
        omega
      · exact r.block b hv hW
    · rw [Mem.noaccess hv, Mem.noaccess (by unfold valid_block at *; rwa [hn])]
  · have hv := Mem.perm_valid_block _ _ _ _ _ hq
    by_cases hW : Writes X b o
    · obtain ⟨lo, hi, h₁, h₂, hx, hy, -, -, x, y, kx, ky⟩ := key b o hv hF hW
      exact absurd ⟨lo, hi, y - x, ⟨hx, hy, x, kx, by rw [show x + (y - x) = y by omega]; exact ky.holds⟩,
        h₁, h₂⟩ hw
    · exact r.contents b o hv hW
  · obtain ⟨hx, hy, x, kx, kx'⟩ := hP
    obtain ⟨h₀, hq, -⟩ := After.updated hc h hx ((apart_free hp).1 hy) kx.valid kx.lt
    exact ⟨h₀, hq, x, kx, kx'⟩

/-- Two operands that make no new block and whose logs have no conflict have the same values and
    logs in the other order. Both may count in the same variables: the memory `m₃` that the
    second one leaves when it runs first differs from `m₂` in the integers that both update, by
    what the first one adds, and likewise `m₄` from `m₁`. -/
theorem After.either {α β : Type} {calm : Calm} {c : Mem → Option (Out α)} {d : Mem → Option (Out β)}
    (hc : Local c calm) (hd : Local d calm) {m m₁ m₂ : Mem} {a : α} {b : β} {X Y : Log}
    (h : c m = some (a, m₁, X)) (k : d m₁ = some (b, m₂, Y))
    (hn : m₁.nextblock = m.nextblock) (hn' : m₂.nextblock = m₁.nextblock) (hp : apart X Y) :
    ∃ m₃ m₄, d m = some (b, m₃, Y) ∧ c m₃ = some (a, m₄, X) ∧
      Near (Uses Y) (fun b lo hi e => Shared X Y m m₁ b lo hi (-e)) m₂ m₃ ∧
      Near (Uses X) (Shared Y X m m₃) m₁ m₄ := by
  have s := (After.seen hc h hn hp).symm
  obtain ⟨m₃, k', n₃⟩ := After.near hd k s (fun _ _ hu => hu) (fun b lo hi e hP => (apart_free hp).2 hP.1)
  have hn₃ : m₃.nextblock = m.nextblock := by rw [n₃.next, hn', hn]
  have s' := After.seen hd k' hn₃ (apart_symm hp)
  obtain ⟨m₄, h', n₄⟩ := After.near hc h s' (fun _ _ hu => hu) (fun b lo hi e hP => (apart_free hp).1 hP.1)
  exact ⟨m₃, m₄, k', h', n₃, n₄⟩

/-- The memories at the end of the two orders. They have the same blocks and the same permissions.
    Outside of the ranges that both logs update they have the same contents at every byte with a
    permission; a range that both update, in a block that was there at the start, has the same
    bytes. -/
theorem After.either_end {α β : Type} {calm : Calm} {c : Mem → Option (Out α)} {d : Mem → Option (Out β)}
    (hc : Local c calm) (hd : Local d calm) {m m₁ m₂ : Mem} {a : α} {b : β} {X Y : Log}
    (h : c m = some (a, m₁, X)) (k : d m₁ = some (b, m₂, Y))
    (hn : m₁.nextblock = m.nextblock) (hn' : m₂.nextblock = m₁.nextblock) (hp : apart X Y) :
    ∃ m₃ m₄, d m = some (b, m₃, Y) ∧ c m₃ = some (a, m₄, X) ∧ m₄.nextblock = m₂.nextblock ∧
      (∀ g o, PMap.get g m₄.mem_access o = PMap.get g m₂.mem_access o) ∧
      (∀ g o, Mem.perm m₂ g o .Max .Nonempty →
        ¬ (∃ lo hi, .bytes .update g lo hi ∈ X ∧ .bytes .update g lo hi ∈ Y ∧ lo ≤ o ∧ o < hi) →
        ZMap.get o (PMap.get g m₄.mem_contents) = ZMap.get o (PMap.get g m₂.mem_contents)) ∧
      ∀ g lo hi, .bytes .update g lo hi ∈ X → .bytes .update g lo hi ∈ Y → valid_block m g → lo < hi →
        getN (hi - lo).toNat lo (PMap.get g m₄.mem_contents) =
          getN (hi - lo).toNat lo (PMap.get g m₂.mem_contents) := by
  obtain ⟨m₃, m₄, k', h', n₃, n₄⟩ := After.either hc hd h k hn hn' hp
  have e₃ : m₃.nextblock = m.nextblock := by rw [n₃.next, hn', hn]
  have r₁ := (hc m a m₁ X h).2.2.1 _ (Pos.le_refl _)
  have r₂ := (hd m₁ b m₂ Y k).2.2.1 _ (Pos.le_refl _)
  have r₃ := (hd m b m₃ Y k').2.2.1 _ (Pos.le_refl _)
  have r₄ := (hc m₃ a m₄ X h').2.2.1 _ (Pos.le_refl _)
  refine ⟨m₃, m₄, k', h', by rw [n₄.next, hn'], fun g o => ?_, fun g o hq hT => ?_,
    fun g lo hi hx hy hv hlt => ?_⟩
  · by_cases v : valid_block m g
    · have v₁ : valid_block m₁ g := by unfold valid_block at *; rwa [hn]
      have v₃ : valid_block m₃ g := by unfold valid_block at *; rwa [e₃]
      by_cases hX : Writes X g o
      · rw [n₄.byte g o (.inr hX)]
        by_cases hY : Writes Y g o
        · obtain ⟨kx, lo, hi, hk, hx, h₁, h₂⟩ := hX
          obtain ⟨ky, l, u, hk', hy, h₃, h₄⟩ := hY
          obtain ⟨q₁, q₂, q₃, q₄⟩ := (apart_writes hp hx hk h₁ h₂).2 ky l u hk' hy h₃ h₄
          subst q₁ q₂ q₃ q₄
          obtain ⟨-, hq, -⟩ := After.updated hd k hy ((apart_free hp).2 hx) v₁ (by omega)
          exact (hq o h₁ h₂).symm
        · exact (r₂.byte g o v₁ hY).symm
      · rw [r₄.byte g o v₃ hX]
        by_cases hY : Writes Y g o
        · exact n₃.byte g o (.inr hY)
        · rw [r₃.byte g o v hY, r₂.byte g o v₁ hY, r₁.byte g o v hX]
    · have e₄ : m₄.nextblock = m.nextblock := by rw [n₄.next, hn]
      have e₂ : m₂.nextblock = m.nextblock := by rw [hn', hn]
      rw [Mem.noaccess (m := m₄) (by unfold valid_block at *; rwa [e₄]),
        Mem.noaccess (m := m₂) (by unfold valid_block at *; rwa [e₂])]
  · have v₂ : valid_block m₂ g := Mem.perm_valid_block _ _ _ _ _ hq
    have v₁ : valid_block m₁ g := by unfold valid_block at *; rwa [hn'] at v₂
    have v : valid_block m g := by unfold valid_block at *; rwa [hn] at v₁
    have v₃ : valid_block m₃ g := by unfold valid_block at *; rwa [e₃]
    by_cases hX : Writes X g o
    · have hY : ¬ Writes Y g o := fun hY => by
        obtain ⟨kx, lo, hi, hk, hx, h₁, h₂⟩ := hX
        obtain ⟨ky, l, u, hk', hy, h₃, h₄⟩ := hY
        obtain ⟨e₁, e₂, e₃, e₄⟩ := (apart_writes hp hx hk h₁ h₂).2 ky l u hk' hy h₃ h₄
        subst e₁ e₂ e₃ e₄
        exact hT ⟨_, _, hx, hy, h₁, h₂⟩
      rw [r₂.contents g o v₁ hY]
      exact n₄.contents g o (r₂.less g o _ _ v₁ hq) (.inr hX) fun ⟨lo, hi, e, hS, h₁, h₂⟩ =>
        hY ⟨.update, lo, hi, by decide, hS.1, h₁, h₂⟩
    · rw [r₄.contents g o v₃ hX]
      by_cases hY : Writes Y g o
      · exact n₃.contents g o hq (.inr hY) fun ⟨lo, hi, e, hS, h₁, h₂⟩ =>
          hX ⟨.update, lo, hi, by decide, hS.1, h₁, h₂⟩
      · rw [r₃.contents g o v hY, r₂.contents g o v₁ hY, r₁.contents g o v hX]
  · have fX : Free X g lo hi := (apart_free hp).1 hy
    have fY : Free Y g lo hi := (apart_free hp).2 hx
    have v₁ : valid_block m₁ g := by unfold valid_block at *; rwa [hn]
    have v₃ : valid_block m₃ g := by unfold valid_block at *; rwa [e₃]
    obtain ⟨-, -, x₁, y₁, hx₁, hy₁⟩ := After.updated hc h hx fX hv hlt
    obtain ⟨-, -, _, y₂, -, hy₂⟩ := After.updated hd k hy fY v₁ hlt
    obtain ⟨-, -, _, y₃, -, hy₃⟩ := After.updated hd k' hy fY hv hlt
    obtain ⟨-, -, _, y₄, -, hy₄⟩ := After.updated hc h' hx fX v₃ hlt
    have P₃ : Shared X Y m m₁ g lo hi (-(x₁ - y₁)) :=
      ⟨hx, hy, x₁, hx₁, by rw [show x₁ + -(x₁ - y₁) = y₁ by omega]; exact hy₁.holds⟩
    obtain ⟨-, -, z, hz, hz'⟩ := n₃.moved g lo hi (x₁ - y₁) P₃
    have P₄ : Shared Y X m m₃ g lo hi (y₃ - x₁) :=
      ⟨hy, hx, x₁, hx₁, by rw [show x₁ + (y₃ - x₁) = y₃ by omega]; exact hy₃.holds⟩
    have s₁ := hy₃.holds.add hz' (y₁ - x₁)
    have s₂ := hz.same hy₂.holds
    rw [n₄.bytes P₄ hy₁ hy₄, hy₂.bytes, show y₁ + (y₃ - x₁) = y₃ + (y₁ - x₁) by omega, s₁,
      show z + (x₁ - y₁) + (y₁ - x₁) = z by omega, s₂]

end LCC.Cparser.CSemantics.Objects
