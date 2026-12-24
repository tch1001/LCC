/-
  The objects of a unit have blocks of their own: no two names have the same
  block, and a string literal does not have the block of a name.
-/
import LCC.Cparser.ObjectStart

namespace LCC.Cparser.CSemantics.Objects
open Mem (valid_block)

structure Layout.Distinct (Λ : Layout) : Prop where
  symbols : ∀ i j b, Λ.symbol i = some b → Λ.symbol j = some b → i = j
  strings : ∀ c i b, Λ.literal c = some b → Λ.symbol i ≠ some b

theorem reserve_nodup : ∀ (ns : List Int) {bs : List Block} {m m' : Mem}, reserve ns m = some (bs, m') →
    bs.Nodup ∧ ∀ b ∈ bs, ¬ valid_block m b
  | [], bs, m, m', h => by cases h; exact ⟨.nil, by simp⟩
  | n :: ns, bs, m, m', h => by
      simp only [reserve] at h
      obtain ⟨m₁, hs, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨cs, _⟩, hr, h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      cases ha : Mem.alloc m 0 n with
      | mk m₀ b =>
      rw [ha] at hs
      obtain ⟨hn, hf⟩ := reserve_nodup ns hr
      have hv : ∀ c, valid_block m₀ c → valid_block m₁ c := fun c hc => Mem.storebytes_valid_block_1 _ _ _ _ _ hs c hc
      refine ⟨List.nodup_cons.mpr ⟨fun h => hf b h (hv b (Mem.valid_new_block _ _ _ _ _ ha)), hn⟩, fun c hc => ?_⟩
      rcases List.mem_cons.mp hc with rfl | hc
      · exact Mem.fresh_block_alloc _ _ _ _ _ ha
      · exact fun h => hf c hc (hv c (Mem.valid_block_alloc _ _ _ _ _ ha c h))

/-- Different keys have different values, if the values are different. -/
theorem lookup_apart {α β} [BEq α] [LawfulBEq α] : ∀ {xs : List α} {ys : List β} {x x' : α} {y : β}, ys.Nodup →
    (xs.zip ys).lookup x = some y → (xs.zip ys).lookup x' = some y → x = x'
  | [], _, _, _, _, _, h, _ => by simp at h
  | _ :: _, [], _, _, _, _, h, _ => by simp at h
  | a :: xs, b :: ys, x, x', y, hn, h, h' => by
      simp only [List.zip_cons_cons, List.lookup_cons] at h h'
      obtain ⟨hb, hn⟩ := List.nodup_cons.mp hn
      cases hx : x == a <;> cases hx' : x' == a <;> rw [hx] at h <;> rw [hx'] at h'
      · exact lookup_apart hn h h'
      · cases h'; exact absurd (lookup_zip h) hb
      · cases h; exact absurd (lookup_zip h') hb
      · rw [beq_iff_eq.mp hx, beq_iff_eq.mp hx']

theorem place_distinct {N : Names} {os : List Object} {gs : List Block} {Λ : Layout} {m : Mem}
    (h : place N os = some (gs, Λ, m)) : Λ.Distinct := by
  simp only [place] at h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨ts, hts, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨ps, hps, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨bs, m₁⟩, hr, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨m₂, hl, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨m₃, hs, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨m₄, hp, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  have hn := (reserve_nodup _ hr).1
  rw [← List.take_append_drop os.length bs, List.nodup_append] at hn
  exact ⟨fun i j b hi hj => lookup_apart hn.1 hi hj,
    fun c i b hc hi => hn.2.2 b (lookup_zip hi) b (lookup_zip hc) rfl⟩

end LCC.Cparser.CSemantics.Objects
