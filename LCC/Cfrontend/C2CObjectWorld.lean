/-
  The memory of the typed semantics next to `Genv.init_mem`. The blocks
  have other numbers, and only the sizes, the rights and the bytes of the
  objects count. A check compares them, with the pointers renamed. This is
  validation: nothing is proved here about how C2C writes initial data.
-/
import LCC.Cfrontend.C2CObjectImage
import LCC.Cfrontend.C2CObjectMove
import LCC.Common.Globalenvs

namespace LCC.Cfrontend.C2CProof.Objects
open Cparser
open Cparser.CSemantics.Objects hiding Local Room join
open Mem (valid_block perm Renaming)

/-- The block has the bytes from 0 to `n`, with the rights `p`. -/
structure Extent (m : Mem) (b : Block) (n : Int) (p : Permission) : Prop where
  valid : valid_block m b
  perm {o k q} : perm m b o k q ↔ (0 ≤ o ∧ o < n) ∧ perm_order p q

theorem Sized.extent {m : Mem} {b : Block} {n : Int} {p : Permission} (h : Sized m b n p) :
    Extent m b n p := ⟨h.valid, h.perm⟩

/-! ## Definitions of a program -/

section
variable {F V : Type}

/-- The size and the rights of a definition of a program. -/
def defExtent (ge : Genv.T F V) (b : Block) : Option (Int × Permission) :=
  match Genv.find_def ge b with
  | some (.Gfun _) => some (1, .Nonempty)
  | some (.Gvar v) => some (init_data_list_size v.gvar_init, Genv.perm_globvar v)
  | none => none

theorem defExtent_extent {p : Program F V} {m : Mem} (hm : Genv.init_mem p = some m) {b : Block}
    {n : Int} {q : Permission} (h : defExtent (Genv.globalenv p) b = some (n, q)) : Extent m b n q := by
  unfold defExtent at h
  split at h
  · rename_i f hf
    cases h
    obtain ⟨h₁, h₂⟩ := Genv.init_mem_characterization_2 p (Genv.find_funct_ptr_iff.mpr hf) hm
    refine ⟨Genv.find_def_not_fresh p hm hf, fun {o k q} => ⟨fun h => ?_, fun ⟨h, hq⟩ => ?_⟩⟩
    · obtain ⟨rfl, rfl⟩ := h₂ o k q h
      exact ⟨by omega, .perm_refl _⟩
    · obtain rfl : o = 0 := by omega
      cases hq <;> exact Mem.perm_cur _ _ _ _ _ h₁
  · rename_i v hv
    cases h
    obtain ⟨h₁, h₂, _⟩ := Genv.init_mem_characterization p (Genv.find_var_info_iff.mpr hv) hm
    refine ⟨Genv.find_def_not_fresh p hm hv, fun {o k q} => ⟨fun h => ?_, fun ⟨h, hq⟩ => ?_⟩⟩
    · obtain ⟨h₃, h₄, h⟩ := h₂ o k q h
      exact ⟨⟨h₃, h₄⟩, h⟩
    · exact Mem.perm_implies _ _ _ _ _ _ (Mem.perm_cur _ _ _ _ _ (h₁ o h)) hq
  · contradiction
end

/-! ## The bytes -/

/-- Pairs of a typed block and a block of the program. -/
abbrev Links := List (Block × Block)

def valFits (ρ : Links) : Val → Val → Bool
  | .Vundef, _ => true
  | .Vptr b o, .Vptr b' o' => ρ.lookup b = some b' && o == o'
  | v, v' => v = v'

def byteFits (ρ : Links) : Memval → Memval → Bool
  | .Undef, _ => true
  | .Byte a, .Byte b => a = b
  | .Fragment v q n, .Fragment v' q' n' => valFits ρ v v' && q = q' && n = n'
  | _, _ => false

def Links.inj (ρ : Links) : Val.Meminj := fun b => (ρ.lookup b).map (·, 0)

theorem valFits_inject {ρ : Links} {v v' : Val} (h : valFits ρ v v') : Val.inject ρ.inj v v' := by
  unfold valFits at h
  split at h
  · constructor
  · rename_i b o b' o'
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨h, rfl⟩ := h
    exact .inject_ptr _ _ _ _ 0 (by simp [Links.inj, h]) (add_zero o).symm
  · rename_i h₁ h₂
    have h := of_decide_eq_true h
    subst h
    cases v with
    | Vundef => exact absurd rfl (h₁ ·)
    | Vptr b o => exact (h₂ b o b o rfl rfl).elim
    | _ => constructor

theorem byteFits_inject {ρ : Links} {v v' : Memval} (h : byteFits ρ v v') :
    memval_inject ρ.inj v v' := by
  unfold byteFits at h
  split at h
  · constructor
  · have h := of_decide_eq_true h
    subst h; constructor
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h, rfl⟩, rfl⟩ := h
    exact .frag _ _ _ _ (valFits_inject h)
  · contradiction

/-- Compare the bytes from 0 to `n` of two blocks. -/
def bytesFit (ρ : Links) (m m' : Mem) (b b' : Block) (n : Int) : Bool :=
  let c := PMap.get b m.mem_contents
  let c' := PMap.get b' m'.mem_contents
  (List.range n.toNat).all fun i => byteFits ρ (ZMap.get (i : Int) c) (ZMap.get (i : Int) c')

theorem bytesFit_inject {ρ : Links} {m m' : Mem} {b b' : Block} {n : Int} (h : bytesFit ρ m m' b b' n)
    {o : Int} (h₀ : 0 ≤ o) (h₁ : o < n) : memval_inject ρ.inj (contents m b o) (contents m' b' o) := by
  have := List.all_eq_true.mp h o.toNat (List.mem_range.mpr (by omega))
  rw [Int.toNat_of_nonneg h₀] at this
  exact byteFits_inject this

/-! ## The world of the start -/

/-- What a pair of blocks has to satisfy. -/
def Matches (ρ : Links) (m m' : Mem) (b b' : Block) : Prop :=
  ∃ n p, Extent m b n p ∧ Extent m' b' n p ∧ (p = .Nonempty ∨ bytesFit ρ m m' b b' n)

theorem Links.map_some {ρ : Links} {b b' : Block} {d : Int} (h : ρ.inj b = some (b', d)) :
    (b, b') ∈ ρ ∧ d = 0 := by
  unfold Links.inj at h
  cases hl : ρ.lookup b with
  | none => rw [hl] at h; contradiction
  | some c => rw [hl] at h; cases h; exact ⟨mem_of_lookup hl, rfl⟩

theorem lookup_of_nodup {α β} [BEq α] [LawfulBEq α] : ∀ {l : List (α × β)} {x : α} {y : β},
    (l.map (·.1)).Nodup → (x, y) ∈ l → l.lookup x = some y
  | [], _, _, _, h => by simp at h
  | (a, b) :: l, x, y, hd, h => by
      obtain ⟨hn, hd⟩ := List.nodup_cons.mp hd
      simp only [List.lookup_cons]
      rcases List.mem_cons.mp h with h | h'
      · cases h; simp
      · have : (x == a) = false := beq_eq_false_iff_ne.mpr
          fun e => hn (List.mem_map.mpr ⟨_, h', e⟩)
        rw [this]
        exact lookup_of_nodup hd h'

theorem snd_nodup {α β} : ∀ {l : List (α × β)} {x y : α} {z : β}, (l.map (·.2)).Nodup →
    (x, z) ∈ l → (y, z) ∈ l → x = y
  | [], _, _, _, _, h, _ => by simp at h
  | (a, b) :: l, x, y, z, hd, h, k => by
      obtain ⟨hn, hd⟩ := List.nodup_cons.mp hd
      rcases List.mem_cons.mp h with h | h' <;> rcases List.mem_cons.mp k with k | k'
      · cases h; cases k; rfl
      · cases h; exact absurd (List.mem_map.mpr ⟨_, k', rfl⟩) hn
      · cases k; exact absurd (List.mem_map.mpr ⟨_, h', rfl⟩) hn
      · exact snd_nodup hd h' k'

/-- The world in which main is called. -/
def opening (ρ : Links) (m m' : Mem) (hd : (ρ.map (·.2)).Nodup)
    (h : ∀ b b', (b, b') ∈ ρ → Matches ρ m m' b b') : World :=
  have ren : Renaming (Links.inj ρ) :=
    ⟨fun h => (Links.map_some h).2, fun h k => snd_nodup hd (Links.map_some h).1 (Links.map_some k).1⟩
  { map := Links.inj ρ
    left := m
    right := m'
    ren := ren
    inj := by
      refine ren.inject ?_ ?_ ?_ ?_ ?_
      · intro b b' o k p hb hp
        obtain ⟨n, q, h₁, h₂, _⟩ := h b b' (Links.map_some hb).1
        exact h₂.perm.mpr (h₁.perm.mp hp)
      · intro b b' o hb hp
        obtain ⟨n, q, h₁, _, hc⟩ := h b b' (Links.map_some hb).1
        obtain ⟨⟨h₀, h₁⟩, hq⟩ := h₁.perm.mp hp
        rcases hc with rfl | hc
        · cases hq
        · exact bytesFit_inject hc h₀ h₁
      · intro b hb
        cases hj : Links.inj ρ b with
        | none => rfl
        | some x =>
          obtain ⟨b', d⟩ := x
          obtain ⟨n, q, h₁, _⟩ := h b b' (Links.map_some hj).1
          exact absurd h₁.valid hb
      · intro b b' d hb
        obtain ⟨n, q, _, h₂, _⟩ := h b b' (Links.map_some hb).1
        exact h₂.valid
      · intro b b' o k p hb hp
        obtain ⟨n, q, h₁, h₂, _⟩ := h b b' (Links.map_some hb).1
        exact .inl (h₁.perm.mpr (h₂.perm.mp hp)) }

end LCC.Cfrontend.C2CProof.Objects
