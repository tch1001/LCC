/- Noninterference of argument shuffles in the overlapping S / D banks. -/
import LCC.ARM.Fixup

namespace LCC.ARM.Asmexpand

/-- Lanes 0..3 are R0..R3. VFP lane S0 starts at index 16. -/
def Copy.internal : Copy → Nat → Nat
  | .single f _ | .double f _ | .coreSingle f | .coreDouble _ f => fun i => 16 + 2*f + i

def Copy.external : Copy → Nat → Nat
  | .single _ s => fun i => 16 + s + i
  | .double _ d => fun i => 16 + 2*d + i
  | .coreSingle r | .coreDouble false r => fun i => r + i
  | .coreDouble true r => fun i => r + (1-i)

def Copy.width : Copy → Nat
  | .single .. | .coreSingle .. => 1
  | _ => 2

def Copy.valid : Copy → Prop
  | .single f s => f < 8 ∧ s < 16
  | .double f d => f < 8 ∧ d < 8
  | .coreSingle r => r < 4
  | .coreDouble _ r => r+1 < 4 ∧ r % 2 = 0

/-- In forward (packing) order, a write cannot clobber a subsequent
    read. Reversing this order is safe when unpacking. -/
def Before (a b : Copy) : Prop :=
  ∀ i, i < a.width → ∀ j, j < b.width →
    a.internal i ≠ b.internal j ∧ a.external i ≠ b.external j ∧ a.external i ≠ b.internal j

inductive Ordered : List Copy → Prop where
  | nil : Ordered []
  | cons {a xs} (valid : a.valid) (safe : ∀ b ∈ xs, Before a b) (tail : Ordered xs) :
      Ordered (a :: xs)

def Pack.valid (p : Pack) : Prop :=
  p.fresh ≤ p.fr ∧ ∀ h, p.hole = some h → h < 2*p.fresh ∧ h % 2 = 1

def Pack.free (p : Pack) (s : Nat) : Prop := 2*p.fresh ≤ s ∨ p.hole = some s

def Pack.available (p : Pack) (a : Copy) : Prop :=
  ∀ i, i < a.width → 16 + 2*p.fr ≤ a.internal i ∧
    (16 + 2*p.fresh ≤ a.external i ∨ ∃ h, p.hole = some h ∧ a.external i = 16+h)

/-- Matches the first-free search of the physical ABI, even when a
    double followed a single and left a gap. -/
theorem first_free_single (p : Pack) (hp : p.valid) :
    p.free (p.single.1.external 0 - 16) ∧
    ∀ s, p.free s → p.single.1.external 0 - 16 ≤ s := by
  rcases p with ⟨f,d,_|s⟩
  · simp [Pack.free, Pack.single, Copy.external]
  · have h := hp.2 s rfl
    simp [Pack.free, Pack.single, Copy.external] at *
    omega

theorem first_free_double (p : Pack) (hp : p.valid) :
    p.free (2*p.fresh) ∧ p.free (2*p.fresh+1) ∧
    ∀ d, p.free (2*d) → p.fresh ≤ d := by
  refine ⟨Or.inl (by omega), Or.inl (by omega), ?_⟩
  rintro d (h | h)
  · omega
  · have hodd := (hp.2 _ h).2
    omega

private def Packed (p : Pack) (xs : List Copy) : Prop :=
  Ordered xs ∧ ∀ a ∈ xs, p.available a

private def Advance (p : Pack) (act : Copy × Pack) : Prop :=
  act.2.valid ∧ act.1.valid ∧ p.available act.1 ∧
  ∀ b, act.2.available b → Before act.1 b ∧ p.available b

private theorem advance_cons {p : Pack} {act : Copy × Pack} {xs : List Copy}
    (ha : Advance p act) (ht : Packed act.2 xs) : Packed p (act.1 :: xs) := by
  refine ⟨.cons ha.2.1 (fun b hb => (ha.2.2.2 b (ht.2 b hb)).1) ht.1, ?_⟩
  intro b hb
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ha.2.2.1
  · exact (ha.2.2.2 b (ht.2 b hb)).2

private theorem single_advance (p : Pack) (hp : p.valid) (hf : p.fr < 8) :
    Advance p p.single := by
  rcases p with ⟨f,d,_|s⟩ <;>
    simp only [Advance, Pack.single]
  all_goals
    simp [Pack.valid] at hp
    simp only at hf
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [Pack.valid] <;> omega
    · simp [Copy.valid] <;> omega
    · intro i hi
      simp [Copy.width, Copy.internal, Copy.external] at hi ⊢ <;> omega
    · intro b hb
      constructor
      · intro i hi j hj
        have hh := hb j hj
        simp [Copy.width, Copy.internal, Copy.external] at hi hh ⊢
        omega
      · intro j hj
        have hh := hb j hj
        simp at hh ⊢
        omega

private theorem double_advance (p : Pack) (hp : p.valid) (hf : p.fr < 8) :
    Advance p p.double := by
  rcases p with ⟨f,d,_|s⟩ <;>
    simp only [Advance, Pack.double]
  all_goals
    simp [Pack.valid] at hp
    simp only at hf
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [Pack.valid] <;> omega
    · simp [Copy.valid] <;> omega
    · intro i hi
      simp [Copy.width, Copy.internal, Copy.external] at hi ⊢ <;> omega
    · intro b hb
      constructor
      · intro i hi j hj
        have hh := hb j hj
        simp [Copy.width, Copy.internal, Copy.external] at hi hh ⊢
        omega
      · intro j hj
        have hh := hb j hj
        simp at hh ⊢
        omega

private theorem packed_hf (ts : List Typ) (p : Pack) (hp : p.valid) :
    Packed p (actionsHF ts p) := by
  induction ts generalizing p with
  | nil => exact ⟨.nil, by intro b hb; cases hb⟩
  | cons t ts ih =>
    rw [actionsHF.eq_def]
    dsimp only
    split
    · exact ⟨.nil, by simp⟩
    · have h := single_advance p hp (by omega)
      have d := double_advance p hp (by omega)
      cases t
      all_goals first
        | exact ih p hp
        | exact advance_cons h (ih _ h.1)
        | exact advance_cons d (ih _ d.1)

private def PackedSF (r : Nat) (xs : List Copy) : Prop :=
  Ordered xs ∧ ∀ b ∈ xs, ∀ j, j < b.width →
    16 + 2*r ≤ b.internal j ∧ r ≤ b.external j ∧ b.external j < 4

private theorem packed_sf_mono {r s xs} (hs : PackedSF s xs) (hr : r ≤ s) :
    PackedSF r xs := by
  refine ⟨hs.1, ?_⟩
  intro b hb j hj
  have := hs.2 b hb j hj
  omega

private theorem packed_sf (big : Bool) (ts : List Typ) (r : Nat) :
    PackedSF r (actionsSF big ts r) := by
  induction ts generalizing r with
  | nil => exact ⟨.nil, by intro b hb; cases hb⟩
  | cons t ts ih =>
    rw [actionsSF.eq_def]
    dsimp only
    split
    · exact ⟨.nil, by simp⟩
    · have hd : PackedSF r (if evenWord r < 4 then
          Copy.coreDouble big (evenWord r) :: actionsSF big ts (evenWord r+2)
          else []) := by
        split
        · have ht := ih (evenWord r+2)
          refine ⟨.cons ?_ ?_ ht.1, ?_⟩
          · unfold evenWord at *
            simp [Copy.valid]
            omega
          · intro b hb i hi j hj
            have := ht.2 b hb j hj
            cases big <;> simp [Copy.width, Copy.internal, Copy.external] at hi this ⊢ <;> omega
          · intro b hb j hj
            rcases List.mem_cons.mp hb with rfl | hb
            · cases big <;> simp [Copy.width, Copy.internal, Copy.external, evenWord] at * <;> omega
            · exact (packed_sf_mono ht (by unfold evenWord; omega : r ≤ _)).2 b hb j hj
        · exact ⟨.nil, by simp⟩
      cases t
      all_goals first
        | exact hd
        | exact packed_sf_mono (ih (evenWord r+2)) (by unfold evenWord; omega)
        | exact packed_sf_mono (ih (r+1)) (Nat.le_succ r)
        | skip
      have ht := ih (r+1)
      refine ⟨.cons (by simp [Copy.valid]; omega) ?_ ht.1, ?_⟩
      · intro b hb i hi j hj
        have := ht.2 b hb j hj
        simp [Copy.width, Copy.internal, Copy.external] at hi this ⊢
        omega
      · intro b hb j hj
        rcases List.mem_cons.mp hb with rfl | hb
        · simp [Copy.width, Copy.internal, Copy.external] at hj ⊢
          omega
        · exact (packed_sf_mono ht (by omega : r ≤ _)).2 b hb j hj

theorem argument_ordered (cfg : Config) (sg : Signature) :
    Ordered (argumentCopies cfg sg) := by
  unfold argumentCopies
  split
  · exact (packed_hf _ _ (by simp [Pack.valid, Pack.start])).1
  · exact (packed_sf _ _ _).1

theorem result_ordered (cfg : Config) (sg : Signature) :
    Ordered (resultCopies cfg sg) := by
  unfold resultCopies
  split
  · exact .nil
  · exact (packed_sf _ _ _).1

end LCC.ARM.Asmexpand
