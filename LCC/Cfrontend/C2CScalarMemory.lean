/-
  The memory of an activation with variables of all integer types. Cells
  are the scalar objects that a function may use: its own variables, and
  the cells G that are shared by all functions. A call leaves every other
  old block alone, whatever is executed in between.
-/
import LCC.Cfrontend.C2CScalarOrder
import LCC.Cfrontend.C2CCallFrame
import LCC.Cparser.ScalarValues

namespace LCC.Cfrontend.C2CProof.Scalars
open Csem Ctypes Csyntax Cop
open Cparser.CSemantics.Scalars (kindType IntType kindType_int)

/-- The types of cells. -/
abbrev Typing := Block → Option Ctypes.type

def Cell (ty : Ctypes.type) : Prop := ∃ k, ty = kindType k

variable {G L : Typing} {σ τ : Cells} {m m' m₀ m₁ m₂ m₃ : Mem} {b : Block} {ty : Ctypes.type}

theorem Cell.chunk (h : Cell ty) : ∃ c, plainChunk ty = some c ∧ access_mode ty = .By_value c ∧
    ∀ ce, sizeof ce ty = size_chunk c := by
  obtain ⟨k, rfl⟩ := h
  cases k <;> exact ⟨_, rfl, rfl, fun _ => rfl⟩

theorem size_small (c : MemoryChunk) :
    POfs.unsigned POfs.zero + size_chunk c ≤ I64.modulus := by
  cases c <;> decide

theorem loadv_zero (c : MemoryChunk) (m : Mem) (b : Block) :
    Mem.loadv c m (.Vptr b POfs.zero) = Mem.load c m b 0 := by
  rw [Mem.loadv, if_pos (size_small c)]
  rfl

theorem storev_zero (c : MemoryChunk) (m : Mem) (b : Block) (v : Val) :
    Mem.storev c m (.Vptr b POfs.zero) v = Mem.store c m b 0 v := by
  rw [Mem.storev, if_pos (size_small c)]
  rfl

/-- Old blocks that are not shared cells keep their permissions and
    contents. Nothing is said about new blocks. -/
def Grows (G : Typing) (m m' : Mem) : Prop :=
  Mem.unchanged_on (fun b _ => Mem.valid_block m b ∧ G b = none) m m'

theorem Grows.refl (G : Typing) (m : Mem) : Grows G m m := Mem.unchanged_on_refl _ _

theorem Grows.valid (h : Grows G m₁ m₂) (hb : Mem.valid_block m₁ b) : Mem.valid_block m₂ b :=
  Mem.valid_block_unchanged_on h hb

theorem Grows.trans (h : Grows G m₁ m₂) (h' : Grows G m₂ m₃) : Grows G m₁ m₃ :=
  Mem.unchanged_on_trans h
    (Mem.unchanged_on_implies _ _ _ _ h' fun _ _ hb _ => ⟨h.valid hb.1, hb.2⟩)

theorem Grows.alloc (h : Grows G m₁ m₂) {lo hi : Int} (ha : Mem.alloc m₂ lo hi = (m₃, b)) :
    Grows G m₁ m₃ :=
  Mem.unchanged_on_trans h (Mem.alloc_unchanged_on _ ha)

theorem Grows.store (h : Grows G m₁ m₂) {c : MemoryChunk} {ofs : Int} {v : Val}
    (hs : Mem.store c m₂ b ofs v = some m₃) (hb : ¬ Mem.valid_block m₁ b ∨ G b ≠ none) :
    Grows G m₁ m₃ :=
  Mem.unchanged_on_trans h (Mem.store_unchanged_on _ hs fun _ _ _ hp => by
    rcases hb with hb | hb
    · exact hb hp.1
    · exact hb hp.2)

theorem Grows.free_list (h : Grows G m₁ m₂) {xs : List (Block × Int × Int)}
    (hs : Mem.free_list m₂ xs = some m₃) (hb : ∀ x ∈ xs, ¬ Mem.valid_block m₁ x.1) :
    Grows G m₁ m₃ := by
  induction xs generalizing m₂ with
  | nil => cases hs; exact h
  | cons x xs ih =>
    obtain ⟨b, lo, hi⟩ := x
    rw [Mem.free_list] at hs
    cases hf : Mem.free m₂ b lo hi <;> rw [hf] at hs
    · contradiction
    exact ih (Mem.unchanged_on_trans h (Mem.free_unchanged_on _ hf
      fun _ _ _ hp => hb _ (.head _) hp.1)) hs fun x hx => hb x (.tail _ hx)

/-- The memory has the values that the cells know. All cells are writable. -/
structure Realizes (L : Typing) (σ : Cells) (m : Mem) : Prop where
  cell : ∀ b ty, L b = some ty → Cell ty
  access : ∀ b ty c, L b = some ty → access_mode ty = .By_value c →
    Mem.valid_access m c b 0 .Writable
  read : ∀ b ty c v, L b = some ty → access_mode ty = .By_value c → σ b = some v →
    Mem.load c m b 0 = some v

theorem Realizes.valid (h : Realizes L σ m) (hb : L b = some ty) : Mem.valid_block m b := by
  obtain ⟨c, _, hc, _⟩ := (h.cell b ty hb).chunk
  exact Mem.valid_access_valid_block _ _ _ _
    (Mem.valid_access_implies _ _ _ _ _ _ (h.access b ty c hb hc) (.perm_any_N _))

theorem Realizes.keep {P : Block → Int → Prop} (h : Realizes L σ m) (hu : Mem.unchanged_on P m m')
    (hp : ∀ b ty i, L b = some ty → P b i) : Realizes L σ m' := by
  refine ⟨h.cell, fun b ty c hb hc => ?_, fun b ty c v hb hc hv => ?_⟩
  · have ha := h.access b ty c hb hc
    exact ⟨fun i hi => Mem.perm_unchanged_on hu (hp b ty i hb) (ha.1 i hi), ha.2⟩
  · exact Mem.load_unchanged_on hu (fun i _ _ => hp b ty i hb) (h.read b ty c v hb hc hv)

theorem Realizes.weaken (h : Realizes L σ m) (hs : ∀ b v, L b ≠ none → τ b = some v → σ b = some v) :
    Realizes L τ m :=
  ⟨h.cell, h.access, fun b ty c v hb hc hv =>
    h.read b ty c v hb hc (hs b v (by rw [hb]; exact nofun) hv)⟩

/-- A store in one cell changes that cell alone. -/
theorem Realizes.store (h : Realizes L σ m) {c : MemoryChunk} {w : Val} (hb : L b = some ty)
    (hc : access_mode ty = .By_value c) (hw : val_casted w ty)
    (hs : Mem.store c m b 0 w = some m') : Realizes L (σ.set b w) m' := by
  refine ⟨h.cell, fun b' ty' c' hb' hc' => ?_, fun b' ty' c' v hb' hc' hv => ?_⟩
  · exact Mem.store_valid_access_1 _ _ _ _ _ _ hs _ _ _ _ (h.access b' ty' c' hb' hc')
  · simp only [Cells.set] at hv
    split at hv
    · rename_i he
      subst he
      cases hv
      cases hb.symm.trans hb'
      cases hc.symm.trans hc'
      rw [Mem.load_store_same _ _ _ _ _ _ hs]
      exact congrArg some (SimplLocalsproof.val_casted_load_result hw hc)
    · rename_i he
      rw [Mem.load_store_other _ _ _ _ _ _ hs _ _ _ (.inl he)]
      exact h.read b' ty' c' v hb' hc' hv

/-! ## The frame of an activation -/

/-- The blocks of the environment are freeable cells, all different. -/
structure Frame (e : env) (m : Mem) : Prop where
  cell : ∀ i b ty, PTree.get i e = some (b, ty) → Cell ty
  access : ∀ i b ty c, PTree.get i e = some (b, ty) → access_mode ty = .By_value c →
    Mem.valid_access m c b 0 .Freeable
  unique : ∀ i j b ty ty', PTree.get i e = some (b, ty) → PTree.get j e = some (b, ty') → i = j

variable {e : env} {ge : genv}

theorem Frame.valid (h : Frame e m) {i : Ident} (hi : PTree.get i e = some (b, ty)) :
    Mem.valid_block m b := by
  obtain ⟨c, _, hc, _⟩ := (h.cell i b ty hi).chunk
  exact Mem.valid_access_valid_block _ _ _ _
    (Mem.valid_access_freeable_any _ _ _ _ _ (h.access i b ty c hi hc))

theorem Frame.empty (m : Mem) : Frame empty_env m := by
  constructor <;> simp [empty_env, PTree.gempty]

theorem Frame.keep (h : Frame e m) (hv : ∀ c b, Mem.valid_access m c b 0 .Freeable →
    (∃ i ty, PTree.get i e = some (b, ty)) → Mem.valid_access m' c b 0 .Freeable) : Frame e m' :=
  ⟨h.cell, fun i b ty c hi hc => hv c b (h.access i b ty c hi hc) ⟨i, ty, hi⟩, h.unique⟩

theorem Frame.add (h : Frame e m) (i : Ident) (ht : Cell ty)
    (ha : Mem.alloc m 0 (sizeof ge.genv_cenv ty) = (m', b)) : Frame (PTree.set i (b, ty) e) m' := by
  have fresh : ∀ j t, PTree.get j e ≠ some (b, t) := fun j t hj =>
    Mem.fresh_block_alloc _ _ _ _ _ ha (h.valid hj)
  obtain ⟨c, _, hc, hsz⟩ := ht.chunk
  refine ⟨fun j b' t hj => ?_, fun j b' t c' hj hc' => ?_, fun j k b' t t' hj hk => ?_⟩
  · by_cases he : j = i
    · subst j; rw [PTree.gss] at hj; cases hj; exact ht
    · rw [PTree.gso _ _ _ _ he] at hj; exact h.cell j b' t hj
  · by_cases he : j = i
    · subst j; rw [PTree.gss] at hj; cases hj
      cases hc.symm.trans hc'
      exact Mem.valid_access_alloc_same _ _ _ _ _ ha _ _ (Int.le_refl _)
        (by rw [hsz]; omega) (Int.dvd_zero _)
    · rw [PTree.gso _ _ _ _ he] at hj
      exact Mem.valid_access_alloc_other _ _ _ _ _ ha _ _ _ _ (h.access j b' t c' hj hc')
  · by_cases hji : j = i <;> by_cases hki : k = i
    · rw [hji, hki]
    · subst j; rw [PTree.gss] at hj; rw [PTree.gso _ _ _ _ hki] at hk
      cases hj; exact (fresh k _ hk).elim
    · subst k; rw [PTree.gss] at hk; rw [PTree.gso _ _ _ _ hji] at hj
      cases hk; exact (fresh j _ hj).elim
    · rw [PTree.gso _ _ _ _ hji] at hj; rw [PTree.gso _ _ _ _ hki] at hk
      exact h.unique _ _ _ _ _ hj hk

open Classical in
/-- The cells of an activation: the shared ones and the frame. -/
noncomputable def cells (G : Typing) (e : env) : Typing := fun b =>
  match G b with
  | some ty => some ty
  | none => if h : ∃ ty i, PTree.get i e = some (b, ty) then some h.choose else none

theorem cells_shared (h : G b = some ty) : cells G e b = some ty := by
  unfold cells; rw [h]

theorem cells_frame (hf : Frame e m) (hg : G b = none) {i : Ident}
    (hi : PTree.get i e = some (b, ty)) : cells G e b = some ty := by
  unfold cells
  rw [hg]
  have h : ∃ ty i, PTree.get i e = some (b, ty) := ⟨ty, i, hi⟩
  simp only [dif_pos h]
  obtain ⟨j, hj⟩ := h.choose_spec
  cases hf.unique _ _ _ _ _ hi hj
  cases hi.symm.trans hj
  rfl

theorem cells_inv (h : cells G e b = some ty) :
    G b = some ty ∨ G b = none ∧ ∃ i, PTree.get i e = some (b, ty) := by
  unfold cells at h
  split at h
  · rename_i hg; cases h; exact .inl hg
  · rename_i hg
    split at h
    · rename_i h'
      cases h
      exact .inr ⟨hg, h'.choose_spec⟩
    · contradiction

/-- The invariant of an activation that started in the memory m₀. -/
structure Active (G : Typing) (e : env) (m₀ : Mem) (σ : Cells) (m : Mem) : Prop where
  frame : Frame e m
  fresh : ∀ i b ty, PTree.get i e = some (b, ty) → ¬ Mem.valid_block m₀ b
  old : ∀ b ty, G b = some ty → Mem.valid_block m₀ b
  grows : Grows G m₀ m
  cells : Realizes (cells G e) σ m

theorem Active.private_ (h : Active G e m₀ σ m) {i : Ident} (hi : PTree.get i e = some (b, ty)) :
    G b = none := by
  cases hg : G b with
  | none => rfl
  | some t => exact (h.fresh i b ty hi (h.old b t hg)).elim

theorem Active.write (h : Active G e m₀ σ m) {w : Val} (hb : Scalars.cells G e b = some ty)
    (hw : val_casted w ty) :
    ∃ c m', plainChunk ty = some c ∧ Mem.storev c m (.Vptr b POfs.zero) w = some m' ∧
      Active G e m₀ (σ.set b w) m' := by
  obtain ⟨c, hp, hc, _⟩ := (h.cells.cell b ty hb).chunk
  obtain ⟨m', hs⟩ := Mem.valid_access_store _ _ _ _ w (h.cells.access b ty c hb hc)
  refine ⟨c, m', hp, (storev_zero _ _ _ _).trans hs, ?_, h.fresh, h.old, h.grows.store hs ?_,
    h.cells.store hb hc hw hs⟩
  · exact h.frame.keep fun c b ha _ => Mem.store_valid_access_1 _ _ _ _ _ _ hs _ _ _ _ ha
  · rcases cells_inv hb with hg | ⟨_, i, hi⟩
    · exact .inr (by rw [hg]; exact nofun)
    · exact .inl (h.fresh i b ty hi)

theorem Active.read (h : Active G e m₀ σ m) {v : Val} (hb : Scalars.cells G e b = some ty)
    (hv : σ b = some v) :
    ∃ c, plainChunk ty = some c ∧ Mem.loadv c m (.Vptr b POfs.zero) = some v := by
  obtain ⟨c, hp, hc, _⟩ := (h.cells.cell b ty hb).chunk
  exact ⟨c, hp, (loadv_zero _ _ _).trans (h.cells.read b ty c v hb hc hv)⟩

/-- Another function has run. It may have changed the shared cells. -/
theorem Active.grow (h : Active G e m₀ σ m) (hg : Grows G m m') (hr : Realizes G τ m')
    (hs : ∀ b, G b = none → τ b = σ b) : Active G e m₀ τ m' := by
  refine ⟨h.frame.keep fun c b ha ⟨i, ty, hi⟩ => ?_, h.fresh, h.old, h.grows.trans hg, ?_⟩
  · exact ⟨fun o ho => Mem.perm_unchanged_on hg ⟨h.frame.valid hi, h.private_ hi⟩ (ha.1 o ho), ha.2⟩
  · refine ⟨h.cells.cell, fun b ty c hb hc => ?_, fun b ty c v hb hc hv => ?_⟩
    · rcases cells_inv hb with hb' | ⟨hn, i, hi⟩
      · exact hr.access b ty c hb' hc
      · have ha := h.cells.access b ty c hb hc
        exact ⟨fun o ho => Mem.perm_unchanged_on hg ⟨h.frame.valid hi, hn⟩ (ha.1 o ho), ha.2⟩
    · rcases cells_inv hb with hb' | ⟨hn, i, hi⟩
      · exact hr.read b ty c v hb' hc hv
      · exact Mem.load_unchanged_on hg (fun _ _ _ => ⟨h.frame.valid hi, hn⟩)
          (h.cells.read b ty c v hb hc (by rw [← hs b hn]; exact hv))

theorem Active.shared (h : Active G e m₀ σ m) : Realizes G σ m :=
  ⟨fun b ty hb => h.cells.cell b ty (cells_shared hb),
    fun b ty c hb => h.cells.access b ty c (cells_shared hb),
    fun b ty c v hb => h.cells.read b ty c v (cells_shared hb)⟩

private theorem free_frame (h : Frame e m) (ge : genv) (xs : List (Ident × Block × Ctypes.type))
    (hn : (xs.map Prod.fst).Nodup)
    (he : ∀ i b ty, (i, b, ty) ∈ xs → PTree.get i e = some (b, ty)) (m₀ : Mem)
    (ha : ∀ i b ty c, (i, b, ty) ∈ xs → access_mode ty = .By_value c →
      Mem.valid_access m₀ c b 0 .Freeable) :
    ∃ m₁, Mem.free_list m₀ (xs.map (block_of_binding ge)) = some m₁ := by
  induction xs generalizing m₀ with
  | nil => exact ⟨_, rfl⟩
  | cons p xs ih =>
    obtain ⟨i, b, ty⟩ := p
    have hb := he i b ty (.head _)
    obtain ⟨c, _, hc, hsz⟩ := (h.cell _ _ _ hb).chunk
    have hp := ha i b _ c (.head _) hc
    have hr : Mem.range_perm m₀ b 0 (sizeof ge.genv_cenv ty) .Cur .Freeable := by
      rw [hsz]
      have := hp.1
      rwa [Int.zero_add] at this
    obtain ⟨m₁, hf⟩ := Mem.range_perm_free _ b _ _ hr
    simp only [List.map_cons, List.nodup_cons] at hn
    change ∃ m₂, Mem.free_list m₀ ((b, 0, sizeof ge.genv_cenv ty) :: xs.map (block_of_binding ge)) =
      some m₂
    rw [Mem.free_list, hf]
    refine ih hn.2 (fun j c t hx => he j c t (.tail _ hx)) m₁ fun j b' t c' hx hc' => ?_
    have hne : b' ≠ b := by
      intro heq
      subst heq
      cases h.unique _ _ _ _ _ hb (he j b' t (.tail _ hx))
      exact hn.1 (List.mem_map.mpr ⟨_, hx, rfl⟩)
    exact Mem.valid_access_free_1 _ _ _ _ _ hf _ _ _ _ (ha j b' t c' (.tail _ hx) hc') (.inl hne)

/-- Leaving the function frees the frame. The shared cells keep their
    values and the memory of the caller is intact. -/
theorem Active.release (h : Active G e m₀ σ m) (ge : genv) :
    ∃ m', Mem.free_list m (blocks_of_env ge e) = some m' ∧ Grows G m₀ m' ∧ Realizes G σ m' := by
  have nodup : ∀ {l : List Ident}, ListNorepet l → l.Nodup := by
    intro l hl
    induction hl with
    | nil => exact .nil
    | cons hnot _ ih => exact .cons (fun a ha he => by subst a; exact hnot ha) ih
  obtain ⟨m', hf⟩ := free_frame h.frame ge (PTree.elements e)
    (nodup (PTree.elements_keys_norepet e)) (fun i _ _ hx => PTree.elements_complete e i _ hx) m
    (fun i _ _ c hx hc => h.frame.access _ _ _ c (PTree.elements_complete e i _ hx) hc)
  have own : ∀ x ∈ blocks_of_env ge e, ∃ i ty, PTree.get i e = some (x.1, ty) := by
    intro x hx
    obtain ⟨⟨i, b, ty⟩, hm, rfl⟩ := List.mem_map.mp hx
    exact ⟨i, ty, PTree.elements_complete e i _ hm⟩
  refine ⟨m', hf, h.grows.free_list hf ?_, ?_⟩
  · intro x hx
    obtain ⟨i, ty, hi⟩ := own x hx
    exact h.fresh i _ ty hi
  · have hu : ∀ {xs : List (Block × Int × Int)} {m₁ m₂ : Mem}, Mem.free_list m₁ xs = some m₂ →
        (∀ x ∈ xs, G x.1 = none) → Mem.unchanged_on (fun b _ => G b ≠ none) m₁ m₂ := by
      intro xs
      induction xs with
      | nil => intro m₁ m₂ hs _; cases hs; exact Mem.unchanged_on_refl _ _
      | cons x xs ih =>
        intro m₁ m₂ hs hx
        obtain ⟨b, lo, hi⟩ := x
        rw [Mem.free_list] at hs
        cases hf : Mem.free m₁ b lo hi <;> rw [hf] at hs
        · contradiction
        exact Mem.unchanged_on_trans (Mem.free_unchanged_on _ hf
          fun _ _ _ hp => hp (hx _ (.head _))) (ih hs fun x hm => hx x (.tail _ hm))
    exact h.shared.keep (hu hf fun x hx => by
      obtain ⟨i, ty, hi⟩ := own x hx
      exact h.private_ hi) fun b ty _ hb => by rw [hb]; exact nofun

end LCC.Cfrontend.C2CProof.Scalars
