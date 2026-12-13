/- CompCert aarch64/Stacklayout.v. Frame offsets are bytes. -/
import LCC.AArch64.Conventions1
import LCC.Common.Separation

namespace LCC.AArch64.Stacklayout
open Separation

structure Bounds : Type where
  used_callee_save : List Mreg
  bound_local : Int
  bound_outgoing : Int
  bound_stack_data : Int
  bound_local_pos : 0 ≤ bound_local
  bound_outgoing_pos : 0 ≤ bound_outgoing
  bound_stack_data_pos : 0 ≤ bound_stack_data
  used_callee_save_norepet : used_callee_save.Nodup
  used_callee_save_prop : ∀ r, r ∈ used_callee_save → is_callee_save r = true

/-- Coq-compatible lower-case name. -/
abbrev bounds := Bounds

def size_callee_save_area_rec : List Mreg → Int → Int
  | [], ofs => ofs
  | r :: l, ofs =>
      let sz := typesize (mreg_type r)
      size_callee_save_area_rec l (align ofs sz + sz)

def size_callee_save_area (b : bounds) (ofs : Int) : Int :=
  size_callee_save_area_rec b.used_callee_save ofs

theorem size_callee_save_area_rec_incr (l : List Mreg) (ofs : Int) :
    ofs ≤ size_callee_save_area_rec l ofs := by
  induction l generalizing ofs with
  | nil => exact Int.le_refl ofs
  | cons r l ih =>
      simp only [size_callee_save_area_rec]
      apply Int.le_trans _ (ih (align ofs (typesize (mreg_type r)) +
        typesize (mreg_type r)))
      have hpos := typesize_pos (mreg_type r)
      have halign := align_le ofs (typesize (mreg_type r)) hpos
      omega

theorem size_callee_save_area_incr (b : bounds) (ofs : Int) :
    ofs ≤ size_callee_save_area b ofs :=
  size_callee_save_area_rec_incr b.used_callee_save ofs

/-- Target-independent facts about a concrete stack-frame layout. -/
structure FrameEnv : Type where
  fe_size : Int
  fe_ofs_link : Int
  fe_ofs_retaddr : Int
  fe_ofs_local : Int
  fe_ofs_callee_save : Int
  fe_stack_data : Int
  fe_used_callee_save : List Mreg

/-- Coq-compatible lower-case name. -/
abbrev frame_env := FrameEnv

def fe_ofs_arg : Int := 0

def make_env (b : Bounds) : FrameEnv :=
  let link := align (4 * b.bound_outgoing) 8
  let ra := link + 8
  let cs := ra + 8
  let loc := align (size_callee_save_area b cs) 8
  let data := align (loc + 4 * b.bound_local) 8
  let sz := align (data + b.bound_stack_data) 16
  ⟨sz, link, ra, loc, cs, data, b.used_callee_save⟩

theorem frame_env_aligned (b : Bounds) :
    let f := make_env b
    8 ∣ fe_ofs_arg ∧ 8 ∣ f.fe_ofs_local ∧ 8 ∣ f.fe_stack_data ∧
    align_chunk Mptr ∣ f.fe_ofs_link ∧ align_chunk Mptr ∣ f.fe_ofs_retaddr ∧
    16 ∣ f.fe_size := by
  have link := align_divides (4 * b.bound_outgoing) 8 (by decide)
  have ra : 8 ∣ align (4 * b.bound_outgoing) 8 + 8 := by omega
  exact ⟨by decide, align_divides _ 8 (by decide), align_divides _ 8 (by decide),
    link, ra, align_divides _ 16 (by decide)⟩

private theorem layout (b : Bounds) :
    let f := make_env b
    0 ≤ 4 * b.bound_outgoing ∧ 4 * b.bound_outgoing ≤ f.fe_ofs_link ∧
    f.fe_ofs_link + 8 = f.fe_ofs_retaddr ∧ f.fe_ofs_retaddr + 8 = f.fe_ofs_callee_save ∧
    f.fe_ofs_callee_save ≤ size_callee_save_area b f.fe_ofs_callee_save ∧
    size_callee_save_area b f.fe_ofs_callee_save ≤ f.fe_ofs_local ∧
    f.fe_ofs_local + 4 * b.bound_local ≤ f.fe_stack_data ∧
    f.fe_stack_data + b.bound_stack_data ≤ f.fe_size :=
  ⟨by have := b.bound_outgoing_pos; omega, align_le _ 8 (by decide), rfl, rfl,
    size_callee_save_area_incr b _, align_le _ 8 (by decide),
    align_le _ 8 (by decide), align_le _ 16 (by decide)⟩

theorem frame_env_range (b : Bounds) :
    let f := make_env b
    0 ≤ f.fe_stack_data ∧ f.fe_stack_data + b.bound_stack_data ≤ f.fe_size := by
  have h := layout b
  have hp := b.bound_local_pos
  dsimp only at h ⊢
  omega

local infixr:35 " ∗ " => sepconj

/-- Split a region into consecutive subregions with optional padding. -/
private theorem partition {sp : Block} {lo left right hi : Int} {P : Massert} {m : Mem}
    (h₁ : lo ≤ left) (h₂ : left ≤ right) (h₃ : right ≤ hi)
    (h : (range sp lo hi ∗ P).m_pred m) :
    (range sp lo left ∗ range sp right hi ∗ P).m_pred m := by
  have pair := range_split ⟨h₁, Int.le_trans h₂ h₃⟩ h
  have leftFirst := (sep_assoc _ _ _).1.1 m pair
  have rightFirst := (sep_swap _ _ _).1.1 m leftFirst
  have drop := range_drop_left ⟨h₂, h₃⟩ rightFirst
  exact (sep_swap _ _ _).1.1 _ drop

theorem frame_env_separated (b : Bounds) (sp : Block) (m : Mem) (P : Massert)
    (h : let f := make_env b
      (range sp 0 f.fe_stack_data ∗
       range sp (f.fe_stack_data + b.bound_stack_data) f.fe_size ∗ P).m_pred m) :
    let f := make_env b
    (range sp f.fe_ofs_local (f.fe_ofs_local + 4 * b.bound_local) ∗
     range sp fe_ofs_arg (fe_ofs_arg + 4 * b.bound_outgoing) ∗
     range sp f.fe_ofs_link (f.fe_ofs_link + size_chunk Mptr) ∗
     range sp f.fe_ofs_retaddr (f.fe_ofs_retaddr + size_chunk Mptr) ∗
     range sp f.fe_ofs_callee_save (size_callee_save_area b f.fe_ofs_callee_save) ∗
     P).m_pred m := by
  let f := make_env b
  have hf := layout b
  have hp := b.bound_local_pos
  dsimp only at hf h ⊢
  have h0 := sep_drop2 h
  have h1 := partition (left := size_callee_save_area b f.fe_ofs_callee_save)
    (right := f.fe_ofs_local) (by unfold f; omega) (by unfold f; omega) (by unfold f; omega) h0
  have h2 := (sep_swap _ _ _).1.1 m h1
  have h3 := range_drop_right (mid := f.fe_ofs_local + 4 * b.bound_local)
    ⟨by unfold f; omega, by unfold f; omega⟩ h2
  have h4 := (sep_swap _ _ _).1.1 m h3
  have h5 := partition (left := f.fe_ofs_callee_save) (right := f.fe_ofs_callee_save)
    (by unfold f; omega) (by omega) (by unfold f; omega) h4
  have h6 := partition (left := f.fe_ofs_retaddr) (right := f.fe_ofs_retaddr)
    (by unfold f; omega) (by omega) (by unfold f; omega) h5
  have h7 := partition (left := f.fe_ofs_link) (right := f.fe_ofs_link)
    (by unfold f; omega) (by omega) (by unfold f; omega) h6
  have h8 := range_drop_right (mid := 4 * b.bound_outgoing)
    ⟨by omega, by unfold f; omega⟩ h7
  have h9 := (sep_swap45 _ _ _ _ _ _).1.1 m h8
  have h10 := (sep_swap34 _ _ _ _ _).1.1 m h9
  have h11 := (sep_swap23 _ _ _ _).1.1 m h10
  simpa only [fe_ofs_arg, Int.zero_add, show size_chunk Mptr = 8 by rfl, f, make_env]
    using (sep_swap12 _ _ _).1.1 m h11

end LCC.AArch64.Stacklayout
