/- CompCert arm/Stacklayout.v with the ARM instance of backend/Bounds.v. -/
import LCC.ARM.Conventions

namespace LCC.ARM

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

def size_callee_save_area_rec : List Mreg → Int → Int
  | [], ofs => ofs
  | r :: l, ofs =>
      let sz := typesize (mreg_type r)
      size_callee_save_area_rec l (align ofs sz + sz)

def size_callee_save_area (b : Bounds) (ofs : Int) : Int :=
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

theorem size_callee_save_area_incr (b : Bounds) (ofs : Int) :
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

def fe_ofs_arg : Int := 0

def make_env (b : Bounds) : FrameEnv :=
  let link := 4 * b.bound_outgoing
  let ra := link + 4
  let locals := align (ra + 4) 8
  let saves := locals + 4 * b.bound_local
  let data := align (size_callee_save_area b saves) 8
  let size := align (data + b.bound_stack_data) 8
  ⟨size, link, ra, locals, saves, data, b.used_callee_save⟩

/-- Numerical separation of the half-open byte intervals in an ARM frame.
    This lemma makes no assumptions on the concrete memory model. -/
theorem frame_env_bounds (b : Bounds) :
    let f := make_env b
    0 ≤ f.fe_ofs_link ∧
    fe_ofs_arg + 4 * b.bound_outgoing = f.fe_ofs_link ∧
    f.fe_ofs_link + 4 = f.fe_ofs_retaddr ∧
    f.fe_ofs_retaddr + 4 ≤ f.fe_ofs_local ∧
    f.fe_ofs_local + 4 * b.bound_local = f.fe_ofs_callee_save ∧
    f.fe_ofs_callee_save ≤ size_callee_save_area b f.fe_ofs_callee_save ∧
    size_callee_save_area b f.fe_ofs_callee_save ≤ f.fe_stack_data ∧
    f.fe_stack_data + b.bound_stack_data ≤ f.fe_size := by
  refine ⟨Int.mul_nonneg (by decide) b.bound_outgoing_pos, Int.zero_add _, rfl,
    align_le _ _ (by decide), rfl, size_callee_save_area_incr b _,
    align_le _ _ (by decide), align_le _ _ (by decide)⟩

theorem frame_env_range (b : Bounds) :
    let f := make_env b
    0 ≤ f.fe_stack_data ∧ f.fe_stack_data + b.bound_stack_data ≤ f.fe_size := by
  obtain ⟨a, _, c, d, e, f, g, h⟩ := frame_env_bounds b
  have := b.bound_local_pos
  exact ⟨by omega, h⟩

theorem frame_env_aligned (b : Bounds) :
    let f := make_env b
    8 ∣ fe_ofs_arg ∧ 8 ∣ f.fe_ofs_local ∧ 8 ∣ f.fe_stack_data ∧
    4 ∣ f.fe_ofs_link ∧ 4 ∣ f.fe_ofs_retaddr ∧ 8 ∣ f.fe_size := by
  refine ⟨by decide, align_divides _ _ (by decide), align_divides _ _ (by decide),
    ⟨b.bound_outgoing, rfl⟩, ⟨b.bound_outgoing + 1, ?_⟩, align_divides _ _ (by decide)⟩
  simp [make_env, Int.mul_add]

end LCC.ARM
