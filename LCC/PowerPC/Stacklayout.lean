/-
  LCC — PowerPC/EABI activation records, from powerpc/Stacklayout.v and
  the register-dependent portion of backend/Bounds.v.
-/
import LCC.PowerPC.Conventions1
import LCC.Common.Separation

namespace LCC.PowerPC.Stacklayout

open Separation

structure Bounds where
  bound_local : Int
  bound_outgoing : Int
  bound_stack_data : Int
  used_callee_save : List Mreg
  bound_local_pos : 0 ≤ bound_local
  bound_outgoing_pos : 0 ≤ bound_outgoing
  bound_stack_data_pos : 0 ≤ bound_stack_data

def size_callee_save_area_rec (c : Config) : List Mreg → Int → Int
  | [], ofs => ofs
  | r :: rs, ofs =>
    let sz := typesize (mreg_type c r)
    size_callee_save_area_rec c rs (align ofs sz + sz)

theorem size_callee_save_area_incr (c : Config) (regs : List Mreg) (ofs : Int) :
    ofs ≤ size_callee_save_area_rec c regs ofs := by
  induction regs generalizing ofs with
  | nil => exact Int.le_refl _
  | cons r rs ih =>
    simp only [size_callee_save_area_rec]
    refine Int.le_trans ?_ (ih _)
    have pos := typesize_pos (mreg_type c r)
    have := align_le ofs _ pos
    omega

structure FrameEnv where
  fe_size : Int
  fe_ofs_link : Int
  fe_ofs_retaddr : Int
  fe_ofs_local : Int
  fe_ofs_callee_save : Int
  fe_stack_data : Int
  fe_used_callee_save : List Mreg
  deriving DecidableEq, Repr

/-- Back pointer at byte zero. Bytes 4..7 are reserved for callees. -/
def fe_ofs_arg : Int := 8

def make_env (c : Config) (b : Bounds) : FrameEnv :=
  let ol := align (fe_ofs_arg + 4 * b.bound_outgoing) 8
  let ora := ol + 4 * b.bound_local
  let ocs := ora + 4
  let oendcs := size_callee_save_area_rec c b.used_callee_save ocs
  let ostkdata := align oendcs 8
  let sz := align (ostkdata + b.bound_stack_data) 16
  ⟨sz, 0, ora, ol, ocs, ostkdata, b.used_callee_save⟩

theorem frame_env_range (c : Config) (b : Bounds) :
    let fe := make_env c b
    0 ≤ fe.fe_stack_data ∧ fe.fe_stack_data + b.bound_stack_data ≤ fe.fe_size := by
  simp only [make_env, fe_ofs_arg]
  refine ⟨Int.le_trans ?_ (align_le _ 8 (by decide)), align_le _ 16 (by decide)⟩
  refine Int.le_trans ?_ (size_callee_save_area_incr _ _ _)
  have := align_le (8 + 4 * b.bound_outgoing) 8 (by decide)
  have := b.bound_outgoing_pos
  have := b.bound_local_pos
  omega

theorem frame_env_aligned (c : Config) (b : Bounds) :
    let fe := make_env c b
    8 ∣ fe_ofs_arg ∧ 8 ∣ fe.fe_ofs_local ∧ 8 ∣ fe.fe_stack_data ∧
    4 ∣ fe.fe_ofs_link ∧ 4 ∣ fe.fe_ofs_retaddr ∧ 16 ∣ fe.fe_size := by
  simp only [make_env]
  have hl := align_divides (fe_ofs_arg + 4 * b.bound_outgoing) 8 (by decide)
  exact ⟨by decide, hl, align_divides _ 8 (by decide), by decide, by omega,
    align_divides _ 16 (by decide)⟩

/-- Only permissions on byte intervals are used here. There is no dependence
    on the shared memory model's encoding of pointers or multi-byte values. -/
theorem frame_env_separated (c : Config) (b : Bounds) (sp : Block) (m : Mem) (P : Massert)
    (h : let fe := make_env c b
      (sepconj (range sp 0 fe.fe_stack_data)
        (sepconj (range sp (fe.fe_stack_data + b.bound_stack_data) fe.fe_size) P)).m_pred m) :
    let fe := make_env c b
    (sepconj (range sp fe.fe_ofs_local (fe.fe_ofs_local + 4 * b.bound_local))
      (sepconj (range sp fe_ofs_arg (fe_ofs_arg + 4 * b.bound_outgoing))
        (sepconj (range sp fe.fe_ofs_link (fe.fe_ofs_link + 4))
          (sepconj (range sp fe.fe_ofs_retaddr (fe.fe_ofs_retaddr + 4))
            (sepconj (range sp fe.fe_ofs_callee_save
              (size_callee_save_area_rec c b.used_callee_save fe.fe_ofs_callee_save))
              P))))).m_pred m := by
  let ol := align (fe_ofs_arg + 4 * b.bound_outgoing) 8
  let ora := ol + 4 * b.bound_local
  let ocs := ora + 4
  let osave := size_callee_save_area_rec c b.used_callee_save ocs
  let ostk := align osave 8
  have harg : 8 ≤ fe_ofs_arg + 4 * b.bound_outgoing := by
    have := b.bound_outgoing_pos
    unfold fe_ofs_arg
    omega
  have hl : fe_ofs_arg + 4 * b.bound_outgoing ≤ ol := align_le _ _ (by decide)
  have hr : ol ≤ ora := Int.le_add_of_nonneg_right (by have := b.bound_local_pos; omega)
  have hs : ocs ≤ osave := size_callee_save_area_incr c b.used_callee_save ocs
  have ht : osave ≤ ostk := align_le _ _ (by decide)
  have hs0 : 0 ≤ osave := by unfold ocs at hs; omega
  have h0 : (sepconj (range sp 0 ostk) P).m_pred m := sep_drop2 h
  have h1 := range_drop_right ⟨hs0, ht⟩ h0
  have h2 := m_pred_morph_imp (sep_assoc_imp₁ _ _ _)
    (range_split (mid := ocs) ⟨by unfold ocs; omega, hs⟩ h1)
  have h3 := m_pred_morph_imp (sep_assoc_imp₁ _ _ _)
    (range_split (mid := ora) ⟨by omega, by unfold ocs; omega⟩ h2)
  have h4 := range_split_2 (al := 8) (mid := fe_ofs_arg + 4 * b.bound_outgoing)
    ⟨show 0 ≤ ol by omega, hr⟩ (by decide) h3
  have h5 := m_pred_morph_imp (sep_assoc_imp₁ _ _ _)
    (range_split (mid := fe_ofs_arg) ⟨by decide, harg⟩ h4)
  have h6 := range_drop_right (mid := 4) ⟨by decide, by decide⟩ h5
  exact (m_pred_morph_eqv (sep_swap3 _ _ _ _) m).mp h6

end LCC.PowerPC.Stacklayout
