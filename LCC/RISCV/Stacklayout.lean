/- LCC — CompCert backend/Bounds.v and riscV/Stacklayout.v.
   Sizes in bytes except for the outgoing and local slot counts. -/
import LCC.RISCV.Conventions1

namespace LCC.RISCV

structure Bounds where
  outgoing : Nat
  localSlots : Nat
  stackData : Nat
  usedCalleeSave : List MReg
  deriving Repr, DecidableEq

structure FrameEnv where
  size : Nat
  link : Nat
  retAddr : Nat
  locals : Nat
  calleeSave : Nat
  stackData : Nat
  usedCalleeSave : List MReg
  deriving Repr, DecidableEq

def sizeCalleeSaveArea (t : Model) : List MReg → Nat → Nat
  | [], ofs => ofs
  | r :: regs, ofs =>
    let sz := (typesize (r.regType t)).toNat
    sizeCalleeSaveArea t regs (aligned ofs sz + sz)

theorem sizeCalleeSaveArea_incr (t : Model) (regs : List MReg) (ofs : Nat) :
    ofs ≤ sizeCalleeSaveArea t regs ofs := by
  induction regs generalizing ofs with
  | nil => exact Nat.le_refl _
  | cons r regs ih =>
    apply Nat.le_trans _ (ih _)
    have h := typesize_pos (r.regType t)
    exact Nat.le_trans (aligned_le _ _ (by omega)) (Nat.le_add_right _ _)

def make_env (t : Model) (b : Bounds) : FrameEnv :=
  let link := aligned (4 * b.outgoing) t.bytes
  let retAddr := link + t.bytes
  let calleeSave := retAddr + t.bytes
  let locals := aligned (sizeCalleeSaveArea t b.usedCalleeSave calleeSave) 8
  let stackData := aligned (locals + 4 * b.localSlots) 8
  ⟨aligned (stackData + b.stackData) 16, link, retAddr, locals, calleeSave, stackData,
   b.usedCalleeSave⟩

/-- Numeric disjointness of the allocated areas in address order.
    This is independent of the x86-specialized separation logic. -/
theorem frame_env_ranges (t : Model) (b : Bounds) :
    let f := make_env t b
    4 * b.outgoing ≤ f.link ∧
    f.link + t.bytes ≤ f.retAddr ∧
    f.retAddr + t.bytes ≤ f.calleeSave ∧
    sizeCalleeSaveArea t b.usedCalleeSave f.calleeSave ≤ f.locals ∧
    f.locals + 4 * b.localSlots ≤ f.stackData ∧
    f.stackData + b.stackData ≤ f.size :=
  ⟨aligned_le _ _ (by cases t <;> decide), Nat.le_refl _, Nat.le_refl _,
   aligned_le _ _ (by decide), aligned_le _ _ (by decide), aligned_le _ _ (by decide)⟩

theorem frame_env_aligned (t : Model) (b : Bounds) :
    let f := make_env t b
    16 ∣ f.size ∧ t.bytes ∣ f.link ∧ t.bytes ∣ f.retAddr ∧
    8 ∣ f.locals ∧ 8 ∣ f.stackData :=
  ⟨aligned_dvd _ _, aligned_dvd _ _, Nat.dvd_add (aligned_dvd _ _) (Nat.dvd_refl _),
   aligned_dvd _ _, aligned_dvd _ _⟩

end LCC.RISCV
