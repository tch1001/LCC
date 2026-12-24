/- After some instructions the flags of the machine are not those of Asm:
   the four instructions of a jump table set them, while `Pjmptbl` leaves
   them alone in Asm, and nothing is known of them at the entry of a
   function. An instruction that does not read the flags can then be
   compared with its execution from undefined flags. -/
import LCC.X86.Binary.Calls.Lower

namespace LCC.Binary.Calls

open Asm AsmexpandProof

/-- The same registers with undefined flags. -/
def wipe (rs : regset) : regset
  | .CR _ => .Vundef
  | r => rs r

/-- Equal except for the flags. -/
def Alike (rs rs' : regset) : Prop := ∀ r : preg, (∀ c, r ≠ .CR c) → rs r = rs' r

theorem wipe_alike (rs : regset) : Alike rs (wipe rs) := fun r h => by
  cases r with
  | CR c => exact (h c rfl).elim
  | _ => rfl

theorem wipe_flags (rs : regset) (flags : Flags) : FlagRel (wipe rs) flags := fun _ _ h => nomatch h

/-- Whether the instruction reads a flag. -/
def consults : Asm.Instruction → Bool
  | .Pcmov .. | .Psetcc .. | .Pjcc .. => true
  | _ => false

/-- Whether the flags afterwards are those before, in Asm. -/
def retains : Asm.Instruction → Bool
  | .Plabel _ | .Pcfi_adjust _ | .Pmovls_rr _ | .Pmov_rr .. | .Pleal .. | .Pleaq .. | .Pmovsd_ff ..
  | .Pmovzb_rr .. | .Pmovsb_rr .. | .Pmovzw_rr .. | .Pmovsw_rr .. | .Pmovzl_rr .. | .Pmovsl_rr ..
  | .Pcvtsd2ss_ff .. | .Pcvtss2sd_ff .. | .Pcvttsd2si_rf .. | .Pcvtsi2sd_fr .. | .Pcvttss2si_rf ..
  | .Pcvtsi2ss_fr .. | .Pcvttsd2sl_rf .. | .Pcvtsl2sd_fr .. | .Pcvttss2sl_rf .. | .Pcvtsl2ss_fr ..
  | .Paddd_ff .. | .Psubd_ff .. | .Pmuld_ff .. | .Pdivd_ff .. | .Padds_ff .. | .Psubs_ff ..
  | .Pmuls_ff .. | .Pdivs_ff .. | .Psqrtsd .. | .Pbswap32 _ | .Pbswap64 _ => true
  | _ => false

private theorem floats_alike {x y : Val} {rs rs' : regset} (h : Alike rs rs') :
    Alike (nextinstr (compare_floats x y rs)) (nextinstr (compare_floats x y rs')) ∧
      ∀ c, nextinstr (compare_floats x y rs) (.CR c) = nextinstr (compare_floats x y rs') (.CR c) := by
  have hp := h .PC nofun
  constructor
  · intro r hr
    cases r with
    | CR c => exact (hr c rfl).elim
    | PC => cases x <;> cases y <;> exact congrArg (Val.offset_ptr · POfs.one) hp
    | _ => cases x <;> cases y <;> exact h _ hr
  · intro c
    cases x <;> cases y <;> cases c <;> rfl

private theorem floats32_alike {x y : Val} {rs rs' : regset} (h : Alike rs rs') :
    Alike (nextinstr (compare_floats32 x y rs)) (nextinstr (compare_floats32 x y rs')) ∧
      ∀ c, nextinstr (compare_floats32 x y rs) (.CR c) = nextinstr (compare_floats32 x y rs') (.CR c) := by
  have hp := h .PC nofun
  constructor
  · intro r hr
    cases r with
    | CR c => exact (hr c rfl).elim
    | PC => cases x <;> cases y <;> exact congrArg (Val.offset_ptr · POfs.one) hp
    | _ => cases x <;> cases y <;> exact h _ hr
  · intro c
    cases x <;> cases y <;> cases c <;> rfl

theorem Alike.symm {rs rs' : regset} (h : Alike rs rs') : Alike rs' rs := fun r hr => (h r hr).symm

set_option maxHeartbeats 2000000 in
theorem wiped_exec {ge f i ops rs m rs' m'} (low : lower i = some ops) (blind : consults i = false)
    (hx : exec ge f i rs m = .Next rs' m') : ∃ rs₁, exec ge f i (wipe rs) m = .Next rs₁ m' ∧
      Alike rs₁ rs' ∧ (retains i = false → ∀ c, rs₁ (.CR c) = rs' (.CR c)) := by
  cases i
  case Pdivl r₀ =>
    obtain ⟨h,l,d,q,u,h2,h0,hd,hq,rfl,rfl⟩ := divl_inv (ge := ge) (f := f) hx
    refine ⟨nextinstr_nf (Pregmap.set (.IR .RDX) (.Vint u) (Pregmap.set (.IR .RAX) (.Vint q) (wipe rs))),?_,
      fun r hr => ?_,fun _ c => by cases c <;> rfl⟩
    · change exec_instr ge f (.Pdivl r₀) (wipe rs) _ = _
      unfold exec_instr
      dsimp only
      rw [show wipe rs (.IR .RDX) = _ from h2, show wipe rs (.IR .RAX) = _ from h0, show wipe rs (.IR _) = _ from hd]
      dsimp only
      split
      · next hq' => cases hq.symm.trans hq'; rfl
      · next hq' => cases hq.symm.trans hq'
    · cases r <;> first | rfl | exact (hr _ rfl).elim
  case Pdivq r₀ =>
    obtain ⟨h,l,d,q,u,h2,h0,hd,hq,rfl,rfl⟩ := divq_inv (ge := ge) (f := f) hx
    refine ⟨nextinstr_nf (Pregmap.set (.IR .RDX) (.Vlong u) (Pregmap.set (.IR .RAX) (.Vlong q) (wipe rs))),?_,
      fun r hr => ?_,fun _ c => by cases c <;> rfl⟩
    · change exec_instr ge f (.Pdivq r₀) (wipe rs) _ = _
      unfold exec_instr
      dsimp only
      rw [show wipe rs (.IR .RDX) = _ from h2, show wipe rs (.IR .RAX) = _ from h0, show wipe rs (.IR _) = _ from hd]
      dsimp only
      split
      · next hq' => cases hq.symm.trans hq'; rfl
      · next hq' => cases hq.symm.trans hq'
    · cases r <;> first | rfl | exact (hr _ rfl).elim
  case Pidivl r₀ =>
    obtain ⟨h,l,d,q,u,h2,h0,hd,hq,rfl,rfl⟩ := idivl_inv (ge := ge) (f := f) hx
    refine ⟨nextinstr_nf (Pregmap.set (.IR .RDX) (.Vint u) (Pregmap.set (.IR .RAX) (.Vint q) (wipe rs))),?_,
      fun r hr => ?_,fun _ c => by cases c <;> rfl⟩
    · change exec_instr ge f (.Pidivl r₀) (wipe rs) _ = _
      unfold exec_instr
      dsimp only
      rw [show wipe rs (.IR .RDX) = _ from h2, show wipe rs (.IR .RAX) = _ from h0, show wipe rs (.IR _) = _ from hd]
      dsimp only
      split
      · next hq' => cases hq.symm.trans hq'; rfl
      · next hq' => cases hq.symm.trans hq'
    · cases r <;> first | rfl | exact (hr _ rfl).elim
  case Pidivq r₀ =>
    obtain ⟨h,l,d,q,u,h2,h0,hd,hq,rfl,rfl⟩ := idivq_inv (ge := ge) (f := f) hx
    refine ⟨nextinstr_nf (Pregmap.set (.IR .RDX) (.Vlong u) (Pregmap.set (.IR .RAX) (.Vlong q) (wipe rs))),?_,
      fun r hr => ?_,fun _ c => by cases c <;> rfl⟩
    · change exec_instr ge f (.Pidivq r₀) (wipe rs) _ = _
      unfold exec_instr
      dsimp only
      rw [show wipe rs (.IR .RDX) = _ from h2, show wipe rs (.IR .RAX) = _ from h0, show wipe rs (.IR _) = _ from hd]
      dsimp only
      split
      · next hq' => cases hq.symm.trans hq'; rfl
      · next hq' => cases hq.symm.trans hq'
    · cases r <;> first | rfl | exact (hr _ rfl).elim
  case Pcomisd_ff a b =>
    cases hx
    have := floats_alike (x := rs (.FR a)) (y := rs (.FR b)) (wipe_alike rs).symm
    exact ⟨_,rfl,this.1,fun _ => this.2⟩
  case Pcomiss_ff a b =>
    cases hx
    have := floats32_alike (x := rs (.FR a)) (y := rs (.FR b)) (wipe_alike rs).symm
    exact ⟨_,rfl,this.1,fun _ => this.2⟩
  all_goals first
    | (cases low; done)
    | (cases blind; done)
    | (cases hx
       refine ⟨_,rfl,fun r hr => ?_,?_⟩
       · cases r <;> first | rfl | exact (hr _ rfl).elim
       · first | (intro e; cases e; done) | (intro _ c; cases c <;> rfl))

/-- An instruction which leaves flags of its own. -/
theorem wiped_clear {ge f i ops rs m rs' m'} (low : lower i = some ops) (blind : consults i = false)
    (clear : retains i = false) (hx : exec ge f i rs m = .Next rs' m') : exec ge f i (wipe rs) m = .Next rs' m' := by
  obtain ⟨rs₁,h,ha,hc⟩ := wiped_exec low blind hx
  rw [h]
  congr 1
  funext r
  cases r with
  | CR c => exact hc clear c
  | _ => exact ha _ nofun

end LCC.Binary.Calls
