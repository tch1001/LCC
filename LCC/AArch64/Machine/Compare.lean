/- Comparisons, conditional selection and instructions without machine code. -/
import LCC.AArch64.Machine.Operands

namespace LCC.AArch64.Machine
open Asm

variable {A : Place} {zones : Zones} {rs rs' : Regset} {m : Mem} {s : MState} {e : Env}
  {l : List Inst} {rel : Relocation} {ge : Genv} {f : Function} {i : Instruction} {v₁ v₂ : Val} {w₁ w₂ : BitVec 64}

/-! ## Flags -/

theorem Regs.setFlags {fl : Flags} (h : Regs A rs s) (keep : ∀ r, (∀ c, r ≠ .CR c) → rs' r = rs r) (hf : Match rs' fl) :
    Regs A rs' { s with flags := fl } := by
  constructor
  · intro r; rw [keep _ (by simp)]; exact h.x r
  · intro r; rw [keep _ (by simp)]; exact h.d r
  · rw [keep _ (by simp)]; exact h.sp
  · exact hf

theorem Sim.flags {x : Inst} {fl : Flags} (st : Start A zones rs m s) (hl : l = [x]) (size : Expand.byteSize i = 4)
    (he : exec x s = some { s.next with flags := fl }) (keep : ∀ r, (∀ c, r ≠ .CR c) → rs' r = rs r) (hf : Match rs' fl)
    (hc : testsBits i = false → Bit (rs' (.CR .CC)) fl.c) (quiet : touches x s = [] := by rfl) :
    Sim A zones i l rs s (.Next (nextinstr rs') m) := by
  intro rs'' m' eq
  cases eq
  subst hl
  refine ⟨_, .one he (.quiet quiet), ⟨(st.regs.setFlags keep hf).next, st.mem, st.layout⟩, ?_, ?_, fun a _ => rfl, ?_, ?_⟩
  · simp only [nextinstr, Asm.set, if_true]
    rw [keep _ (by simp)]
  · rw [size]; rfl
  · intro h _
    simpa [nextinstr, Asm.set] using hc h
  · intro _ b o h
    refine ⟨o, ?_⟩
    rw [← keep _ (by simp)]
    simpa [nextinstr, Asm.set] using h

theorem compare_long_keeps (rs : Regset) (v₁ v₂ : Val) (m : Mem) (r : Preg) (h : ∀ c, r ≠ .CR c) :
    compare_long rs v₁ v₂ m r = rs r := by
  cases r <;> first | rfl | exact absurd rfl (h _)

theorem compare_int_keeps (rs : Regset) (v₁ v₂ : Val) (m : Mem) (r : Preg) (h : ∀ c, r ≠ .CR c) :
    compare_int rs v₁ v₂ m r = rs r := by
  cases r <;> first | rfl | exact absurd rfl (h _)

theorem Sim.cmp_long {x : Inst} (st : Start A zones rs m s) (hl : l = [x]) (size : Expand.byteSize i = 4)
    (h₁ : Rep A v₁ w₁) (h₂ : Rep A v₂ w₂) (he : exec x s = some { s.next with flags := difference w₁ w₂ })
    (quiet : touches x s = [] := by rfl) :
    Sim A zones i l rs s (.Next (nextinstr (compare_long rs v₁ v₂ m)) m) :=
  have := h₁.compare rs st.layout h₂
  .flags st hl size he (compare_long_keeps _ _ _ _) this.1 (fun _ => this.2) quiet

theorem Sim.cmp_int {x : Inst} (st : Start A zones rs m s) (hl : l = [x]) (size : Expand.byteSize i = 4)
    (h₁ : Low v₁ w₁) (h₂ : Low v₂ w₂)
    (he : exec x s = some { s.next with flags := difference (w₁.setWidth 32) (w₂.setWidth 32) })
    (quiet : touches x s = [] := by rfl) :
    Sim A zones i l rs s (.Next (nextinstr (compare_int rs v₁ v₂ m)) m) :=
  have := h₁.compare (m := m) rs h₂
  .flags st hl size he (compare_int_keeps _ _ _ _) this.1 (fun _ => this.2) quiet

theorem exec_cmpReg {sf : Bool} {type : BitVec 2} {k : BitVec 6} {a n : Reg} {w : BitVec 64} (ht : type ≠ 3)
    (h : shiftReg sf type k (s.r a) = some w) :
    exec (.addReg sf true true type a k n 31) s = some { s.next with flags := (addSub sf true (s.r n) w).2 } := by
  simp only [exec, ht, if_false, h, if_true]; rfl

theorem sim_cmpimm {sz : Isize} {r : Ireg} {n : Int} (st : Start A zones rs m s)
    (h : lower e s.pc (.Pcmpimm sz r n) = some l) :
    Sim A zones (.Pcmpimm sz r n) l rs s (Expanded.exec rel ge f (.Pcmpimm sz r n) rs m) := by
  obtain ⟨x, hx, rfl⟩ := one_some h
  obtain ⟨shift, imm, rfl, hk⟩ := addImmediate_some hx
  cases sz
  · refine .cmp_int st rfl rfl (st.regs.ir r).low (Low.constant n) ?_
    simp only [exec, hk, wide, addSub_int, if_true, rsp_xr, r_xr]; rfl
  · refine .cmp_long st rfl rfl (st.regs.ir r) (Rep.constant_long n) ?_
    simp only [exec, hk, wide, addSub_long, if_true, rsp_xr, r_xr]; rfl

theorem sim_cmp {sz : Isize} {r₁ : Ireg0} {r₂ : Ireg} {sh : ShiftOp} (st : Start A zones rs m s)
    (h : lower e s.pc (.Pcmp sz r₁ r₂ sh) = some l) :
    Sim A zones (.Pcmp sz r₁ r₂ sh) l rs s (Expanded.exec rel ge f (.Pcmp sz r₁ r₂ sh) rs m) := by
  obtain ⟨x, hx, rfl⟩ := one_some h
  obtain ⟨type, k, hs, ht, rfl⟩ := shiftedSum_some hx
  cases sz
  · obtain ⟨w, hw, hv⟩ := (st.regs.ir r₂).low.shift_int hs
    refine .cmp_int st rfl rfl (st.regs.ir0w r₁).low hv ?_
    rw [wide, exec_cmpReg ht hw, addSub_int]
  · obtain ⟨w, hw, hv⟩ := (st.regs.ir r₂).shift_long hs
    refine .cmp_long st rfl rfl (st.regs.ir0x r₁) hv ?_
    rw [wide, exec_cmpReg ht hw, addSub_long]

theorem sim_cmpext {r₁ r₂ : Ireg} {x : ExtendOp} (st : Start A zones rs m s)
    (h : lower e s.pc (.Pcmpext r₁ r₂ x) = some l) :
    Sim A zones (.Pcmpext r₁ r₂ x) l rs s (Expanded.exec rel ge f (.Pcmpext r₁ r₂ x) rs m) := by
  obtain ⟨i, hx, rfl⟩ := one_some h
  obtain ⟨option, k, hs, rfl⟩ := extended_some hx
  obtain ⟨hk, hv⟩ := (st.regs.ir r₂).extend hs
  refine .cmp_long st rfl rfl (st.regs.ir r₁) hv ?_
  simp only [exec, show ¬4 < k.toNat by omega, if_false, if_true, addSub_long, rsp_xr, r_xr]; rfl

/-! ## Comparison by addition -/

theorem immediate_small {shift : Bool} {imm : BitVec 12} {k : BitVec 64}
    (h : imm.setWidth 64 <<< (if shift then 12 else 0) = k) : k.toNat < 2 ^ 24 := by
  subst h
  have := imm.isLt
  cases shift <;> simp only [if_true, if_false, Bool.false_eq_true, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth,
    Nat.shiftLeft_eq] <;> omega

theorem addition_long (a k : BitVec 64) (pos : k ≠ 0) (small : k.toNat < 2 ^ 24) :
    (addSub true false a k).2 = difference a (-k) := by
  have : 0 < k.toNat := Nat.pos_of_ne_zero fun h => pos (BitVec.eq_of_toNat_eq h)
  simp only [addSub, if_true, Bool.false_eq_true, if_false]
  rw [addition_flags (n := 63) a k this (by omega)]

theorem addition_int (a k : BitVec 64) (pos : k ≠ 0) (small : k.toNat < 2 ^ 24) :
    (addSub false false a k).2 = difference (a.setWidth 32) (-(k.setWidth 32)) := by
  have : 0 < k.toNat := Nat.pos_of_ne_zero fun h => pos (BitVec.eq_of_toNat_eq h)
  simp only [addSub, Bool.false_eq_true, if_false]
  rw [addition_flags (n := 31) _ _ (by rw [BitVec.toNat_setWidth]; omega) (by rw [BitVec.toNat_setWidth]; omega)]

theorem sim_cmnimm {sz : Isize} {r : Ireg} {n : Int} (st : Start A zones rs m s)
    (h : lower e s.pc (.Pcmnimm sz r n) = some l) :
    Sim A zones (.Pcmnimm sz r n) l rs s (Expanded.exec rel ge f (.Pcmnimm sz r n) rs m) := by
  have h : (if constant sz n = 0 then none
    else one (addImmediate (wide sz) false true (constant sz n) (xr r) 31)) = some l := h
  split at h
  · contradiction
  rename_i nz
  obtain ⟨x, hx, rfl⟩ := one_some h
  obtain ⟨shift, imm, rfl, hk⟩ := addImmediate_some hx
  have small := immediate_small hk
  cases sz
  · refine .cmp_int st rfl rfl (st.regs.ir r).low (w₂ := (-(I32.repr n)).setWidth 64) (fun _ e => ?_) ?_
    · cases e; exact low_low _
    · have : (constant .W n).setWidth 32 = I32.repr n := low_low _
      simp only [exec, hk, wide, addition_int _ _ nz small, if_true, rsp_xr, r_xr, low_low, this]; rfl
  · refine .cmp_long st rfl rfl (st.regs.ir r) (w₂ := -(I64.repr n)) rfl ?_
    simp only [exec, hk, wide, addition_long _ _ nz small, if_true, rsp_xr, r_xr]; rfl

/-! ## Bit tests -/

theorem Sim.tst_long {x : Inst} (st : Start A zones rs m s) (hl : l = [x]) (size : Expand.byteSize i = 4)
    (hi : testsBits i = true) (h₁ : Rep A v₁ w₁) (he : exec x s = some { s.next with flags := logicFlags true w₁ })
    (quiet : touches x s = [] := by rfl) :
    Sim A zones i l rs s (.Next (nextinstr (compare_long rs v₁ (.Vlong I64.zero) m)) m) := by
  have := (h₁.compare rs st.layout (Rep.long (A := A) 0)).1
  rw [show difference w₁ 0 = _ from compare_zero (n := 63) w₁] at this
  exact .flags st hl size he (compare_long_keeps _ _ _ _) ⟨this.n, this.z, this.v⟩ (fun h => by rw [hi] at h; contradiction) quiet

theorem Sim.tst_int {x : Inst} (st : Start A zones rs m s) (hl : l = [x]) (size : Expand.byteSize i = 4)
    (hi : testsBits i = true) (h₁ : Low v₁ w₁) (he : exec x s = some { s.next with flags := logicFlags false w₁ })
    (quiet : touches x s = [] := by rfl) :
    Sim A zones i l rs s (.Next (nextinstr (compare_int rs v₁ (.Vint I32.zero) m)) m) := by
  have := (h₁.compare (m := m) rs (v₂ := .Vint 0) (w₂ := 0) (fun _ e => by cases e; rfl)).1
  rw [show (0 : BitVec 64).setWidth 32 = 0#(31 + 1) from rfl, compare_zero (n := 31) (w₁.setWidth 32)] at this
  exact .flags st hl size he (compare_int_keeps _ _ _ _) ⟨this.n, this.z, this.v⟩ (fun h => by rw [hi] at h; contradiction) quiet

theorem sim_tstimm {sz : Isize} {r : Ireg} {n : Int} (st : Start A zones rs m s)
    (h : lower e s.pc (.Ptstimm sz r n) = some l) :
    Sim A zones (.Ptstimm sz r n) l rs s (Expanded.exec rel ge f (.Ptstimm sz r n) rs m) := by
  obtain ⟨x, hx, rfl⟩ := one_some h
  obtain ⟨N, immr, imms, rfl, hk⟩ := logicImmediate_some hx
  cases sz
  · refine .tst_int st rfl rfl rfl (Rep.and (A := A) (st.regs.ir r).low (Low.constant n)).low ?_
    simp only [wide] at hk
    simp only [exec, wide, hk, if_true]; rfl
  · refine .tst_long st rfl rfl rfl ((st.regs.ir r).andl (Rep.constant_long n)) ?_
    simp only [wide] at hk
    simp only [exec, wide, hk, if_true]; rfl

theorem sim_tst {sz : Isize} {r₁ : Ireg0} {r₂ : Ireg} {sh : ShiftOp} (st : Start A zones rs m s)
    (h : lower e s.pc (.Ptst sz r₁ r₂ sh) = some l) :
    Sim A zones (.Ptst sz r₁ r₂ sh) l rs s (Expanded.exec rel ge f (.Ptst sz r₁ r₂ sh) rs m) := by
  obtain ⟨x, hx, rfl⟩ := one_some h
  obtain ⟨type, k, hs, rfl⟩ := shifted_some hx
  cases sz
  · obtain ⟨w, hw, hv⟩ := (st.regs.ir r₂).low.shift_int hs
    refine .tst_int st rfl rfl rfl (Rep.and (A := A) (st.regs.ir0w r₁).low hv).low ?_
    simp only [exec, wide, hw, if_true]; rfl
  · obtain ⟨w, hw, hv⟩ := (st.regs.ir r₂).shift_long hs
    refine .tst_long st rfl rfl rfl ((st.regs.ir0x r₁).andl hv) ?_
    simp only [exec, wide, hw, if_true]; rfl

/-! ## Selection by a condition -/

/-- The condition that an instruction reads. -/
def conditionOf : Instruction → Option Testcond
  | .Pbc c _ | .Pcsel _ _ _ c | .Pcset _ c | .Pfsel _ _ _ c => some c
  | _ => none

/-- What is known of the carry flag before `i`. -/
def CarryOk (rs : Regset) (s : MState) (i : Instruction) : Prop :=
  (conditionOf i).any readsCarry = true → Bit (rs (.CR .CC)) s.flags.c

theorem Rep.select {c : Testcond} (st : Regs A rs s) (hc : readsCarry c = true → Bit (rs (.CR .CC)) s.flags.c)
    (h₁ : Rep A v₁ w₁) (h₂ : Rep A v₂ w₂) :
    Rep A (select c rs v₁ v₂) (if holds (condition c) s.flags then w₁ else w₂) := by
  unfold Asm.select
  split
  · rw [st.flags.cond hc (by assumption)]; exact h₁
  · rw [st.flags.cond hc (by assumption)]; exact h₂
  · trivial

theorem sim_csel {rd r₁ r₂ : Ireg} {c : Testcond} (st : Start A zones rs m s) (hc : CarryOk rs s (.Pcsel rd r₁ r₂ c))
    (h : lower e s.pc (.Pcsel rd r₁ r₂ c) = some l) :
    Sim A zones (.Pcsel rd r₁ r₂ c) l rs s (Expanded.exec rel ge f (.Pcsel rd r₁ r₂ c) rs m) :=
  .x st rd (Option.some.inj h).symm rfl (.select st.regs hc (st.regs.ir r₁) (st.regs.ir r₂)) rfl (fun _ => rfl)

theorem holds_not (c : Testcond) (f : Flags) : holds (condition c ^^^ 1) f = !holds (condition c) f := by
  obtain ⟨n, z, k, v⟩ := f
  cases c <;> cases n <;> cases z <;> cases k <;> cases v <;> rfl

theorem sim_cset {rd : Ireg} {c : Testcond} (st : Start A zones rs m s) (hc : CarryOk rs s (.Pcset rd c))
    (h : lower e s.pc (.Pcset rd c) = some l) :
    Sim A zones (.Pcset rd c) l rs s (Expanded.exec rel ge f (.Pcset rd c) rs m) := by
  refine .x (w := if holds (condition c ^^^ 1) s.flags then 0 else 1) st rd (Option.some.inj h).symm rfl ?_ ?_ (fun _ => rfl)
  · rw [holds_not]
    cases hb : eval_testcond c rs with
    | none => trivial
    | some b =>
      rw [st.regs.flags.cond hc hb]
      cases b <;> rfl
  · simp only [exec, if_true, r_zero]
    rfl

/-! ## Instructions without machine code -/

/-- A relabelling of the registers that the machine does not see. -/
theorem Sim.silent (st : Start A zones rs m s) (hl : l = []) (size : Expand.byteSize i = 0) (regs : Regs A rs' s)
    (pc : rs' .PC = Val.offset_ptr (rs .PC) POfs.one) (hc : rs' (.CR .CC) = rs (.CR .CC)) (sp : rs' .SP = rs .SP)
    (hs : setsFlags i = false) : Sim A zones i l rs s (.Next rs' m) := by
  intro rs'' m' eq
  cases eq
  subst hl
  refine ⟨s, .done s, ⟨regs, st.mem, st.layout⟩, pc, by rw [size]; simp, fun _ _ => rfl, ?_, ?_⟩
  · intro _ h
    rw [hs] at h
    rw [hc]
    simpa using h
  · intro _ b o h
    exact ⟨o, by rw [← sp, h]⟩

theorem Regs.nextinstr (h : Regs A rs s) : Regs A (nextinstr rs) s :=
  h.congr (fun r hr _ => by simp [Asm.nextinstr, Asm.set, hr]) rfl rfl rfl rfl

theorem Sim.skip (st : Start A zones rs m s) (hl : l = []) (size : Expand.byteSize i = 0) (hs : setsFlags i = false) :
    Sim A zones i l rs s (.Next (Asm.nextinstr rs) m) :=
  .silent st hl size st.regs.nextinstr (by simp [Asm.nextinstr, Asm.set]) (by simp [Asm.nextinstr, Asm.set])
    (by simp [Asm.nextinstr, Asm.set]) hs

theorem sim_label {lbl : Label} (st : Start A zones rs m s) (h : lower e s.pc (.Plabel lbl) = some l) :
    Sim A zones (.Plabel lbl) l rs s (Expanded.exec rel ge f (.Plabel lbl) rs m) :=
  .skip st (Option.some.inj h).symm rfl rfl

theorem sim_cfi_adjust {n : Int32} (st : Start A zones rs m s) (h : lower e s.pc (.Pcfi_adjust n) = some l) :
    Sim A zones (.Pcfi_adjust n) l rs s (Expanded.exec rel ge f (.Pcfi_adjust n) rs m) :=
  .skip st (Option.some.inj h).symm rfl rfl

theorem sim_cfi_rel_offset {n : Int32} (st : Start A zones rs m s) (h : lower e s.pc (.Pcfi_rel_offset n) = some l) :
    Sim A zones (.Pcfi_rel_offset n) l rs s (Expanded.exec rel ge f (.Pcfi_rel_offset n) rs m) :=
  .skip st (Option.some.inj h).symm rfl rfl

theorem sim_cvtx2w {rd : Ireg} (st : Start A zones rs m s) (h : lower e s.pc (.Pcvtx2w rd) = some l) :
    Sim A zones (.Pcvtx2w rd) l rs s (Expanded.exec rel ge f (.Pcvtx2w rd) rs m) := by
  refine .silent st (Option.some.inj h).symm rfl ?_ (by simp [write, nextinstr, Asm.set]) (by simp [write, nextinstr, Asm.set])
    (by simp [write, nextinstr, Asm.set]) rfl
  have := st.regs.setX rd (st.regs.x rd).loword
  rw [show upd s.x (xr rd) (s.x (xr rd)) = s.x from funext fun n => by simp only [upd]; split <;> simp_all] at this
  exact this.nextinstr

theorem sim_nop (st : Start A zones rs m s) (h : lower e s.pc .Pnop = some l) :
    Sim A zones .Pnop l rs s (Expanded.exec rel ge f .Pnop rs m) := by
  intro rs' m' eq
  cases eq
  cases Option.some.inj h
  refine ⟨_, .one rfl (.quiet rfl), ⟨st.regs.next, st.mem, st.layout⟩, by simp [nextinstr, Asm.set], rfl, fun a _ => rfl, ?_, ?_⟩
  · intro _ h
    simpa [nextinstr, Asm.set, setsFlags, MState.next] using h
  · intro _ b o h
    exact ⟨o, by simpa [nextinstr, Asm.set] using h⟩

end LCC.AArch64.Machine
