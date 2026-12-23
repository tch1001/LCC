/- Integer instructions with two or three register operands. -/
import LCC.AArch64.Machine.Integer

namespace LCC.AArch64.Machine
open Asm

variable {A : Place} {fixed : Address → Prop} {rs : Regset} {m : Mem} {s : MState} {e : Env} {pc : Address}
  {l : List Inst} {rel : Relocation} {ge : Genv} {f : Function}

/-! ## Shifted operands -/

theorem exec_addReg {sf sub : Bool} {type : BitVec 2} {k : BitVec 6} {a n d : Reg} {w : BitVec 64} (ht : type ≠ 3)
    (h : shiftReg sf type k (s.r a) = some w) :
    exec (.addReg sf sub false type a k n d) s = some (s.setR d (addSub sf sub (s.r n) w).1).next := by
  simp only [exec, ht, if_false, h, Bool.false_eq_true]; rfl

theorem exec_logicReg {sf invert : Bool} {op : Logic} {type : BitVec 2} {k : BitVec 6} {a n d : Reg} {w : BitVec 64}
    (hop : op ≠ .ands) (h : shiftReg sf type k (s.r a) = some w) :
    exec (.logicReg sf op type invert a k n d) s =
      some (s.setR d (sized sf (logic op) (s.r n) (if invert then ~~~w else w))).next := by
  simp only [exec, hop, if_false, h]; rfl

theorem sim_add {sz : Isize} {rd : Ireg} {r₁ : Ireg0} {r₂ : Ireg} {sh : ShiftOp} (st : Start A fixed rs m s)
    (h : lower e s.pc (.Padd sz rd r₁ r₂ sh) = some l) :
    Sim A fixed (.Padd sz rd r₁ r₂ sh) l rs s (Expanded.exec rel ge f (.Padd sz rd r₁ r₂ sh) rs m) := by
  obtain ⟨x, hx, rfl⟩ := one_some h
  obtain ⟨type, k, hs, ht, rfl⟩ := shiftedSum_some hx
  cases sz
  · obtain ⟨w, hw, hv⟩ := (st.regs.ir r₂).low.shift_int hs
    exact .x st rd rfl rfl (.addSub_add (st.regs.ir0w r₁).low hv) (exec_addReg ht hw) (fun _ => rfl)
  · obtain ⟨w, hw, hv⟩ := (st.regs.ir r₂).shift_long hs
    exact .x st rd rfl rfl (.addSub_addl (st.regs.ir0x r₁) hv) (exec_addReg ht hw) (fun _ => rfl)

theorem sim_sub {sz : Isize} {rd : Ireg} {r₁ : Ireg0} {r₂ : Ireg} {sh : ShiftOp} (st : Start A fixed rs m s)
    (h : lower e s.pc (.Psub sz rd r₁ r₂ sh) = some l) :
    Sim A fixed (.Psub sz rd r₁ r₂ sh) l rs s (Expanded.exec rel ge f (.Psub sz rd r₁ r₂ sh) rs m) := by
  obtain ⟨x, hx, rfl⟩ := one_some h
  obtain ⟨type, k, hs, ht, rfl⟩ := shiftedSum_some hx
  cases sz
  · obtain ⟨w, hw, hv⟩ := (st.regs.ir r₂).low.shift_int hs
    exact .x st rd rfl rfl (.addSub_sub (st.regs.ir0w r₁).low hv) (exec_addReg ht hw) (fun _ => rfl)
  · obtain ⟨w, hw, hv⟩ := (st.regs.ir r₂).shift_long hs
    exact .x st rd rfl rfl (.addSub_subl (st.regs.ir0x r₁) hv) (exec_addReg ht hw) (fun _ => rfl)

theorem sim_and {sz : Isize} {rd : Ireg} {r₁ : Ireg0} {r₂ : Ireg} {sh : ShiftOp} (st : Start A fixed rs m s)
    (h : lower e s.pc (.Pand sz rd r₁ r₂ sh) = some l) :
    Sim A fixed (.Pand sz rd r₁ r₂ sh) l rs s (Expanded.exec rel ge f (.Pand sz rd r₁ r₂ sh) rs m) := by
  obtain ⟨x, hx, rfl⟩ := one_some h
  obtain ⟨type, k, hs, rfl⟩ := shifted_some hx
  cases sz
  · obtain ⟨w, hw, hv⟩ := (st.regs.ir r₂).low.shift_int hs
    exact .x st rd rfl rfl (.and (st.regs.ir0w r₁).low hv) (exec_logicReg (by decide) hw) (fun _ => rfl)
  · obtain ⟨w, hw, hv⟩ := (st.regs.ir r₂).shift_long hs
    exact .x st rd rfl rfl ((st.regs.ir0x r₁).andl hv) (exec_logicReg (by decide) hw) (fun _ => rfl)

theorem sim_eor {sz : Isize} {rd : Ireg} {r₁ : Ireg0} {r₂ : Ireg} {sh : ShiftOp} (st : Start A fixed rs m s)
    (h : lower e s.pc (.Peor sz rd r₁ r₂ sh) = some l) :
    Sim A fixed (.Peor sz rd r₁ r₂ sh) l rs s (Expanded.exec rel ge f (.Peor sz rd r₁ r₂ sh) rs m) := by
  obtain ⟨x, hx, rfl⟩ := one_some h
  obtain ⟨type, k, hs, rfl⟩ := shifted_some hx
  cases sz
  · obtain ⟨w, hw, hv⟩ := (st.regs.ir r₂).low.shift_int hs
    exact .x st rd rfl rfl (.xor (st.regs.ir0w r₁).low hv) (exec_logicReg (by decide) hw) (fun _ => rfl)
  · obtain ⟨w, hw, hv⟩ := (st.regs.ir r₂).shift_long hs
    exact .x st rd rfl rfl ((st.regs.ir0x r₁).xorl hv) (exec_logicReg (by decide) hw) (fun _ => rfl)

theorem sim_orr {sz : Isize} {rd : Ireg} {r₁ : Ireg0} {r₂ : Ireg} {sh : ShiftOp} (st : Start A fixed rs m s)
    (h : lower e s.pc (.Porr sz rd r₁ r₂ sh) = some l) :
    Sim A fixed (.Porr sz rd r₁ r₂ sh) l rs s (Expanded.exec rel ge f (.Porr sz rd r₁ r₂ sh) rs m) := by
  obtain ⟨x, hx, rfl⟩ := one_some h
  obtain ⟨type, k, hs, rfl⟩ := shifted_some hx
  cases sz
  · obtain ⟨w, hw, hv⟩ := (st.regs.ir r₂).low.shift_int hs
    exact .x st rd rfl rfl (.or (st.regs.ir0w r₁).low hv) (exec_logicReg (by decide) hw) (fun _ => rfl)
  · obtain ⟨w, hw, hv⟩ := (st.regs.ir r₂).shift_long hs
    exact .x st rd rfl rfl ((st.regs.ir0x r₁).orl hv) (exec_logicReg (by decide) hw) (fun _ => rfl)

theorem sim_bic {sz : Isize} {rd : Ireg} {r₁ : Ireg0} {r₂ : Ireg} {sh : ShiftOp} (st : Start A fixed rs m s)
    (h : lower e s.pc (.Pbic sz rd r₁ r₂ sh) = some l) :
    Sim A fixed (.Pbic sz rd r₁ r₂ sh) l rs s (Expanded.exec rel ge f (.Pbic sz rd r₁ r₂ sh) rs m) := by
  obtain ⟨x, hx, rfl⟩ := one_some h
  obtain ⟨type, k, hs, rfl⟩ := shifted_some hx
  cases sz
  · obtain ⟨w, hw, hv⟩ := (st.regs.ir r₂).low.shift_int hs
    exact .x st rd rfl rfl (.and (st.regs.ir0w r₁).low hv.notint) (exec_logicReg (by decide) hw) (fun _ => rfl)
  · obtain ⟨w, hw, hv⟩ := (st.regs.ir r₂).shift_long hs
    exact .x st rd rfl rfl ((st.regs.ir0x r₁).andl hv.notl) (exec_logicReg (by decide) hw) (fun _ => rfl)

theorem sim_eon {sz : Isize} {rd : Ireg} {r₁ : Ireg0} {r₂ : Ireg} {sh : ShiftOp} (st : Start A fixed rs m s)
    (h : lower e s.pc (.Peon sz rd r₁ r₂ sh) = some l) :
    Sim A fixed (.Peon sz rd r₁ r₂ sh) l rs s (Expanded.exec rel ge f (.Peon sz rd r₁ r₂ sh) rs m) := by
  obtain ⟨x, hx, rfl⟩ := one_some h
  obtain ⟨type, k, hs, rfl⟩ := shifted_some hx
  cases sz
  · obtain ⟨w, hw, hv⟩ := (st.regs.ir r₂).low.shift_int hs
    exact .x st rd rfl rfl (.xor (st.regs.ir0w r₁).low hv.notint) (exec_logicReg (by decide) hw) (fun _ => rfl)
  · obtain ⟨w, hw, hv⟩ := (st.regs.ir r₂).shift_long hs
    exact .x st rd rfl rfl ((st.regs.ir0x r₁).xorl hv.notl) (exec_logicReg (by decide) hw) (fun _ => rfl)

theorem sim_orn {sz : Isize} {rd : Ireg} {r₁ : Ireg0} {r₂ : Ireg} {sh : ShiftOp} (st : Start A fixed rs m s)
    (h : lower e s.pc (.Porn sz rd r₁ r₂ sh) = some l) :
    Sim A fixed (.Porn sz rd r₁ r₂ sh) l rs s (Expanded.exec rel ge f (.Porn sz rd r₁ r₂ sh) rs m) := by
  obtain ⟨x, hx, rfl⟩ := one_some h
  obtain ⟨type, k, hs, rfl⟩ := shifted_some hx
  cases sz
  · obtain ⟨w, hw, hv⟩ := (st.regs.ir r₂).low.shift_int hs
    exact .x st rd rfl rfl (.or (st.regs.ir0w r₁).low hv.notint) (exec_logicReg (by decide) hw) (fun _ => rfl)
  · obtain ⟨w, hw, hv⟩ := (st.regs.ir r₂).shift_long hs
    exact .x st rd rfl rfl ((st.regs.ir0x r₁).orl hv.notl) (exec_logicReg (by decide) hw) (fun _ => rfl)

/-! ## Extended operands -/

theorem exec_addExt {sub : Bool} {option k : BitVec 3} {a n d : Reg} (hk : k.toNat ≤ 4) :
    exec (.addExt true sub false a option k n d) s =
      some (s.setRsp d (addSub true sub (s.rsp n) (extendReg option k.toNat (s.r a))).1).next := by
  simp only [exec, show ¬4 < k.toNat by omega, if_false, Bool.false_eq_true]

/-- An extended operand is a number, not a pointer. -/
theorem extend_number (v : Val) (x : ExtendOp) :
    Asm.eval_extend v x = .Vundef ∨ ∃ n, Asm.eval_extend v x = .Vlong n := by
  have shll : ∀ (u : Val) (n : Int32), Val.shll u (.Vint n) = .Vundef ∨ ∃ k, Val.shll u (.Vint n) = .Vlong k := by
    intro u n
    cases u <;> try exact .inl rfl
    simp only [Val.shll]
    split
    · exact .inr ⟨_, rfl⟩
    · exact .inl rfl
  cases x <;> exact shll _ _

theorem sim_addext {rd r₁ : Iregsp} {r₂ : Ireg} {x : ExtendOp} (st : Start A fixed rs m s)
    (h : lower e s.pc (.Paddext rd r₁ r₂ x) = some l) :
    Sim A fixed (.Paddext rd r₁ r₂ x) l rs s (Expanded.exec rel ge f (.Paddext rd r₁ r₂ x) rs m) := by
  obtain ⟨i, hx, rfl⟩ := one_some h
  obtain ⟨option, k, hs, rfl⟩ := extended_some hx
  obtain ⟨hk, hv⟩ := (st.regs.ir r₂).extend hs
  refine .xsp st rd rfl rfl (.addSub_addl (st.regs.irsp r₁) hv) (exec_addExt hk) (fun _ => rfl) fun k h b o e => ?_
  subst h
  rcases extend_number (rs (.IR r₂)) x with hn | ⟨n, hn⟩ <;> rw [hn] at e
  · cases hr : rs (preg_of_iregsp r₁) <;> rw [hr] at e <;> cases e
  · exact stack_sum r₁ (eq_of_beq k) e (.inl rfl)

theorem sim_subext {rd r₁ : Iregsp} {r₂ : Ireg} {x : ExtendOp} (st : Start A fixed rs m s)
    (h : lower e s.pc (.Psubext rd r₁ r₂ x) = some l) :
    Sim A fixed (.Psubext rd r₁ r₂ x) l rs s (Expanded.exec rel ge f (.Psubext rd r₁ r₂ x) rs m) := by
  obtain ⟨i, hx, rfl⟩ := one_some h
  obtain ⟨option, k, hs, rfl⟩ := extended_some hx
  obtain ⟨hk, hv⟩ := (st.regs.ir r₂).extend hs
  refine .xsp st rd rfl rfl (.addSub_subl (st.regs.irsp r₁) hv) (exec_addExt hk) (fun _ => rfl) fun k h b o e => ?_
  subst h
  rcases extend_number (rs (.IR r₂)) x with hn | ⟨n, hn⟩ <;> rw [hn] at e
  · cases hr : rs (preg_of_iregsp r₁) <;> rw [hr] at e <;> cases e
  · exact stack_sum r₁ (eq_of_beq k) e (.inr rfl)

/-! ## Shifts, division and multiplication -/

theorem sim_asrv {sz : Isize} {rd r₁ r₂ : Ireg} (st : Start A fixed rs m s)
    (h : lower e s.pc (.Pasrv sz rd r₁ r₂) = some l) :
    Sim A fixed (.Pasrv sz rd r₁ r₂) l rs s (Expanded.exec rel ge f (.Pasrv sz rd r₁ r₂) rs m) := by
  cases sz
  · exact .x st rd (Option.some.inj h).symm rfl (.asrv_int (st.regs.ir r₁).low (st.regs.ir r₂).low) rfl (fun _ => rfl)
  · exact .x st rd (Option.some.inj h).symm rfl ((st.regs.ir r₁).asrv (st.regs.ir r₂)) rfl (fun _ => rfl)

theorem sim_lslv {sz : Isize} {rd r₁ r₂ : Ireg} (st : Start A fixed rs m s)
    (h : lower e s.pc (.Plslv sz rd r₁ r₂) = some l) :
    Sim A fixed (.Plslv sz rd r₁ r₂) l rs s (Expanded.exec rel ge f (.Plslv sz rd r₁ r₂) rs m) := by
  cases sz
  · exact .x st rd (Option.some.inj h).symm rfl (.lslv_int (st.regs.ir r₁).low (st.regs.ir r₂).low) rfl (fun _ => rfl)
  · exact .x st rd (Option.some.inj h).symm rfl ((st.regs.ir r₁).lslv (st.regs.ir r₂)) rfl (fun _ => rfl)

theorem sim_lsrv {sz : Isize} {rd r₁ r₂ : Ireg} (st : Start A fixed rs m s)
    (h : lower e s.pc (.Plsrv sz rd r₁ r₂) = some l) :
    Sim A fixed (.Plsrv sz rd r₁ r₂) l rs s (Expanded.exec rel ge f (.Plsrv sz rd r₁ r₂) rs m) := by
  cases sz
  · exact .x st rd (Option.some.inj h).symm rfl (.lsrv_int (st.regs.ir r₁).low (st.regs.ir r₂).low) rfl (fun _ => rfl)
  · exact .x st rd (Option.some.inj h).symm rfl ((st.regs.ir r₁).lsrv (st.regs.ir r₂)) rfl (fun _ => rfl)

theorem sim_rorv {sz : Isize} {rd r₁ r₂ : Ireg} (st : Start A fixed rs m s)
    (h : lower e s.pc (.Prorv sz rd r₁ r₂) = some l) :
    Sim A fixed (.Prorv sz rd r₁ r₂) l rs s (Expanded.exec rel ge f (.Prorv sz rd r₁ r₂) rs m) := by
  cases sz
  · exact .x st rd (Option.some.inj h).symm rfl (.rorv_int (st.regs.ir r₁).low (st.regs.ir r₂).low) rfl (fun _ => rfl)
  · exact .x st rd (Option.some.inj h).symm rfl ((st.regs.ir r₁).rorv (st.regs.ir r₂)) rfl (fun _ => rfl)

theorem sim_sdiv {sz : Isize} {rd r₁ r₂ : Ireg} (st : Start A fixed rs m s)
    (h : lower e s.pc (.Psdiv sz rd r₁ r₂) = some l) :
    Sim A fixed (.Psdiv sz rd r₁ r₂) l rs s (Expanded.exec rel ge f (.Psdiv sz rd r₁ r₂) rs m) := by
  cases sz
  · exact .x st rd (Option.some.inj h).symm rfl (.sdiv_int (st.regs.ir r₁).low (st.regs.ir r₂).low) rfl (fun _ => rfl)
  · exact .x st rd (Option.some.inj h).symm rfl ((st.regs.ir r₁).sdiv (st.regs.ir r₂)) rfl (fun _ => rfl)

theorem sim_udiv {sz : Isize} {rd r₁ r₂ : Ireg} (st : Start A fixed rs m s)
    (h : lower e s.pc (.Pudiv sz rd r₁ r₂) = some l) :
    Sim A fixed (.Pudiv sz rd r₁ r₂) l rs s (Expanded.exec rel ge f (.Pudiv sz rd r₁ r₂) rs m) := by
  cases sz
  · exact .x st rd (Option.some.inj h).symm rfl (.udiv_int (st.regs.ir r₁).low (st.regs.ir r₂).low) rfl (fun _ => rfl)
  · exact .x st rd (Option.some.inj h).symm rfl ((st.regs.ir r₁).udiv (st.regs.ir r₂)) rfl (fun _ => rfl)

theorem sim_madd {sz : Isize} {rd r₁ r₂ : Ireg} {r₃ : Ireg0} (st : Start A fixed rs m s)
    (h : lower e s.pc (.Pmadd sz rd r₁ r₂ r₃) = some l) :
    Sim A fixed (.Pmadd sz rd r₁ r₂ r₃) l rs s (Expanded.exec rel ge f (.Pmadd sz rd r₁ r₂ r₃) rs m) := by
  cases sz
  · exact .x st rd (Option.some.inj h).symm rfl
      (.madd_int (st.regs.ir r₁).low (st.regs.ir r₂).low (st.regs.ir0w r₃).low) rfl (fun _ => rfl)
  · exact .x st rd (Option.some.inj h).symm rfl ((st.regs.ir r₁).madd (st.regs.ir r₂) (st.regs.ir0x r₃)) rfl (fun _ => rfl)

theorem sim_msub {sz : Isize} {rd r₁ r₂ : Ireg} {r₃ : Ireg0} (st : Start A fixed rs m s)
    (h : lower e s.pc (.Pmsub sz rd r₁ r₂ r₃) = some l) :
    Sim A fixed (.Pmsub sz rd r₁ r₂ r₃) l rs s (Expanded.exec rel ge f (.Pmsub sz rd r₁ r₂ r₃) rs m) := by
  cases sz
  · exact .x st rd (Option.some.inj h).symm rfl
      (.msub_int (st.regs.ir r₁).low (st.regs.ir r₂).low (st.regs.ir0w r₃).low) rfl (fun _ => rfl)
  · exact .x st rd (Option.some.inj h).symm rfl ((st.regs.ir r₁).msub (st.regs.ir r₂) (st.regs.ir0x r₃)) rfl (fun _ => rfl)

theorem sim_smulh {rd r₁ r₂ : Ireg} (st : Start A fixed rs m s)
    (h : lower e s.pc (.Psmulh rd r₁ r₂) = some l) :
    Sim A fixed (.Psmulh rd r₁ r₂) l rs s (Expanded.exec rel ge f (.Psmulh rd r₁ r₂) rs m) := by
  exact .x st rd (Option.some.inj h).symm rfl ((st.regs.ir r₁).smulh (w₃ := s.r 31) (st.regs.ir r₂)) rfl (fun _ => rfl)

theorem sim_umulh {rd r₁ r₂ : Ireg} (st : Start A fixed rs m s)
    (h : lower e s.pc (.Pumulh rd r₁ r₂) = some l) :
    Sim A fixed (.Pumulh rd r₁ r₂) l rs s (Expanded.exec rel ge f (.Pumulh rd r₁ r₂) rs m) := by
  exact .x st rd (Option.some.inj h).symm rfl ((st.regs.ir r₁).umulh (w₃ := s.r 31) (st.regs.ir r₂)) rfl (fun _ => rfl)

/-! ## Conversions -/

theorem sim_cvtsw2x {rd r : Ireg} (st : Start A fixed rs m s)
    (h : lower e s.pc (.Pcvtsw2x rd r) = some l) :
    Sim A fixed (.Pcvtsw2x rd r) l rs s (Expanded.exec rel ge f (.Pcvtsw2x rd r) rs m) := by
  refine .x st rd (Option.some.inj h).symm rfl (st.regs.ir r).longofint (exec_bitfield ?_) (fun _ => rfl)
  simp only [bitfield, moveField]
  rfl

theorem sim_cvtuw2x {rd r : Ireg} (st : Start A fixed rs m s)
    (h : lower e s.pc (.Pcvtuw2x rd r) = some l) :
    Sim A fixed (.Pcvtuw2x rd r) l rs s (Expanded.exec rel ge f (.Pcvtuw2x rd r) rs m) := by
  refine .x st rd (Option.some.inj h).symm rfl (st.regs.ir r).longofintu (exec_bitfield ?_) (fun _ => rfl)
  simp only [bitfield, moveField]
  rfl

/-! ## Bit counting and reversal -/

theorem Rep.onSize {sz : Isize} {g₃₂ : Int32 → Int32} {g₆₄ : Int64 → Int64} {v : Val} {w r : BitVec 64} (h : Rep A v w)
    (hr : r = match sz with
      | .W => (g₃₂ (w.setWidth 32)).setWidth 64
      | .X => g₆₄ w) : Rep A (Expanded.onSize sz g₃₂ g₆₄ v) r := by
  subst hr
  cases sz <;> cases v <;> try trivial
  · simp only [Expanded.onSize, Expanded.onInt]
    rw [← show w.setWidth 32 = _ from h]
    exact .int _
  · simp only [Expanded.onSize, Expanded.onLong]
    rw [← show w = _ from h]
    exact .long _

theorem reverseBytes_toNat (n : Nat) (hn : n ≤ 7) (x : BitVec 64) :
    (reverseBytes (n + 1) x).toNat = 256 ^ n * (x.toNat % 256) + (reverseBytes n (x >>> 8)).toNat ∧
      (reverseBytes n (x >>> 8)).toNat < 256 ^ n := by
  have small : ∀ n ≤ 8, ∀ x : BitVec 64, (reverseBytes n x).toNat < 256 ^ n ∧
      ∀ k, n = k + 1 → (reverseBytes n x).toNat = 256 ^ k * (x.toNat % 256) + (reverseBytes k (x >>> 8)).toNat := by
    intro n hn
    induction n with
    | zero => intro x; exact ⟨by simp [reverseBytes], fun k h => by omega⟩
    | succ n ih =>
      intro x
      have := (ih (by omega) (x >>> 8)).1
      have p : 256 ^ n ≤ 256 ^ 7 := Nat.pow_le_pow_right (by decide) (by omega)
      have e : (2 : Nat) ^ (8 * n) = 256 ^ n := Nat.pow_mul 2 8 n
      have eq : (reverseBytes (n + 1) x).toNat = 256 ^ n * (x.toNat % 256) + (reverseBytes n (x >>> 8)).toNat := by
        rw [reverseBytes, BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
          Nat.mod_eq_of_lt (show x.toNat % 2 ^ 8 < 2 ^ 64 by omega), Nat.shiftLeft_eq, Nat.mod_eq_of_lt, ← Nat.shiftLeft_eq,
          ← Nat.shiftLeft_add_eq_or_of_lt (by rw [e]; exact this), Nat.shiftLeft_eq, e, Nat.mul_comm]
        rw [e]
        calc x.toNat % 2 ^ 8 * 256 ^ n ≤ 255 * 256 ^ 7 := Nat.mul_le_mul (by omega) p
          _ < 2 ^ 64 := by decide
      refine ⟨?_, fun k h => by cases h; exact eq⟩
      rw [eq, Nat.pow_succ]
      have : 256 ^ n * (x.toNat % 256) ≤ 256 ^ n * 255 := Nat.mul_le_mul_left _ (by omega)
      omega
  exact ⟨(small (n + 1) (by omega) x).2 n rfl, (small n (by omega) _).1⟩

theorem quotient_byte (x : Nat) : (x : Int) / 256 = ((x / 256 : Nat) : Int) := by omega
theorem byte_value (x : Nat) : ((BitVec.ofInt 8 (x : Int)).toNat : Int) = ((x % 256 : Nat) : Int) := by
  rw [BitVec.toNat_ofInt]; omega

theorem byteswap_word (x : BitVec 64) (hx : x.toNat < 2 ^ 32) :
    (Expanded.byteswap32 (x.setWidth 32)).setWidth 64 = reverseBytes 4 x := by
  have e₃ := reverseBytes_toNat 3 (by decide) x
  have e₂ := reverseBytes_toNat 2 (by decide) (x >>> 8)
  have e₁ := reverseBytes_toNat 1 (by decide) (x >>> 8 >>> 8)
  have e₀ := reverseBytes_toNat 0 (by decide) (x >>> 8 >>> 8 >>> 8)
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.reduceAdd, Nat.reducePow] at e₀ e₁ e₂ e₃
  simp only [Expanded.byteswap32, encode_int, decode_int, rev_if_be, show LCC.Archi.big_endian = false from rfl,
    Bool.false_eq_true, if_false, bytes_of_int, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    int_of_bytes, I32.repr, I32.unsigned, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hx, quotient_byte, byte_value]
  rw [BitVec.toNat_ofInt]
  generalize x.toNat / 256 = q₁ at *
  generalize q₁ / 256 = q₂ at *
  generalize q₂ / 256 = q₃ at *
  omega

theorem rev_word (w : BitVec 64) : alu1 false .rev w = (Expanded.byteswap32 (w.setWidth 32)).setWidth 64 := by
  have := byteswap_word ((w.setWidth 32).setWidth 64) (by rw [BitVec.toNat_setWidth]; omega)
  rw [low_low] at this
  exact this.symm

theorem byteswap_long (x : BitVec 64) : Expanded.byteswap64 x = reverseBytes 8 x := by
  have e₇ := reverseBytes_toNat 7 (by decide) x
  have e₆ := reverseBytes_toNat 6 (by decide) (x >>> 8)
  have e₅ := reverseBytes_toNat 5 (by decide) (x >>> 8 >>> 8)
  have e₄ := reverseBytes_toNat 4 (by decide) (x >>> 8 >>> 8 >>> 8)
  have e₃ := reverseBytes_toNat 3 (by decide) (x >>> 8 >>> 8 >>> 8 >>> 8)
  have e₂ := reverseBytes_toNat 2 (by decide) (x >>> 8 >>> 8 >>> 8 >>> 8 >>> 8)
  have e₁ := reverseBytes_toNat 1 (by decide) (x >>> 8 >>> 8 >>> 8 >>> 8 >>> 8 >>> 8)
  have e₀ := reverseBytes_toNat 0 (by decide) (x >>> 8 >>> 8 >>> 8 >>> 8 >>> 8 >>> 8 >>> 8)
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.reduceAdd, Nat.reducePow] at e₀ e₁ e₂ e₃ e₄ e₅ e₆ e₇
  simp only [Expanded.byteswap64, encode_int, decode_int, rev_if_be, show LCC.Archi.big_endian = false from rfl,
    Bool.false_eq_true, if_false, bytes_of_int, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    int_of_bytes, I64.repr, I64.unsigned, quotient_byte, byte_value]
  rw [BitVec.toNat_ofInt]
  generalize x.toNat / 256 = q₁ at *
  generalize q₁ / 256 = q₂ at *
  generalize q₂ / 256 = q₃ at *
  generalize q₃ / 256 = q₄ at *
  generalize q₄ / 256 = q₅ at *
  generalize q₅ / 256 = q₆ at *
  generalize q₆ / 256 = q₇ at *
  omega

theorem mask_long : ∀ i < 64, (0x00ff00ff00ff00ff#64).getLsbD i = decide (i % 16 < 8) := by decide
theorem mask_word : ∀ i < 32, (0x00ff00ff#32).getLsbD i = decide (i % 16 < 8) := by decide

theorem halfswap_word (x : BitVec 32) :
    (Expanded.halfswap x 0x00ff00ff#32).setWidth 64 = reverseHalves (x.setWidth 64) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [Expanded.halfswap, reverseHalves, BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_and,
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and, mask_long i hi]
  by_cases h : i < 32
  · rw [mask_word i h]
    by_cases h8 : i < 8
    · simp [h8, h, show 8 + i < 64 by omega]
    · rw [mask_word _ (by omega), mask_long _ (by omega)]
      simp [h, h8, show i - 8 < 64 by omega]
      by_cases h' : 8 + i < 64 <;> simp [h'] ; omega
  · rw [BitVec.getLsbD_of_ge x (8 + i) (by omega), BitVec.getLsbD_of_ge _ i (by omega)]
    by_cases h8 : i - 8 < 32
    · rw [mask_long _ (by omega), show decide ((i - 8) % 16 < 8) = false by simp; omega]
      simp [h]
    · rw [BitVec.getLsbD_of_ge x (i - 8) (by omega)]
      simp [h]

theorem sim_cls {sz : Isize} {rd r : Ireg} (st : Start A fixed rs m s)
    (h : lower e s.pc (.Pcls sz rd r) = some l) :
    Sim A fixed (.Pcls sz rd r) l rs s (Expanded.exec rel ge f (.Pcls sz rd r) rs m) := by
  cases sz
  · exact .x st rd (Option.some.inj h).symm rfl ((st.regs.ir r).onSize (sz := .W) (rfl)) rfl (fun _ => rfl)
  · exact .x st rd (Option.some.inj h).symm rfl ((st.regs.ir r).onSize (sz := .X) (rfl)) rfl (fun _ => rfl)

theorem sim_clz {sz : Isize} {rd r : Ireg} (st : Start A fixed rs m s)
    (h : lower e s.pc (.Pclz sz rd r) = some l) :
    Sim A fixed (.Pclz sz rd r) l rs s (Expanded.exec rel ge f (.Pclz sz rd r) rs m) := by
  cases sz
  · exact .x st rd (Option.some.inj h).symm rfl ((st.regs.ir r).onSize (sz := .W) (rfl)) rfl (fun _ => rfl)
  · exact .x st rd (Option.some.inj h).symm rfl ((st.regs.ir r).onSize (sz := .X) (rfl)) rfl (fun _ => rfl)

theorem sim_rbit {sz : Isize} {rd r : Ireg} (st : Start A fixed rs m s)
    (h : lower e s.pc (.Prbit sz rd r) = some l) :
    Sim A fixed (.Prbit sz rd r) l rs s (Expanded.exec rel ge f (.Prbit sz rd r) rs m) := by
  cases sz
  · exact .x st rd (Option.some.inj h).symm rfl ((st.regs.ir r).onSize (sz := .W) (rfl)) rfl (fun _ => rfl)
  · exact .x st rd (Option.some.inj h).symm rfl ((st.regs.ir r).onSize (sz := .X) (rfl)) rfl (fun _ => rfl)

theorem sim_rev16 {sz : Isize} {rd r : Ireg} (st : Start A fixed rs m s)
    (h : lower e s.pc (.Prev16 sz rd r) = some l) :
    Sim A fixed (.Prev16 sz rd r) l rs s (Expanded.exec rel ge f (.Prev16 sz rd r) rs m) := by
  cases sz
  · exact .x st rd (Option.some.inj h).symm rfl ((st.regs.ir r).onSize (sz := .W) ((halfswap_word _).symm)) rfl (fun _ => rfl)
  · exact .x st rd (Option.some.inj h).symm rfl ((st.regs.ir r).onSize (sz := .X) (rfl)) rfl (fun _ => rfl)

theorem sim_rev {sz : Isize} {rd r : Ireg} (st : Start A fixed rs m s)
    (h : lower e s.pc (.Prev sz rd r) = some l) :
    Sim A fixed (.Prev sz rd r) l rs s (Expanded.exec rel ge f (.Prev sz rd r) rs m) := by
  cases sz
  · exact .x st rd (Option.some.inj h).symm rfl ((st.regs.ir r).onSize (sz := .W) (rev_word _)) rfl (fun _ => rfl)
  · exact .x st rd (Option.some.inj h).symm rfl ((st.regs.ir r).onSize (sz := .X) ((byteswap_long _).symm)) rfl (fun _ => rfl)


end LCC.AArch64.Machine
