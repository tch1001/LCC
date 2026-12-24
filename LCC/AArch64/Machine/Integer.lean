/- Integer instructions other than comparisons, one by one. -/
import LCC.AArch64.Machine.Arith

namespace LCC.AArch64.Machine
open Asm

variable {A : Place} {fixed : Address → Prop} {rs : Regset} {m : Mem} {s : MState} {e : Env} {pc : Address}
  {l : List Inst} {rel : Relocation} {ge : Genv} {f : Function}

/-! ## What lowering checks -/

theorem one_some {o : Option Inst} (h : one o = some l) : ∃ x, o = some x ∧ l = [x] := by
  cases o with
  | none => contradiction
  | some x => cases h; exact ⟨x, rfl, rfl⟩

theorem addImmediate_some {sf sub flags : Bool} {k : BitVec 64} {n d : Reg} {x : Inst}
    (h : addImmediate sf sub flags k n d = some x) : ∃ shift imm, x = .addImm sf sub flags shift imm n d ∧
      imm.setWidth 64 <<< (if shift then 12 else 0) = k := by
  unfold addImmediate at h
  generalize decide (4096 ≤ k.toNat) = shift at h
  dsimp only at h
  generalize (if shift = true then k >>> 12 else k).setWidth 12 = imm at h
  by_cases c : imm.setWidth 64 <<< (if shift then 12 else 0) = k
  · rw [if_pos c] at h
    cases h; exact ⟨_, _, rfl, c⟩
  · rw [if_neg c] at h
    contradiction

theorem logicImmediate_some {sf : Bool} {op : Logic} {k : BitVec 64} {n d : Reg} {x : Inst}
    (h : logicImmediate sf op k n d = some x) : ∃ N immr imms, x = .logicImm sf op N immr imms n d ∧
      decodeMask sf N immr imms = some k := by
  unfold logicImmediate at h
  split at h
  · split at h
    · cases h; exact ⟨_, _, _, rfl, by assumption⟩
    · contradiction
  · contradiction

theorem shifted_some {g : BitVec 2 → BitVec 6 → Inst} {sf : Bool} {op : ShiftOp} {x : Inst}
    (h : shifted g sf op = some x) : ∃ type k, shiftOperand sf op = some (type, k) ∧ x = g type k := by
  simp only [shifted, Option.map_eq_some_iff] at h
  obtain ⟨⟨type, k⟩, h, rfl⟩ := h
  exact ⟨type, k, h, rfl⟩

theorem shiftedSum_some {g : BitVec 2 → BitVec 6 → Inst} {sf : Bool} {op : ShiftOp} {x : Inst}
    (h : shiftedSum g sf op = some x) : ∃ type k, shiftOperand sf op = some (type, k) ∧ type ≠ 3 ∧ x = g type k := by
  cases op with
  | SOror n => contradiction
  | SOnone =>
    obtain ⟨type, k, h', rfl⟩ := shifted_some h
    refine ⟨_, _, h', ?_, rfl⟩
    cases h'
    decide
  | _ =>
    obtain ⟨type, k, h', rfl⟩ := shifted_some h
    refine ⟨_, _, h', ?_, rfl⟩
    simp only [shiftOperand, Option.map_eq_some_iff, Prod.mk.injEq] at h'
    obtain ⟨_, _, rfl, _⟩ := h'
    decide

theorem extended_some {g : BitVec 3 → BitVec 3 → Inst} {op : ExtendOp} {x : Inst}
    (h : extended g op = some x) : ∃ option k, extendOperand op = some (option, k) ∧ x = g option k := by
  simp only [extended, Option.map_eq_some_iff] at h
  obtain ⟨⟨option, k⟩, h, rfl⟩ := h
  exact ⟨option, k, h, rfl⟩

theorem Rep.constant_int (n : Int) : Rep A (.Vint (I32.repr n)) (constant .W n) := .int _
theorem Low.constant (n : Int) : Low (.Vint (I32.repr n)) (constant .W n) := (Rep.constant_int (A := fun _ => none) n).low
theorem Rep.constant_long (n : Int) : Rep A (.Vlong (I64.repr n)) (constant .X n) := .long _

/-! ## Sums with constants -/

theorem stack_sum {v : Val} {n : Int64} (r : Iregsp) (h : r = .XSP) {b : Block} {o : Ptrofs}
    (e : v = .Vptr b o) (hv : v = Val.addl (rs (preg_of_iregsp r)) (.Vlong n) ∨ v = Val.subl (rs (preg_of_iregsp r)) (.Vlong n)) :
    ∃ o', rs .SP = .Vptr b o' := by
  subst h
  change v = Val.addl (rs .SP) _ ∨ v = Val.subl (rs .SP) _ at hv
  subst e
  cases hr : rs .SP <;> rw [hr] at hv <;> rcases hv with hv | hv <;> cases hv <;> exact ⟨_, rfl⟩

theorem sim_addimm {sz : Isize} {rd r : Iregsp} {n : Int} (st : Start A fixed rs m s)
    (h : lower e s.pc (.Paddimm sz rd r n) = some l) :
    Sim A fixed (.Paddimm sz rd r n) l rs s (Expanded.exec rel ge f (.Paddimm sz rd r n) rs m) := by
  obtain ⟨x, hx, rfl⟩ := one_some h
  obtain ⟨shift, imm, rfl, hk⟩ := addImmediate_some hx
  cases sz
  · exact .xsp st rd rfl rfl (Rep.addSub_add (st.regs.irsp r).low (hk ▸ Low.constant n)) rfl (fun _ => rfl)
      fun _ _ b o e => by cases hr : rs (preg_of_iregsp r) <;> rw [hr] at e <;> cases e
  · exact .xsp st rd rfl rfl (Rep.addSub_addl (st.regs.irsp r) (hk ▸ Rep.constant_long n)) rfl (fun _ => rfl)
      fun k h b o e => by subst h; exact stack_sum r (eq_of_beq k) e (.inl rfl)

theorem sim_subimm {sz : Isize} {rd r : Iregsp} {n : Int} (st : Start A fixed rs m s)
    (h : lower e s.pc (.Psubimm sz rd r n) = some l) :
    Sim A fixed (.Psubimm sz rd r n) l rs s (Expanded.exec rel ge f (.Psubimm sz rd r n) rs m) := by
  obtain ⟨x, hx, rfl⟩ := one_some h
  obtain ⟨shift, imm, rfl, hk⟩ := addImmediate_some hx
  cases sz
  · exact .xsp st rd rfl rfl (Rep.addSub_sub (st.regs.irsp r).low (hk ▸ Low.constant n)) rfl (fun _ => rfl)
      fun _ _ b o e => by cases hr : rs (preg_of_iregsp r) <;> rw [hr] at e <;> cases e
  · exact .xsp st rd rfl rfl (Rep.addSub_subl (st.regs.irsp r) (hk ▸ Rep.constant_long n)) rfl (fun _ => rfl)
      fun k h b o e => by subst h; exact stack_sum r (eq_of_beq k) e (.inr rfl)

/-! ## Logical operations with constants -/

theorem exec_logicImm {sf : Bool} {op : Logic} {N : BitVec 1} {immr imms : BitVec 6} {k : BitVec 64} {n : Reg} {rd : Ireg}
    (hk : decodeMask sf N immr imms = some k) (hop : op ≠ .ands) :
    exec (.logicImm sf op N immr imms n (xr rd)) s = some (s.setR (xr rd) (sized sf (logic op) (s.r n) k)).next := by
  simp only [exec, hk, hop, if_false, setRsp_xr]
  rfl

theorem sim_andimm {sz : Isize} {rd : Ireg} {r : Ireg0} {n : Int} (st : Start A fixed rs m s)
    (h : lower e s.pc (.Pandimm sz rd r n) = some l) :
    Sim A fixed (.Pandimm sz rd r n) l rs s (Expanded.exec rel ge f (.Pandimm sz rd r n) rs m) := by
  obtain ⟨x, hx, rfl⟩ := one_some h
  obtain ⟨N, immr, imms, rfl, hk⟩ := logicImmediate_some hx
  cases sz
  · refine .x st rd rfl rfl (.and (st.regs.ir0w r).low (Low.constant n)) (exec_logicImm hk (by decide)) (fun _ => rfl)
  · refine .x st rd rfl rfl ((st.regs.ir0x r).andl (Rep.constant_long n)) (exec_logicImm hk (by decide)) (fun _ => rfl)

theorem sim_eorimm {sz : Isize} {rd : Ireg} {r : Ireg0} {n : Int} (st : Start A fixed rs m s)
    (h : lower e s.pc (.Peorimm sz rd r n) = some l) :
    Sim A fixed (.Peorimm sz rd r n) l rs s (Expanded.exec rel ge f (.Peorimm sz rd r n) rs m) := by
  obtain ⟨x, hx, rfl⟩ := one_some h
  obtain ⟨N, immr, imms, rfl, hk⟩ := logicImmediate_some hx
  cases sz
  · refine .x st rd rfl rfl (.xor (st.regs.ir0w r).low (Low.constant n)) (exec_logicImm hk (by decide)) (fun _ => rfl)
  · refine .x st rd rfl rfl ((st.regs.ir0x r).xorl (Rep.constant_long n)) (exec_logicImm hk (by decide)) (fun _ => rfl)

theorem sim_orrimm {sz : Isize} {rd : Ireg} {r : Ireg0} {n : Int} (st : Start A fixed rs m s)
    (h : lower e s.pc (.Porrimm sz rd r n) = some l) :
    Sim A fixed (.Porrimm sz rd r n) l rs s (Expanded.exec rel ge f (.Porrimm sz rd r n) rs m) := by
  obtain ⟨x, hx, rfl⟩ := one_some h
  obtain ⟨N, immr, imms, rfl, hk⟩ := logicImmediate_some hx
  cases sz
  · refine .x st rd rfl rfl (.or (st.regs.ir0w r).low (Low.constant n)) (exec_logicImm hk (by decide)) (fun _ => rfl)
  · refine .x st rd rfl rfl ((st.regs.ir0x r).orl (Rep.constant_long n)) (exec_logicImm hk (by decide)) (fun _ => rfl)

/-! ## Moves -/

theorem sim_mov {rd r : Iregsp} (st : Start A fixed rs m s) (h : lower e s.pc (.Pmov rd r) = some l) :
    Sim A fixed (.Pmov rd r) l rs s (Expanded.exec rel ge f (.Pmov rd r) rs m) := by
  have immediate : l = [.addImm true false false false 0 (sr r) (sr rd)] →
      Sim A fixed (.Pmov rd r) l rs s (Expanded.exec rel ge f (.Pmov rd r) rs m) := by
    intro hl
    refine .xsp st rd hl rfl (st.regs.irsp r) ?_ (fun _ => rfl) fun k h b o e => ?_
    · have : (addSub true false (s.rsp (sr r)) ((0 : BitVec 12).setWidth 64 <<< 0)).1 = s.rsp (sr r) := by
        rw [addSub_value]; simp [sized]
      change some (s.setRsp (sr rd) (addSub true false (s.rsp (sr r)) ((0 : BitVec 12).setWidth 64 <<< 0)).1).next = _
      rw [this]
    · subst h
      cases eq_of_beq (show (r == .XSP) = true from k)
      exact ⟨o, e⟩
  cases rd with
  | XSP => cases r <;> exact immediate (Option.some.inj h).symm
  | RR1 rd =>
    cases r with
    | XSP => exact immediate (Option.some.inj h).symm
    | RR1 r =>
      refine .x st rd (Option.some.inj h).symm rfl (st.regs.ir r) ?_ (fun _ => rfl)
      simp only [exec, shiftReg, shiftConst]
      simp [sized, logic]

theorem moveImmediate_some {sz : Isize} {op : Wide} {imm : BitVec 16} {pos : Nat} {d : Reg} {x : Inst}
    (h : moveImmediate sz op imm pos d = some x) : ∃ hw : BitVec 2, x = .moveWide (wide sz) op hw imm d ∧
      16 * hw.toNat = pos ∧ pos < sz.width := by
  unfold moveImmediate at h
  split at h
  · rename_i c
    cases h
    refine ⟨_, rfl, ?_, c.2⟩
    have : sz.width ≤ 64 := by cases sz <;> decide
    rw [BitVec.toNat_ofNat]
    omega
  · contradiction

/-- The machine step of a wide move, at both sizes. -/
theorem exec_moveWide {sz : Isize} {op : Wide} {hw : BitVec 2} {imm : BitVec 16} {rd : Ireg} {pos : Nat}
    (hp : 16 * hw.toNat = pos) (lt : pos < sz.width) {v : Val}
    (hv : match sz with
      | .X => Rep A v (moveWide op imm pos (s.x (xr rd)))
      | .W => Rep A v ((moveWide op imm pos ((s.x (xr rd)).setWidth 32)).setWidth 64)) :
    ∃ w, Rep A v w ∧ exec (.moveWide (wide sz) op hw imm (xr rd)) s = some (s.setR (xr rd) w).next := by
  subst hp
  cases sz
  · refine ⟨_, hv, ?_⟩
    simp only [exec, wide, Bool.false_eq_true, if_false, r_xr]
    exact if_pos (by simp only [Isize.width] at lt; omega)
  · refine ⟨_, hv, ?_⟩
    simp only [exec, wide, if_true, r_xr]

theorem sim_movz {sz : Isize} {rd : Ireg} {n : BitVec 16} {pos : Nat} (st : Start A fixed rs m s)
    (h : lower e s.pc (.Pmovz sz rd n pos) = some l) :
    Sim A fixed (.Pmovz sz rd n pos) l rs s (Expanded.exec rel ge f (.Pmovz sz rd n pos) rs m) := by
  obtain ⟨x, hx, rfl⟩ := one_some h
  obtain ⟨hw, rfl, hp, lt⟩ := moveImmediate_some hx
  obtain ⟨w, hv, ex⟩ := exec_moveWide (A := A) (s := s) (op := .movz) (imm := n) (rd := rd)
    (v := sz.value (n.setWidth sz.width <<< pos)) hp lt (by
      cases sz
      · exact .int _
      · exact .long _)
  exact .x st rd rfl rfl hv ex (fun _ => rfl)

theorem sim_movn {sz : Isize} {rd : Ireg} {n : BitVec 16} {pos : Nat} (st : Start A fixed rs m s)
    (h : lower e s.pc (.Pmovn sz rd n pos) = some l) :
    Sim A fixed (.Pmovn sz rd n pos) l rs s (Expanded.exec rel ge f (.Pmovn sz rd n pos) rs m) := by
  obtain ⟨x, hx, rfl⟩ := one_some h
  obtain ⟨hw, rfl, hp, lt⟩ := moveImmediate_some hx
  obtain ⟨w, hv, ex⟩ := exec_moveWide (A := A) (s := s) (op := .movn) (imm := n) (rd := rd)
    (v := sz.value (~~~(n.setWidth sz.width <<< pos))) hp lt (by
      cases sz
      · exact .int _
      · exact .long _)
  exact .x st rd rfl rfl hv ex (fun _ => rfl)

theorem sim_movk {sz : Isize} {rd : Ireg} {n : BitVec 16} {pos : Nat} (st : Start A fixed rs m s)
    (h : lower e s.pc (.Pmovk sz rd n pos) = some l) :
    Sim A fixed (.Pmovk sz rd n pos) l rs s (Expanded.exec rel ge f (.Pmovk sz rd n pos) rs m) := by
  obtain ⟨x, hx, rfl⟩ := one_some h
  obtain ⟨hw, rfl, hp, lt⟩ := moveImmediate_some hx
  obtain ⟨w, hv, ex⟩ := exec_moveWide (A := A) (s := s) (op := .movk) (imm := n) (rd := rd)
    (v := insert_in_reg sz (rs (.IR rd)) n pos) hp lt (by
      have := st.regs.x rd
      cases hr : rs (.IR rd) <;> rw [hr] at this <;> cases sz <;> try trivial
      · rw [show (s.x (xr rd)).setWidth 32 = _ from this]; exact .int _
      · rw [show s.x (xr rd) = _ from this]; exact .long _)
  exact .x st rd rfl rfl hv ex (fun _ => rfl)

/-! ## Addresses of symbols -/

/-- The linker's addresses agree with the places of the blocks, and with the
    halves of an address that `Asm` leaves to the linker. -/
structure Linked (A : Place) (rel : Relocation) (ge : Genv) (e : Env) : Prop where
  symbol : ∀ id ofs a, e.symbolAt id ofs = some a → Rep A (LCC.Genv.symbol_address ge id ofs) a
  low : ∀ id ofs a, e.symbolAt id ofs = some a → Rep A (rel.low ge id ofs) (low12 a)
  high : ∀ id ofs a, e.symbolAt id ofs = some a → Rep A (rel.high ge id ofs) (page a)

theorem adrp_some {dst : Address} {d : Reg} {x : Inst} (h : adrp pc dst d = some x) :
    ∃ imm : BitVec 21, x = .adr true imm d ∧ page pc + imm.signExtend 64 <<< 12 = page dst := by
  unfold adrp at h
  generalize ((page dst - page pc).sshiftRight 12).setWidth 21 = imm at h
  dsimp only at h
  split at h
  · cases h; exact ⟨_, rfl, by assumption⟩
  · contradiction

theorem exec_adrp {imm : BitVec 21} {dst : Address} {d : Reg} (h : page s.pc + imm.signExtend 64 <<< 12 = page dst) :
    exec (.adr true imm d) s = some (s.setR d (page dst)).next := by
  simp only [exec, if_true, ← h]; rfl

theorem low12_field (a : Address) : ((low12 a).setWidth 12).setWidth 64 = low12 a := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [low12, BitVec.getLsbD_setWidth, BitVec.getLsbD_and]
  have : (0xfff#64).getLsbD i = decide (i < 12) := by
    have : ∀ i < 64, (0xfff#64).getLsbD i = decide (i < 12) := by decide
    exact this i hi
  rw [this]
  by_cases h : i < 12 <;> simp [h, hi]

theorem page_low (a : Address) : page a + low12 a = a := by
  rw [page, low12, BitVec.add_eq_or_of_and_eq_zero]
  · rw [← BitVec.and_or_distrib_left]
    exact BitVec.and_allOnes
  · rw [← BitVec.and_assoc, BitVec.and_assoc a, BitVec.and_comm _ a, BitVec.and_assoc a, BitVec.and_assoc]
    simp

theorem exec_addLow {a : Address} {n : Reg} {rd : Ireg} :
    exec (addLow a n (xr rd)) s = some (s.setR (xr rd) (s.rsp n + low12 a)).next := by
  simp only [exec, addLow, Bool.false_eq_true, if_false, setRsp_xr, addSub_value, sized, if_true, low12_field,
    BitVec.shiftLeft_zero]

theorem sim_adrp {rd : Ireg} {id : Ident} {ofs : Ptrofs} (ok : Linked A rel ge e) (st : Start A fixed rs m s)
    (h : lower e s.pc (.Padrp rd id ofs) = some l) :
    Sim A fixed (.Padrp rd id ofs) l rs s (Expanded.exec rel ge f (.Padrp rd id ofs) rs m) := by
  obtain ⟨x, hx, rfl⟩ := one_some h
  obtain ⟨a, ha, hx⟩ := Option.bind_eq_some_iff.mp hx
  obtain ⟨imm, rfl, hi⟩ := adrp_some hx
  exact .x st rd rfl rfl (ok.high _ _ _ ha) (exec_adrp hi) (fun _ => rfl)

theorem sim_addadr {rd r : Ireg} {id : Ident} {ofs : Ptrofs} (ok : Linked A rel ge e) (st : Start A fixed rs m s)
    (h : lower e s.pc (.Paddadr rd r id ofs) = some l) :
    Sim A fixed (.Paddadr rd r id ofs) l rs s (Expanded.exec rel ge f (.Paddadr rd r id ofs) rs m) := by
  obtain ⟨x, hx, rfl⟩ := one_some h
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp hx
  refine .x st rd rfl rfl ((st.regs.x r).addl (ok.low _ _ _ ha)) ?_ (fun _ => rfl)
  rw [exec_addLow, rsp_xr]

/-! ## Bit fields -/

theorem exec_bitfield {sf : Bool} {op : Field} {N : BitVec 1} {immr imms : BitVec 6} {n d : Reg} {w : BitVec 64}
    (h : bitfield sf op N immr imms (s.r n) = some w) :
    exec (.bitfield sf op N immr imms n d) s = some (s.setR d w).next := by
  simp only [exec, h]; rfl

theorem unsigned_int {r : Int32} (h : r.toNat < 32) : I32.ltu r I32.iwordsize = true := by
  simp only [I32.ltu, BitVec.ult_eq_decide, decide_eq_true_eq]
  exact h

theorem unsigned_long {r : Int32} (h : r.toNat < 64) : I32.ltu r I64.iwordsize' = true := by
  simp only [I32.ltu, BitVec.ult_eq_decide, decide_eq_true_eq]
  exact h

theorem sim_sbfiz {sz : Isize} {rd r : Ireg} {k : Int32} {z : Int} (st : Start A fixed rs m s)
    (h : lower e s.pc (.Psbfiz sz rd r k z) = some l) :
    Sim A fixed (.Psbfiz sz rd r k z) l rs s (Expanded.exec rel ge f (.Psbfiz sz rd r k z) rs m) := by
  obtain ⟨x, hx, rfl⟩ := one_some h
  have hr := st.regs.ir r
  cases sz
  · obtain ⟨N, immr, imms, rfl, lt, ex⟩ := field_int (by decide) hx (s.r (xr r))
    refine .x st rd rfl rfl ?_ (exec_bitfield ex) (fun _ => rfl)
    cases hv : rs (.IR r) <;> rw [hv] at hr <;> try trivial
    rw [show (s.r (xr r)).setWidth 32 = _ from hr]
    simp only [Val.sign_ext, Val.shl, unsigned_int lt, if_true, Rep, low_low, I32.shl, BitVec.shiftLeft_eq', I32.sign_ext]; rfl
  · obtain ⟨N, immr, imms, rfl, lt, ex⟩ := field_long (by decide) hx (s.r (xr r))
    refine .x st rd rfl rfl ?_ (exec_bitfield ex) (fun _ => rfl)
    cases hv : rs (.IR r) <;> rw [hv] at hr <;> try trivial
    rw [show s.r (xr r) = _ from hr]
    simp only [Val.sign_ext_l, Val.shll, unsigned_long lt, if_true, Rep, I64.shl', I64.shl, BitVec.shiftLeft_eq', I64.sign_ext, small_count _ lt]; rfl

theorem sim_sbfx {sz : Isize} {rd r : Ireg} {k : Int32} {z : Int} (st : Start A fixed rs m s)
    (h : lower e s.pc (.Psbfx sz rd r k z) = some l) :
    Sim A fixed (.Psbfx sz rd r k z) l rs s (Expanded.exec rel ge f (.Psbfx sz rd r k z) rs m) := by
  obtain ⟨x, hx, rfl⟩ := one_some h
  have hr := st.regs.ir r
  cases sz
  · obtain ⟨N, immr, imms, rfl, lt, ex⟩ := field_int (by decide) hx (s.r (xr r))
    refine .x st rd rfl rfl ?_ (exec_bitfield ex) (fun _ => rfl)
    cases hv : rs (.IR r) <;> rw [hv] at hr <;> try trivial
    rw [show (s.r (xr r)).setWidth 32 = _ from hr]
    simp only [Val.sign_ext, Val.shr, unsigned_int lt, if_true, Rep, low_low, I32.shr, BitVec.sshiftRight_eq', I32.sign_ext]; rfl
  · obtain ⟨N, immr, imms, rfl, lt, ex⟩ := field_long (by decide) hx (s.r (xr r))
    refine .x st rd rfl rfl ?_ (exec_bitfield ex) (fun _ => rfl)
    cases hv : rs (.IR r) <;> rw [hv] at hr <;> try trivial
    rw [show s.r (xr r) = _ from hr]
    simp only [Val.sign_ext_l, Val.shrl, unsigned_long lt, if_true, Rep, I64.shr', I64.shr, BitVec.sshiftRight_eq', I64.sign_ext, small_count _ lt]; rfl

theorem sim_ubfiz {sz : Isize} {rd r : Ireg} {k : Int32} {z : Int} (st : Start A fixed rs m s)
    (h : lower e s.pc (.Pubfiz sz rd r k z) = some l) :
    Sim A fixed (.Pubfiz sz rd r k z) l rs s (Expanded.exec rel ge f (.Pubfiz sz rd r k z) rs m) := by
  obtain ⟨x, hx, rfl⟩ := one_some h
  have hr := st.regs.ir r
  cases sz
  · obtain ⟨N, immr, imms, rfl, lt, ex⟩ := field_int (by decide) hx (s.r (xr r))
    refine .x st rd rfl rfl ?_ (exec_bitfield ex) (fun _ => rfl)
    cases hv : rs (.IR r) <;> rw [hv] at hr <;> try trivial
    rw [show (s.r (xr r)).setWidth 32 = _ from hr]
    simp only [Val.zero_ext, Val.shl, unsigned_int lt, if_true, Rep, low_low, I32.shl, BitVec.shiftLeft_eq', I32.zero_ext]; rfl
  · obtain ⟨N, immr, imms, rfl, lt, ex⟩ := field_long (by decide) hx (s.r (xr r))
    refine .x st rd rfl rfl ?_ (exec_bitfield ex) (fun _ => rfl)
    cases hv : rs (.IR r) <;> rw [hv] at hr <;> try trivial
    rw [show s.r (xr r) = _ from hr]
    simp only [Val.zero_ext_l, Val.shll, unsigned_long lt, if_true, Rep, I64.shl', I64.shl, BitVec.shiftLeft_eq', I64.zero_ext, small_count _ lt]; rfl

theorem sim_ubfx {sz : Isize} {rd r : Ireg} {k : Int32} {z : Int} (st : Start A fixed rs m s)
    (h : lower e s.pc (.Pubfx sz rd r k z) = some l) :
    Sim A fixed (.Pubfx sz rd r k z) l rs s (Expanded.exec rel ge f (.Pubfx sz rd r k z) rs m) := by
  obtain ⟨x, hx, rfl⟩ := one_some h
  have hr := st.regs.ir r
  cases sz
  · obtain ⟨N, immr, imms, rfl, lt, ex⟩ := field_int (by decide) hx (s.r (xr r))
    refine .x st rd rfl rfl ?_ (exec_bitfield ex) (fun _ => rfl)
    cases hv : rs (.IR r) <;> rw [hv] at hr <;> try trivial
    rw [show (s.r (xr r)).setWidth 32 = _ from hr]
    simp only [Val.zero_ext, Val.shru, unsigned_int lt, if_true, Rep, low_low, I32.shru, BitVec.ushiftRight_eq', I32.zero_ext]; rfl
  · obtain ⟨N, immr, imms, rfl, lt, ex⟩ := field_long (by decide) hx (s.r (xr r))
    refine .x st rd rfl rfl ?_ (exec_bitfield ex) (fun _ => rfl)
    cases hv : rs (.IR r) <;> rw [hv] at hr <;> try trivial
    rw [show s.r (xr r) = _ from hr]
    simp only [Val.zero_ext_l, Val.shrlu, unsigned_long lt, if_true, Rep, I64.shru', I64.shru, BitVec.ushiftRight_eq', I64.zero_ext, small_count _ lt]; rfl


end LCC.AArch64.Machine
