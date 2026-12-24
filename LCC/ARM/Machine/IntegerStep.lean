/- The simulation of instructions on core registers, one by one. -/
import LCC.ARM.Machine.Integer

namespace LCC.ARM.A32
open Asm Preg
open Expanded (Regs)

variable {A : Place} {fixed : Address → Prop} {cfg : Config} {rs rs' : Regset} {r r' : Regs} {m m' : Mem} {s s' s₁ s₂ : MState}
  {v v₁ v₂ : Val} {w w₁ w₂ : BitVec 32} {i : Instruction} {t : Target} {l : List Item} {d a b c : Ireg} {so so' : ShiftOp} {op : Alu}
  {e : Env} {ge : Symbols} {f : Function} {st' : Expanded.State}

theorem alu_add (x y : BitVec 32) (c : Bool) : (alu .add x y c).1 = x + y := add_zero x y
theorem alu_sub (x y : BitVec 32) (c : Bool) : (alu .sub x y c).1 = x - y := not_add_one x y
theorem alu_rsb (x y : BitVec 32) (c : Bool) : (alu .rsb x y c).1 = y - x :=
  (congrArg (· + _) (BitVec.add_comm _ _)).trans (not_add_one y x)
theorem alu_rsc (x y : BitVec 32) (c : Bool) : (alu .rsc x y c).1 = y + ~~~x + (BitVec.ofBool c).setWidth 32 :=
  congrArg (· + _) (BitVec.add_comm _ _)

theorem valid_true (m : Mem) : ∀ b o, Mem.valid_pointer m b o = true → Mem.valid_pointer m b o = true := fun _ _ h => h

/-- The instructions with one data-processing word. -/
def arithmetic : Instruction → Bool
  | .Padd .. | .Pand .. | .Pbic .. | .Peor .. | .Porr .. | .Prsb .. | .Psub .. | .Padc .. | .Psbc .. | .Prsc .. | .Padds ..
  | .Psubs .. | .Prsbs .. | .Pmvn .. | .Pmov .. | .Pcmp .. | .Pcmn .. | .Plsl .. | .Plsr .. | .Pasr .. | .Pmovw .. | .Pmovt ..
  | .Pmul .. | .Pmla .. | .Pumull .. | .Psmull .. | .Pclz .. | .Prev .. | .Prev16 .. | .Psbfx .. | .Pmovite .. => true
  | _ => false

theorem toNat_append' {n m : Nat} (a : BitVec n) (b : BitVec m) : (a ++ b).toNat = a.toNat * 2 ^ m + b.toNat := by
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt b.isLt, Nat.shiftLeft_eq]

theorem reverse4_value (n : Int32) : reverse4 n = Expanded.byteswap n := by
  have big : LCC.Archi.big_endian = false := rfl
  apply BitVec.eq_of_toNat_eq
  have := n.isLt
  simp only [reverse4, toNat_append', BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, Expanded.byteswap, I32.repr,
    decode_int, encode_int, rev_if_be, big, Bool.false_eq_true, if_false, bytes_of_int, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, int_of_bytes, BitVec.toNat_ofInt, I32.unsigned,
    show (((2 : Nat) ^ 8 : Nat) : Int) = 256 from rfl, show (((2 : Nat) ^ 32 : Nat) : Int) = 4294967296 from rfl]
  generalize n.toNat = x at *
  have h₁ : ((x : Int) % 256).toNat = x % 256 := by omega
  have h₂ : ((x : Int) / 256 % 256).toNat = x / 256 % 256 := by omega
  have h₃ : ((x : Int) / 256 / 256 % 256).toNat = x / 65536 % 256 := by omega
  have h₄ : ((x : Int) / 256 / 256 / 256 % 256).toNat = x / 16777216 % 256 := by omega
  rw [h₁, h₂, h₃, h₄]
  have := Nat.mod_lt x (show 0 < 256 by decide)
  have := Nat.mod_lt (x / 256) (show 0 < 256 by decide)
  have := Nat.mod_lt (x / 65536) (show 0 < 256 by decide)
  have := Nat.mod_lt (x / 16777216) (show 0 < 256 by decide)
  simp only [show 2 ^ 0 = 1 from rfl, show 2 ^ 8 = 256 from rfl, show 2 ^ 16 = 65536 from rfl, show 2 ^ 24 = 16777216 from rfl,
    show 2 ^ (8 + 8) = 65536 from rfl, show 2 ^ (8 + (8 + 8)) = 16777216 from rfl, Nat.div_one]
  generalize x % 256 = a at *
  generalize x / 256 % 256 = b at *
  generalize x / 65536 % 256 = c at *
  generalize x / 16777216 % 256 = d at *
  omega

theorem arithmetic_step (st : Start A fixed r m s) (hi : arithmetic i = true) (hl : lower e s.pc i = some l)
    (h : Expanded.exec cfg ge f i ⟨r,m⟩ = some st') : Fits A fixed cfg.target i l s st' := by
  have core := st.regs.core
  cases i <;> first | contradiction | skip
  case Padd d a so =>
    obtain rfl := Option.some.inj h
    exact alu_fits_nf st rfl hl fun w hw => by rw [alu_add]; exact (core.x a).add hw
  case Pand d a so =>
    obtain rfl := Option.some.inj h
    exact alu_fits_nf st rfl hl fun w hw => (core.x a).and hw
  case Pbic d a so =>
    obtain rfl := Option.some.inj h
    exact alu_fits_nf st rfl hl fun w hw => (core.x a).and hw.not
  case Peor d a so =>
    obtain rfl := Option.some.inj h
    exact alu_fits_nf st rfl hl fun w hw => (core.x a).xor hw
  case Porr d a so =>
    obtain rfl := Option.some.inj h
    exact alu_fits_nf st rfl hl fun w hw => (core.x a).or hw
  case Prsb d a so =>
    obtain rfl := Option.some.inj h
    exact alu_fits_nf st rfl hl fun w hw => by rw [alu_rsb]; exact hw.sub (core.x a)
  case Psub d a so =>
    obtain rfl := Option.some.inj h
    exact alu_fits_nf st rfl hl fun w hw => by rw [alu_sub]; exact (core.x a).sub hw
  case Pmvn d so =>
    obtain rfl := Option.some.inj h
    exact alu_fits_nf st rfl hl fun w hw => hw.not
  case Padc d a so =>
    obtain rfl := Option.some.inj h
    exact alu_fits st rfl hl fun w hw => by
      rw [show (alu .adc _ _ _).1 = _ from add_carry_value _ _ _]
      exact ((core.x a).add hw).add (core.flags .CC).rep
  case Psbc d a so =>
    obtain rfl := Option.some.inj h
    exact alu_fits st rfl hl fun w hw => (core.x a).subCarry hw (core.flags .CC)
  case Prsc d a so =>
    obtain rfl := Option.some.inj h
    exact alu_fits_nf st rfl hl fun w hw => by rw [alu_rsc]; exact hw.subCarry (core.x a) (core.flags .CC)
  case Padds d a so =>
    obtain rfl := Option.some.inj h
    refine alus_fits st rfl hl (fun _ _ _ => by simp [alu]) (fun w hw => by rw [alu_add]; exact (core.x a).add hw)
      addFlags_keeps fun w hw f hf => ?_
    cases hf
    exact (core.x a).addition _ hw
  case Psubs d a so =>
    obtain rfl := Option.some.inj h
    refine alus_fits st rfl hl (fun _ _ _ => by simp [alu]) (fun w hw => by rw [alu_sub]; exact (core.x a).sub hw)
      compare_int_keeps fun w hw f hf => ?_
    cases hf
    rw [compare_flags]
    exact (core.x a).compare _ st.layout (fun _ _ h => by contradiction) hw
  case Prsbs d a so =>
    obtain rfl := Option.some.inj h
    refine alus_fits st rfl hl (fun _ _ _ => by simp [alu]) (fun w hw => by rw [alu_rsb]; exact hw.sub (core.x a))
      compare_int_keeps fun w hw f hf => ?_
    cases hf
    rw [addWithCarry_comm, compare_flags]
    exact hw.compare _ st.layout (fun _ _ h => by contradiction) (core.x a)
  case Pmov d so =>
    obtain rfl := Option.some.inj h
    obtain ⟨x, hx, hl⟩ := Option.bind_eq_some_iff.mp hl
    obtain ⟨o, ho, hx⟩ := Option.bind_eq_some_iff.mp hx
    cases hx
    obtain ⟨w, hw, hr⟩ := operand_rep core ho
    exact set_fits_nf st rfl (Option.some.inj hl).symm (exec_alu hw) hr
  case Pcmp a so =>
    obtain rfl := Option.some.inj h
    obtain ⟨o, ho, hl⟩ := Option.bind_eq_some_iff.mp hl
    obtain ⟨w, hw, hr⟩ := operand_rep core ho
    refine .reg st (Option.some.inj hl).symm rfl (exec_cmp hw) rfl rfl (core.reflag compare_int_keeps ?_)
    simp only [Bool.false_eq_true, if_false, Bool.not_false]
    rw [compare_flags]
    exact (core.x a).compare _ st.layout (valid_true m) hr
  case Pcmn a so =>
    obtain rfl := Option.some.inj h
    obtain ⟨o, ho, hl⟩ := Option.bind_eq_some_iff.mp hl
    obtain ⟨w, hw, hr⟩ := operand_rep core ho
    exact .reg st (Option.some.inj hl).symm rfl (exec_cmp hw) rfl rfl (core.reflag addFlags_keeps ((core.x a).addition _ hr))
  case Plsl d a b =>
    obtain rfl := Option.some.inj h
    exact set_fits_nf st rfl (Option.some.inj hl).symm exec_shiftReg ((core.x a).shl (core.x b))
  case Plsr d a b =>
    obtain rfl := Option.some.inj h
    exact set_fits_nf st rfl (Option.some.inj hl).symm exec_shiftReg ((core.x a).shru (core.x b))
  case Pasr d a b =>
    obtain rfl := Option.some.inj h
    exact set_fits_nf st rfl (Option.some.inj hl).symm exec_shiftReg ((core.x a).shr (core.x b))
  case Pmovw d n =>
    obtain rfl := Option.some.inj h
    have hl : (if n.toNat < 65536 then some [always (.wide false (n.setWidth 16) (num d))] else none) = some l := hl
    split at hl <;> cases hl
    rename_i hn
    refine set_fits (w := (n.setWidth 16).setWidth 32) st rfl rfl (by simp [exec]) ?_
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth]
    omega
  case Pmovt d n =>
    obtain rfl := Option.some.inj h
    have hl : (if n.toNat < 65536 then some [always (.wide true (n.setWidth 16) (num d))] else none) = some l := hl
    split at hl <;> cases hl
    rename_i hn
    exact set_fits st rfl rfl (by simp [exec]) (.movt hn (core.x d))
  case Pmul d a b =>
    obtain rfl := Option.some.inj h
    exact set_fits st rfl (Option.some.inj hl).symm (by simp [exec]) ((core.x a).mul (core.x b))
  case Pmla d a b c =>
    obtain rfl := Option.some.inj h
    exact set_fits st rfl (Option.some.inj hl).symm (by simp [exec]) (((core.x a).mul (core.x b)).add (core.x c))
  case Pumull lo top a b =>
    obtain rfl := Option.some.inj h
    have hl : (if lo = top then none else some [always (.mul .umull (num top) (num lo) (num b) (num a))]) = some l := hl
    split at hl <;> cases hl
    rename_i hne
    have hne : num top ≠ num lo := fun h => hne (num_inj h).symm
    refine .reg (s' := (s.setR (num lo) (low ((s.x (num a)).setWidth 64 * (s.x (num b)).setWidth 64))).setR (num top) (high ((s.x (num a)).setWidth 64 * (s.x (num b)).setWidth 64)))
      st rfl rfl (by simp [exec, hne]) rfl rfl ((core.setR lo ?_).setR top ((core.x a).mulhu (core.x b)))
    rw [low_mul]; exact (core.x a).mul (core.x b)
  case Psmull lo top a b =>
    obtain rfl := Option.some.inj h
    have hl : (if lo = top then none else some [always (.mul .smull (num top) (num lo) (num b) (num a))]) = some l := hl
    split at hl <;> cases hl
    rename_i hne
    have hne : num top ≠ num lo := fun h => hne (num_inj h).symm
    refine .reg (s' := (s.setR (num lo) (low ((s.x (num a)).signExtend 64 * (s.x (num b)).signExtend 64))).setR (num top) (high ((s.x (num a)).signExtend 64 * (s.x (num b)).signExtend 64)))
      st rfl rfl (by simp [exec, hne]) rfl rfl ((core.setR lo ?_).setR top ((core.x a).mulhs (core.x b)))
    rw [low_mul_signed]; exact (core.x a).mul (core.x b)
  case Pclz d a =>
    obtain rfl := Option.some.inj h
    refine set_fits (w := (s.x (num a)).clz) st rfl (Option.some.inj hl).symm (by simp [exec]) ?_
    have := core.x a
    generalize r.rs (.IR a) = v at this
    values
    rw [show s.x (num a) = _ from this]; rfl
  case Prev d a =>
    obtain rfl := Option.some.inj h
    refine set_fits (w := reverse4 (s.x (num a))) st rfl (Option.some.inj hl).symm (by simp [exec]) ?_
    have := core.x a
    generalize r.rs (.IR a) = v at this
    values
    rw [show s.x (num a) = _ from this]; exact reverse4_value _
  case Prev16 d a =>
    obtain rfl := Option.some.inj h
    refine set_fits (w := reverse22 (s.x (num a))) st rfl (Option.some.inj hl).symm (by simp [exec]) ?_
    have := core.x a
    generalize r.rs (.IR a) = v at this
    values
    rw [show s.x (num a) = _ from this]; rfl
  case Psbfx d a lsb sz =>
    obtain rfl := Option.some.inj h
    have hl : (if 0 < sz.toNat ∧ lsb.toNat + sz.toNat ≤ 32 then
      some [always (.sbfx (num d) (num a) (lsb.setWidth 5) ((sz - 1).setWidth 5))] else none) = some l := hl
    split at hl <;> cases hl
    rename_i hs
    obtain ⟨pos, le⟩ := hs
    have hz : ((sz - 1).setWidth 5).toNat + 1 = sz.toNat := by
      simp only [BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_ofNat]
      change ((2 ^ 32 - 1 + sz.toNat) % 2 ^ 32) % 2 ^ 5 + 1 = _
      omega
    have hb : (lsb.setWidth 5).toNat = lsb.toNat := by rw [BitVec.toNat_setWidth]; omega
    refine set_fits (w := I32.sign_ext (((sz - 1).setWidth 5).toNat + 1) (s.x (num a) >>> (lsb.setWidth 5).toNat)) st rfl rfl ?_ ?_
    · have : ¬ 32 ≤ (lsb.setWidth 5).toNat + ((sz - 1).setWidth 5).toNat := by omega
      simp only [exec, num_ne, this, or_self, if_false]
      rfl
    · rw [hz, hb]
      have := core.x a
      generalize r.rs (.IR a) = v at this
      values
      simp only [Val.shru, small_ltu (show lsb.toNat < 32 by omega), if_true, Val.sign_ext, Rep, I32.shru, BitVec.ushiftRight_eq']
      rw [show s.x (num a) = _ from this]
  case Pmovite c d t f =>
    obtain rfl := Option.some.inj h
    obtain ⟨x, hx, hl⟩ := Option.bind_eq_some_iff.mp hl
    obtain ⟨y, hy, hl⟩ := Option.bind_eq_some_iff.mp hl
    obtain ⟨o, ho, hx⟩ := Option.bind_eq_some_iff.mp hx
    obtain ⟨o', ho', hy⟩ := Option.bind_eq_some_iff.mp hy
    cases hx; cases hy; cases hl
    obtain ⟨w, hw, hr⟩ := operand_rep core ho
    obtain ⟨w', hw', hr'⟩ := operand_rep (core.congr (s' := s.next) (fun _ _ => rfl) rfl rfl rfl) ho'
    obtain ⟨run, pc, mem⟩ := either (fixed := fixed) (i := .Pmovite c d t f) rfl rfl (exec_alu hw) (exec_alu hw') rfl rfl rfl rfl rfl
    refine ⟨_, run, ⟨?_, ?_, st.layout⟩, pc⟩
    · have := (core.setR d (hr.ite core.flags hr' c)).congr (rs' := nextinstr (set r.rs (.IR d)
        (ite_val (eval_testcond c r.rs) (eval_shift_op t r.rs) (eval_shift_op f r.rs)))) (s' := if holds (condition c) s.flags then
          (s.setR (num d) (alu .mov (s.r 0) w s.flags.c).1).next.next else (s.next.setR (num d) (alu .mov (s.next.r 0) w' s.next.flags.c).1).next)
        (fun q hq => by simp [nextinstr, Asm.set, hq]) (by split <;> rfl) (by split <;> rfl) (by split <;> rfl)
      exact this.of
    · rw [mem]; exact st.mem

end LCC.ARM.A32
