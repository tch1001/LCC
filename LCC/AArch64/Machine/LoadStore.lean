/- The load and store instructions, and pairs. -/
import LCC.AArch64.Machine.Transfer

namespace LCC.AArch64.Machine
open Asm

variable {A : Place} {zones : Zones} {rs rs₁ : Regset} {m m₁ : Mem} {s s₁ : MState} {e : Env}
  {l : List Inst} {rel : Relocation} {ge : Genv} {f : Function} {i : Instruction} {v v₁ v₂ : Val} {w w₁ w₂ : BitVec 64}

/-! ## Results of loads -/

theorem unsigned_load {n : Nat} (h : n < 2 ^ 32) (hv : Rep A v (BitVec.ofNat 64 n)) :
    Rep A (Val.longofintu v) (BitVec.ofNat 64 n) := by
  have := hv.longofintu
  rwa [setWidth_ofNat' (by decide), show (BitVec.ofNat 32 n).setWidth 64 = BitVec.ofNat 64 n by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]] at this

theorem signExtend_twice {k n p : Nat} (x : BitVec k) (h : k ≤ n) (h' : n ≤ p) :
    (x.signExtend n).signExtend p = x.signExtend p := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend_of_le h', BitVec.toInt_signExtend_of_le h, BitVec.toInt_signExtend_of_le (Nat.le_trans h h')]

theorem signed_load {k n : Nat} (hk : k ≤ 32)
    (hv : Rep A v (((BitVec.ofNat k n).signExtend 32).setWidth 64)) :
    Rep A (Val.longofint v) ((BitVec.ofNat k n).signExtend 64) := by
  have := hv.longofint
  rwa [low_low, signExtend_twice _ hk (by decide)] at this

theorem signed_word {n : Nat} (hv : Rep A v (BitVec.ofNat 64 n)) :
    Rep A (Val.longofint v) ((BitVec.ofNat 32 n).signExtend 64) := by
  have := hv.longofint
  rwa [setWidth_ofNat' (by decide)] at this

theorem sim_ldrw {rd : Ireg} {am : Asm.Addressing} (st : Start A zones rs m s) (ok : Linked A rel ge e)
    (al : Expanded.usesSP (.Pldrw rd am) = true → s.sp.toNat % 16 = 0) (h : lower e s.pc (.Pldrw rd am) = some l) :
    Sim A zones (.Pldrw rd am) l rs s (Expanded.exec rel ge f (.Pldrw rd am) rs m) := by
  obtain ⟨x, hx, rfl⟩ := one_some h
  exact Sim.loadX (chunk := .Mint32) st ok (fun h => al (by simp only [Expanded.usesSP, Expanded.accessOf, h]; rfl)) hx rfl rfl rfl rfl rfl
    (fun v n hn hv => hv) (loads_expanded .Mint32 am _)

theorem sim_ldrw_a {rd : Ireg} {am : Asm.Addressing} (st : Start A zones rs m s) (ok : Linked A rel ge e)
    (al : Expanded.usesSP (.Pldrw_a rd am) = true → s.sp.toNat % 16 = 0) (h : lower e s.pc (.Pldrw_a rd am) = some l) :
    Sim A zones (.Pldrw_a rd am) l rs s (Expanded.exec rel ge f (.Pldrw_a rd am) rs m) := by
  obtain ⟨x, hx, rfl⟩ := one_some h
  exact Sim.loadX (chunk := .Many32) st ok (fun h => al (by simp only [Expanded.usesSP, Expanded.accessOf, h]; rfl)) hx rfl rfl rfl rfl rfl
    (fun v n hn hv => hv) (loads_exec .Many32 _ am _)

theorem sim_ldrx {rd : Ireg} {am : Asm.Addressing} (st : Start A zones rs m s) (ok : Linked A rel ge e)
    (al : Expanded.usesSP (.Pldrx rd am) = true → s.sp.toNat % 16 = 0) (h : lower e s.pc (.Pldrx rd am) = some l) :
    Sim A zones (.Pldrx rd am) l rs s (Expanded.exec rel ge f (.Pldrx rd am) rs m) := by
  obtain ⟨x, hx, rfl⟩ := one_some h
  exact Sim.loadX (chunk := .Mint64) st ok (fun h => al (by simp only [Expanded.usesSP, Expanded.accessOf, h]; rfl)) hx rfl rfl rfl rfl rfl
    (fun v n hn hv => hv) (loads_expanded .Mint64 am _)

theorem sim_ldrx_a {rd : Ireg} {am : Asm.Addressing} (st : Start A zones rs m s) (ok : Linked A rel ge e)
    (al : Expanded.usesSP (.Pldrx_a rd am) = true → s.sp.toNat % 16 = 0) (h : lower e s.pc (.Pldrx_a rd am) = some l) :
    Sim A zones (.Pldrx_a rd am) l rs s (Expanded.exec rel ge f (.Pldrx_a rd am) rs m) := by
  obtain ⟨x, hx, rfl⟩ := one_some h
  exact Sim.loadX (chunk := .Many64) st ok (fun h => al (by simp only [Expanded.usesSP, Expanded.accessOf, h]; rfl)) hx rfl rfl rfl rfl rfl
    (fun v n hn hv => hv) (loads_exec .Many64 _ am _)

theorem sim_ldrzw {rd : Ireg} {am : Asm.Addressing} (st : Start A zones rs m s) (ok : Linked A rel ge e)
    (al : Expanded.usesSP (.Pldrzw rd am) = true → s.sp.toNat % 16 = 0) (h : lower e s.pc (.Pldrzw rd am) = some l) :
    Sim A zones (.Pldrzw rd am) l rs s (Expanded.exec rel ge f (.Pldrzw rd am) rs m) := by
  obtain ⟨x, hx, rfl⟩ := one_some h
  exact Sim.loadX (chunk := .Mint32) st ok (fun h => al (by simp only [Expanded.usesSP, Expanded.accessOf, h]; rfl)) hx rfl rfl rfl rfl rfl
    (fun v n hn hv => unsigned_load hn hv) (loads_exec .Mint32 _ am _)

theorem sim_ldrsw {rd : Ireg} {am : Asm.Addressing} (st : Start A zones rs m s) (ok : Linked A rel ge e)
    (al : Expanded.usesSP (.Pldrsw rd am) = true → s.sp.toNat % 16 = 0) (h : lower e s.pc (.Pldrsw rd am) = some l) :
    Sim A zones (.Pldrsw rd am) l rs s (Expanded.exec rel ge f (.Pldrsw rd am) rs m) := by
  obtain ⟨x, hx, rfl⟩ := one_some h
  exact Sim.loadX (chunk := .Mint32) st ok (fun h => al (by simp only [Expanded.usesSP, Expanded.accessOf, h]; rfl)) hx rfl rfl rfl rfl rfl
    (fun v n hn hv => signed_word hv) (loads_exec .Mint32 _ am _)

theorem sim_ldrb {sz : Isize} {rd : Ireg} {am : Asm.Addressing} (st : Start A zones rs m s) (ok : Linked A rel ge e)
    (al : Expanded.usesSP (.Pldrb sz rd am) = true → s.sp.toNat % 16 = 0) (h : lower e s.pc (.Pldrb sz rd am) = some l) :
    Sim A zones (.Pldrb sz rd am) l rs s (Expanded.exec rel ge f (.Pldrb sz rd am) rs m) := by
  obtain ⟨x, hx, rfl⟩ := one_some h
  cases sz
  · exact Sim.loadX st ok (fun h => al (by simp only [Expanded.usesSP, Expanded.accessOf, h]; rfl)) hx rfl rfl rfl rfl rfl
      (fun v n hn hv => hv) (loads_expanded .Mint8unsigned am _)
  · exact Sim.loadX st ok (fun h => al (by simp only [Expanded.usesSP, Expanded.accessOf, h]; rfl)) hx rfl rfl rfl rfl rfl
      (fun v n hn hv => unsigned_load (Nat.lt_trans hn (by decide)) hv) (loads_exec .Mint8unsigned _ am _)

theorem sim_ldrh {sz : Isize} {rd : Ireg} {am : Asm.Addressing} (st : Start A zones rs m s) (ok : Linked A rel ge e)
    (al : Expanded.usesSP (.Pldrh sz rd am) = true → s.sp.toNat % 16 = 0) (h : lower e s.pc (.Pldrh sz rd am) = some l) :
    Sim A zones (.Pldrh sz rd am) l rs s (Expanded.exec rel ge f (.Pldrh sz rd am) rs m) := by
  obtain ⟨x, hx, rfl⟩ := one_some h
  cases sz
  · exact Sim.loadX st ok (fun h => al (by simp only [Expanded.usesSP, Expanded.accessOf, h]; rfl)) hx rfl rfl rfl rfl rfl
      (fun v n hn hv => hv) (loads_expanded .Mint16unsigned am _)
  · exact Sim.loadX st ok (fun h => al (by simp only [Expanded.usesSP, Expanded.accessOf, h]; rfl)) hx rfl rfl rfl rfl rfl
      (fun v n hn hv => unsigned_load (Nat.lt_trans hn (by decide)) hv) (loads_exec .Mint16unsigned _ am _)

theorem sim_ldrsb {sz : Isize} {rd : Ireg} {am : Asm.Addressing} (st : Start A zones rs m s) (ok : Linked A rel ge e)
    (al : Expanded.usesSP (.Pldrsb sz rd am) = true → s.sp.toNat % 16 = 0) (h : lower e s.pc (.Pldrsb sz rd am) = some l) :
    Sim A zones (.Pldrsb sz rd am) l rs s (Expanded.exec rel ge f (.Pldrsb sz rd am) rs m) := by
  obtain ⟨x, hx, rfl⟩ := one_some h
  cases sz
  · exact Sim.loadX st ok (fun h => al (by simp only [Expanded.usesSP, Expanded.accessOf, h]; rfl)) hx rfl rfl rfl rfl rfl
      (fun v n hn hv => hv) (loads_exec .Mint8signed _ am _)
  · exact Sim.loadX st ok (fun h => al (by simp only [Expanded.usesSP, Expanded.accessOf, h]; rfl)) hx rfl rfl rfl rfl rfl
      (fun v n hn hv => signed_load (k := 8) (by decide) hv) (loads_exec .Mint8signed _ am _)

theorem sim_ldrsh {sz : Isize} {rd : Ireg} {am : Asm.Addressing} (st : Start A zones rs m s) (ok : Linked A rel ge e)
    (al : Expanded.usesSP (.Pldrsh sz rd am) = true → s.sp.toNat % 16 = 0) (h : lower e s.pc (.Pldrsh sz rd am) = some l) :
    Sim A zones (.Pldrsh sz rd am) l rs s (Expanded.exec rel ge f (.Pldrsh sz rd am) rs m) := by
  obtain ⟨x, hx, rfl⟩ := one_some h
  cases sz
  · exact Sim.loadX st ok (fun h => al (by simp only [Expanded.usesSP, Expanded.accessOf, h]; rfl)) hx rfl rfl rfl rfl rfl
      (fun v n hn hv => hv) (loads_exec .Mint16signed _ am _)
  · exact Sim.loadX st ok (fun h => al (by simp only [Expanded.usesSP, Expanded.accessOf, h]; rfl)) hx rfl rfl rfl rfl rfl
      (fun v n hn hv => signed_load (k := 16) (by decide) hv) (loads_exec .Mint16signed _ am _)

theorem sim_ldrs {rd : Freg} {am : Asm.Addressing} (st : Start A zones rs m s) (ok : Linked A rel ge e)
    (al : Expanded.usesSP (.Pldrs rd am) = true → s.sp.toNat % 16 = 0) (h : lower e s.pc (.Pldrs rd am) = some l) :
    Sim A zones (.Pldrs rd am) l rs s (Expanded.exec rel ge f (.Pldrs rd am) rs m) := by
  obtain ⟨x, hx, rfl⟩ := one_some h
  exact Sim.loadD (chunk := .Mfloat32) st ok (fun h => al (by simp only [Expanded.usesSP, Expanded.accessOf, h]; rfl)) hx rfl rfl rfl rfl rfl
    (fun v n hn hv => hv) (loads_exec .Mfloat32 _ am _)

theorem sim_ldrd {rd : Freg} {am : Asm.Addressing} (st : Start A zones rs m s) (ok : Linked A rel ge e)
    (al : Expanded.usesSP (.Pldrd rd am) = true → s.sp.toNat % 16 = 0) (h : lower e s.pc (.Pldrd rd am) = some l) :
    Sim A zones (.Pldrd rd am) l rs s (Expanded.exec rel ge f (.Pldrd rd am) rs m) := by
  obtain ⟨x, hx, rfl⟩ := one_some h
  exact Sim.loadD (chunk := .Mfloat64) st ok (fun h => al (by simp only [Expanded.usesSP, Expanded.accessOf, h]; rfl)) hx rfl rfl rfl rfl rfl
    (fun v n hn hv => hv) (loads_exec .Mfloat64 _ am _)

theorem sim_ldrd_a {rd : Freg} {am : Asm.Addressing} (st : Start A zones rs m s) (ok : Linked A rel ge e)
    (al : Expanded.usesSP (.Pldrd_a rd am) = true → s.sp.toNat % 16 = 0) (h : lower e s.pc (.Pldrd_a rd am) = some l) :
    Sim A zones (.Pldrd_a rd am) l rs s (Expanded.exec rel ge f (.Pldrd_a rd am) rs m) := by
  obtain ⟨x, hx, rfl⟩ := one_some h
  exact Sim.loadD (chunk := .Many64) st ok (fun h => al (by simp only [Expanded.usesSP, Expanded.accessOf, h]; rfl)) hx rfl rfl rfl rfl rfl
    (fun v n hn hv => hv) (loads_exec .Many64 _ am _)

theorem base_other {p : Prop} (r : Ireg) : ∀ b, Preg.IR r ≠ preg_of_iregsp b → p ∨ sr b = 31 ∨ sr b ≠ xr r := by
  intro b hb
  right
  cases b with
  | XSP => exact .inl rfl
  | RR1 r' => exact .inr fun h => hb (by rw [← xr_inj h]; rfl)

theorem sim_strw {r : Ireg} {am : Asm.Addressing} (st : Start A zones rs m s) (ok : Linked A rel ge e)
    (al : Expanded.usesSP (.Pstrw r am) = true → s.sp.toNat % 16 = 0) (h : lower e s.pc (.Pstrw r am) = some l) :
    Sim A zones (.Pstrw r am) l rs s (Expanded.exec rel ge f (.Pstrw r am) rs m) := by
  obtain ⟨x, hx, rfl⟩ := one_some h
  exact Sim.store (r := .IR r) st ok (fun h => al (by simp only [Expanded.usesSP, Expanded.accessOf, h]; rfl)) hx rfl rfl rfl rfl
    (base_other r) (st.regs.ir r) (stores_expanded .Mint32 am _)

theorem sim_strw_a {r : Ireg} {am : Asm.Addressing} (st : Start A zones rs m s) (ok : Linked A rel ge e)
    (al : Expanded.usesSP (.Pstrw_a r am) = true → s.sp.toNat % 16 = 0) (h : lower e s.pc (.Pstrw_a r am) = some l) :
    Sim A zones (.Pstrw_a r am) l rs s (Expanded.exec rel ge f (.Pstrw_a r am) rs m) := by
  obtain ⟨x, hx, rfl⟩ := one_some h
  exact Sim.store (r := .IR r) st ok (fun h => al (by simp only [Expanded.usesSP, Expanded.accessOf, h]; rfl)) hx rfl rfl rfl rfl
    (base_other r) (st.regs.ir r) (stores_exec .Many32 am _)

theorem sim_strx {r : Ireg} {am : Asm.Addressing} (st : Start A zones rs m s) (ok : Linked A rel ge e)
    (al : Expanded.usesSP (.Pstrx r am) = true → s.sp.toNat % 16 = 0) (h : lower e s.pc (.Pstrx r am) = some l) :
    Sim A zones (.Pstrx r am) l rs s (Expanded.exec rel ge f (.Pstrx r am) rs m) := by
  obtain ⟨x, hx, rfl⟩ := one_some h
  exact Sim.store (r := .IR r) st ok (fun h => al (by simp only [Expanded.usesSP, Expanded.accessOf, h]; rfl)) hx rfl rfl rfl rfl
    (base_other r) (st.regs.ir r) (stores_expanded .Mint64 am _)

theorem sim_strx_a {r : Ireg} {am : Asm.Addressing} (st : Start A zones rs m s) (ok : Linked A rel ge e)
    (al : Expanded.usesSP (.Pstrx_a r am) = true → s.sp.toNat % 16 = 0) (h : lower e s.pc (.Pstrx_a r am) = some l) :
    Sim A zones (.Pstrx_a r am) l rs s (Expanded.exec rel ge f (.Pstrx_a r am) rs m) := by
  obtain ⟨x, hx, rfl⟩ := one_some h
  exact Sim.store (r := .IR r) st ok (fun h => al (by simp only [Expanded.usesSP, Expanded.accessOf, h]; rfl)) hx rfl rfl rfl rfl
    (base_other r) (st.regs.ir r) (stores_exec .Many64 am _)

theorem sim_strb {r : Ireg} {am : Asm.Addressing} (st : Start A zones rs m s) (ok : Linked A rel ge e)
    (al : Expanded.usesSP (.Pstrb r am) = true → s.sp.toNat % 16 = 0) (h : lower e s.pc (.Pstrb r am) = some l) :
    Sim A zones (.Pstrb r am) l rs s (Expanded.exec rel ge f (.Pstrb r am) rs m) := by
  obtain ⟨x, hx, rfl⟩ := one_some h
  exact Sim.store (r := .IR r) st ok (fun h => al (by simp only [Expanded.usesSP, Expanded.accessOf, h]; rfl)) hx rfl rfl rfl rfl
    (base_other r) (st.regs.ir r) (stores_expanded .Mint8unsigned am _)

theorem sim_strh {r : Ireg} {am : Asm.Addressing} (st : Start A zones rs m s) (ok : Linked A rel ge e)
    (al : Expanded.usesSP (.Pstrh r am) = true → s.sp.toNat % 16 = 0) (h : lower e s.pc (.Pstrh r am) = some l) :
    Sim A zones (.Pstrh r am) l rs s (Expanded.exec rel ge f (.Pstrh r am) rs m) := by
  obtain ⟨x, hx, rfl⟩ := one_some h
  exact Sim.store (r := .IR r) st ok (fun h => al (by simp only [Expanded.usesSP, Expanded.accessOf, h]; rfl)) hx rfl rfl rfl rfl
    (base_other r) (st.regs.ir r) (stores_expanded .Mint16unsigned am _)

theorem sim_strs {r : Freg} {am : Asm.Addressing} (st : Start A zones rs m s) (ok : Linked A rel ge e)
    (al : Expanded.usesSP (.Pstrs r am) = true → s.sp.toNat % 16 = 0) (h : lower e s.pc (.Pstrs r am) = some l) :
    Sim A zones (.Pstrs r am) l rs s (Expanded.exec rel ge f (.Pstrs r am) rs m) := by
  obtain ⟨x, hx, rfl⟩ := one_some h
  exact Sim.store (r := .FR r) st ok (fun h => al (by simp only [Expanded.usesSP, Expanded.accessOf, h]; rfl)) hx rfl rfl rfl rfl
    (fun _ _ => .inl rfl) (st.regs.d r) (stores_exec .Mfloat32 am _)

theorem sim_strd {r : Freg} {am : Asm.Addressing} (st : Start A zones rs m s) (ok : Linked A rel ge e)
    (al : Expanded.usesSP (.Pstrd r am) = true → s.sp.toNat % 16 = 0) (h : lower e s.pc (.Pstrd r am) = some l) :
    Sim A zones (.Pstrd r am) l rs s (Expanded.exec rel ge f (.Pstrd r am) rs m) := by
  obtain ⟨x, hx, rfl⟩ := one_some h
  exact Sim.store (r := .FR r) st ok (fun h => al (by simp only [Expanded.usesSP, Expanded.accessOf, h]; rfl)) hx rfl rfl rfl rfl
    (fun _ _ => .inl rfl) (st.regs.d r) (stores_exec .Mfloat64 am _)

theorem sim_strd_a {r : Freg} {am : Asm.Addressing} (st : Start A zones rs m s) (ok : Linked A rel ge e)
    (al : Expanded.usesSP (.Pstrd_a r am) = true → s.sp.toNat % 16 = 0) (h : lower e s.pc (.Pstrd_a r am) = some l) :
    Sim A zones (.Pstrd_a r am) l rs s (Expanded.exec rel ge f (.Pstrd_a r am) rs m) := by
  obtain ⟨x, hx, rfl⟩ := one_some h
  exact Sim.store (r := .FR r) st ok (fun h => al (by simp only [Expanded.usesSP, Expanded.accessOf, h]; rfl)) hx rfl rfl rfl rfl
    (fun _ _ => .inl rfl) (st.regs.d r) (stores_exec .Many64 am _)

/-! ## Pairs -/

/-- The two accesses of a pair. -/
theorem Safe.pair {load : Bool} {x : Inst} {addr : Address} (ht : touches x s = [⟨!load, addr, 8⟩, ⟨!load, addr + 8, 8⟩])
    (h₁ : ∀ k < 8, (if load then zones.readable else zones.writable) (addr + BitVec.ofNat 64 k))
    (h₂ : ∀ k < 8, (if load then zones.readable else zones.writable) (addr + 8 + BitVec.ofNat 64 k)) : Safe zones x s := by
  intro t ht'
  rw [ht] at ht'
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht'
  rcases ht' with rfl | rfl <;> intro k hk
  · cases load <;> exact h₁ k hk
  · cases load <;> exact h₂ k hk

theorem pair_exec {load : Bool} {r₁ r₂ : Ireg} {am : Asm.Addressing} {x : Inst}
    (h : lowerPair load (xr r₁) (xr r₂) am = some x) (st : Regs A rs s)
    (al : Expanded.baseOf am = .XSP → s.sp.toNat % 16 = 0) (ne : load = true → r₁ ≠ r₂)
    (wb₁ : Expanded.writesBack am ≠ some (.IR r₁)) (wb₂ : Expanded.writesBack am ≠ some (.IR r₂)) :
    ∃ addr v' w', Rep A (Expanded.address rel ge am rs).1 addr ∧ (Expanded.address rel ge am rs).2 = back am v' rs ∧
      Rep A v' w' ∧ (∀ b o, back am v' rs .SP = .Vptr b o → ∃ o', rs .SP = .Vptr b o') ∧
      exec x s = some (finish am w' (if load then
          (s.setR (xr r₁) (BitVec.ofNat 64 (readBytes s.mem addr 8))).setR (xr r₂)
            (BitVec.ofNat 64 (readBytes s.mem (addr + 8) 8))
        else { s with mem := writeBytes (writeBytes s.mem addr 8 (s.r (xr r₁))) (addr + 8) 8 (s.r (xr r₂)) })).next ∧
      touches x s = [⟨!load, addr, 8⟩, ⟨!load, addr + 8, 8⟩] := by
  have pair : ∀ {idx k b}, pairAccess load idx k (xr r₁) (xr r₂) (sr b) = some x →
      ∃ imm : BitVec 7, x = .pair idx load imm (xr r₂) (sr b) (xr r₁) ∧ imm.signExtend 64 <<< 3 = k := by
    intro idx k b h
    unfold pairAccess at h
    dsimp only at h
    split at h
    · cases h; exact ⟨_, rfl, by assumption⟩
    · contradiction
  have other : ∀ idx b (r : Ireg), Expanded.writesBack am = some (preg_of_iregsp b) ∨ idx = .off →
      Expanded.writesBack am ≠ some (.IR r) → writebackOk idx false (sr b) (xr r) = true := by
    intro idx b r hw ne
    rcases hw with hw | rfl
    · cases b with
      | XSP => simp [writebackOk, sr]
      | RR1 r' =>
        have : xr r' ≠ xr r := fun h => ne (by rw [hw, xr_inj h]; rfl)
        simp [writebackOk, sr, this]
    · rfl
  have distinct : (!(load && xr r₁ == xr r₂)) = true := by
    cases load with
    | false => rfl
    | true =>
      have : xr r₁ ≠ xr r₂ := fun h => ne rfl (xr_inj h)
      simp [this]
  cases am with
  | ADimm b k =>
    obtain ⟨imm, rfl, hk⟩ := pair h
    refine ⟨s.rsp (sr b) + k, .Vundef, 0, (st.irsp b).addl (.long k), rfl, trivial, fun b o h => ⟨o, h⟩, ?_,
      by simp only [touches, indexed, hk]⟩
    simp only [exec, baseOk_of b al, other .off b _ (.inr rfl) wb₁, other .off b _ (.inr rfl) wb₂, distinct, Bool.and_self,
      if_true, indexed, hk]
    rfl
  | ADpreincr b k =>
    obtain ⟨imm, rfl, hk⟩ := pair h
    have hv : Rep A (Val.addl (rs (preg_of_iregsp b)) (.Vlong k)) (s.rsp (sr b) + k) := (st.irsp b).addl (.long k)
    refine ⟨_, _, _, hv, rfl, hv, ?_, ?_, by simp only [touches, indexed, hk]⟩
    · intro b' o h
      cases b with
      | RR1 r => exact ⟨o, by simpa [back, Asm.set, preg_of_iregsp] using h⟩
      | XSP => exact stack_sum .XSP rfl (by simpa [back, Asm.set, preg_of_iregsp] using h) (.inl rfl)
    · simp only [exec, baseOk_of b al, other .pre b _ (.inl rfl) wb₁, other .pre b _ (.inl rfl) wb₂, distinct, Bool.and_self,
        if_true, indexed, hk]
      rfl
  | ADpostincr b k =>
    obtain ⟨imm, rfl, hk⟩ := pair h
    have hv : Rep A (Val.addl (rs (preg_of_iregsp b)) (.Vlong k)) (s.rsp (sr b) + k) := (st.irsp b).addl (.long k)
    refine ⟨_, _, _, st.irsp b, rfl, hv, ?_, ?_, rfl⟩
    · intro b' o h
      cases b with
      | RR1 r => exact ⟨o, by simpa [back, Asm.set, preg_of_iregsp] using h⟩
      | XSP => exact stack_sum .XSP rfl (by simpa [back, Asm.set, preg_of_iregsp] using h) (.inl rfl)
    · simp only [exec, baseOk_of b al, other .post b _ (.inl rfl) wb₁, other .post b _ (.inl rfl) wb₂, distinct, Bool.and_self,
        if_true, indexed, hk]
      rfl
  | _ => contradiction

theorem sim_ldp {r₁ r₂ : Ireg} {am : Asm.Addressing} (st : Start A zones rs m s) (ok : Linked A rel ge e)
    (al : Expanded.usesSP (.Pldp r₁ r₂ am) = true → s.sp.toNat % 16 = 0) (h : lower e s.pc (.Pldp r₁ r₂ am) = some l) :
    Sim A zones (.Pldp r₁ r₂ am) l rs s (Expanded.exec rel ge f (.Pldp r₁ r₂ am) rs m) := by
  obtain ⟨x, hx, rfl⟩ := one_some h
  intro rs' m' eq
  change Expanded.loadPair rel ge am (.IR r₁) (.IR r₂) rs m = .Next rs' m' at eq
  unfold Expanded.loadPair at eq
  split at eq
  · contradiction
  rename_i ne
  simp only [not_or, Preg.IR.injEq] at ne
  obtain ⟨addr, v', w', ha, hb, hw, sp, ex, ht⟩ := pair_exec (rel := rel) (ge := ge) hx st.regs
    (fun h => al (by simp only [Expanded.usesSP, Expanded.accessOf, h]; rfl)) (fun _ => ne.1) ne.2.1 ne.2.2
  dsimp only at eq
  split at eq
  · rename_i v₁ v₂ hv₁ hv₂
    cases eq
    have val₁ := st.mem.load hv₁ ha
    have val₂ := st.mem.load hv₂ (ha.addl (.long 8))
    simp only [if_true] at ex
    have regs := ((st.regs.setR r₁ val₁).setR r₂ val₂).finish am hw
    obtain ⟨f₁, f₂, f₃⟩ := finish_fields am w' ((s.setR (xr r₁) (BitVec.ofNat 64 (readBytes s.mem addr 8))).setR (xr r₂)
      (BitVec.ofNat 64 (readBytes s.mem (addr + 8) 8)))
    rw [hb, write, back_set ne.2.1, back_set ne.2.2]
    refine Sim.of rfl rfl ex ⟨regs, ?_, st.layout⟩ ?_ ?_ ?_ ?_ ?_ ?_ _ _ rfl
    · rw [f₁]; simp only [setR_xr]; exact st.mem
    · rw [back_other (by intro b; cases b <;> simp [preg_of_iregsp])]; simp [Asm.set]
    · rw [f₂]; simp only [setR_xr]
    · exact .pair ht (st.layout.loadable hv₁ ha) (st.layout.loadable hv₂ (ha.addl (.long 8)))
    · rw [back_other (by intro b; cases b <;> simp [preg_of_iregsp])]; simp [Asm.set]
    · rw [f₃]; simp only [setR_xr]
    · intro b o h
      rw [← back_set ne.2.2, ← back_set ne.2.1] at h
      exact sp b o (by simpa [Asm.set] using h)
  · contradiction

theorem sim_stp {r₁ r₂ : Ireg} {am : Asm.Addressing} (st : Start A zones rs m s) (ok : Linked A rel ge e)
    (al : Expanded.usesSP (.Pstp r₁ r₂ am) = true → s.sp.toNat % 16 = 0) (h : lower e s.pc (.Pstp r₁ r₂ am) = some l) :
    Sim A zones (.Pstp r₁ r₂ am) l rs s (Expanded.exec rel ge f (.Pstp r₁ r₂ am) rs m) := by
  obtain ⟨x, hx, rfl⟩ := one_some h
  intro rs' m' eq
  change Expanded.storePair rel ge am (.IR r₁) (.IR r₂) rs m = .Next rs' m' at eq
  unfold Expanded.storePair at eq
  split at eq
  · contradiction
  rename_i ne
  simp only [not_or] at ne
  obtain ⟨addr, v', w', ha, hb, hw, sp, ex, ht⟩ := pair_exec (rel := rel) (ge := ge) hx st.regs
    (fun h => al (by simp only [Expanded.usesSP, Expanded.accessOf, h]; rfl)) (fun h => by contradiction) ne.1 ne.2
  dsimp only at eq
  split at eq
  · contradiction
  rename_i m₁ hv₁
  split at eq
  · contradiction
  rename_i m₂ hv₂
  cases eq
  obtain ⟨mem₁, lay₁⟩ := st.mem.store st.layout hv₁ ha (st.regs.ir r₁)
  obtain ⟨mem₂, lay₂⟩ := mem₁.store lay₁ hv₂ (ha.addl (.long 8)) (st.regs.ir r₂)
  simp only [Bool.false_eq_true, if_false] at ex
  have regs : Regs A rs { s with mem := writeBytes (writeBytes s.mem addr 8 (s.r (xr r₁))) (addr + 8) 8 (s.r (xr r₂)) } :=
    st.regs.congr (fun _ _ _ => rfl) rfl rfl rfl rfl
  obtain ⟨f₁, f₂, f₃⟩ := finish_fields am w'
    { s with mem := writeBytes (writeBytes s.mem addr 8 (s.r (xr r₁))) (addr + 8) 8 (s.r (xr r₂)) }
  rw [hb]
  refine Sim.of rfl rfl ex ⟨regs.finish am hw, ?_, lay₂⟩ ?_ ?_ ?_ ?_ ?_ ?_ _ _ rfl
  · rw [f₁]; exact mem₂
  · exact back_other (by intro b; cases b <;> simp [preg_of_iregsp])
  · rw [f₂]
  · exact .pair ht (st.layout.storable hv₁ ha) (lay₁.storable hv₂ (ha.addl (.long 8)))
  · exact back_other (by intro b; cases b <;> simp [preg_of_iregsp])
  · rw [f₃]
  · exact sp


end LCC.AArch64.Machine
