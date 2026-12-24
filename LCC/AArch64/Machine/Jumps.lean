/- Branches, calls and returns on the machine. -/
import LCC.AArch64.Machine.World

namespace LCC.AArch64.Machine
open Asm

variable {A : Place} {zones : Zones} {rs rs₀ rs' : Regset} {m m' : Mem} {s s' : MState}
  {l : List Inst} {rel : Relocation} {ge : Genv} {f : Function} {i : Instruction} {v : Val} {w : BitVec 64}
  {b : Block} {o : Ptrofs} {base : Address} {img : Image} {library : Address → Option ExternalFunction} {lbl : Label}

/-- At least one instruction runs. -/
def Ran (zones : Zones) (l : List Inst) (s s' : MState) : Prop :=
  ∃ x s₁, l[0]? = some x ∧ exec x s = some s₁ ∧ Safe zones x s ∧ Run zones l s.pc s₁ s'

theorem Ran.one {x : Inst} (h : exec x s = some s') (safe : Safe zones x s) : Ran zones [x] s s' :=
  ⟨x, s', rfl, h, safe, .done _⟩

/-- The machine instructions `l` do what `i` does, wherever control goes. -/
def Moves (A : Place) (zones : Zones) (ge : Genv) (i : Instruction) (l : List Inst) (rs : Regset) (s : MState)
    (out : Outcome) : Prop :=
  ∀ rs' m', out = .Next rs' m' → ∃ s',
    (Ran zones l s s' ∨ l = [] ∧ s' = s ∧ rs' .PC = Val.offset_ptr (rs .PC) POfs.one) ∧ Start A zones rs' m' s' ∧
    (∀ x, zones.fixed x → s'.mem x = s.mem x) ∧ PcRel A ge rs' s' ∧
    (keepsStack i = true → ∀ b o, rs' .SP = .Vptr b o → ∃ o', rs .SP = .Vptr b o')

theorem Here.size (h : Here A zones img library ge f b o base i rs s) : Expand.byteSize i < 2 ^ 64 := by
  obtain ⟨pre, suf, e, -⟩ := find_split h.instr
  have := checkCode_bytes h.placed.check
  rw [e, Expanded.bytes_append, Expand.bytes] at this
  omega

theorem Sim.moves {out : Outcome} (h : Sim A zones i l rs s out) (here : Here A zones img library ge f b o base i rs s)
    (size : 4 * l.length = Expand.byteSize i) : Moves A zones ge i l rs s out := by
  intro rs' m' eq
  obtain ⟨s', run, post⟩ := h rs' m' eq
  refine ⟨s', ?_, post.start, post.code, here.step post.pc post.next post.carry, post.stack⟩
  generalize hb : s.pc = base' at run
  cases run with
  | done =>
    refine .inr ⟨?_, rfl, post.pc⟩
    have := here.size
    have next := post.next
    cases l with
    | nil => rfl
    | cons x l =>
      simp only [List.length_cons] at size
      have : (BitVec.ofNat 64 (Expand.byteSize i)).toNat = 0 := by
        rw [show BitVec.ofNat 64 (Expand.byteSize i) = 0 by simpa using next]; rfl
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt here.size] at this
      omega
  | step k hpc hi he safe tail =>
    subst hb
    refine .inl ⟨_, _, ?_, he, safe, tail⟩
    have lt := (List.getElem?_eq_some_iff.mp hi).1
    have small := here.size
    have : (BitVec.ofNat 64 (4 * k)).toNat = 0 := by
      rw [show BitVec.ofNat 64 (4 * k) = 0 by simpa using hpc]; rfl
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    rwa [show k = 0 by omega] at hi

/-! ## Branches to labels -/

theorem reach_some {n : Nat} {pc dst : Address} {imm : BitVec n} (h : reach n pc dst = some imm) : target pc imm = dst := by
  unfold reach at h
  dsimp only at h
  split at h
  · cases h; assumption
  · contradiction

theorem branchTo_some {e : Env} {pc : Address} {n : Nat} {g : BitVec n → Inst} {x : Inst} (h : branchTo e pc lbl n g = some x) :
    ∃ imm a, x = g imm ∧ e.label lbl = some a ∧ target pc imm = a := by
  obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨imm, hi, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨imm, a, rfl, ha, reach_some hi⟩

/-- A jump to a label arrives where the label is. -/
theorem Here.goto (here : Here A zones img library ge f b o base i rs s) {a : Address}
    (hl : (img.env f base).label lbl = some a) (hpc : rs₀ .PC = .Vptr b o) (hs : s'.pc = a)
    (h : goto_label f lbl rs₀ m = .Next rs' m') : m' = m ∧ (∃ v, rs' = Asm.set rs₀ .PC v) ∧ PcRel A ge rs' s' := by
  unfold goto_label at h
  rw [hpc] at h
  split at h
  · rename_i pos b' o' hp he
    cases he
    cases h
    obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp hl
    obtain ⟨pre, suf, e, rfl, rfl⟩ := label_split hp hk
    obtain ⟨len, carry, -, -⟩ := checkCode_some here.placed.check
    have e' : f.fn_code = (pre ++ [.Plabel lbl]) ++ suf := by rw [e]; simp
    have small : (POfs.repr (0 + (pre.length : Int) + 1)).toNat = (pre ++ [Instruction.Plabel lbl]).length := by
      rw [e, List.length_append, List.length_cons] at len
      simp only [POfs.repr, I64.repr, BitVec.toNat_ofInt, List.length_append, List.length_singleton]
      omega
    refine ⟨rfl, ⟨_, rfl⟩, ?_, ?_, ?_⟩
    · intro b' o' f' hpc' hf'
      cases Eq.trans (show _ = _ from rfl) hpc'
      cases here.func.symm.trans hf'
      refine ⟨base, here.place, ?_, ?_⟩
      · rw [small, hs, e', List.take_left' rfl, Expanded.bytes_append]
        rfl
      · intro hc
        rw [small, e', List.drop_left' rfl] at hc
        rw [e] at carry
        rw [carryOk_at carry (by simp [losesCarry])] at hc
        contradiction
    · intro b' ef hpc' hf'
      obtain ⟨rfl, -⟩ := Val.Vptr.inj (Eq.trans (show Val.Vptr b _ = _ from rfl) hpc')
      cases here.func.symm.trans hf'
    · intro n hpc'
      cases Eq.trans (show Val.Vptr b _ = _ from rfl) hpc'
  · contradiction

theorem branch_moves (st : Start A zones rs m s) (here : Here A zones img library ge f b o base i rs s) (hl : l = [x])
    (size : Expand.byteSize i = 4) (hs : testsBits i = false → setsFlags i = false) {a : Address}
    (label : (img.env f base).label lbl = some a) {yes taken : Bool} {test : Option Bool}
    (he : exec x s = some (if taken then { s with pc := a } else s.next))
    (ht : ∀ b, test = some b → taken = (b == yes)) (hi : testsBits i = false) (quiet : touches x s = [] := by rfl) :
    Moves A zones ge i l rs s (branch f lbl rs m yes test) := by
  intro rs' m' eq
  subst hl
  unfold branch at eq
  split at eq
  · contradiction
  rename_i t
  have tk := ht t rfl
  split at eq
  · rename_i ty
    subst ty
    simp only [tk, beq_self_eq_true, if_true] at he
    obtain ⟨rfl, ⟨v, rfl⟩, pc⟩ := here.goto (s' := { s with pc := a }) label here.pc rfl eq
    refine ⟨_, .inl (.one he (.quiet quiet)), ⟨(st.regs.setPC v).congr (fun _ _ _ => rfl) rfl rfl rfl rfl, st.mem, st.layout⟩,
      fun _ _ => rfl, pc, fun _ b o h => ⟨o, by simpa [Asm.set] using h⟩⟩
  · rename_i ty
    have : (t == yes) = false := by simpa using ty
    rw [tk, this] at he
    cases eq
    refine ⟨_, .inl (.one he (.quiet quiet)), ⟨st.regs.next, st.mem, st.layout⟩, fun _ _ => rfl, here.step ?_ ?_ ?_, ?_⟩
    · simp [nextinstr, Asm.set]
    · rw [size]; rfl
    · intro _ h
      rw [hs hi] at h
      simpa [nextinstr, Asm.set, MState.next] using h
    · exact fun _ b o h => ⟨o, by simpa [nextinstr, Asm.set] using h⟩

theorem sim_b (st : Start A zones rs m s) (here : Here A zones img library ge f b o base (.Pb lbl) rs s)
    (h : lower (img.env f base) s.pc (.Pb lbl) = some l) :
    Moves A zones ge (.Pb lbl) l rs s (Expanded.exec rel ge f (.Pb lbl) rs m) := by
  obtain ⟨x, hx, rfl⟩ := one_some h
  obtain ⟨imm, a, rfl, ha, ht⟩ := branchTo_some hx
  have he : exec (.branch false imm) s = some (if true then { s with pc := a } else s.next) := by
    rw [← ht]; rfl
  exact branch_moves (yes := true) (test := some true) (taken := true) st here rfl rfl (fun _ => rfl) ha
    he (fun _ h => by cases h; rfl) rfl

theorem sim_bc {c : Testcond} (st : Start A zones rs m s) (here : Here A zones img library ge f b o base (.Pbc c lbl) rs s)
    (h : lower (img.env f base) s.pc (.Pbc c lbl) = some l) :
    Moves A zones ge (.Pbc c lbl) l rs s (Expanded.exec rel ge f (.Pbc c lbl) rs m) := by
  obtain ⟨x, hx, rfl⟩ := one_some h
  obtain ⟨imm, a, rfl, ha, ht⟩ := branchTo_some hx
  exact branch_moves (yes := true) (taken := holds (condition c) s.flags) st here rfl rfl (fun _ => rfl) ha
    (by simp only [exec, ht]) (fun b hb => by rw [st.regs.flags.cond here.carryOk hb]; simp) rfl

/-! ## Tests of registers -/

theorem testzero {sz : Isize} (st : Start A zones rs m s) (hv : Rep A v w) {t : Bool} (h : eval_testzero sz v m = some t) :
    (if wide sz then w == 0 else w.setWidth 32 == 0#32) = t := by
  cases sz
  · cases v <;> try contradiction
    simp only [eval_testzero, Val.cmpu_bool, Option.some.injEq] at h
    rw [show w.setWidth 32 = _ from hv, ← h]
    rfl
  · exact (st.layout.unsigned .Ceq hv (.long 0) h).symm

theorem sim_cbnz {sz : Isize} {r : Ireg} (st : Start A zones rs m s)
    (here : Here A zones img library ge f b o base (.Pcbnz sz r lbl) rs s)
    (h : lower (img.env f base) s.pc (.Pcbnz sz r lbl) = some l) :
    Moves A zones ge (.Pcbnz sz r lbl) l rs s (Expanded.exec rel ge f (.Pcbnz sz r lbl) rs m) := by
  obtain ⟨x, hx, rfl⟩ := one_some h
  obtain ⟨imm, a, rfl, ha, ht⟩ := branchTo_some hx
  refine branch_moves (yes := false) (test := eval_testzero sz (rs (.IR r)) m)
    (taken := (if wide sz then s.r (xr r) == 0 else (s.r (xr r)).setWidth 32 == 0#32) != true) st here rfl rfl
    (fun _ => rfl) ha (by simp only [exec, ht]) (fun b hb => ?_) rfl
  rw [testzero st (st.regs.ir r) hb]
  cases b <;> rfl

theorem sim_cbz {sz : Isize} {r : Ireg} (st : Start A zones rs m s)
    (here : Here A zones img library ge f b o base (.Pcbz sz r lbl) rs s)
    (h : lower (img.env f base) s.pc (.Pcbz sz r lbl) = some l) :
    Moves A zones ge (.Pcbz sz r lbl) l rs s (Expanded.exec rel ge f (.Pcbz sz r lbl) rs m) := by
  obtain ⟨x, hx, rfl⟩ := one_some h
  obtain ⟨imm, a, rfl, ha, ht⟩ := branchTo_some hx
  refine branch_moves (yes := true) (test := eval_testzero sz (rs (.IR r)) m)
    (taken := (if wide sz then s.r (xr r) == 0 else (s.r (xr r)).setWidth 32 == 0#32) != false) st here rfl rfl
    (fun _ => rfl) ha (by simp only [exec, ht]) (fun b hb => ?_) rfl
  rw [testzero st (st.regs.ir r) hb]
  cases b <;> rfl

theorem bit_test {n : Nat} (x : BitVec n) (k : Nat) (hk : k < n) : (!(x &&& (1#n <<< k) == 0#n)) = x.getLsbD k := by
  cases hx : x.getLsbD k with
  | false =>
    have : x &&& (1#n <<< k) = 0#n := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_one, BitVec.getLsbD_zero]
      by_cases e : i = k
      · subst e; simp [hx]
      · by_cases lt : i < k
        · simp [lt]
        · simp [show i - k ≠ 0 by omega]
    simp [this]
  | true =>
    have : x &&& (1#n <<< k) ≠ 0#n := by
      intro h
      have h := congrArg (·.getLsbD k) h
      have h : x.getLsbD k = false := by simpa [hk] using h
      rw [hx] at h
      contradiction
    simpa using this

theorem testbit {sz : Isize} {n : Int32} {k : BitVec 6} (hv : Rep A v w) (hk : amount (wide sz) n = some k) {t : Bool}
    (h : eval_testbit sz v n = some t) : w.getLsbD k.toNat = t := by
  obtain ⟨e, lt⟩ := amount_some hk
  rw [e]
  cases sz
  · cases v <;> try contradiction
    simp only [eval_testbit, Val.and, Val.cmp_bool, Option.some.injEq] at h
    rename_i x
    have := bit_test x n.toNat lt
    rw [← h, ← show w.setWidth 32 = _ from hv]
    rw [← show w.setWidth 32 = _ from hv, BitVec.getLsbD_setWidth] at this
    have lt' : n.toNat < 32 := lt
    simp only [lt', decide_true, Bool.true_and] at this
    exact this.symm
  · cases v <;> try contradiction
    simp only [eval_testbit, Val.andl, Val.cmpl_bool, Option.some.injEq] at h
    rename_i x
    have := bit_test x n.toNat lt
    rw [← h, show w = _ from hv, ← this]
    simp only [I64.cmp, I64.eq, I64.and, I64.shl', I64.shl, BitVec.shiftLeft_eq', small_count n lt]
    rfl

theorem tested_some {e : Env} {pc : Address} {sf nonzero : Bool} {n : Int32} {t : Reg} {x : Inst}
    (h : (amount sf n).bind (fun k => branchTo e pc lbl 14 (.testBranch nonzero k · t)) = some x) :
    ∃ k imm a, amount sf n = some k ∧ x = .testBranch nonzero k imm t ∧ e.label lbl = some a ∧ target pc imm = a := by
  obtain ⟨k, hk, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨imm, a, rfl, ha, ht⟩ := branchTo_some h
  exact ⟨k, imm, a, hk, rfl, ha, ht⟩

theorem sim_tbnz {sz : Isize} {r : Ireg} {n : Int32} (st : Start A zones rs m s)
    (here : Here A zones img library ge f b o base (.Ptbnz sz r n lbl) rs s)
    (h : lower (img.env f base) s.pc (.Ptbnz sz r n lbl) = some l) :
    Moves A zones ge (.Ptbnz sz r n lbl) l rs s (Expanded.exec rel ge f (.Ptbnz sz r n lbl) rs m) := by
  obtain ⟨x, hx, rfl⟩ := one_some h
  obtain ⟨k, imm, a, hk, rfl, ha, ht⟩ := tested_some hx
  exact branch_moves (yes := true) (test := eval_testbit sz (rs (.IR r)) n)
    (taken := (s.r (xr r)).getLsbD k.toNat == true) st here rfl rfl
    (fun _ => rfl) ha (by simp only [exec, ht]) (fun b hb => by rw [testbit (st.regs.ir r) hk hb]) rfl

theorem sim_tbz {sz : Isize} {r : Ireg} {n : Int32} (st : Start A zones rs m s)
    (here : Here A zones img library ge f b o base (.Ptbz sz r n lbl) rs s)
    (h : lower (img.env f base) s.pc (.Ptbz sz r n lbl) = some l) :
    Moves A zones ge (.Ptbz sz r n lbl) l rs s (Expanded.exec rel ge f (.Ptbz sz r n lbl) rs m) := by
  obtain ⟨x, hx, rfl⟩ := one_some h
  obtain ⟨k, imm, a, hk, rfl, ha, ht⟩ := tested_some hx
  exact branch_moves (yes := false) (test := eval_testbit sz (rs (.IR r)) n)
    (taken := (s.r (xr r)).getLsbD k.toNat == false) st here rfl rfl
    (fun _ => rfl) ha (by simp only [exec, ht]) (fun b hb => by rw [testbit (st.regs.ir r) hk hb]) rfl

/-! ## Calls and returns -/

theorem return_value (here : Here A zones img library ge f b o base i rs s) (size : Expand.byteSize i = 4) :
    Rep A (Expanded.returnAddress f (rs .PC)) (s.pc + 4) := by
  obtain ⟨pre, suf, e, hn, h₁, -, h₃, -⟩ := find_split here.instr
  rw [unsigned_toNat] at h₁ h₃
  rw [here.pc]
  refine ⟨base, here.place, ?_⟩
  rw [here.next, unsigned_toNat]
  simp only [POfs.repr, I64.repr, ofInt_natCast]
  rw [bytes_take_succ h₁ h₃, size, BitVec.add_assoc]
  rfl

theorem Moves.jump {x : Inst} (hl : l = [x]) (he : exec x s = some s') (st : Start A zones rs' m s')
    (mem : s'.mem = s.mem) (pc : PcRel A ge rs' s') (sp : rs' .SP = rs .SP) (quiet : touches x s = [] := by rfl) :
    Moves A zones ge i l rs s (.Next rs' m) := by
  intro rs'' m' eq
  cases eq
  subst hl
  exact ⟨s', .inl (.one he (.quiet quiet)), st, fun _ _ => by rw [mem], pc, fun _ b o h => ⟨o, by rw [← sp, h]⟩⟩

theorem callTo_some {e : Env} {pc : Address} {id : Ident} {link : Bool} {x : Inst} (h : callTo e pc id link = some x) :
    ∃ imm a, x = .branch link imm ∧ e.symbolAt id 0 = some a ∧ target pc imm = a := by
  obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨imm, hi, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨imm, a, rfl, ha, reach_some hi⟩

theorem linked_state (st : Start A zones rs m s) (hv : Rep A v w) (u : Val) (a : Address) :
    Start A zones (Asm.set (Asm.set rs (.IR .X30) v) .PC u) m { s.setR 30 w with pc := a } := by
  refine ⟨((st.regs.setR .X30 hv).setPC u).congr (fun _ _ _ => rfl) rfl rfl rfl rfl, ?_, st.layout⟩
  exact st.mem

theorem jumped_state (st : Start A zones rs m s) (u : Val) (a : Address) :
    Start A zones (Asm.set rs .PC u) m { s with pc := a } :=
  ⟨(st.regs.setPC u).congr (fun _ _ _ => rfl) rfl rfl rfl rfl, st.mem, st.layout⟩

theorem sim_bl {id : Ident} {sg : Signature} (st : Start A zones rs m s)
    (here : Here A zones img library ge f b o base (.Pbl id sg) rs s)
    (h : lower (img.env f base) s.pc (.Pbl id sg) = some l) :
    Moves A zones ge (.Pbl id sg) l rs s (Expanded.exec rel ge f (.Pbl id sg) rs m) := by
  obtain ⟨x, hx, rfl⟩ := one_some h
  obtain ⟨imm, a, rfl, ha, ht⟩ := callTo_some hx
  refine .jump (s' := { s.setR 30 (s.pc + 4) with pc := a }) rfl (by simp only [exec, if_true, ht])
    (linked_state st (return_value here rfl) _ a) rfl ?_ (by simp [Asm.set])
  exact here.world.enter ((here.world.linked f base).symbol _ _ _ ha) (by simp [Asm.set]) rfl

theorem sim_bs {id : Ident} {sg : Signature} (st : Start A zones rs m s)
    (here : Here A zones img library ge f b o base (.Pbs id sg) rs s)
    (h : lower (img.env f base) s.pc (.Pbs id sg) = some l) :
    Moves A zones ge (.Pbs id sg) l rs s (Expanded.exec rel ge f (.Pbs id sg) rs m) := by
  obtain ⟨x, hx, rfl⟩ := one_some h
  obtain ⟨imm, a, rfl, ha, ht⟩ := callTo_some hx
  refine .jump (s' := { s with pc := a }) rfl (by simp only [exec, Bool.false_eq_true, if_false, ht])
    (jumped_state st _ a) rfl ?_ (by simp [Asm.set])
  exact here.world.enter ((here.world.linked f base).symbol _ _ _ ha) (by simp [Asm.set]) rfl

theorem sim_blr {r : Ireg} {sg : Signature} (st : Start A zones rs m s)
    (here : Here A zones img library ge f b o base (.Pblr r sg) rs s)
    (h : lower (img.env f base) s.pc (.Pblr r sg) = some l) :
    Moves A zones ge (.Pblr r sg) l rs s (Expanded.exec rel ge f (.Pblr r sg) rs m) := by
  refine .jump (s' := { s.setR 30 (s.pc + 4) with pc := s.r (xr r) }) (Option.some.inj h).symm rfl
    (linked_state st (return_value here rfl) _ _) rfl ?_ (by simp [Asm.set])
  exact here.world.enter (st.regs.ir r) (by simp [Asm.set]) rfl

theorem sim_br {r : Ireg} {sg : Signature} (st : Start A zones rs m s)
    (here : Here A zones img library ge f b o base (.Pbr r sg) rs s)
    (h : lower (img.env f base) s.pc (.Pbr r sg) = some l) :
    Moves A zones ge (.Pbr r sg) l rs s (Expanded.exec rel ge f (.Pbr r sg) rs m) := by
  refine .jump (s' := { s with pc := s.r (xr r) }) (Option.some.inj h).symm rfl
    (jumped_state st _ _) rfl ?_ (by simp [Asm.set])
  exact here.world.enter (st.regs.ir r) (by simp [Asm.set]) rfl

theorem sim_ret {r : Ireg} (st : Start A zones rs m s) (here : Here A zones img library ge f b o base (.Pret r) rs s)
    (h : lower (img.env f base) s.pc (.Pret r) = some l) :
    Moves A zones ge (.Pret r) l rs s (Expanded.exec rel ge f (.Pret r) rs m) := by
  refine .jump (s' := { s with pc := s.r (xr r) }) (Option.some.inj h).symm rfl
    (jumped_state st _ _) rfl ?_ (by simp [Asm.set])
  exact here.world.enter (st.regs.ir r) (by simp [Asm.set]) rfl

end LCC.AArch64.Machine
