/- Lines which transfer control: jumps and branches in a function, calls
   and tail calls through the table, and returns to an Asm caller or, from
   the outermost frame, to the machine caller. -/
import LCC.X86.Binary.Calls.Access

namespace LCC.Binary.Calls

open Asm AsmexpandProof

/-- Only the program counter moves, within one function. -/
theorem Facts.moved {E : Env} {rs m s f k pc A e cs} (h : Facts E rs m s f k pc A e cs) (k' : Nat)
    (pc' : Int) : Facts E (Pregmap.set .PC (.Vptr f.block (BitVec.ofNat 64 k')) rs) m
      { s with rip := E.at f pc' } f k' pc' A e cs :=
  ⟨h.table,if_pos rfl,h.sp,rfl,h.regs,h.flags,h.mem,h.bounded,h.outside,h.stack,h.low,h.frame,
    h.kept,h.link,h.plain⟩

theorem goto_inv {fn : Asm.Function} {f : Fn} (hc : fn.fn_code = f.code) {l : label} {t k : Nat}
    (ht : label_pos l 0 f.code = some (t : Nat)) {rs m rs' m'}
    (hp : rs .PC = .Vptr f.block (BitVec.ofNat 64 k)) (hx : goto_label fn l rs m = .Next rs' m') :
    rs' = Pregmap.set .PC (.Vptr f.block (BitVec.ofNat 64 t)) rs ∧ m' = m := by
  simp only [goto_label, hc, ht, hp] at hx
  injection hx with h1 h2
  refine ⟨?_,h2.symm⟩
  rw [← h1, ← BitVec.ofInt_natCast]
  rfl

theorem Facts.jump_step {E : Env} {ge : genv} (good : E.Good ge) {rs m s f k A e cs}
    {fn : Asm.Function} {pc size t : Nat} {l : label} {disp : Int} {rs' m'}
    (h : Facts E rs m s f k pc A e cs) (formed : A.Formed) (hc : fn.fn_code = f.code)
    (code : f.fetch pc = some ⟨size,.jmp none disp⟩) (target : label_pos l 0 f.code = some (t : Nat))
    (next : f.Reaches t A (pc+size+disp))
    (hx : exec ge fn (.Pjmp_l l) rs m = .Next rs' m') (choices : Nat → Flags) :
    ∃ t, Steps E.Stop choices s ([pc].map fun p : Nat => E.at f p) t ∧ Match E (.State rs' m') t := by
  obtain ⟨rfl,rfl⟩ := goto_inv hc target h.pc hx
  have hsmall : e + A.frame < 2^63 := Nat.lt_of_lt_of_le (h.small good formed) (by decide)
  refine ⟨_,run_one (choices := choices) good h.table hsmall code h.outside h.rip h.rsp_eq
    (t := { s with rip := E.at f (pc+size+disp) }) ?_,(h.moved t _).arrive next⟩
  simp only [Op.exec, Option.map_none, Option.getD_none, if_true, E.at_disp]

theorem Facts.branch_step {E : Env} {ge : genv} (good : E.Good ge) {rs m s f k A e cs}
    {fn : Asm.Function} {pc size t : Nat} {c : Testcond} {l : label} {disp : Int} {rs' m'}
    (h : Facts E rs m s f k pc A e cs) (formed : A.Formed) (hc : fn.fn_code = f.code)
    (code : f.fetch pc = some ⟨size,.jmp (some (cc c)) disp⟩)
    (target : label_pos l 0 f.code = some (t : Nat))
    (next : f.Reaches t A (pc+size+disp)) (other : f.Reaches (k+1) A (pc+size))
    (hx : exec ge fn (.Pjcc c l) rs m = .Next rs' m') (choices : Nat → Flags) :
    ∃ t, Steps E.Stop choices s ([pc].map fun p : Nat => E.at f p) t ∧ Match E (.State rs' m') t := by
  have hsmall : e + A.frame < 2^63 := Nat.lt_of_lt_of_le (h.small good formed) (by decide)
  have go := fun {t} => run_one (t := t) (choices := choices) good h.table hsmall code h.outside h.rip h.rsp_eq
  change (match eval_testcond c rs with
    | some true => goto_label fn l rs m
    | some false => .Next (nextinstr rs) m
    | none => .Stuck) = _ at hx
  split at hx
  · next hb =>
    obtain ⟨rfl,rfl⟩ := goto_inv hc target h.pc hx
    refine ⟨_,go (t := { s with rip := E.at f (pc+size+disp) }) ?_,(h.moved t _).arrive next⟩
    simp only [Op.exec, Option.map_some, Option.getD_some, h.flags.condition hb, if_true, E.at_disp]
  · next hb =>
    injection hx with h1 h2
    subst h1; subst h2
    refine ⟨_,go (t := { s with rip := E.at f (pc+size) }) ?_,?_⟩
    · simp only [Op.exec, Option.map_some, Option.getD_some, h.flags.condition hb, if_false, Bool.false_eq_true]
    · have := (h.moved (k+1) (pc+size)).arrive other
      rwa [← next_index, ← h.pc] at this
  · contradiction

/-! ## Entering a function -/

private theorem of_eight : POfs.of_int64 (I64.repr 8) = BitVec.ofInt 64 8 := by decide

private theorem target_at {E : Env} {f g : Fn} {pc size : Nat} {disp : Int}
    (h : (f.addr : Int) + (pc + size : Nat) + disp = g.addr) : E.at f (pc+size+disp) = E.at g 0 := by
  unfold Env.at
  congr 1
  omega

private theorem symbol_block {E : Env} {ge : genv} (good : E.Good ge) {g : Fn} (hg : g ∈ E.table) :
    Genv.symbol_address ge g.id POfs.zero = .Vptr g.block (BitVec.ofNat 64 0) := by
  obtain ⟨_,hs,_⟩ := good.found g hg
  unfold Genv.symbol_address
  rw [hs]
  rfl

theorem Facts.tail_step {E : Env} {ge : genv} (good : E.Good ge) {rs m s f k A e cs}
    {fn : Asm.Function} {pc size : Nat} {id : Ident} {sg : Signature} {disp : Int} {rs' m'}
    (h : Facts E rs m s f k pc A e cs) (formed : A.Formed)
    (code : f.fetch pc = some ⟨size,.jmp none disp⟩)
    (goal : Target E.table f id (pc+size) disp f.args) (restored : A.Restored)
    (hx : exec ge fn (.Pjmp_s id sg) rs m = .Next rs' m') (choices : Nat → Flags) :
    ∃ t, Steps E.Stop choices s ([pc].map fun p : Nat => E.at f p) t ∧ Match E (.State rs' m') t := by
  obtain ⟨g,hg,rfl,haddr,hargs⟩ := goal
  have hsmall : e + A.frame < 2^63 := Nat.lt_of_lt_of_le (h.small good formed) (by decide)
  have hx : Outcome.Next (Pregmap.set .PC (Genv.symbol_address ge g.id POfs.zero) rs) m = .Next rs' m' := hx
  rw [symbol_block good hg] at hx
  injection hx with h1 h2
  subst h1; subst h2
  refine ⟨_,run_one (choices := choices) good h.table hsmall code h.outside h.rip h.rsp_eq
    (t := { s with rip := E.at g 0 }) ?_,Facts.arrive (e := e) (cs := cs) ?_ (good.sound g hg).entry⟩
  · simp only [Op.exec, Option.map_none, Option.getD_none, if_true, E.at_disp, target_at haddr]
  · refine ⟨hg,if_pos rfl,?_,rfl,h.regs,h.flags,h.mem,h.bounded,h.outside,h.stack.weaken hargs,h.low,
      ⟨nofun,nofun⟩,fun r hr => h.kept r (restored.2 r hr),nofun,nofun⟩
    have := h.sp
    rw [restored.1] at this
    exact this

theorem Facts.call_step {E : Env} {ge : genv} (good : E.Good ge) {rs m s f k A e cs}
    {fn : Asm.Function} {pc size : Nat} {id : Ident} {sg : Signature} {disp : Int} {rs' m'}
    (h : Facts E rs m s f k pc A e cs) (formed : A.Formed) (deep : E.Deep (.State rs' m'))
    (code : f.fetch pc = some ⟨size,.call disp⟩)
    (goal : Target E.table f id (pc+size) disp A.frame) (next : f.Reaches (k+1) A.called (pc+size))
    (hx : exec ge fn (.Pcall_s id sg) rs m = .Next rs' m') (choices : Nat → Flags) :
    ∃ t, Steps E.Stop choices s ([pc].map fun p : Nat => E.at f p) t ∧ Match E (.State rs' m') t := by
  obtain ⟨g,hg,rfl,haddr,hargs⟩ := goal
  have hsmall' := h.small good formed
  have hsmall : e + A.frame < 2^63 := Nat.lt_of_lt_of_le hsmall' (by decide)
  have hx : pushReturn (Genv.symbol_address ge g.id POfs.zero) rs m = .Next rs' m' := hx
  have hsp : Val.subl (rs (.IR .RSP)) (.Vlong (I64.repr 8)) = .Vptr E.w.stk (ofs ((e + A.frame + 8 : Nat) : Int)) := by
    rw [h.sp]
    change Val.Vptr _ (POfs.sub (ofs _) (POfs.of_int64 (I64.repr 8))) = _
    rw [of_eight, ofs_sub]
    congr 2
  unfold pushReturn at hx
  rw [symbol_block good hg, hsp, h.pc, next_index] at hx
  dsimp only at hx
  split at hx
  · exact nomatch hx
  next m₁ hst =>
  injection hx with h1 h2
  subst h1; subst h2
  have hd : e + A.frame + 8 ≤ E.w.depth := by
    rcases deep with hd | hd
    · have := h.bounded.coordinate (storev_inv hst).1 (by omega) (by omega)
      omega
    · exact shallow_ofs (hd _ _ rfl) (by omega)
  have hw : s.regs rsp - 8 = BitVec.ofInt 64 ((E.w.top : Int) - ((e + A.frame + 8 : Nat) : Int)) := by
    rw [h.rsp_eq]
    change BitVec.ofInt 64 _ - BitVec.ofInt 64 8 = _
    rw [BitVec.sub_eq_add_neg, ← BitVec.ofInt_neg, ← BitVec.ofInt_add]
    exact congrArg (BitVec.ofInt 64) (by omega)
  have hret : Rel E.w (.Vptr f.block (BitVec.ofNat 64 (k+1))) (E.at f (pc+size)) := by
    intro a ha
    rw [good.foreign f h.table] at ha
    exact nomatch ha
  have hs8 : Stored Mptr 8 := .inr (.inl ⟨rfl,rfl⟩)
  obtain ⟨w1,w2,w3,w4⟩ := written good h.mem h.bounded h.outside hs8 (by omega) hd hret hst
  have hAbove := w4 (e + A.frame) (Nat.le_refl _)
  have go := run_one (choices := choices) good h.table hsmall code h.outside h.rip h.rsp_eq rfl
  simp only [hw, position_toNat good.fits hd, E.at_disp, target_at haddr] at go
  obtain ⟨l,B,hl,hB,hpc,hab⟩ := next
  have hab' := hab
  obtain ⟨hf,_,hk,hlink,_,hp⟩ := hab
  have hframe : B.frame = A.frame := hf
  have other : ∀ r ∈ callee, set s.regs rsp
      (BitVec.ofInt 64 ((E.w.top : Int) - ((e + A.frame + 8 : Nat) : Int))) r = s.regs r :=
    fun r hr => set_other (callee_rsp hr)
  have fr : Frame E m s.mem A.called e cs := ⟨h.frame.saved,h.frame.slot⟩
  have formed' : A.called.Formed := formed
  have key := Stack.call (E := E) (m := m₁) (mm := write s.mem (E.w.top - (e + A.frame + 8))
      (digits 8 (E.at f (pc+size)).toNat)) (f := f) (k := k+1) (l := l) (A := B) (e := e) (cs := cs)
      (args := g.args) (cs' := set s.regs rsp
        (BitVec.ofInt 64 ((E.w.top : Int) - ((e + A.frame + 8 : Nat) : Int))))
    h.table hl hB
    ⟨by cases hb : B.link with
        | false => rfl
        | true => exact absurd (hlink hb) (by simp [Abs.called]),
      List.eq_nil_iff_forall_not_mem.mpr fun r hr => by simpa [Abs.called] using hp r hr⟩
    (by rw [hframe]; exact reload hst)
    (by rw [hframe, read_write, hpc])
    ((fr.above formed' hAbove).mono hab')
    (fun r hr => by
      have hr : r ∈ A.kept := hk r hr
      rw [other r (formed.2.2.1 r hr)]
      exact h.kept r hr)
    (by rw [hframe]; exact hargs)
    (h.stack.above good (hAbove.mono (Nat.le_add_right _ _)))
  rw [hframe] at key
  refine ⟨_,go,Facts.arrive (e := e + A.frame + 8) (cs := set s.regs rsp
    (BitVec.ofInt 64 ((E.w.top : Int) - ((e + A.frame + 8 : Nat) : Int)))) ?_ (good.sound g hg).entry⟩
  refine ⟨hg,if_pos rfl,rfl,rfl,?_,h.flags,w1,w2,w3,key,hd,⟨nofun,nofun⟩,fun _ _ => rfl,nofun,nofun⟩
  exact h.regs.set (Rel.stack.mpr (slot_ofs _ _).symm)

/-! ## Leaving a function -/

theorem set_same {regs : Reg → Word} {r : Reg} {v : Word} : set regs r v r = v := if_pos rfl

/-- The state after RET, given what was on top of the stack. -/
theorem Stack.resume {E : Env} {ge : genv} (good : E.Good ge) {m mm e cs n ra} {rs : regset} {t : State}
    (h : Stack E m mm e cs n) (top : Mem.loadv Mptr m (.Vptr E.w.stk (ofs (e : Int))) = some ra)
    (pc : rs .PC = ra) (sp : rs (.IR .RSP) = .Vptr E.w.stk (ofs ((e : Int) - 8)))
    (rip : t.rip = BitVec.ofNat 64 (read mm (E.w.top - e) 8))
    (reg : t.regs rsp = BitVec.ofInt 64 ((E.w.top : Int) - ((e : Int) - 8)))
    (regs : RegRel E.w rs t.regs) (flags : FlagRel rs t.flags) (hmem : t.mem = mm) (mem : MemRel E.w m mm)
    (bounded : Bounded m E.w.stk) (outside : E.Outside mm) (low : e ≤ E.w.depth)
    (kept : ∀ r ∈ callee, t.regs r = cs r) : Arrives E (.State rs m) t := by
  subst hmem
  cases h with
  | base sentinel =>
    right
    refine ⟨rs,m,rfl,?_⟩
    rw [Int.natCast_zero, sentinel] at top
    injection top with top
    refine ⟨pc.trans top.symm,sp,regs,?_,?_,outside,kept⟩
    · rw [rip, Nat.sub_zero]
      refine congrArg _ (read_congr fun i _ => ?_)
      exact outside _ (.inr (Nat.le_add_right _ _))
    · refine reg.trans ?_
      rw [← BitVec.ofInt_natCast]
      exact congrArg (BitVec.ofInt 64) (by omega)
  | @call f' k' l' A' e' args cs' _ table hl' hab blank asm ret frame kept' room' tail =>
    left
    rw [asm] at top
    injection top with top
    have formed'' := ((good.sound f' table).line k' l' A' hl' hab).1
    refine ⟨f',k',l',A',e',cs',hl',hab,table,pc.trans top.symm,?_,rip.trans ret,regs,flags,mem,bounded,
      outside,tail,by omega,frame,?_,?_,?_⟩
    · rw [sp]
      exact congrArg (fun j => Val.Vptr E.w.stk (ofs j)) (by omega)
    · intro r hr
      exact (kept r (formed''.2.2.1 r hr)).trans (kept' r hr)
    · intro hk; exact nomatch blank.1.symm.trans hk
    · intro r hr; rw [blank.2] at hr; exact nomatch hr

theorem Facts.ret_step {E : Env} {ge : genv} (good : E.Good ge) {rs m s f k A e cs}
    {fn : Asm.Function} {pc size : Nat} {rs' m'}
    (h : Facts E rs m s f k pc A e cs) (formed : A.Formed)
    (code : f.fetch pc = some ⟨size,.ret⟩) (restored : A.Restored)
    (hx : exec ge fn .Pret rs m = .Next rs' m') (choices : Nat → Flags) :
    ∃ t, Steps E.Stop choices s ([pc].map fun p : Nat => E.at f p) t ∧ Arrives E (.State rs' m') t := by
  have hsmall' := h.small good formed
  have hsmall : e + A.frame < 2^63 := Nat.lt_of_lt_of_le hsmall' (by decide)
  have hx : popReturn rs m = .Next rs' m' := hx
  obtain ⟨hf0,hkept⟩ := restored
  have hsp := h.sp
  rw [hf0, Nat.add_zero] at hsp
  have hup : Val.addl (.Vptr E.w.stk (ofs (e : Int))) (.Vlong (I64.repr 8)) = .Vptr E.w.stk (ofs ((e : Int) - 8)) := by
    change Val.Vptr _ (POfs.add (ofs _) (POfs.of_int64 (I64.repr 8))) = _
    rw [of_eight, ofs_add]
  unfold popReturn at hx
  rw [hsp] at hx
  dsimp only at hx
  rw [hup] at hx
  split at hx
  · exact nomatch hx
  next ra hl =>
  injection hx with h1 h2
  subst h1; subst h2
  have low := h.low
  have hreg : s.regs rsp = BitVec.ofInt 64 ((E.w.top : Int) - (e : Int)) := by
    rw [h.rsp_eq, hf0, Nat.add_zero]
  have hw : s.regs rsp + 8 = BitVec.ofInt 64 ((E.w.top : Int) - ((e : Int) - 8)) := by
    rw [hreg]
    change BitVec.ofInt 64 _ + BitVec.ofInt 64 8 = _
    rw [← BitVec.ofInt_add]
    exact congrArg (BitVec.ofInt 64) (by omega)
  have go := run_one (choices := choices) good h.table hsmall code h.outside h.rip h.rsp_eq rfl
  rw [hw] at go
  refine ⟨_,go,h.stack.resume good (rs := Pregmap.set .PC ra (Pregmap.set (.IR .RSP)
    (.Vptr E.w.stk (ofs ((e : Int) - 8))) rs)) hl (if_pos rfl) rfl ?_ (by dsimp only; exact set_same)
    (h.regs.set (Rel.stack.mpr (slot_ofs _ _).symm)) h.flags rfl h.mem h.bounded h.outside low ?_⟩
  · rw [hreg, position_toNat good.fits low]
  · exact fun r hr => (set_other (callee_rsp hr)).trans (h.kept r (hkept r hr))

end LCC.Binary.Calls
