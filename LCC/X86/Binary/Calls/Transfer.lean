/- Lines which transfer control: jumps and branches in a function, calls
   and tail calls through the table, and returns to an Asm caller or, from
   the outermost frame, to the machine caller. -/
import LCC.X86.Binary.Calls.Pointer

namespace LCC.Binary.Calls

open Asm AsmexpandProof

/-- Only the program counter moves, within one function. -/
theorem Facts.moved {E : Env} {rs m s f k pc A e cs} (h : Facts E rs m s f k pc A e cs) (k' : Nat)
    (pc' : Int) : Facts E (Pregmap.set .PC (.Vptr f.block (BitVec.ofNat 64 k')) rs) m
      { s with rip := E.at f pc' } f k' pc' A e cs :=
  ⟨h.table,if_pos rfl,h.sp,rfl,h.regs,h.flags,fun r => h.floats r,h.mem,h.bounded,h.data,h.outside,h.stack,h.low,h.frame,
    h.kept,h.link,h.plain,h.clean,h.short⟩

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
    (wide : Wide E rs m A e) (next : f.Flows t A (pc+size+disp))
    (hx : exec ge fn (.Pjmp_l l) rs m = .Next rs' m') (choices : Nat → Flags) :
    ∃ t, Steps E.Stop choices s ([pc].map fun p : Nat => E.at f p) t ∧ Match E (.State rs' m') t := by
  obtain ⟨rfl,rfl⟩ := goto_inv hc target h.pc hx
  have hsmall : e + A.frame < 2^63 := Nat.lt_of_lt_of_le (h.small good formed) (by decide)
  refine ⟨_,run_one (choices := choices) good h.table hsmall code h.outside h.rip h.rsp_eq
    (t := { s with rip := E.at f (pc+size+disp) }) ?_,
    (h.moved t _).flow (wide.move rfl rfl fun _ hx => ⟨hx,fun _ _ => rfl⟩) next⟩
  simp only [Op.exec, Option.map_none, Option.getD_none, if_true, E.at_disp]

theorem Facts.branch_step {E : Env} {ge : genv} (good : E.Good ge) {rs m s f k A e cs}
    {fn : Asm.Function} {pc size t : Nat} {c : Testcond} {l : label} {disp : Int} {rs' m'}
    (h : Facts E rs m s f k pc A e cs) (formed : A.Formed) (hc : fn.fn_code = f.code)
    (code : f.fetch pc = some ⟨size,.jmp (some (cc c)) disp⟩)
    (target : label_pos l 0 f.code = some (t : Nat)) (known : A.stale = false)
    (wide : Wide E rs m A e) (next : f.Flows t A (pc+size+disp)) (other : f.Flows (k+1) A (pc+size))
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
    refine ⟨_,go (t := { s with rip := E.at f (pc+size+disp) }) ?_,
      (h.moved t _).flow (wide.move rfl rfl fun _ hx => ⟨hx,fun _ _ => rfl⟩) next⟩
    simp only [Op.exec, Option.map_some, Option.getD_some, (h.flags known).condition hb, if_true, E.at_disp]
  · next hb =>
    injection hx with h1 h2
    subst h1; subst h2
    refine ⟨_,go (t := { s with rip := E.at f (pc+size) }) ?_,?_⟩
    · simp only [Op.exec, Option.map_some, Option.getD_some, (h.flags known).condition hb, if_false, Bool.false_eq_true]
    · have := (h.moved (k+1) (pc+size)).flow (wide.move rfl rfl fun _ hx => ⟨hx,fun _ _ => rfl⟩) other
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

/-- A function whose first instruction is reached. -/
theorem Entered.arrive {E : Env} {ge : genv} (good : E.Good ge) {rs m s e cs} {g : Fn} (hg : g ∈ E.table)
    (h : Entered E rs m s e cs g.args g.result) (pc : rs .PC = .Vptr g.block (BitVec.ofNat 64 0))
    (rip : s.rip = E.at g 0) (given : ∀ r, num r ∈ g.given → Clean E.w (rs (.IR r)) (s.regs (num r)))
    (brief : Short g.brief s.regs) (wide : Wide E rs m (.entry g.given g.brief g.wide) e) :
    Match E (.State rs m) s :=
  Facts.flow (A := .entry g.given g.brief g.wide) (pc := 0) (e := e) (cs := cs) ⟨hg,pc,h.sp,rip,h.regs,nofun,h.floats,h.mem,h.bounded,h.data,h.outside,h.stack,h.low,
    ⟨nofun,nofun,nofun,nofun⟩,h.kept,nofun,nofun,given,brief⟩ wide (good.sound g hg).entry

/-- The ranges which a function assumes, at a jump from a function which has
    given back its frame: they belong to callers of both. -/
theorem Wide.take {E : Env} {rs rs' m A e} {g : Fn} (h : Wide E rs m A e) (formed : A.Formed)
    (frame : A.frame = 0) (meets : Meets g A) (same : ∀ r : Ireg, rs' (.IR r) = rs (.IR r)) :
    Wide E rs' m (.entry g.given g.brief g.wide) e := by
  intro x hx
  obtain ⟨pos,_,y,hy,h1,h2⟩ := meets.2.2 x hx
  obtain ⟨_,r,hr,j,lo,hi,hq,act,l1,l2⟩ := h y hy
  have := formed.2.2.2.2.2.1
  refine ⟨pos,r,hr.trans h1,j,lo,hi,(same r).trans hq,?_,l1,by omega⟩
  exact act.lifted (by omega) (by omega) (by rw [frame]; rfl)

/-- The frame of a caller, seen from a function which has no frame yet. -/
theorem Active.enter {T m b} {f : Fn} {k : Nat} {l B} {A : Abs} {o lo hi : Int} (member : f ∈ T)
    (line : f.lines[k]? = some l) (abs : l.abs = some B) (bound : k < 2^64) (frame : A.frame = 0)
    (ret : Mem.loadv Mptr m (.Vptr b (BitVec.ofInt 64 o)) = some (.Vptr f.block (BitVec.ofNat 64 k)))
    (rest : Active T m b B (o + 8) lo hi) : Active T m b A o lo hi :=
  .up member line abs bound (by rw [frame, Int.natCast_zero, Int.add_zero]; exact ret)
    (by rw [frame, Int.natCast_zero, Int.add_zero]; exact rest)

/-- Any jump to the start of a function which takes over the frame. -/
theorem Facts.hand_over {E : Env} {ge : genv} (good : E.Good ge) {rs m s f k A e cs}
    {pc size : Nat} {op : Op} {b : LCC.Block} {to : Word} {args : Nat} {result : Yield} {rs' m'}
    (h : Facts E rs m s f k pc A e cs) (formed : A.Formed) (code : f.fetch pc = some ⟨size,op⟩)
    (hop : ∀ choice, op.exec (E.at f (pc+size)) choice s = some { s with rip := to })
    (hargs : args ≤ f.args) (hresult : f.result.Within result) (restored : A.Restored)
    (hx : Outcome.Next (Pregmap.set .PC (.Vptr b (BitVec.ofNat 64 0)) rs) m = .Next rs' m')
    (choices : Nat → Flags) :
    ∃ t, Steps E.Stop choices s ([pc].map fun p : Nat => E.at f p) t ∧ t.rip = to ∧
      rs' .PC = .Vptr b (BitVec.ofNat 64 0) ∧ Entered E rs' m' t e cs args result ∧
      (∀ r, num r ∈ A.clean → Clean E.w (rs' (.IR r)) (t.regs (num r))) ∧ Short A.short t.regs := by
  have hsmall : e + A.frame < 2^63 := Nat.lt_of_lt_of_le (h.small good formed) (by decide)
  injection hx with h1 h2
  subst h1; subst h2
  refine ⟨_,run_one (choices := choices) good h.table hsmall code h.outside h.rip h.rsp_eq (hop _),rfl,if_pos rfl,
    ⟨?_,h.regs,fun r => h.floats r,h.mem,h.bounded,h.data,h.outside,h.stack.weaken hargs hresult,h.low,h.kept.sub restored.2⟩,
    h.clean,h.short⟩
  have := h.sp
  rw [restored.1] at this
  exact this

theorem Facts.take_over {E : Env} {ge : genv} (good : E.Good ge) {rs m s f k A e cs}
    {pc size : Nat} {op : Op} {g : Fn} {rs' m'} (h : Facts E rs m s f k pc A e cs) (formed : A.Formed)
    (code : f.fetch pc = some ⟨size,op⟩)
    (hop : ∀ choice, op.exec (E.at f (pc+size)) choice s = some { s with rip := E.at g 0 }) (hg : g ∈ E.table)
    (args : g.args ≤ f.args) (meets : Meets g A) (result : f.result.Within g.result)
    (restored : A.Restored) (wide : Wide E rs m A e)
    (hx : Outcome.Next (Pregmap.set .PC (.Vptr g.block (BitVec.ofNat 64 0)) rs) m = .Next rs' m')
    (choices : Nat → Flags) :
    ∃ t, Steps E.Stop choices s ([pc].map fun p : Nat => E.at f p) t ∧ Match E (.State rs' m') t := by
  obtain ⟨t,ht,hrip,hpc,hen,hcl,hsh⟩ := h.hand_over good formed code hop args result restored hx choices
  injection hx with h1 h2
  subst h1; subst h2
  exact ⟨t,ht,hen.arrive good hg hpc hrip (fun r hr => hcl r (meets.1 _ hr)) (fun r hr => hsh r (meets.2.1 r hr))
    (wide.take formed restored.1 meets fun _ => rfl)⟩

private theorem import_block {E : Env} {ge : genv} (good : E.Good ge) {f : Fn} (hf : f ∈ E.table) {x : Import}
    (hx : x ∈ f.imports) : Genv.symbol_address ge x.id POfs.zero = .Vptr x.block (BitVec.ofNat 64 0) := by
  unfold Genv.symbol_address
  rw [(good.imports f hf x hx).1]
  rfl

private theorem leaves_at {E : Env} {f : Fn} {x : Import} {pc size : Nat} {disp : Int}
    (h : Leaves f x (pc+size) disp) : E.at f (pc+size+disp) = BitVec.ofNat 64 (E.bias + x.addr) := by
  unfold Leaves at h
  unfold Env.at
  rw [← BitVec.ofInt_natCast]
  congr 1
  omega

theorem Facts.tailOut_step {E : Env} {ge : genv} (good : E.Good ge) {rs m s f k A e cs}
    {fn : Asm.Function} {pc size : Nat} {x : Import} {sg : Signature} {disp : Int} {rs' m'}
    (h : Facts E rs m s f k pc A e cs) (formed : A.Formed)
    (code : f.fetch pc = some ⟨size,.jmp none disp⟩) (hm : x ∈ f.imports) (goal : Leaves f x (pc+size) disp)
    (result : f.result.Within x.result) (restored : A.Restored)
    (hx : exec ge fn (.Pjmp_s x.id sg) rs m = .Next rs' m') (choices : Nat → Flags) :
    ∃ t, Steps E.Stop choices s ([pc].map fun p : Nat => E.at f p) t ∧ Arrives E (.State rs' m') t := by
  have hx : Outcome.Next (Pregmap.set .PC (Genv.symbol_address ge x.id POfs.zero) rs) m = .Next rs' m' := hx
  rw [import_block good h.table hm] at hx
  obtain ⟨t,ht,hrip,hpc,hen,_⟩ := h.hand_over good formed code (to := BitVec.ofNat 64 (E.bias + x.addr))
    (args := 0) (result := x.result)
    (fun choice => by simp only [Op.exec, Option.map_none, Option.getD_none, if_true, E.at_disp, leaves_at goal])
    (Nat.zero_le _) result restored hx choices
  exact ⟨t,ht,.inr (.inr ⟨rs',m',x,rfl,hpc,hrip,⟨f,h.table,hm⟩,e,cs,hen⟩)⟩

theorem Facts.tail_step {E : Env} {ge : genv} (good : E.Good ge) {rs m s f k A e cs}
    {fn : Asm.Function} {pc size : Nat} {g : Fn} {sg : Signature} {disp : Int} {rs' m'}
    (h : Facts E rs m s f k pc A e cs) (formed : A.Formed)
    (code : f.fetch pc = some ⟨size,.jmp none disp⟩) (hg : g ∈ E.table)
    (goal : Target f g (pc+size) disp f.args A) (result : f.result.Within g.result)
    (restored : A.Restored) (wide : Wide E rs m A e)
    (hx : exec ge fn (.Pjmp_s g.id sg) rs m = .Next rs' m') (choices : Nat → Flags) :
    ∃ t, Steps E.Stop choices s ([pc].map fun p : Nat => E.at f p) t ∧ Match E (.State rs' m') t := by
  obtain ⟨haddr,hargs,meets⟩ := goal
  have hx : Outcome.Next (Pregmap.set .PC (Genv.symbol_address ge g.id POfs.zero) rs) m = .Next rs' m' := hx
  rw [symbol_block good hg] at hx
  refine h.take_over good formed code (fun choice => ?_) hg hargs meets result restored wide hx choices
  simp only [Op.exec, Option.map_none, Option.getD_none, if_true, E.at_disp, target_at haddr]

/-- A clean function pointer on both sides. -/
theorem Callable.start {E : Env} {ge : genv} (good : E.Good ge) {args A v x} (h : Callable E.table args A v)
    (hc : Clean E.w v x) : ∃ g ∈ E.table, v = .Vptr g.block (BitVec.ofNat 64 0) ∧ x = E.at g 0 ∧
      g.args ≤ args ∧ Meets g A := by
  obtain ⟨g,hg,rfl,h1,h2⟩ := h
  refine ⟨g,hg,rfl,?_,h1,h2⟩
  have hs := (named_clean good (.inr ⟨g,hg,rfl,rfl⟩) POfs.zero).2
  rw [symbol_block good hg] at hs
  have origin : E.w.wide.origin g.block ≠ none := by
    unfold World.origin
    split
    · exact nofun
    · change ((E.w.place g.block).or ((E.w.code g.block).map _)).map _ ≠ none
      rw [good.entry g hg]
      cases E.w.place g.block <;> exact nofun
  obtain ⟨a,ha⟩ := Option.ne_none_iff_exists'.mp origin
  rw [hc.2 a ha]
  refine (hs a ha).symm.trans ?_
  unfold Env.at
  rw [Int.add_zero, ← Int.natCast_add, BitVec.ofInt_natCast]
  exact BitVec.add_zero _

theorem common_within {T : List Fn} {g} (hg : g ∈ T) : (common T).Within g.result :=
  ⟨fun h => List.all_eq_true.mp h g hg,fun h => List.all_eq_true.mp h g hg⟩

theorem Facts.tailAny_step {E : Env} {ge : genv} (good : E.Good ge) {rs m s f k A e cs}
    {fn : Asm.Function} {pc size : Nat} {r : Ireg} {sg : Signature} {rs' m'}
    (h : Facts E rs m s f k pc A e cs) (formed : A.Formed) (fair : Fair E.table E.vars ge rs m A (.Pjmp_r r sg))
    (code : f.fetch pc = some ⟨size,.jmpReg (num r)⟩) (clean : num r ∈ A.clean)
    (result : f.result.Within (common E.table)) (restored : A.Restored) (wide : Wide E rs m A e)
    (hx : exec ge fn (.Pjmp_r r sg) rs m = .Next rs' m') (choices : Nat → Flags) :
    ∃ t, Steps E.Stop choices s ([pc].map fun p : Nat => E.at f p) t ∧ Match E (.State rs' m') t := by
  obtain ⟨g,hg,hv,hrip,hargs,meets⟩ := Callable.start good (fair.2.1 _ rfl) (h.clean r clean)
  have hx : Outcome.Next (Pregmap.set .PC (rs (.IR r)) rs) m = .Next rs' m' := hx
  dsimp only at hv
  rw [hv] at hx
  refine h.take_over good formed code (fun choice => ?_) hg (Nat.le_trans hargs (Nat.zero_le _)) meets
    ⟨fun hr => (common_within hg).1 (result.1 hr),fun hr => (common_within hg).2 (result.2 hr)⟩ restored wide hx choices
  simp only [Op.exec, hrip]

/-- Any instruction which pushes the return address and starts a function,
    in the table or not. -/
theorem Facts.push {E : Env} {ge : genv} (good : E.Good ge) (len : ∀ f ∈ E.table, f.lines.length < 2^64)
    {rs m s f k A e cs}
    {pc size : Nat} {op : Op} {b : LCC.Block} {to : Word} {args : Nat} {promise : Yield} {rs' m'} {clear : Yield}
    (h : Facts E rs m s f k pc A e cs) (formed : A.Formed) (deep : E.Deep (.State rs' m'))
    (code : f.fetch pc = some ⟨size,op⟩)
    (hop : ∀ choice, op.exec (E.at f (pc+size)) choice s = some { s with
      rip := to
      regs := set s.regs rsp (s.regs rsp - 8)
      mem := write s.mem (s.regs rsp - 8).toNat (digits 8 (E.at f (pc+size)).toNat) })
    (hargs : args ≤ A.frame) (result : clear.Within promise)
    (next : f.Reaches (k+1) (A.called clear) (pc+size))
    (hx : pushReturn (.Vptr b (BitVec.ofNat 64 0)) rs m = .Next rs' m') (choices : Nat → Flags) :
    ∃ t, Steps E.Stop choices s ([pc].map fun p : Nat => E.at f p) t ∧ t.rip = to ∧
      rs' .PC = .Vptr b (BitVec.ofNat 64 0) ∧ (∃ cs', Entered E rs' m' t (e + A.frame + 8) cs' args promise) ∧
      (∀ r, num r ∈ A.clean → Clean E.w (rs' (.IR r)) (t.regs (num r))) ∧ Short A.short t.regs ∧
      ∀ g : Fn, Meets g A → Wide E rs m A e →
        Wide E rs' m' (.entry g.given g.brief g.wide) (e + A.frame + 8) := by
  have hsmall' := h.small good formed
  have hsmall : e + A.frame < 2^63 := Nat.lt_of_lt_of_le hsmall' (by decide)
  have hsp : Val.subl (rs (.IR .RSP)) (.Vlong (I64.repr 8)) = .Vptr E.w.stk (ofs ((e + A.frame + 8 : Nat) : Int)) := by
    rw [h.sp]
    change Val.Vptr _ (POfs.sub (ofs _) (POfs.of_int64 (I64.repr 8))) = _
    rw [of_eight, ofs_sub]
    congr 2
  unfold pushReturn at hx
  rw [hsp, h.pc, next_index] at hx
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
  have hs8 : Chunk Mptr := .inr (.inl rfl)
  obtain ⟨w1,w2,w3,w4,w5⟩ := written good h.mem h.bounded h.data h.outside hs8 (Nat.le_add_left 8 _) hd hret hst
  have hAbove := w5 (e + A.frame) (Nat.le_refl _)
  have go := run_one (choices := choices) good h.table hsmall code h.outside h.rip h.rsp_eq (hop _)
  simp only [hw, position_toNat good.fits hd] at go
  obtain ⟨l,B,hl,hB,hpc,hab,hwide⟩ := next
  have hab' := hab
  obtain ⟨hf,_,hk,hlink,_,hp,hc,_,_,hs,hstale⟩ := hab
  have hframe : B.frame = A.frame := hf
  have other : ∀ r ∈ callee, set s.regs rsp
      (BitVec.ofInt 64 ((E.w.top : Int) - ((e + A.frame + 8 : Nat) : Int))) r = s.regs r :=
    fun r hr => set_other (callee_rsp hr)
  have same : ∀ {v v'} {r : Ireg}, num r ≠ rsp →
      Pregmap.set .PC v (Pregmap.set (.IR .RSP) v' rs) (.IR r) = rs (.IR r) := by
    intro v v' r hr
    have : r ≠ .RSP := fun e => hr (e ▸ rfl)
    simp [Pregmap.set, this]
  have fr : Frame E m s.mem (A.called clear) e cs := ⟨h.frame.saved,h.frame.value,h.frame.slot,h.frame.spill⟩
  have formed' : (A.called clear).Formed := formed
  let cs' : Bank := ⟨set s.regs rsp (BitVec.ofInt 64 ((E.w.top : Int) - ((e + A.frame + 8 : Nat) : Int))),
    fun r => (Pregmap.set .PC (.Vptr b (BitVec.ofNat 64 0)) (Pregmap.set (.IR .RSP)
      (.Vptr E.w.stk (ofs ((e + A.frame + 8 : Nat) : Int))) rs)) (.IR r)⟩
  have val : ∀ {r : Ireg}, num r ≠ rsp → cs'.val r = rs (.IR r) :=
    fun hr => same (v := .Vptr b (BitVec.ofNat 64 0)) hr
  have key := Stack.call (E := E) (m := m₁) (mm := write s.mem (E.w.top - (e + A.frame + 8))
      (digits 8 (E.at f (pc+size)).toNat)) (f := f) (k := k+1) (l := l) (A := B) (e := e) (cs := cs)
      (args := args) (cs' := cs') (result := promise)
    h.table hl hB
    ⟨by cases hb : B.link with
        | false => rfl
        | true => exact absurd (hlink hb) (by simp [Abs.called]),
      fun r hr => by
        obtain ⟨hr,hc⟩ := List.mem_filter.mp (hp _ hr)
        have hc := of_decide_eq_true hc
        refine ⟨hc,?_⟩
        rw [val (callee_rsp hc)]
        exact h.plain r hr,
      fun r hr => by
        rcases extra_mem (hc _ hr) with hr | ⟨hr,hs⟩
        · obtain ⟨hr,hc⟩ := List.mem_filter.mp hr
          have hc := of_decide_eq_true hc
          refine .inl ⟨hc,?_⟩
          rw [val (callee_rsp hc), show cs'.word (num r) = s.regs (num r) from other _ hc]
          exact h.clean r hr
        · exact .inr ⟨hr,result.1 hs⟩,
      fun r hr => by
        rcases extra_mem (hs r hr) with hr | ⟨hr,hs⟩
        · obtain ⟨hr,hc⟩ := List.mem_filter.mp hr
          have hc := of_decide_eq_true hc
          refine .inl ⟨hc,?_⟩
          rw [show cs'.word r = s.regs r from other _ hc]
          exact h.short r hr (callee_rsp hc)
        · exact .inr ⟨hr,result.2 hs⟩,
      hstale rfl,hwide⟩
    (by rw [hframe]; exact reload hst)
    (by rw [hframe, read_write, hpc])
    ((fr.above good.fits formed' hAbove).mono hab')
    ⟨fun r hr => by
      have hr : r ∈ A.kept := hk r hr
      exact (other r (formed.2.2.1 r hr)).trans (h.kept.1 r hr),
     fun r hr => by
      have hr : num r ∈ A.kept := hk _ hr
      exact (val (callee_rsp (formed.2.2.1 _ hr))).trans (h.kept.2 r hr)⟩
    (by rw [hframe]; exact hargs)
    (h.stack.above good (hAbove.mono (Nat.le_add_right _ _)) h.low)
  rw [hframe] at key
  refine ⟨_,go,rfl,if_pos rfl,⟨cs',rfl,?_,fun r => h.floats r,w1,w2,w3,w4,key,hd,⟨fun _ _ => rfl,fun _ _ => rfl⟩⟩,fun r hr => ?_,fun r hr hn => ?_,
    fun g meets wide x hx => ?_⟩
  · exact h.regs.set (Rel.stack.mpr (slot_ofs _ _).symm)
  · have hn : num r ≠ rsp := fun e => h.rsp_unclean good (by rw [e] at hr; exact hr)
    rw [same hn]
    dsimp only
    rw [set_other hn]
    exact h.clean r hr
  · dsimp only
    rw [set_other hn]
    exact h.short r hr hn
  · obtain ⟨pos,hne,y,hy,y1,y2⟩ := meets.2.2 x hx
    obtain ⟨_,r,hr,j,lo,hi,hq,act,l1,l2⟩ := wide y hy
    have harea : B.area = A.area := hab'.2.2.2.2.2.2.2.2.1
    have hk1 : k + 1 < 2^64 := Nat.lt_trans (List.getElem?_eq_some_iff.mp hl).1 (len f h.table)
    have act' := (act.above good len rfl h.stack (hAbove.mono (Nat.le_add_right _ _))).congr hframe harea
    refine ⟨pos,r,hr.trans y1,j,lo,hi,(same (by rw [hr, y1]; exact hne)).trans hq,?_,l1,by omega⟩
    change Active E.table m₁ E.w.stk _ (outer - ((e + A.frame + 8 : Nat) : Int)) lo hi
    refine Active.enter h.table hl hB hk1 rfl (reload hst) ?_
    rw [show (outer - ((e + A.frame + 8 : Nat) : Int) + 8 : Int) = outer - ((e + A.frame : Nat) : Int) by omega]
    rw [← hframe] at act' ⊢
    exact act'

theorem Facts.descend {E : Env} {ge : genv} (good : E.Good ge) (len : ∀ f ∈ E.table, f.lines.length < 2^64)
    {rs m s f k A e cs} {pc size : Nat} {op : Op} {g : Fn} {rs' m'} {clear : Yield}
    (h : Facts E rs m s f k pc A e cs) (formed : A.Formed) (wide : Wide E rs m A e) (deep : E.Deep (.State rs' m'))
    (code : f.fetch pc = some ⟨size,op⟩)
    (hop : ∀ choice, op.exec (E.at f (pc+size)) choice s = some { s with
      rip := E.at g 0
      regs := set s.regs rsp (s.regs rsp - 8)
      mem := write s.mem (s.regs rsp - 8).toNat (digits 8 (E.at f (pc+size)).toNat) }) (hg : g ∈ E.table)
    (hargs : g.args ≤ A.frame) (meets : Meets g A) (result : clear.Within g.result)
    (next : f.Reaches (k+1) (A.called clear) (pc+size))
    (hx : pushReturn (.Vptr g.block (BitVec.ofNat 64 0)) rs m = .Next rs' m') (choices : Nat → Flags) :
    ∃ t, Steps E.Stop choices s ([pc].map fun p : Nat => E.at f p) t ∧ Match E (.State rs' m') t := by
  obtain ⟨t,ht,hrip,hpc,⟨_,hen⟩,hcl,hsh,hwd⟩ := h.push good len formed deep code hop hargs result next hx choices
  exact ⟨t,ht,hen.arrive good hg hpc hrip (fun r hr => hcl r (meets.1 _ hr)) (fun r hr => hsh r (meets.2.1 r hr))
    (hwd g meets wide)⟩

theorem Facts.callOut_step {E : Env} {ge : genv} (good : E.Good ge) (len : ∀ f ∈ E.table, f.lines.length < 2^64)
    {rs m s f k A e cs} {fn : Asm.Function} {pc size : Nat} {x : Import} {sg : Signature} {disp : Int} {rs' m'}
    (h : Facts E rs m s f k pc A e cs) (formed : A.Formed) (deep : E.Deep (.State rs' m'))
    (code : f.fetch pc = some ⟨size,.call disp⟩) (hm : x ∈ f.imports) (goal : Leaves f x (pc+size) disp)
    (next : f.Reaches (k+1) (A.called x.result) (pc+size))
    (hx : exec ge fn (.Pcall_s x.id sg) rs m = .Next rs' m') (choices : Nat → Flags) :
    ∃ t, Steps E.Stop choices s ([pc].map fun p : Nat => E.at f p) t ∧ Arrives E (.State rs' m') t := by
  have hx : pushReturn (Genv.symbol_address ge x.id POfs.zero) rs m = .Next rs' m' := hx
  rw [import_block good h.table hm] at hx
  obtain ⟨t,ht,hrip,hpc,⟨cs',hen⟩,_⟩ := h.push good len formed deep code (to := BitVec.ofNat 64 (E.bias + x.addr))
    (args := 0) (promise := x.result) (clear := x.result)
    (fun choice => by simp only [Op.exec, E.at_disp, leaves_at goal]) (Nat.zero_le _) (.refl _) next hx choices
  exact ⟨t,ht,.inr (.inr ⟨rs',m',x,rfl,hpc,hrip,⟨f,h.table,hm⟩,_,cs',hen⟩)⟩

theorem Facts.call_step {E : Env} {ge : genv} (good : E.Good ge) (len : ∀ f ∈ E.table, f.lines.length < 2^64)
    {rs m s f k A e cs} {fn : Asm.Function} {pc size : Nat} {g : Fn} {sg : Signature} {disp : Int} {rs' m'}
    (h : Facts E rs m s f k pc A e cs) (formed : A.Formed) (wide : Wide E rs m A e) (deep : E.Deep (.State rs' m'))
    (code : f.fetch pc = some ⟨size,.call disp⟩) (hg : g ∈ E.table)
    (goal : Target f g (pc+size) disp A.frame A) (next : f.Reaches (k+1) (A.called g.result) (pc+size))
    (hx : exec ge fn (.Pcall_s g.id sg) rs m = .Next rs' m') (choices : Nat → Flags) :
    ∃ t, Steps E.Stop choices s ([pc].map fun p : Nat => E.at f p) t ∧ Match E (.State rs' m') t := by
  obtain ⟨haddr,hargs,meets⟩ := goal
  have hx : pushReturn (Genv.symbol_address ge g.id POfs.zero) rs m = .Next rs' m' := hx
  rw [symbol_block good hg] at hx
  refine h.descend good len formed wide deep code (fun choice => ?_) hg hargs meets (.refl _) next hx choices
  simp only [Op.exec, E.at_disp, target_at haddr]

theorem Facts.callAny_step {E : Env} {ge : genv} (good : E.Good ge) (len : ∀ f ∈ E.table, f.lines.length < 2^64)
    {rs m s f k A e cs} {fn : Asm.Function} {pc size : Nat} {r : Ireg} {sg : Signature} {rs' m'}
    (h : Facts E rs m s f k pc A e cs) (formed : A.Formed) (wide : Wide E rs m A e) (deep : E.Deep (.State rs' m'))
    (fair : Fair E.table E.vars ge rs m A (.Pcall_r r sg))
    (code : f.fetch pc = some ⟨size,.callReg (num r)⟩) (clean : num r ∈ A.clean)
    (next : f.Reaches (k+1) (A.called (common E.table)) (pc+size))
    (hx : exec ge fn (.Pcall_r r sg) rs m = .Next rs' m') (choices : Nat → Flags) :
    ∃ t, Steps E.Stop choices s ([pc].map fun p : Nat => E.at f p) t ∧ Match E (.State rs' m') t := by
  obtain ⟨g,hg,hv,hrip,hargs,meets⟩ := Callable.start good (fair.2.1 _ rfl) (h.clean r clean)
  have hx : pushReturn (rs (.IR r)) rs m = .Next rs' m' := hx
  dsimp only at hv
  rw [hv] at hx
  refine h.descend good len formed wide deep code (fun choice => ?_) hg hargs meets (common_within hg)
    next hx choices
  simp only [Op.exec, hrip]

/-! ## Leaving a function -/

theorem set_same {regs : Reg → Word} {r : Reg} {v : Word} : set regs r v r = v := if_pos rfl

/-- The state after RET, given what was on top of the stack. -/
theorem Stack.resume {E : Env} {ge : genv} (good : E.Good ge) {m mm e cs n ra result} {rs : regset} {t : State}
    (h : Stack E m mm e cs n result) (top : Mem.loadv Mptr m (.Vptr E.w.stk (ofs (e : Int))) = some ra)
    (pc : rs .PC = ra) (sp : rs (.IR .RSP) = .Vptr E.w.stk (ofs ((e : Int) - 8)))
    (rip : t.rip = BitVec.ofNat 64 (read mm (E.w.top - e) 8))
    (reg : t.regs rsp = BitVec.ofInt 64 ((E.w.top : Int) - ((e : Int) - 8)))
    (regs : RegRel E.w rs t.regs) (floats : FloatRel E.w rs t.xmm)
    (hmem : t.mem = mm) (mem : MemRel E.w m mm)
    (bounded : Bounded m E.w.stk) (data : Data E.w m mm) (outside : E.Outside mm) (low : e ≤ E.w.depth)
    (kept : Bank.Agree callee (bank rs t) cs) (clean : result.clean = true → Clean E.w (rs (.IR .RAX)) (t.regs 0))
    (short : result.short = true → (t.regs 0).toNat < 2^32) :
    Arrives E (.State rs m) t := by
  subst hmem
  cases h with
  | base sentinel =>
    refine .inr (.inl ⟨rs,m,rfl,?_⟩)
    rw [Int.natCast_zero, sentinel] at top
    injection top with top
    refine ⟨pc.trans top.symm,sp,regs,floats,?_,?_,mem,outside,kept.1⟩
    · rw [rip, Nat.sub_zero]
      refine congrArg _ (read_congr fun i hi => ?_)
      refine outside _ (.inr (Nat.le_add_right _ _)) fun b a n hp => ?_
      have := good.fits.apart b a n hp
      omega
    · refine reg.trans ?_
      rw [← BitVec.ofInt_natCast]
      exact congrArg (BitVec.ofInt 64) (by omega)
  | @call f' k' l' A' e' args cs' _ _ table hl' hab blank asm ret frame kept' room' tail =>
    left
    rw [asm] at top
    injection top with top
    have formed'' := ((good.sound f' table).line k' l' A' hl' hab).1
    refine ⟨f',k',l',A',e',cs',hl',hab,⟨table,pc.trans top.symm,?_,rip.trans ret,regs,
      fun hb => (nomatch blank.stale.symm.trans hb),floats,mem,bounded,data,
      outside,tail,by omega,frame,(kept.sub formed''.2.2.1).trans kept' fun _ h => h,?_,?_,?_,
      fun r hr _ => ?_⟩,.none blank.wide⟩
    · rw [sp]
      exact congrArg (fun j => Val.Vptr E.w.stk (ofs j)) (by omega)
    · intro hk; exact nomatch blank.1.symm.trans hk
    · intro r hr
      obtain ⟨hc,hs⟩ := blank.plain r hr
      rw [show rs (.IR r) = _ from kept.2 r hc]
      exact hs
    · intro r hr
      rcases blank.clean r hr with ⟨hc,hs⟩ | ⟨h0,hs⟩
      · rw [show rs (.IR r) = _ from kept.2 r hc, show t.regs (num r) = _ from kept.1 _ hc]
        exact hs
      · obtain rfl : r = .RAX := num_inj h0
        exact clean hs
    · rcases blank.short r hr with ⟨hc,hs⟩ | ⟨rfl,hs⟩
      · rw [show t.regs r = _ from kept.1 _ hc]
        exact hs
      · exact short hs

theorem Facts.ret_step {E : Env} {ge : genv} (good : E.Good ge) {rs m s f k A e cs}
    {fn : Asm.Function} {pc size : Nat} {rs' m'}
    (h : Facts E rs m s f k pc A e cs) (formed : A.Formed)
    (code : f.fetch pc = some ⟨size,.ret⟩) (restored : A.Restored)
    (result : f.result.Kept A)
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
    (h.regs.set (Rel.stack.mpr (slot_ofs _ _).symm)) (fun r => h.floats r) rfl h.mem h.bounded h.data h.outside low
    ⟨?_,?_⟩ (fun hr => h.clean .RAX (result.1 hr)) fun hr => h.short 0 (result.2 hr) (by decide)⟩
  · rw [hreg, position_toNat good.fits low]
  · exact fun r hr => (set_other (callee_rsp hr)).trans (h.kept.1 r (hkept r hr))
  · intro r hr
    have : r ≠ .RSP := fun e => callee_rsp hr (e ▸ rfl)
    refine Eq.trans ?_ (h.kept.2 r (hkept _ hr))
    simp [bank, Pregmap.set, this]

end LCC.Binary.Calls
