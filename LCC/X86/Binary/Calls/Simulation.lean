/- One step of the expanded Asm machine is matched by the machine
   instructions of the same line, from every corresponding state and for
   every choice of undefined flags. -/
import LCC.X86.Binary.Calls.Frames

namespace LCC.Binary.Calls

open Asm AsmexpandProof

/-- RSP has risen above the caller's return slot. -/
def Env.Stop (E : Env) (s : State) : Prop := s.regs rsp = BitVec.ofNat 64 (E.w.top + 8)

/-- The registers at one moment of both executions. -/
def bank (rs : regset) (s : State) : Bank := ⟨s.regs,fun r => rs (.IR r)⟩

/-- Correspondence at one line. `e` is the position of the return address
    of the active function and `cs` the registers at its entry. -/
structure Facts (E : Env) (rs : regset) (m : LCC.Mem) (s : State) (f : Fn) (k : Nat) (pos : Int)
    (A : Abs) (e : Nat) (cs : Bank) : Prop where
  table : f ∈ E.table
  pc : rs .PC = .Vptr f.block (BitVec.ofNat 64 k)
  sp : rs (.IR .RSP) = .Vptr E.w.stk (ofs ((e + A.frame : Nat) : Int))
  rip : s.rip = E.at f pos
  regs : RegRel E.w rs s.regs
  flags : A.stale = false → FlagRel rs s.flags
  floats : FloatRel E.w rs s.xmm
  mem : MemRel E.w m s.mem
  bounded : Bounded m E.w.stk
  data : Data E.w m s.mem
  outside : E.Outside s.mem
  stack : Stack E m s.mem e cs f.args f.result
  low : e ≤ E.w.depth
  frame : Frame E m s.mem A e cs
  kept : Bank.Agree A.kept (bank rs s) cs
  link : A.link = true → rs (.IR .RAX) = .Vptr E.w.stk (ofs ((e : Int) - 8))
  plain : ∀ r, num r ∈ A.plain → Scalar (rs (.IR r))
  clean : ∀ r, num r ∈ A.clean → Clean E.w (rs (.IR r)) (s.regs (num r))
  short : Short A.short s.regs

/-- The registers of `A.wide` hold addresses in the data of active frames:
    of the function at return position `e`, or of a suspended caller. The
    callers are found through the return addresses in Asm memory, as for the
    condition of a guarded line. The address is at position `j` below the
    return slot of the program, which need not be inside the block of the
    stack before something is accessed there. -/
def Wide (E : Env) (rs : regset) (m : LCC.Mem) (A : Abs) (e : Nat) : Prop :=
  ∀ x ∈ A.wide, 0 < x.2 ∧ ∃ r : Ireg, num r = x.1 ∧ ∃ j lo hi : Int, rs (.IR r) = .Vptr E.w.stk (ofs j) ∧
    Active E.table m E.w.stk A (outer - ((e + A.frame : Nat) : Int)) lo hi ∧
    lo ≤ outer - j ∧ outer - j + (x.2 : Int) ≤ hi

theorem Wide.none {E rs m A e} (h : A.wide = []) : Wide E rs m A e := by
  intro x hx
  rw [h] at hx
  exact nomatch hx

/-- Other facts about the same frame and the same integer registers. -/
theorem Wide.move {E rs rs' m A B e} (h : Wide E rs m A e) (hf : B.frame = A.frame) (ha : B.area = A.area)
    (hw : ∀ x ∈ B.wide, x ∈ A.wide ∧ ∀ r : Ireg, num r = x.1 → rs' (.IR r) = rs (.IR r)) : Wide E rs' m B e := by
  intro x hx
  obtain ⟨hx,same⟩ := hw x hx
  obtain ⟨pos,r,hr,q,lo,hi,hq,act,l1,l2⟩ := h x hx
  refine ⟨pos,r,hr,q,lo,hi,(same r hr).trans hq,?_,l1,l2⟩
  rw [hf]
  exact act.congr hf ha

/-- The same after a change of memory below the return slot of the function,
    or in a variable. -/
theorem Wide.above {E : Env} {ge : genv} (good : E.Good ge) (len : ∀ f ∈ E.table, f.lines.length < 2^64)
    {rs rs' m m' mm mm' A B e cs args result} (h : Wide E rs m A e) (st : Stack E m mm e cs args result)
    (above : Above E m m' mm mm' e) (hf : B.frame = A.frame) (ha : B.area = A.area)
    (hw : ∀ x ∈ B.wide, x ∈ A.wide ∧ ∀ r : Ireg, num r = x.1 → rs' (.IR r) = rs (.IR r)) : Wide E rs' m' B e := by
  intro x hx
  obtain ⟨hx,same⟩ := hw x hx
  obtain ⟨pos,r,hr,q,lo,hi,hq,act,l1,l2⟩ := h x hx
  refine ⟨pos,r,hr,q,lo,hi,(same r hr).trans hq,?_,l1,l2⟩
  rw [hf]
  exact (act.above good len rfl st above).congr hf ha

/-- The same after a store to the data of an active function. -/
theorem Wide.stays {E : Env} {ge : genv} (good : E.Good ge) (len : ∀ f ∈ E.table, f.lines.length < 2^64)
    {rs rs' m m' mm A B e cs args result lo hi} (h : Wide E rs m A e)
    (active : Active E.table m E.w.stk A (outer - ((e + A.frame : Nat) : Int)) lo hi)
    {cells : List Memval} {j n : Nat} (hs : Put m E.w.stk (POfs.unsigned (ofs (j : Int))) cells m')
    (hn : cells.length = n) (hj : j ≤ E.w.depth) (h1 : lo ≤ outer - j) (h2 : outer - j + n ≤ hi)
    (formed : A.Formed) (low : e ≤ E.w.depth) (st : Stack E m mm e cs args result)
    (hf : B.frame = A.frame) (ha : B.area = A.area)
    (hw : ∀ x ∈ B.wide, x ∈ A.wide ∧ ∀ r : Ireg, num r = x.1 → rs' (.IR r) = rs (.IR r)) : Wide E rs' m' B e := by
  intro x hx
  obtain ⟨hx,same⟩ := hw x hx
  obtain ⟨pos,r,hr,q,lo',hi',hq,act,l1,l2⟩ := h x hx
  refine ⟨pos,r,hr,q,lo',hi',(same r hr).trans hq,?_,l1,l2⟩
  rw [hf]
  exact (active.stays good len hs hn hj h1 h2 rfl formed low st act).congr hf ha

/-- Correspondence of whole states at some line of the table. -/
def Match (E : Env) : Asm.State → State → Prop
  | .State rs m, s => ∃ f k l A e cs, f.lines[k]? = some l ∧ l.abs = some A ∧
      Facts E rs m s f k l.pc A e cs ∧ Wide E rs m A e

theorem Facts.entail {E rs m s f k pc A B e cs} (h : Facts E rs m s f k pc A e cs)
    (hab : A.Entails B) : Facts E rs m s f k pc B e cs := by
  have hab' := hab
  obtain ⟨hf,_,hk,hlink,_,hp,hc,_,_,hs,hstale⟩ := hab
  refine ⟨h.table,h.pc,?_,h.rip,h.regs,
    fun hB => h.flags (Bool.eq_false_iff.mpr fun hA => by rw [hstale hA] at hB; contradiction),h.floats,h.mem,h.bounded,h.data,h.outside,
    h.stack,h.low,h.frame.mono hab',h.kept.sub hk,fun hl => h.link (hlink hl),
    fun r hr => h.plain r (hp _ hr),fun r hr => h.clean r (hc _ hr),
    fun r hr => h.short r (hs r hr)⟩
  rw [hf]
  exact h.sp

theorem Facts.arrive {E rs m s f k pc A e cs} (h : Facts E rs m s f k pc A e cs)
    (hr : f.Reaches k A pc) : Match E (.State rs m) s := by
  obtain ⟨l,B,hl,hB,rfl,hab,hw⟩ := hr
  exact ⟨f,k,l,B,e,cs,hl,hB,h.entail hab,.none hw⟩

/-- The same for a line which keeps ranges of data. -/
theorem Facts.flow {E rs m s f k pc A e cs} (h : Facts E rs m s f k pc A e cs) (wide : Wide E rs m A e)
    (hr : f.Flows k A pc) : Match E (.State rs m) s := by
  obtain ⟨l,B,hl,hB,rfl,hab,hc⟩ := hr
  refine ⟨f,k,l,B,e,cs,hl,hB,h.entail hab,fun x hx => ?_⟩
  obtain ⟨pos,y,hy,h1,h2⟩ := hc x hx
  obtain ⟨_,r,hr,q,lo,hi,hq,act,l1,l2⟩ := wide y hy
  have hf : B.frame = A.frame := hab.1
  have ha : B.area = A.area := hab.2.2.2.2.2.2.2.2.1
  refine ⟨pos,r,hr.trans h1,q,lo,hi,hq,?_,l1,by omega⟩
  rw [hf]
  exact act.congr hf ha

/-- The ranges are no part of the other facts. -/
theorem Facts.rewide {E rs m s f k pc A e cs} (h : Facts E rs m s f k pc A e cs) (W : List (Reg × Nat)) :
    Facts E rs m s f k pc { A with wide := W } e cs :=
  ⟨h.table,h.pc,h.sp,h.rip,h.regs,h.flags,h.floats,h.mem,h.bounded,h.data,h.outside,h.stack,h.low,
    ⟨h.frame.saved,h.frame.value,h.frame.slot,h.frame.spill⟩,h.kept,h.link,h.plain,h.clean,h.short⟩

theorem Fn.Reaches.flows {f : Fn} {k A pc} (h : f.Reaches k A pc) : f.Flows k A pc := by
  obtain ⟨l,B,hl,hB,hpc,hab,hw⟩ := h
  exact ⟨l,B,hl,hB,hpc,hab,fun x hx => by rw [hw] at hx; exact nomatch hx⟩

/-- The flags correspond after all. -/
theorem Facts.fresh {E rs m s f k pc A e cs} (h : Facts E rs m s f k pc A e cs) (flags : FlagRel rs s.flags) :
    Facts E rs m s f k pc A.fresh e cs :=
  ⟨h.table,h.pc,h.sp,h.rip,h.regs,fun _ => flags,h.floats,h.mem,h.bounded,h.data,h.outside,h.stack,h.low,
    ⟨h.frame.saved,h.frame.value,h.frame.slot,h.frame.spill⟩,h.kept,h.link,h.plain,h.clean,h.short⟩

/-- Asm states which differ in the flags only. -/
theorem Facts.alike {E rs rs' m s f k pc A e cs} (h : Facts E rs m s f k pc A e cs) (hr : Alike rs rs')
    {b : Bool} (flags : b = false → FlagRel rs' s.flags) : Facts E rs' m s f k pc { A with stale := b } e cs := by
  have ints : ∀ r : Ireg, rs' (.IR r) = rs (.IR r) := fun r => (hr (.IR r) nofun).symm
  refine ⟨h.table,(hr .PC nofun).symm.trans h.pc,(ints _).trans h.sp,h.rip,fun r => ?_,flags,fun r => ?_,h.mem,
    h.bounded,h.data,h.outside,h.stack,h.low,⟨h.frame.saved,h.frame.value,h.frame.slot,h.frame.spill⟩,
    ⟨h.kept.1,fun r hk => (ints r).trans (h.kept.2 r hk)⟩,fun hl => (ints _).trans (h.link hl),
    fun r hp => ?_,fun r hc => ?_,h.short⟩
  · rw [ints]; exact h.regs r
  · rw [← hr (.FR r) nofun]; exact h.floats r
  · rw [ints]; exact h.plain r hp
  · rw [ints]; exact h.clean r hc

theorem Wide.alike {E rs rs' m A e} (h : Wide E rs m A e) (hr : Alike rs rs') (b : Bool) :
    Wide E rs' m { A with stale := b } e :=
  h.move rfl rfl fun _ hx => ⟨hx,fun r _ => (hr (.IR r) nofun).symm⟩

theorem Wide.wiped {E rs m A e} (h : Wide E rs m A e) : Wide E (wipe rs) m A.fresh e := h.alike (wipe_alike rs) false

theorem Facts.wiped {E rs m s f k pc A e cs} (h : Facts E rs m s f k pc A e cs) :
    Facts E (wipe rs) m s f k pc A.fresh e cs := h.alike (wipe_alike rs) fun _ => wipe_flags rs s.flags

/-- The machine is back in the caller. -/
structure Done (E : Env) (rs : regset) (m : LCC.Mem) (s : State) : Prop where
  pc : rs .PC = Vnullptr
  sp : rs (.IR .RSP) = .Vptr E.w.stk (POfs.repr stackSize)
  regs : RegRel E.w rs s.regs
  floats : FloatRel E.w rs s.xmm
  rip : s.rip = BitVec.ofNat 64 (read E.entry.mem E.w.top 8)
  stop : E.Stop s
  mem : MemRel E.w m s.mem
  outside : E.Outside s.mem
  kept : ∀ r ∈ callee, s.regs r = E.entry.regs r

/-- At the first instruction of a function in which nothing has happened yet.
    `e` is the position of its return address. -/
structure Entered (E : Env) (rs : regset) (m : LCC.Mem) (s : State) (e : Nat) (cs : Bank) (args : Nat)
    (result : Yield) : Prop where
  sp : rs (.IR .RSP) = .Vptr E.w.stk (ofs (e : Int))
  regs : RegRel E.w rs s.regs
  floats : FloatRel E.w rs s.xmm
  mem : MemRel E.w m s.mem
  bounded : Bounded m E.w.stk
  data : Data E.w m s.mem
  outside : E.Outside s.mem
  stack : Stack E m s.mem e cs args result
  low : e ≤ E.w.depth
  kept : Bank.Agree callee (bank rs s) cs

/-- At the entry of an external function. -/
structure Waits (E : Env) (rs : regset) (m : LCC.Mem) (s : State) (x : Import) : Prop where
  pc : rs .PC = .Vptr x.block POfs.zero
  rip : s.rip = BitVec.ofNat 64 (E.bias + x.addr)
  member : ∃ f ∈ E.table, x ∈ f.imports
  entered : ∃ e cs, Entered E rs m s e cs 0 x.result

def Arrives (E : Env) (st : Asm.State) (s : State) : Prop :=
  Match E st s ∨ (∃ rs m, st = .State rs m ∧ Done E rs m s) ∨ ∃ rs m x, st = .State rs m ∧ Waits E rs m s x

/-- Stack stores never go below the backed depth. -/
def Shallow (d : Nat) : Asm.State → Prop
  | .State rs _ => ∀ b o, rs (.IR .RSP) = .Vptr b o → (ofs (-8) - o).toNat ≤ d + 8

theorem shallow_ofs {d j : Nat} (h : (ofs (-8) - ofs j).toNat ≤ d + 8) (hj : j < 2^63) : j ≤ d := by
  have e : ofs (-8) - ofs j = BitVec.ofNat 64 (j+8) := by
    unfold ofs
    rw [BitVec.sub_eq_add_neg, ← BitVec.ofInt_neg, ← BitVec.ofInt_add, ← BitVec.ofInt_natCast]
    congr 1
    omega
  rw [e, BitVec.toNat_ofNat] at h
  omega

theorem Env.at_add (E : Env) (f : Fn) (pc : Int) (n : Nat) :
    E.at f pc + BitVec.ofNat 64 n = E.at f (pc + n) := by
  unfold Env.at
  rw [← BitVec.ofInt_natCast, ← BitVec.ofInt_add]
  congr 1
  omega

section Position
variable {E : Env} {rs : regset} {m : LCC.Mem} {s : State} {f : Fn} {k : Nat} {pc : Int}
  {A : Abs} {e : Nat} {cs : Bank}

/-- The machine's RSP. -/
theorem Facts.rsp_eq (h : Facts E rs m s f k pc A e cs) :
    s.regs rsp = BitVec.ofInt 64 (E.w.top - ((e + A.frame : Nat) : Int)) := by
  have := h.regs .RSP
  rw [h.sp, Rel.stack, slot_ofs] at this
  exact this

theorem not_stop {E : Env} (hw : E.w.Fits) {s : State} {j : Nat} (hj : j < 2^63)
    (h : s.regs rsp = BitVec.ofInt 64 (E.w.top - (j : Int))) : ¬ E.Stop s := by
  intro hs
  have ht := hw.high
  have := congrArg BitVec.toInt (h.symm.trans hs)
  rw [← BitVec.ofInt_natCast, BitVec.toInt_ofInt, BitVec.toInt_ofInt, Int.bmod_eq_bmod_iff_bmod_sub_eq_zero] at this
  rw [Int.bmod_eq_emod] at this
  have hz : ((E.w.top : Int) - j - ((E.w.top + 8 : Nat) : Int)) = -(j+8) := by omega
  rw [hz] at this
  split at this <;> omega

end Position

/-! ## Machine steps of one line -/

theorem run_ops {E : Env} {ge : genv} (good : E.Good ge) {f : Fn} (hf : f ∈ E.table) {P : State → Prop}
    {j : Nat} (hj : j < 2^63) :
    ∀ {ops : List Op} {pc : Nat} {emits pc'} {s : State}, f.follows ops pc = some (emits,pc') →
      Runs P ops s → E.Outside s.mem → s.rip = E.at f pc → rsp ∉ ops.flatMap Op.writes →
      s.regs rsp = BitVec.ofInt 64 (E.w.top - (j : Int)) → ∀ choices, ∃ t,
        Steps E.Stop choices s (emits.map fun p : Nat => E.at f p) t ∧ t.rip = E.at f pc' ∧
        t.mem = s.mem ∧ P t ∧ ∀ r, r ∉ ops.flatMap Op.writes → t.regs r = s.regs r := by
  intro ops
  induction ops with
  | nil =>
    intro pc emits pc' s hc hr _ hp _ _ choices
    cases hc
    exact ⟨s,.nil,hp,rfl,hr,fun _ _ => rfl⟩
  | cons op ops ih =>
    intro pc emits pc' s hc hr ho hp hw hsp choices
    rw [Fn.follows] at hc
    split at hc <;> try contradiction
    next i hi =>
    split at hc <;> try contradiction
    next hop =>
    obtain ⟨⟨es,p'⟩,hc',he⟩ := Option.map_eq_some_iff.mp hc
    cases he
    obtain ⟨t,ht,hrip,hmem,hr⟩ := hr (E.at f ((pc + i.size : Nat) : Int)) (choices 0)
    rw [List.flatMap_cons, List.mem_append, not_or] at hw
    have hsp' : t.regs rsp = BitVec.ofInt 64 (E.w.top - (j : Int)) := by
      rw [Op.exec_writes ht hw.1, hsp]
    obtain ⟨u,hu,h1,h2,h3,h5⟩ := ih hc' hr (hmem ▸ ho) hrip hw.2 hsp' (fun n => choices (n+1))
    have one := good.step hf ho hi (choices 0) rfl hp
    rw [show (pc : Int) + (i.size : Int) = ((pc + i.size : Nat) : Int) by omega, good.means hf ho hop, ht] at one
    refine ⟨u,?_,h1,h2.trans hmem,h3,?_⟩
    · have := Steps.cons (not_stop good.fits hj hsp) one hu
      rw [hp] at this
      exact this
    · intro r hr
      rw [List.flatMap_cons, List.mem_append, not_or] at hr
      rw [h5 r hr.2, Op.exec_writes ht hr.1]

/-- One machine instruction with any effect. -/
theorem run_one {E : Env} {ge : genv} (good : E.Good ge) {f : Fn} (hf : f ∈ E.table) {j : Nat}
    (hj : j < 2^63) {pc size : Nat} {op : Op} {s t : State} {choices : Nat → Flags}
    (hc : f.fetch pc = some ⟨size,op⟩) (ho : E.Outside s.mem) (hp : s.rip = E.at f pc)
    (hsp : s.regs rsp = BitVec.ofInt 64 (E.w.top - (j : Int)))
    (hx : op.exec (E.at f (pc + size)) (choices 0) s = some t) :
    Steps E.Stop choices s ([pc].map fun p : Nat => E.at f p) t := by
  have := Steps.cons (not_stop good.fits hj hsp) ((good.step hf ho hc (choices 0) rfl hp).trans hx) .nil
  rw [hp] at this
  exact this

/-! ## Asm steps -/

theorem find_instr_get {c : Asm.code} {k : Nat} : find_instr k c = c[k]? := by
  induction c generalizing k with
  | nil => rfl
  | cons i c ih =>
    cases k with
    | zero => rfl
    | succ k =>
      rw [find_instr, if_neg (by omega), show ((k+1 : Nat) : Int) - 1 = k by omega, ih]
      rfl

/-- The instruction executed from a matched state is that of its line. -/
theorem Facts.instr {E : Env} {ge : genv} (good : E.Good ge) {rs m s f k l A e cs st'}
    (h : Facts E rs m s f k l.pc A e cs) (hl : f.lines[k]? = some l) (hk : f.lines.length < 2^64)
    (ht : tick exec ge (.State rs m) = some st') :
    ∃ fn rs' m', fn.fn_code = f.code ∧ exec ge fn l.instr rs m = .Next rs' m' ∧ st' = .State rs' m' := by
  obtain ⟨b,o,fn,i,rs',m',hp,hf,hi,hx,rfl⟩ := tick_internal ht
  rw [h.pc] at hp
  cases hp
  obtain ⟨fn',_,hf',hc⟩ := good.found f h.table
  rw [hf'] at hf
  cases hf
  have hlt := (List.getElem?_eq_some_iff.mp hl).1
  have hu : POfs.unsigned (BitVec.ofNat 64 k) = k := by
    change ((BitVec.ofNat 64 k).toNat : Int) = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [hu, find_instr_get, hc, Fn.code, List.getElem?_map, hl] at hi
  cases hi
  exact ⟨fn,rs',m',hc,hx,rfl⟩

end LCC.Binary.Calls
