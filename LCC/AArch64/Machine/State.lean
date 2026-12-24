/-
  Machine states that stand for states of expanded assembly, and what one
  instruction does to them.
-/
import LCC.AArch64.Machine.Flags

namespace LCC.AArch64.Machine
open Asm

variable {A : Place} {zones : Zones} {rs rs' : Regset} {m m' : Mem} {s s' : MState} {v : Val} {w : BitVec 64}
  {i : Instruction}

/-! ## Registers -/

structure Regs (A : Place) (rs : Regset) (s : MState) : Prop where
  x : ∀ r, Rep A (rs (.IR r)) (s.x (xr r))
  d : ∀ r, Rep A (rs (.FR r)) (s.d (dr r))
  sp : Rep A (rs .SP) s.sp
  flags : Match rs s.flags

theorem xr_ne (r : Ireg) : xr r ≠ 31 := by cases r <;> decide
theorem xr_inj {r r' : Ireg} (h : xr r = xr r') : r = r' := by cases r <;> cases r' <;> first | rfl | contradiction
theorem dr_inj {r r' : Freg} (h : dr r = dr r') : r = r' := by cases r <;> cases r' <;> first | rfl | contradiction

@[simp] theorem r_xr (s : MState) (r : Ireg) : s.r (xr r) = s.x (xr r) := if_neg (xr_ne r)
@[simp] theorem rsp_xr (s : MState) (r : Ireg) : s.rsp (xr r) = s.x (xr r) := if_neg (xr_ne r)
@[simp] theorem r_zero (s : MState) : s.r 31#5 = 0 := rfl
@[simp] theorem rsp_sp (s : MState) : s.rsp 31#5 = s.sp := rfl
@[simp] theorem setR_zero (s : MState) (w : BitVec 64) : s.setR 31#5 w = s := rfl
@[simp] theorem setRsp_sp (s : MState) (w : BitVec 64) : s.setRsp 31#5 w = { s with sp := w } := rfl
theorem setR_xr (s : MState) (r : Ireg) (w : BitVec 64) : s.setR (xr r) w = { s with x := upd s.x (xr r) w } :=
  if_neg (xr_ne r)
@[simp] theorem setRsp_xr (s : MState) (r : Ireg) (w : BitVec 64) : s.setRsp (xr r) w = s.setR (xr r) w := by
  rw [MState.setR, MState.setRsp, if_neg (xr_ne r), if_neg (xr_ne r)]

theorem Regs.ir (h : Regs A rs s) (r : Ireg) : Rep A (rs (.IR r)) (s.r (xr r)) := by simpa using h.x r

theorem Regs.irsp (h : Regs A rs s) (r : Iregsp) : Rep A (rs (preg_of_iregsp r)) (s.rsp (sr r)) := by
  cases r with
  | RR1 r => rw [sr, rsp_xr]; exact h.x r
  | XSP => exact h.sp

theorem Regs.ir0x (h : Regs A rs s) (r : Ireg0) : Rep A (ir0x rs r) (s.r (zr r)) := by
  cases r with
  | RR0 r => exact h.ir r
  | XZR => exact .long 0

theorem Regs.ir0w (h : Regs A rs s) (r : Ireg0) : Rep A (ir0w rs r) (s.r (zr r)) := by
  cases r with
  | RR0 r => exact h.ir r
  | XZR => exact .int 0

/-- Only registers, not the program counter or the memory, matter. -/
theorem Regs.congr (h : Regs A rs s) (hrs : ∀ r, r ≠ .PC → r ≠ .CR .CC → rs' r = rs r) (hx : s'.x = s.x) (hd : s'.d = s.d)
    (hs : s'.sp = s.sp) (hf : s'.flags = s.flags) : Regs A rs' s' := by
  constructor
  · intro r; rw [hrs _ (by simp) (by simp), hx]; exact h.x r
  · intro r; rw [hrs _ (by simp) (by simp), hd]; exact h.d r
  · rw [hrs _ (by simp) (by simp), hs]; exact h.sp
  · rw [hf]
    constructor <;> rw [hrs _ (by simp) (by simp)]
    · exact h.flags.n
    · exact h.flags.z
    · exact h.flags.v

theorem Regs.setX (h : Regs A rs s) (r : Ireg) (hv : Rep A v w) :
    Regs A (set rs (.IR r) v) { s with x := upd s.x (xr r) w } := by
  constructor
  · intro r'
    by_cases e : r' = r
    · subst e; simpa [Asm.set, upd] using hv
    · have e' : xr r' ≠ xr r := fun h => e (xr_inj h)
      simp only [Asm.set, upd, Preg.IR.injEq, e, e', if_false]
      exact h.x r'
  · intro r'; simpa [Asm.set] using h.d r'
  · simpa [Asm.set] using h.sp
  · constructor <;> simp only [Asm.set, reduceCtorEq, if_false]
    · exact h.flags.n
    · exact h.flags.z
    · exact h.flags.v

theorem Regs.setR (h : Regs A rs s) (r : Ireg) (hv : Rep A v w) :
    Regs A (set rs (.IR r) v) (s.setR (xr r) w) := by
  rw [setR_xr]; exact h.setX r hv

theorem Regs.setD (h : Regs A rs s) (r : Freg) (hv : Rep A v w) :
    Regs A (set rs (.FR r) v) (s.setD (dr r) w) := by
  constructor
  · intro r'; simpa [Asm.set, MState.setD] using h.x r'
  · intro r'
    by_cases e : r' = r
    · subst e; simpa [Asm.set, upd, MState.setD] using hv
    · have e' : dr r' ≠ dr r := fun h => e (dr_inj h)
      simp only [Asm.set, upd, Preg.FR.injEq, e, e', if_false, MState.setD]
      exact h.d r'
  · simpa [Asm.set, MState.setD] using h.sp
  · constructor <;> simp only [Asm.set, reduceCtorEq, if_false]
    · exact h.flags.n
    · exact h.flags.z
    · exact h.flags.v

theorem Regs.setSP (h : Regs A rs s) (hv : Rep A v w) : Regs A (set rs .SP v) { s with sp := w } := by
  constructor
  · intro r'; simpa [Asm.set] using h.x r'
  · intro r'; simpa [Asm.set] using h.d r'
  · simpa [Asm.set] using hv
  · constructor <;> simp only [Asm.set, reduceCtorEq, if_false]
    · exact h.flags.n
    · exact h.flags.z
    · exact h.flags.v

theorem Regs.setRsp (h : Regs A rs s) (r : Iregsp) (hv : Rep A v w) :
    Regs A (set rs (preg_of_iregsp r) v) (s.setRsp (sr r) w) := by
  cases r with
  | RR1 r => rw [sr, setRsp_xr]; exact h.setR r hv
  | XSP => exact h.setSP hv

theorem Regs.setPC (h : Regs A rs s) (v : Val) : Regs A (set rs .PC v) s :=
  h.congr (fun r hr _ => by simp [Asm.set, hr]) rfl rfl rfl rfl

theorem Regs.next (h : Regs A rs s) : Regs A (nextinstr rs) s.next :=
  h.congr (fun r hr _ => by simp [nextinstr, Asm.set, hr]) rfl rfl rfl rfl

/-- A register about which nothing is known any more. -/
theorem Regs.forget (h : Regs A rs s) (r : Ireg) : Regs A (set rs (.IR r) .Vundef) s := by
  have := h.setX (v := .Vundef) (w := s.x (xr r)) r trivial
  rwa [show upd s.x (xr r) (s.x (xr r)) = s.x from funext fun n => by simp only [upd]; split <;> simp_all] at this

theorem Regs.mono {A' : Place} (sub : ∀ b a, A b = some a → A' b = some a) (h : Regs A rs s) : Regs A' rs s :=
  ⟨fun r => (h.x r).mono sub, fun r => (h.d r).mono sub, h.sp.mono sub, h.flags⟩

/-! ## Instructions in sequence -/

/-- Memory corresponds, apart from code and constants that no pointer reaches. -/
structure Start (A : Place) (zones : Zones) (rs : Regset) (m : Mem) (s : MState) : Prop where
  regs : Regs A rs s
  mem : MemRel A m s.mem
  layout : Layout A zones m

/-- ANDS sets the carry flag differently from `Asm`, where it is a comparison
    with zero. -/
def testsBits : Instruction → Bool
  | .Ptst .. | .Ptstimm .. => true
  | _ => false

def setsFlags : Instruction → Bool
  | .Pcmpimm .. | .Pcmnimm .. | .Pcmp .. | .Pcmn .. | .Pcmpext .. | .Pcmnext .. | .Pfcmp .. | .Pfcmp0 .. => true
  | _ => false

/-- The stack pointer is only computed from the stack pointer. -/
def keepsStack : Instruction → Bool
  | .Paddimm _ .XSP r _ | .Psubimm _ .XSP r _ | .Pmov .XSP r | .Paddext .XSP r _ _ | .Psubext .XSP r _ _ => r == .XSP
  | _ => true

/-- Execution of `l` from address `base` on. -/
inductive Run (zones : Zones) (l : List Inst) (base : Address) : MState → MState → Prop where
  | done (s : MState) : Run zones l base s s
  | step {s s₁ s₂ : MState} {i : Inst} (k : Nat) (hpc : s.pc = base + BitVec.ofNat 64 (4 * k)) (hi : l[k]? = some i)
      (he : exec i s = some s₁) (safe : Safe zones i s) (tail : Run zones l base s₁ s₂) :
      Run zones l base s s₂

theorem Run.one {x : Inst} (h : exec x s = some s') (safe : Safe zones x s) : Run zones [x] s.pc s s' :=
  .step 0 (by simp) rfl h safe (.done _)

/-- What is left after an instruction that is not a jump. -/
structure Post (A : Place) (zones : Zones) (i : Instruction) (rs : Regset) (s : MState)
    (rs' : Regset) (m' : Mem) (s' : MState) : Prop where
  start : Start A zones rs' m' s'
  pc : rs' .PC = Val.offset_ptr (rs .PC) POfs.one
  next : s'.pc = s.pc + BitVec.ofNat 64 (Expand.byteSize i)
  code : ∀ x, zones.fixed x → s'.mem x = s.mem x
  carry : testsBits i = false → (setsFlags i = true ∨ Bit (rs (.CR .CC)) s.flags.c) → Bit (rs' (.CR .CC)) s'.flags.c
  stack : keepsStack i = true → ∀ b o, rs' .SP = .Vptr b o → ∃ o', rs .SP = .Vptr b o'

/-- The machine instructions `l` do what the assembly instruction `i` does. -/
def Sim (A : Place) (zones : Zones) (i : Instruction) (l : List Inst) (rs : Regset) (s : MState)
    (out : Outcome) : Prop :=
  ∀ rs' m', out = .Next rs' m' → ∃ s', Run zones l s.pc s s' ∧ Post A zones i rs s rs' m' s'

theorem Sim.x {x : Inst} {l : List Inst} (st : Start A zones rs m s) (rd : Ireg) (hl : l = [x]) (size : Expand.byteSize i = 4)
    (hv : Rep A v w) (he : exec x s = some (s.setR (xr rd) w).next)
    (hs : testsBits i = false → setsFlags i = false) (quiet : touches x s = [] := by rfl) :
    Sim A zones i l rs s (.Next (write rs (.IR rd) v) m) := by
  intro rs' m' e
  cases e
  subst hl
  refine ⟨_, .one he (.quiet quiet), ⟨(st.regs.setR rd hv).next, ?_, st.layout⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [setR_xr]; exact st.mem
  · simp [write, nextinstr, Asm.set]
  · rw [setR_xr, size]; rfl
  · intro a _; rw [setR_xr]; rfl
  · intro h h'
    rw [hs h] at h'
    rw [setR_xr]
    simpa [write, nextinstr, Asm.set, MState.next, MState.setD] using h'
  · intro _ b o h
    exact ⟨o, by simpa [write, nextinstr, Asm.set] using h⟩

theorem Sim.xsp {x : Inst} {l : List Inst} (st : Start A zones rs m s) (rd : Iregsp) (hl : l = [x]) (size : Expand.byteSize i = 4)
    (hv : Rep A v w) (he : exec x s = some (s.setRsp (sr rd) w).next)
    (hs : testsBits i = false → setsFlags i = false)
    (hk : keepsStack i = true → rd = .XSP → ∀ b o, v = .Vptr b o → ∃ o', rs .SP = .Vptr b o')
    (quiet : touches x s = [] := by rfl) :
    Sim A zones i l rs s (.Next (write rs (preg_of_iregsp rd) v) m) := by
  cases rd with
  | RR1 rd => exact .x st rd hl size hv (by rwa [sr, setRsp_xr] at he) hs quiet
  | XSP =>
    intro rs' m' e
    cases e
    subst hl
    refine ⟨_, .one he (.quiet quiet), ⟨(st.regs.setSP hv).next, st.mem, st.layout⟩, ?_, ?_, fun a _ => rfl, ?_, ?_⟩
    · simp [write, nextinstr, Asm.set, preg_of_iregsp]
    · rw [size]; rfl
    · intro h h'
      rw [hs h] at h'
      simpa [write, nextinstr, Asm.set, preg_of_iregsp, MState.next, MState.setRsp, sr] using h'
    · intro h b o e
      exact hk h rfl b o (by simpa [write, nextinstr, Asm.set, preg_of_iregsp] using e)

theorem Sim.d {x : Inst} {l : List Inst} (st : Start A zones rs m s) (rd : Freg) (hl : l = [x]) (size : Expand.byteSize i = 4)
    (hv : Rep A v w) (he : exec x s = some (s.setD (dr rd) w).next)
    (hs : testsBits i = false → setsFlags i = false) (quiet : touches x s = [] := by rfl) :
    Sim A zones i l rs s (.Next (write rs (.FR rd) v) m) := by
  intro rs' m' e
  cases e
  subst hl
  refine ⟨_, .one he (.quiet quiet), ⟨(st.regs.setD rd hv).next, st.mem, st.layout⟩, ?_, ?_, fun a _ => rfl, ?_, ?_⟩
  · simp [write, nextinstr, Asm.set]
  · rw [size]; rfl
  · intro h h'
    rw [hs h] at h'
    simpa [write, nextinstr, Asm.set, MState.next, MState.setD] using h'
  · intro _ b o h
    exact ⟨o, by simpa [write, nextinstr, Asm.set] using h⟩

end LCC.AArch64.Machine
