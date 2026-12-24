/- A program in machine memory, and the correspondence of program counters. -/
import LCC.ARM.Machine.Position

namespace LCC.ARM.A32
open Asm Preg
open Expanded (Regs)

attribute [local instance] byteOffsets

variable [Caller] {A : Place} {fixed : Address → Prop} {rs rs' : Regset} {m m' : Mem} {s s' : MState} {l : List Item} {ge : Genv Asm.Fundef}
  {f : Function} {i : Instruction} {v : Val} {w : BitVec 32} {b : Block} {o : Int32} {base : Address}
  {address : Ident → Option Address} {library : Address → Option ExternalFunction} {mem mem' : Memory}

/-- The words of `f` are in memory from `base` on, and are not changed. Entry
    points of the library and the address to which `main` returns are
    elsewhere. -/
structure Placed [Caller] (fixed : Address → Prop) (address : Ident → Option Address) (library : Address → Option ExternalFunction)
    (mem : Memory) (f : Function) (base : Address) : Prop where
  aligned : base.toNat % 4 = 0
  small : small f.fn_code = true
  code : ∃ out, lowerFunction address base f = some out ∧ Holds mem base out
  fixed : ∀ k, k < 4 * codeWords f.fn_code → fixed (base + BitVec.ofNat 32 k)
  outside : ∀ k, k < 4 * codeWords f.fn_code → library (base + BitVec.ofNat 32 k) = none ∧ base + BitVec.ofNat 32 k ≠ Caller.address

/-- The program is loaded at the places given by `A`. -/
structure World [Caller] (A : Place) (fixed : Address → Prop) (address : Ident → Option Address) (library : Address → Option ExternalFunction)
    (ge : Genv Asm.Fundef) (mem : Memory) : Prop where
  symbol : Linked A ge.symbols ⟨fun _ => none, address⟩
  internal : ∀ b f, ge.find_funct_ptr b = some (.Internal f) → ∃ base, A b = some base ∧ Placed fixed address library mem f base
  external : ∀ b ef, ge.find_funct_ptr b = some (.External ef) → ∃ a, A b = some a ∧ library a = some ef ∧ a ≠ Caller.address

theorem Placed.congr (h : Placed fixed address library mem f base) (hm : ∀ x, fixed x → mem' x = mem x) :
    Placed fixed address library mem' f base := by
  obtain ⟨out, hl, hh⟩ := h.code
  refine ⟨h.aligned, h.small, ⟨out, hl, fun k x hx => ?_⟩, h.fixed, h.outside⟩
  rw [readBytes_congr, hh k x hx]
  intro j hj
  apply hm
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  apply h.fixed
  have := (List.getElem?_eq_some_iff.mp hx).1
  have := lowerCode_length hl
  omega

theorem World.congr (h : World A fixed address library ge mem) (hm : ∀ x, fixed x → mem' x = mem x) :
    World A fixed address library ge mem' :=
  ⟨h.symbol, fun b f hf => let ⟨base, hb, hp⟩ := h.internal b f hf; ⟨base, hb, hp.congr hm⟩, h.external⟩

theorem Placed.widen {fixed' : Address → Prop} (h : Placed fixed address library mem f base) (sub : ∀ x, fixed x → fixed' x) :
    Placed fixed' address library mem f base :=
  ⟨h.aligned, h.small, h.code, fun k hk => sub _ (h.fixed k hk), h.outside⟩

theorem World.widen {fixed' : Address → Prop} (h : World A fixed address library ge mem) (sub : ∀ x, fixed x → fixed' x) :
    World A fixed' address library ge mem :=
  ⟨h.symbol, fun b f hf => let ⟨base, hb, hp⟩ := h.internal b f hf; ⟨base, hb, hp.widen sub⟩, h.external⟩

theorem World.mono {A' : Place} (h : World A fixed address library ge mem) (sub : ∀ b a, A b = some a → A' b = some a) :
    World A' fixed address library ge mem := by
  refine ⟨fun id b a hs ha => sub _ _ (h.symbol id b a hs ha), fun b f hf => ?_, fun b ef hf => ?_⟩
  · obtain ⟨base, hb, hp⟩ := h.internal b f hf
    exact ⟨base, sub _ _ hb, hp⟩
  · obtain ⟨a, ha, ho⟩ := h.external b ef hf
    exact ⟨a, sub _ _ ha, ho⟩

/-! ## Program counters -/

structure PcRel (A : Place) (ge : Genv Asm.Fundef) (rs : Regset) (s : MState) : Prop where
  internal : ∀ b o f, rs .PC = .Vptr b o → ge.find_funct_ptr b = some (.Internal f) → o.toNat < f.fn_code.length →
    ∃ base, A b = some base ∧ s.pc = base + BitVec.ofNat 32 (byteOffset f.fn_code o.toNat)
  external : ∀ b ef, rs .PC = .Vptr b 0 → ge.find_funct_ptr b = some (.External ef) → A b = some s.pc
  /-- Outside the program, at an address that is a number for it. -/
  outside : ∀ n, rs .PC = .Vint n → s.pc = n

/-- Control at instruction `i` of the function `f` in block `b`. -/
structure Here [Caller] (A : Place) (fixed : Address → Prop) (address : Ident → Option Address) (library : Address → Option ExternalFunction)
    (ge : Genv Asm.Fundef) (f : Function) (b : Block) (o : Int32) (base : Address) (i : Instruction) (rs : Regset) (s : MState) : Prop where
  world : World A fixed address library ge s.mem
  pc : rs .PC = .Vptr b o
  func : ge.find_funct_ptr b = some (.Internal f)
  instr : f.fn_code[o.toNat]? = some i
  place : A b = some base
  placed : Placed fixed address library s.mem f base
  next : s.pc = base + BitVec.ofNat 32 (byteOffset f.fn_code o.toNat)

theorem Placed.sizes (h : Placed fixed address library mem f base) :
    f.fn_code.length < 2 ^ 32 ∧ 4 * codeWords f.fn_code < 2 ^ 32 := by
  have := h.small
  simpa only [A32.small, Bool.and_eq_true, decide_eq_true_eq] using this

theorem Here.lt (h : Here A fixed address library ge f b o base i rs s) : o.toNat < f.fn_code.length :=
  (List.getElem?_eq_some_iff.mp h.instr).1

theorem Here.succ (h : Here A fixed address library ge f b o base i rs s) : (o + 1).toNat = o.toNat + 1 := by
  have := h.lt
  have := h.placed.sizes
  change (o + 1#32).toNat = _
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- The environment of the instructions of a function. -/
def env (address : Ident → Option Address) (f : Function) (base : Address) : Env :=
  ⟨fun l => (labelWords l f.fn_code).map (wordAt base), address⟩

theorem Here.widen {fixed' : Address → Prop} (h : Here A fixed address library ge f b o base i rs s) (sub : ∀ x, fixed x → fixed' x) :
    Here A fixed' address library ge f b o base i rs s :=
  ⟨h.world.widen sub, h.pc, h.func, h.instr, h.place, h.placed.widen sub, h.next⟩

/-- The words of the instruction are code. -/
theorem Here.text (h : Here A fixed address library ge f b o base i rs s) {k : Nat} (lt : k < 4 * words i) : fixed (s.pc + BitVec.ofNat 32 k) := by
  have := byteOffset_succ h.instr
  have := byteOffset_le f.fn_code (o.toNat + 1)
  rw [h.next, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h.placed.fixed _ (by omega)

theorem Here.lower (h : Here A fixed address library ge f b o base i rs s) :
    ∃ l, lower (env address f base) s.pc i = some l ∧ l.length = words i ∧ Holds s.mem s.pc l := by
  obtain ⟨out, hl, hh⟩ := h.placed.code
  rw [h.next]
  exact hh.at hl h.instr

theorem Here.pc_mod (h : Here A fixed address library ge f b o base i rs s) (k : Nat) :
    (s.pc + BitVec.ofNat 32 (4 * k)).toNat % 4 = 0 := by
  rw [h.next]
  have := h.placed.aligned
  simp only [byteOffset, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- Control passes to the next instruction. -/
theorem Here.step (h : Here A fixed address library ge f b o base i rs s) (hpc : rs' .PC = Val.offset_ptr (rs .PC) 1)
    (hs : s'.pc = s.pc + BitVec.ofNat 32 (4 * words i)) : PcRel A ge rs' s' := by
  rw [h.pc] at hpc
  refine ⟨?_, ?_, ?_⟩
  · intro b' o' f' hpc' hf' _
    cases hpc.symm.trans hpc'
    cases h.func.symm.trans hf'
    refine ⟨base, h.place, ?_⟩
    rw [show (I32.add o 1).toNat = o.toNat + 1 from h.succ, byteOffset_succ h.instr, BitVec.ofNat_add, ← BitVec.add_assoc, ← h.next, hs]
  · intro b' ef hpc' hf'
    obtain ⟨rfl, -⟩ := Val.Vptr.inj (hpc.symm.trans hpc')
    cases h.func.symm.trans hf'
  · intro n hpc'
    cases hpc.symm.trans hpc'

/-- The address after a call is what the call saves. -/
theorem Here.link (h : Here A fixed address library ge f b o base i rs s) (hc : Expanded.calls i = true) :
    Rep A (Expanded.linkAddress f (rs .PC)) (s.pc + 4) := by
  rw [h.pc]
  refine ⟨base, h.place, ?_⟩
  change s.pc + 4 = base + (if A32.small f.fn_code then _ else _)
  rw [if_pos h.placed.small, byteOffset_succ h.instr, call_words hc, BitVec.ofNat_add, ← BitVec.add_assoc, ← h.next]
  rfl

/-- Entering a function, or returning to one. -/
theorem World.enter (h : World A fixed address library ge mem) (hv : Rep A v w) (hpc : rs' .PC = Expanded.arrive ge v)
    (hs : s'.pc = w) : PcRel A ge rs' s' := by
  subst hs
  cases v with
  | Vptr b o =>
    obtain ⟨a, ha, hs⟩ := hv
    simp only [Expanded.arrive] at hpc
    split at hpc
    · rename_i f hf
      refine ⟨?_, ?_, ?_⟩
      · intro b' o' f' hpc' hf' lt
        cases hpc.symm.trans hpc'
        cases hf.symm.trans hf'
        obtain ⟨base, hb, placed⟩ := h.internal _ _ hf
        cases ha.symm.trans hb
        refine ⟨a, ha, ?_⟩
        rw [hs]
        change (if A32.small f.fn_code then _ else o).toNat < _ at lt
        change _ = a + BitVec.ofNat 32 (byteOffset f.fn_code (if A32.small f.fn_code then _ else o).toNat)
        rw [if_pos placed.small] at lt ⊢
        have le : position f.fn_code o.toNat ≤ f.fn_code.length := by
          unfold position
          cases e : (List.range f.fn_code.length).find? _ with
          | none => exact Nat.le_refl _
          | some n => exact Nat.le_of_lt (List.mem_range.mp (List.mem_of_find?_eq_some e))
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt le placed.sizes.1)] at lt ⊢
        rw [position_offset lt, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      · intro b' ef hpc' hf'
        obtain ⟨rfl, -⟩ := Val.Vptr.inj (hpc.symm.trans hpc')
        cases hf.symm.trans hf'
      · intro n hpc'
        cases hpc.symm.trans hpc'
    · rename_i no
      refine ⟨?_, ?_, ?_⟩
      · intro b' o' f' hpc' hf'
        cases hpc.symm.trans hpc'
        exact absurd hf' (no _)
      · intro b' ef hpc' hf'
        cases hpc.symm.trans hpc'
        rw [hs, ha]
        exact congrArg some (BitVec.add_zero a).symm
      · intro n hpc'
        cases hpc.symm.trans hpc'
  | Vint n =>
    refine ⟨fun _ _ _ h => ?_, fun _ _ h => ?_, fun _ h => ?_⟩ <;> cases hpc.symm.trans h
    exact hv
  | _ => refine ⟨fun _ _ _ h => ?_, fun _ _ h => ?_, fun _ h => ?_⟩ <;> cases hpc.symm.trans h

end LCC.ARM.A32
