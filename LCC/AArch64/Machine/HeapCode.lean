/-
  Machine code for `malloc` and `free`.

  Blocks lie one after the other in an arena of fixed size, whose first cell
  holds the number of bytes in use. `malloc` takes the next bytes, `free`
  does nothing. If the rest of the arena is too small, `malloc` writes to
  address 0. The process ends there with a fault: for CompCert `malloc`
  always succeeds, so there is no result that would tell the program.
-/
import LCC.AArch64.Machine.Stubs

namespace LCC.AArch64.Machine
open Asm Smallstep

/-- The address and the size of the arena. -/
def heapBase : Nat := 2 ^ 36
def heapSize : Nat := 2 ^ 30
def arena : Address := BitVec.ofNat 64 heapBase

theorem arena_toNat : arena.toNat = 2 ^ 36 := by decide

/-- What a request of `n` bytes takes: a header, the bytes, and what is
    missing to a multiple of 16. -/
def taken (n : Nat) : Nat := (n + 31) / 16 * 16

/-- The size comes in X0. X1 is the arena, X2 the number of bytes in use, X3
    this number after the call, and X4 the address of the cell, or 0. -/
def mallocCount : List Inst :=
  [.moveWide true .movz 2 16 1, .memImm .ldrx 0 1 2, .addImm true false false false 31 0 3,
    .logicReg true .orr 1 false 3 4 31 3, .addReg true false false 0 3 4 2 3, .logicReg true .orr 0 false 3 0 0 4,
    .logicReg true .orr 1 false 4 30 31 4]

def mallocTest : List Inst := [.addImm true true true false 0 4 31, .select true false 31 0 1 4]

def mallocBefore : List Inst := mallocCount ++ mallocTest

def mallocStore : Inst := .memImm .strx 0 4 3

def mallocAfter : List Inst :=
  [mallocStore, .addReg true false false 0 2 0 1 0, .addImm true false false false 16 0 0, .jump .ret 30]

def mallocCode : List Word := (mallocBefore ++ mallocAfter).map (·.encode)
def freeCode : List Word := [(Inst.jump .ret 30).encode]

variable {zones : Zones} {s s' s₁ : MState} {a : Address}

/-- The number of bytes in use. -/
def cellOf (mem : Memory) : BitVec 64 := BitVec.ofNat 64 (readBytes mem arena 8)

/-- The number after a request. -/
def grown (used n : BitVec 64) : BitVec 64 := used + (n + 31) >>> 4 <<< 4

theorem zero_flag (w : BitVec 64) : holds 0 (addSub true true w (BitVec.setWidth 64 0#12 <<< 0)).2 = (w == 0) := by
  have zero : ∀ f : Flags, holds 0 f = f.z := fun f => by cases f; rfl
  rw [zero]
  change (w + 0xffffffffffffffff#64 + 1#64 == 0#64) = _
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  constructor <;> intro h <;> bv_omega

/-- One piece of straight code after another. -/
theorem Runs.append {l l' : List Inst} {s s₁ s' : MState} (h : Runs zones l s s₁) (pc : s₁.pc = s.pc + BitVec.ofNat 64 (4 * l.length))
    (h' : Runs zones l' s₁ s') : Runs zones (l ++ l') s s' := by
  induction h with
  | last h safe => exact .cons h safe pc h'
  | @cons x l s s₁ _ h safe hpc _ ih =>
    refine .cons h safe hpc (ih ?_ h')
    rw [pc, hpc, BitVec.add_assoc, List.length_cons, Nat.mul_add, Nat.add_comm, BitVec.ofNat_add]
    rfl

theorem choose_cell (s : MState) (base : s.x 1 = arena) :
    ∃ s', Runs zones mallocTest s s' ∧ s'.x = upd s.x 4 (if s.x 4 = 0 then arena else 0) ∧
      s'.d = s.d ∧ s'.sp = s.sp ∧ s'.pc = s.pc + 8 ∧ s'.mem = s.mem := by
  have first : exec (.addImm true true true false 0 4 31) s =
      some { s with flags := (addSub true true (s.x 4) (BitVec.setWidth 64 0#12 <<< 0)).2, pc := s.pc + 4 } := by
    simp only [exec, MState.rsp, MState.setR, MState.next, show ¬ (4 : Reg) = 31 by decide, if_true, if_false, Bool.false_eq_true]
    rfl
  have second : exec (.select true false 31 0 1 4)
      { s with flags := (addSub true true (s.x 4) (BitVec.setWidth 64 0#12 <<< 0)).2, pc := s.pc + 4 } =
      some { s with
        x := upd s.x 4 (if holds 0 (addSub true true (s.x 4) (BitVec.setWidth 64 0#12 <<< 0)).2 = true then s.x 1 else 0)
        flags := (addSub true true (s.x 4) (BitVec.setWidth 64 0#12 <<< 0)).2
        pc := s.pc + 4 + 4 } := by
    simp only [exec, MState.r, MState.setR, MState.next, show ¬ (1 : Reg) = 31 by decide, show ¬ (4 : Reg) = 31 by decide,
      if_true, if_false, Bool.false_eq_true]
  rw [zero_flag, base] at second
  refine ⟨_, .cons first (.quiet rfl) rfl (.last second (.quiet rfl)), ?_, rfl, rfl, ?_, rfl⟩
  · simp only [beq_iff_eq]
  · dsimp only
    rw [BitVec.add_assoc]
    rfl

/-- X3, as it is computed. -/
def countOf (mem : Memory) (n : BitVec 64) : BitVec 64 :=
  (addSub true false (BitVec.ofNat 64 (readBytes mem (arena + 0) 8))
    (logic .orr 0#64 (shiftConst 1 4 (addSub true false n (BitVec.setWidth 64 31#12 <<< 0)).1) <<< 4)).1

theorem count_value (mem : Memory) (n : BitVec 64) : countOf mem n = grown (cellOf mem) n := by
  rw [countOf, show arena + 0 = arena from BitVec.add_zero _, addSub_value, addSub_value]
  change cellOf mem + (0#64 ||| (n + 31) >>> 4) <<< 4 = _
  rw [BitVec.zero_or]
  rfl

theorem test_value (n k : BitVec 64) : logic .orr 0#64 (shiftConst 1 30 (logic .orr n (shiftConst 0 0 k))) = (n ||| k) >>> 30 := by
  change 0#64 ||| (n ||| k <<< 0) >>> 30 = _
  rw [BitVec.zero_or, BitVec.shiftLeft_zero]

theorem count_runs (s : MState) (cell : ∀ k < 8, zones.readable (arena + BitVec.ofNat 64 k)) :
    ∃ s₁, Runs zones mallocCount s s₁ ∧ Same s s₁ ∧ s₁.pc = s.pc + BitVec.ofNat 64 28 ∧ s₁.mem = s.mem ∧
      s₁.x 1 = arena ∧ s₁.x 2 = cellOf s.mem ∧ s₁.x 3 = grown (cellOf s.mem) (s.x 0) ∧
      s₁.x 4 = (s.x 0 ||| grown (cellOf s.mem) (s.x 0)) >>> 30 ∧ s₁.x 30 = s.x 30 := by
  refine ⟨_, .cons rfl (.quiet rfl) rfl (.cons rfl (.load (addr := arena + 0) rfl rfl fun k hk => ?_) rfl
    (.cons rfl (.quiet rfl) rfl (.cons rfl (.quiet rfl) rfl (.cons rfl (.quiet rfl) rfl (.cons rfl (.quiet rfl) rfl
    (.last rfl (.quiet rfl))))))), ⟨?_, rfl, rfl⟩, ?_, rfl, rfl, ?_, ?_, ?_, rfl⟩
  · rw [show arena + 0 = arena from BitVec.add_zero _]
    exact cell k hk
  · intro r hr
    change upd (upd (upd (upd (upd (upd (upd s.x 1 _) 2 _) 3 _) 3 _) 3 _) 4 _) 4 _ r = _
    repeat rw [upd_used hr rfl]
  · change s.pc + 4 + 4 + 4 + 4 + 4 + 4 + 4 = _
    simp only [BitVec.add_assoc]
    rfl
  · change BitVec.ofNat 64 (readBytes s.mem (arena + 0) 8) = _
    rw [show arena + 0 = arena from BitVec.add_zero _]
    rfl
  · change countOf s.mem (s.x 0) = _
    exact count_value _ _
  · change logic .orr 0#64 (shiftConst 1 30 (logic .orr (s.x 0) (shiftConst 0 0 (countOf s.mem (s.x 0))))) = _
    rw [test_value, count_value]

theorem malloc_before (s : MState) (cell : ∀ k < 8, zones.readable (arena + BitVec.ofNat 64 k)) :
    ∃ s', Runs zones mallocBefore s s' ∧ Same s s' ∧ s'.pc = s.pc + BitVec.ofNat 64 36 ∧ s'.mem = s.mem ∧
      s'.x 1 = arena ∧ s'.x 2 = cellOf s.mem ∧ s'.x 3 = grown (cellOf s.mem) (s.x 0) ∧
      s'.x 4 = (if (s.x 0 ||| grown (cellOf s.mem) (s.x 0)) >>> 30 = 0 then arena else 0) ∧ s'.x 30 = s.x 30 := by
  obtain ⟨s₁, run, same, pc, mem, x₁, x₂, x₃, x₄, x₃₀⟩ := count_runs s cell
  obtain ⟨s₂, run', x, d, sp, pc', mem'⟩ := choose_cell (zones := zones) s₁ x₁
  have other : ∀ r, r ≠ 4 → s₂.x r = s₁.x r := fun r ne => by rw [x, upd_other _ _ ne]
  have len : 4 * mallocCount.length = 28 := rfl
  refine ⟨s₂, run.append (by rw [len]; exact pc) run', same.trans ⟨fun r hr => other r ?_, d, sp⟩, ?_, mem'.trans mem, (other _ (by decide)).trans x₁,
    (other _ (by decide)).trans x₂, (other _ (by decide)).trans x₃, ?_, (other _ (by decide)).trans x₃₀⟩
  · rintro rfl
    contradiction
  · rw [pc', pc, BitVec.add_assoc]
    rfl
  · rw [x, upd_same, x₄]

theorem taken_mod (n : Nat) : taken n % 16 = 0 := by unfold taken; omega
theorem le_taken (n : Nat) : n + 16 ≤ taken n := by unfold taken; omega

/-- The test in the code. -/
theorem grown_ok {used n : BitVec 64} (small : used.toNat < 2 ^ 30) :
    if used.toNat + taken n.toNat < 2 ^ 30 then (n ||| grown used n) >>> 30 = 0 ∧ (grown used n).toNat = used.toNat + taken n.toNat
    else (n ||| grown used n) >>> 30 ≠ 0 := by
  have test : (n ||| grown used n) >>> 30 = 0 ↔ n.toNat < 2 ^ 30 ∧ (grown used n).toNat < 2 ^ 30 := by
    rw [← BitVec.toNat_inj, BitVec.toNat_ushiftRight, BitVec.toNat_or, Nat.shiftRight_eq_div_pow]
    change _ / 2 ^ 30 = 0 ↔ _
    rw [Nat.div_eq_zero_iff_lt (by decide)]
    exact ⟨fun h => ⟨Nat.lt_of_le_of_lt Nat.left_le_or h, Nat.lt_of_le_of_lt Nat.right_le_or h⟩, fun h => Nat.or_lt_two_pow h.1 h.2⟩
  have value : n.toNat < 2 ^ 30 → (grown used n).toNat = used.toNat + taken n.toNat := by
    intro lt
    simp only [grown, taken, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      Nat.shiftLeft_eq, show (31 : BitVec 64).toNat = 31 from rfl]
    omega
  have le := le_taken n.toNat
  split
  · rename_i lt
    have value := value (by omega)
    exact ⟨test.mpr ⟨by omega, by omega⟩, value⟩
  · rename_i lt
    intro h
    obtain ⟨h₁, h₂⟩ := test.mp h
    rw [value h₁] at h₂
    exact lt h₂

/-! ## Runs -/

/-- `malloc` has found the rest of the arena too small: the next instruction
    writes to address 0. -/
structure HeapFull (zones : Zones) (s : MState) : Prop where
  fault : ¬ Allowed zones s
  next : decode (fetch s) = some mallocStore
  null : s.x 4 = 0

theorem malloc_steps (st : Stub zones s.mem s.pc mallocCode) (cell : ∀ k < 8, zones.readable (arena + BitVec.ofNat 64 k)) :
    ∃ s', Steps zones 9 s E0 s' ∧ Same s s' ∧ s'.pc = s.pc + BitVec.ofNat 64 36 ∧ s'.mem = s.mem ∧
      s'.x 1 = arena ∧ s'.x 2 = cellOf s.mem ∧ s'.x 3 = grown (cellOf s.mem) (s.x 0) ∧
      s'.x 4 = (if (s.x 0 ||| grown (cellOf s.mem) (s.x 0)) >>> 30 = 0 then arena else 0) ∧ s'.x 30 = s.x 30 := by
  obtain ⟨s₁, run, rest⟩ := malloc_before s cell
  refine ⟨s₁, (run.steps (k := 0) st (fun i x hx => ?_) (by simp)).1, rest⟩
  rw [Nat.zero_add, mallocCode, List.getElem?_map, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hx).1, hx]
  rfl

theorem malloc_done (st : Stub zones s.mem s.pc mallocCode)
    (cell : ∀ k < 8, zones.readable (arena + BitVec.ofNat 64 k) ∧ zones.writable (arena + BitVec.ofNat 64 k))
    (fits : (s.x 0 ||| grown (cellOf s.mem) (s.x 0)) >>> 30 = 0) :
    ∃ s', Steps zones 13 s E0 s' ∧ Same s s' ∧ s'.pc = s.x 30 ∧ s'.mem = writeBytes s.mem arena 8 (grown (cellOf s.mem) (s.x 0)) ∧
      s'.x 0 = arena + cellOf s.mem + 16 := by
  obtain ⟨s₁, run, same, pc, mem, x₁, x₂, x₃, x₄, x₃₀⟩ := malloc_steps st fun k hk => (cell k hk).1
  rw [if_pos fits] at x₄
  have store : exec mallocStore s₁ = some { s₁ with mem := writeBytes s₁.mem (s₁.x 4 + 0) 8 (s₁.x 3), pc := s₁.pc + 4 } := rfl
  have after : ∃ s', Runs zones mallocAfter s₁ s' ∧ s'.x = upd (upd s₁.x 0 (addSub true false (s₁.x 1) (s₁.x 2 <<< 0)).1) 0
      (addSub true false (addSub true false (s₁.x 1) (s₁.x 2 <<< 0)).1 (BitVec.setWidth 64 16#12 <<< 0)).1 ∧ s'.d = s₁.d ∧ s'.sp = s₁.sp ∧
      s'.pc = s₁.x 30 ∧ s'.mem = writeBytes s₁.mem (s₁.x 4 + 0) 8 (s₁.x 3) := by
    refine ⟨_, .cons store (.store (addr := s₁.x 4 + 0) rfl rfl fun k hk => ?_) rfl (.cons rfl (.quiet rfl) rfl
      (.cons rfl (.quiet rfl) rfl (.last rfl (.quiet rfl)))), rfl, rfl, rfl, rfl, rfl⟩
    rw [x₄, show arena + 0 = arena from BitVec.add_zero _]
    exact (cell k hk).2
  obtain ⟨s₂, run', x, d, sp, pc', mem'⟩ := after
  have steps := (run'.steps (k := 9) (mem ▸ st) (fun i x hx => ?_) (by rw [pc])).1
  · refine ⟨s₂, run.append steps, same.trans ⟨fun r hr => ?_, d, sp⟩, pc'.trans x₃₀, ?_, ?_⟩
    · rw [x, upd_used hr rfl, upd_used hr rfl]
    · rw [mem', x₄, x₃, mem, show arena + 0 = arena from BitVec.add_zero _]
    · rw [x, upd_same, addSub_value, addSub_value, x₁, x₂, BitVec.shiftLeft_zero]
      rfl
  · rw [mallocCode, List.getElem?_map, List.getElem?_append_right (show mallocBefore.length ≤ 9 + i from Nat.le_add_right 9 i),
      show 9 + i - mallocBefore.length = i from Nat.add_sub_cancel_left 9 i, hx]
    rfl

theorem malloc_full (st : Stub zones s.mem s.pc mallocCode)
    (cell : ∀ k < 8, zones.readable (arena + BitVec.ofNat 64 k)) (null : ¬ zones.writable 0)
    (full : (s.x 0 ||| grown (cellOf s.mem) (s.x 0)) >>> 30 ≠ 0) : ∃ u, Steps zones 9 s E0 u ∧ HeapFull zones u := by
  obtain ⟨s₁, run, same, pc, mem, x₁, x₂, x₃, x₄, x₃₀⟩ := malloc_steps st cell
  rw [if_neg full] at x₄
  have word : decode (fetch s₁) = some mallocStore := by
    rw [fetch, mem, pc, st.word 9 mallocStore.encode rfl, decode_encode]
  refine ⟨s₁, run, fun allowed => null ?_, word, x₄⟩
  have := allowed.safe _ word ⟨true, s₁.x 4 + 0, 8⟩ List.mem_cons_self 0 (show 0 < 8 by decide)
  rw [x₄] at this
  exact this

theorem free_done (st : Stub zones s.mem s.pc freeCode) : Steps zones 1 s E0 { s with pc := s.x 30 } :=
  .succ (st.instruction (x := .jump .ret 30) (k := 0) rfl (by simp) rfl (.quiet rfl)) (.zero _)

/-! ## The library -/

/-- `Machine.stub` with the two functions. -/
def heapStub : ExternalFunction → List Word
  | .EF_malloc => mallocCode
  | .EF_free => freeCode
  | ef => stub ef

end LCC.AArch64.Machine
