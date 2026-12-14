/- Checked projected execution of a linked AMD64 integer leaf, including
   the stack write and RET through the incoming caller's return slot. -/
import LCC.X86.Binary.Loop.Run

namespace LCC.Binary.Loop

/-- Prologue effects on volatile registers. The frame model projects away
    flags, so the body result must hold for *every* post-prologue flag vector. -/
def bodyBank (sp : Nat) (regs : Reg → LCC.Int64) (flags : Machine.Flags) : Bank :=
  ⟨fun r => some (if r = .ax then BitVec.ofNat 64 (sp+8) else regs r),
    fun f => some (flags f)⟩

/-- A finite projected machine execution. `Path` uses PCs relative to base
    and fetches every instruction from the post-store memory. The stack
    pointer stays at sp-8 throughout the register-only part. -/
def Returned (m : Machine.Mem) (base size sp ra : Nat)
    (regs : Reg → LCC.Int64) (flags : Machine.Flags)
    (pcs : List Nat) (n : LCC.Int32) : Prop :=
  let scratch := Machine.store m (sp-8) (sp+8)
  Machine.step ⟨base,sp,(regs .ax).toNat,m⟩ =
    some ⟨base+4,sp-8,(regs .ax).toNat,m⟩ ∧
  Machine.step ⟨base+4,sp-8,(regs .ax).toNat,m⟩ =
    some ⟨base+9,sp-8,sp+8,m⟩ ∧
  Machine.step ⟨base+9,sp-8,sp+8,m⟩ =
    some ⟨base+13,sp-8,sp+8,scratch⟩ ∧
  ∃ body t x,
    Path scratch base size ⟨13,bodyBank sp regs flags⟩ body t ∧
    pcs = 0 :: 4 :: 9 :: (body ++ [t.pc,t.pc+4]) ∧ t.pc+5 = size ∧
    Machine.Holds scratch (base+t.pc) epilogue ∧
    t.bank.regs .ax = some x ∧ x.setWidth 32 = n ∧
    Machine.step ⟨base+t.pc,sp-8,x.toNat,scratch⟩ =
      some ⟨base+t.pc+4,sp,x.toNat,scratch⟩ ∧
    Machine.step ⟨base+t.pc+4,sp,x.toNat,scratch⟩ =
      some ⟨ra,sp+8,x.toNat,scratch⟩

/-- Independent of the PIE load bias, caller return address, unrelated
    memory, incoming volatile register contents and flag values. -/
def Returns (exe : ByteArray) (s : Elf.Symbol) (pcs : List Nat) (n : LCC.Int32) : Prop :=
  ∀ bias sp ra m, Machine.Entry exe s bias sp ra m →
    ∀ regs flags, Returned m (bias+s.addr) s.size sp ra regs flags pcs n

/-- All decoded instructions, including the frame and RET, count against
    fuel. The supplied image provides bytes only, never an expected result. -/
def execute (fuel : Nat) (exe : ByteArray) (s : Elf.Symbol) :
    Option (List Nat × LCC.Int32) :=
  let text := s.bytes exe
  if text.take prologue.length = prologue then
    (run text (fuel-3) ⟨13,unknown⟩).map fun p => (0::4::9::p.1,p.2)
  else none

private theorem entered {m base sp a bytes}
    (hm : Machine.Holds m base bytes)
    (head : bytes.take prologue.length = prologue)
    (lo : 8 ≤ sp) (hi : sp+8 < 2^64) :
    Machine.step ⟨base,sp,a,m⟩ = some ⟨base+4,sp-8,a,m⟩ ∧
    Machine.step ⟨base+4,sp-8,a,m⟩ = some ⟨base+9,sp-8,sp+8,m⟩ ∧
    Machine.step ⟨base+9,sp-8,sp+8,m⟩ =
      some ⟨base+13,sp-8,sp+8,Machine.store m (sp-8) (sp+8)⟩ := by
  have hpre : Machine.Holds m base (prologue ++ bytes.drop prologue.length) := by
    have hb := List.take_append_drop prologue.length bytes
    rw [head] at hb
    rw [hb]
    exact hm
  obtain ⟨subLea,store⟩ := hpre.split.1.split
  obtain ⟨sub,lea⟩ := subLea.split
  have hl := Machine.lea_rax (sp := sp-8) (a := a) lea (by omega)
  rw [show sp-8+16 = sp+8 by omega] at hl
  exact ⟨Machine.sub_rsp sub lo (by omega),hl,Machine.store_rax store⟩

theorem execute_sound {fuel exe s pcs n} (h : execute fuel exe s = some (pcs,n)) :
    Returns exe s pcs n := by
  unfold execute at h
  dsimp only at h
  split at h
  next head =>
    obtain ⟨⟨ps,k⟩,hr,he⟩ := Option.map_eq_some_iff.mp h
    cases he
    intro bias sp ra m entry regs flags
    have lo := entry.scratch
    have hi := entry.stackRange
    have code := entry.holds
    obtain ⟨sub,lea,store⟩ := entered (a := (regs .ax).toNat) code head lo hi
    refine ⟨sub,lea,store,?_⟩
    let scratch := Machine.store m (sp-8) (sp+8)
    have sep := entry.separate
    have loaded : Machine.Holds scratch (bias+s.addr) (s.bytes exe) := by
      apply code.disjoint
      simp only [Elf.Symbol.bytes, slice_length]
      unfold Apart at *
      omega
    unfold Machine.Holds at loaded
    rw [show (s.bytes exe).length = s.size from slice_length ..] at loaded
    obtain ⟨body,t,x,hp,rfl,_,last,ht,hx,hv⟩ :=
      run_sound loaded hr (unknown_refines (bodyBank sp regs flags))
    have slot : Machine.Holds scratch sp (digits 8 ra) :=
      entry.returnSlot.disjoint (.inl (by omega))
    have add := Machine.add_rsp (sp := sp-8) (a := x.toNat) last.split.1 (by omega)
    rw [show sp-8+8 = sp by omega] at add
    exact ⟨body,t,x,hp,rfl,ht,last,hx,hv,add,Machine.ret last.split.2 slot hi entry.address⟩
  next => contradiction

/-- Bind the execution to a mapped public main in the validated object
    and image. Neither a compiler-success assumption nor an assembler or
    linker correctness assumption is needed. -/
def evaluate (fuel : Nat) (name : Ident → String) (p : Asm.program) (obj exe : ByteArray) :
    Option (List Nat × LCC.Int32) :=
  if validate name p obj exe then
    match locate ⟨name,p,obj,exe⟩ p.prog_main with
    | some s => execute fuel exe s.val.exe
    | none => none
  else none

theorem evaluate_sound {fuel name p obj exe pcs n}
    (h : evaluate fuel name p obj exe = some (pcs,n)) :
    Valid name p obj exe ∧ ∃ s, Located ⟨name,p,obj,exe⟩ p.prog_main s ∧
      Returns exe s.exe pcs n := by
  unfold evaluate at h
  split at h
  next ok =>
    split at h
    next s _ => exact ⟨validate_sound ok,s.val,s.property,execute_sound h⟩
    next => contradiction
  next => contradiction

end LCC.Binary.Loop
