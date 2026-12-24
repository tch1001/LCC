/-
  Final states of programs that call `malloc`: the stack is the first block
  after the globals, but not the last block of the memory.
-/
import LCC.X86.AsmexpandProof.Machine

namespace LCC.AsmexpandProof
open Asm

/-- Return to the outer sentinel, with the stack pointer at the top of the
    block `stk`. -/
def exitAt (stk : Block) : Asm.State → Option Int32
  | s@(.State rs _) =>
    match rs (.IR .RSP) with
    | .Vptr b ofs => if b = stk ∧ ofs = POfs.repr stackSize then result s else none
    | _ => none

theorem exitAt_iff {stk : Block} {rs : regset} {m : Mem} {n : Int32} : exitAt stk (.State rs m) = some n ↔
    rs .PC = Vnullptr ∧ rs (.IR .RAX) = .Vint n ∧ rs (.IR .RSP) = .Vptr stk (POfs.repr stackSize) := by
  constructor
  · intro h
    simp only [exitAt] at h
    split at h
    · next b o hb =>
      split at h
      · next hc =>
        obtain ⟨rfl,rfl⟩ := hc
        cases result_sound h with
        | final_state_intro _ _ _ hp hr => exact ⟨hp,hr,hb⟩
      · cases h
    · cases h
  · rintro ⟨hp,hr,hb⟩
    simp only [exitAt, hb, and_self, if_true, result, hp, hr]

/-- Final states of the closed semantics are of this form. -/
theorem exitResult_at {s : Asm.State} {n : Int32} (h : exitResult s = some n) : ∃ b, exitAt b s = some n := by
  cases s with
  | State rs m =>
  simp only [exitResult] at h
  split at h
  · next b o hb =>
    split at h
    · next hc =>
      cases result_sound h with
      | final_state_intro _ _ _ hp hr => exact ⟨b,exitAt_iff.mpr ⟨hp,hr,by rw [hb, hc.2]⟩⟩
    · cases h
  · cases h

/-- The block that `start` allocates. -/
theorem start_block {p : Asm.program} {rs : regset} {m : Mem} (h : start p = some (.State rs m)) :
    rs (.IR .RSP) = .Vptr (Genv.globalenv p).genv_next (POfs.repr (stackSize - 8)) := by
  unfold start at h
  obtain ⟨m₀,h0,h⟩ := Option.bind_eq_some_iff.mp h
  cases ha : Mem.alloc m₀ 0 stackSize with
  | mk m₁ b =>
  rw [ha] at h
  obtain ⟨m₂,_,h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  rw [Genv.init_mem_genv_next p h0, ← Mem.alloc_result _ _ _ _ _ ha]
  exact Pregmap.gss ..

end LCC.AsmexpandProof
