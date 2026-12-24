/-
  Memory blocks stay valid: no step of the expanded program takes a block
  away. New blocks come from external functions only.
-/
import LCC.AArch64.Expanded

namespace LCC.AArch64.Expanded
open Asm

variable {rel : Relocation} {ge : Genv} {f : Function} {i : Instruction} {rs rs' : Regset} {m m' : Mem}

theorem storev_next {chunk : MemoryChunk} {a v : Val} (h : Mem.storev chunk m a v = some m') : m'.nextblock = m.nextblock := by
  cases a <;> try contradiction
  simp only [Mem.storev] at h
  split at h <;> try contradiction
  exact Mem.nextblock_store _ _ _ _ _ _ h

theorem exec_load_next {chunk : MemoryChunk} {g : Val → Val} {a : Asm.Addressing} {r : Preg}
    (h : exec_load rel ge chunk g a r rs m = .Next rs' m') : m'.nextblock = m.nextblock := by
  unfold exec_load at h
  split at h <;> cases h
  rfl

theorem exec_store_next {chunk : MemoryChunk} {a : Asm.Addressing} {v : Val}
    (h : exec_store rel ge chunk a v rs m = .Next rs' m') : m'.nextblock = m.nextblock := by
  unfold exec_store at h
  split at h <;> cases h
  exact storev_next (by assumption)

theorem goto_next {l : Label} (h : goto_label f l rs m = .Next rs' m') : m'.nextblock = m.nextblock := by
  unfold goto_label at h
  split at h <;> cases h
  rfl

theorem branch_next {l : Label} {b : Bool} {c : Option Bool} (h : branch f l rs m b c = .Next rs' m') : m'.nextblock = m.nextblock := by
  unfold branch at h
  split at h <;> first | contradiction | exact goto_next h | (split at h <;> first | contradiction | exact goto_next h | (cases h; rfl)) | (cases h; rfl)

theorem load_next {chunk : MemoryChunk} {a : Asm.Addressing} {r : Preg}
    (h : load rel ge chunk a r rs m = .Next rs' m') : m'.nextblock = m.nextblock := by
  unfold load at h
  split at h <;> try contradiction
  dsimp only at h
  split at h <;> cases h
  rfl

theorem store_next {chunk : MemoryChunk} {a : Asm.Addressing} {r : Preg}
    (h : store rel ge chunk a r rs m = .Next rs' m') : m'.nextblock = m.nextblock := by
  unfold store at h
  split at h <;> try contradiction
  dsimp only at h
  split at h <;> cases h
  exact storev_next (by assumption)

theorem loadPair_next {a : Asm.Addressing} {r₁ r₂ : Preg}
    (h : loadPair rel ge a r₁ r₂ rs m = .Next rs' m') : m'.nextblock = m.nextblock := by
  unfold loadPair at h
  split at h <;> try contradiction
  dsimp only at h
  split at h <;> cases h
  rfl

theorem storePair_next {a : Asm.Addressing} {r₁ r₂ : Preg}
    (h : storePair rel ge a r₁ r₂ rs m = .Next rs' m') : m'.nextblock = m.nextblock := by
  unfold storePair at h
  split at h <;> try contradiction
  dsimp only at h
  split at h <;> try contradiction
  split at h <;> cases h
  rename_i h₁ _ h₂
  exact (storev_next h₂).trans (storev_next h₁)

theorem table_next {r : Ireg} {tbl : List Label} (h : exec_instr rel ge f (.Pbtbl r tbl) rs m = .Next rs' m') : m'.nextblock = m.nextblock := by
  change (match (set rs (.IR .X16) .Vundef) (.IR r) with
    | .Vint n => match list_nth_z tbl (I32.unsigned n) with
      | none => Outcome.Stuck
      | some lbl => goto_label f lbl (set rs (.IR .X16) .Vundef) m
    | _ => .Stuck) = _ at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  exact goto_next h

set_option maxRecDepth 4096 in
theorem exec_next (h : exec rel ge f i rs m = .Next rs' m') : m'.nextblock = m.nextblock := by
  cases i
  case Pbtbl => exact table_next (rel := rel) (ge := ge) h
  all_goals first
    | (cases h; rfl)
    | exact load_next h
    | exact store_next h
    | exact loadPair_next h
    | exact storePair_next h
    | exact exec_load_next h
    | exact exec_store_next h
    | exact goto_next h
    | exact branch_next h
    | contradiction
    | (rename_i sz _ _; cases sz <;> first | exact load_next h | exact exec_load_next h)
    | (rename_i sz _; cases sz <;> cases h <;> rfl)
    | (rename_i sz _ _; cases sz <;> cases h <;> rfl)
    | (rename_i sz _ _ _; cases sz <;> cases h <;> rfl)
    | (rename_i sz _ _ _ _; cases sz <;> cases h <;> rfl)
    | (rename_i a b _ _; cases a <;> cases b <;> cases h <;> rfl)
    | skip

theorem yield_next {sp : Val} (h : yield sp m = some m') : m'.nextblock = m.nextblock := by
  unfold yield at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  exact Mem.nextblock_storebytes _ _ _ _ _ h

/-- The memory of a state. -/
def memory : State → Mem
  | .State _ m => m

theorem step_valid [ExternalCalls] {abi : Archi.AbiKind} {st st' : State} {t : Trace} (h : Step abi rel ge st t st') {b : Block}
    (hb : Mem.valid_block (memory st) b) : Mem.valid_block (memory st') b := by
  cases h with
  | internal _ _ _ _ _ _ _ _ _ _ _ _ hexec =>
    simp only [Mem.valid_block, memory, exec_next hexec]
    exact hb
  | builtin _ _ _ ef _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hext _ =>
    exact (external_call_spec ef).ec_valid_block _ _ _ _ _ _ _ hext hb
  | external _ ef _ _ _ _ _ _ _ _ _ _ _ _ hstack hext _ =>
    refine (external_call_spec ef).ec_valid_block _ _ _ _ _ _ _ hext ?_
    simp only [Mem.valid_block, yield_next hstack]
    exact hb

end LCC.AArch64.Expanded
