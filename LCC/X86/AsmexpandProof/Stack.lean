/-
  Allocation and permission invariants for every expanded instruction.
  This connects the stack identity check at exit to the initial allocation.
-/
import LCC.X86.AsmexpandProof.Machine

namespace LCC.AsmexpandProof

open Asm

/-- A complete allocation and permission map, excluding memory contents. -/
def footprint (m : Mem) := (m.nextblock, m.mem_access)

private theorem storev_footprint {ch : MemoryChunk} {m m' : Mem} {v p : Val}
    (h : Mem.storev ch m p v = some m') : footprint m' = footprint m := by
  cases p <;> try contradiction
  have hs := Mem.storev_store _ _ _ _ _ _ h
  exact Prod.ext (Mem.nextblock_store _ _ _ _ _ _ hs) (Mem.store_access _ _ _ _ _ _ hs)

private theorem moves_footprint {w n : Nat} {m m' : Mem} {s d s' d' : Val}
    (h : moves w n s d m = some (s', d', m')) : footprint m' = footprint m := by
  induction n generalizing m s d with
  | zero => cases h; rfl
  | succ n ih =>
    cases s <;> try contradiction
    cases d <;> try contradiction
    rw [moves] at h
    split at h <;> try contradiction
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, _, _, hs, ht⟩ := h
    exact (ih ht).trans (Prod.ext (Mem.nextblock_storebytes _ _ _ _ _ hs)
      (Mem.storebytes_access _ _ _ _ _ hs))

private theorem string_footprint {w n : Nat} {rep : Bool} {m m' : Mem} {rs rs' : regset}
    (h : stringMove rs m w n rep = .Next rs' m') : footprint m' = footprint m := by
  unfold stringMove at h
  split at h <;> try contradiction
  cases h
  exact moves_footprint (by assumption)

private theorem goto_footprint {f : Asm.Function} {l : label} {rs rs' : regset} {m m' : Mem}
    (h : goto_label f l rs m = .Next rs' m') : footprint m' = footprint m := by
  unfold goto_label at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  cases h
  rfl

private theorem load_footprint {ge : genv} {ch : MemoryChunk} {a : addrmode} {r : preg}
    {rs rs' : regset} {m m' : Mem}
    (h : exec_load ge ch m a rs r = .Next rs' m') : footprint m' = footprint m := by
  unfold exec_load at h
  split at h <;> try contradiction
  cases h
  rfl

private theorem store_footprint {ge : genv} {ch : MemoryChunk} {a : addrmode} {r : preg}
    {dl : List preg} {rs rs' : regset} {m m' : Mem}
    (h : exec_store ge ch m a rs r dl = .Next rs' m') : footprint m' = footprint m := by
  unfold exec_store at h
  split at h <;> try contradiction
  cases h
  exact storev_footprint (by assumption)

private theorem push_footprint {dst : Val} {rs rs' : regset} {m m' : Mem}
    (h : pushReturn dst rs m = .Next rs' m') : footprint m' = footprint m := by
  simp only [pushReturn] at h
  split at h <;> try contradiction
  cases h
  exact storev_footprint (by assumption)

private theorem next_footprint {rs rs' : regset} {m m' : Mem}
    (h : Outcome.Next rs m = .Next rs' m') : footprint m' = footprint m := by cases h; rfl

private theorem stuck_footprint {rs' : regset} {m m' : Mem}
    (h : Outcome.Stuck = .Next rs' m') : footprint m' = footprint m := by contradiction

theorem exec_footprint {ge : genv} {f : Asm.Function} {i : Instruction}
    {rs rs' : regset} {m m' : Mem}
    (h : exec ge f i rs m = .Next rs' m') : footprint m' = footprint m := by
  cases i <;> first | exact next_footprint h | exact stuck_footprint h | skip
  all_goals first
    | exact load_footprint h
    | exact store_footprint h
    | exact push_footprint h
    | exact string_footprint h
    | exact goto_footprint h
    | skip
  all_goals conv at h => lhs; whnf
  all_goals split at h <;> try contradiction
  all_goals first
    | exact string_footprint h
    | exact goto_footprint h
    | exact next_footprint h
    | skip
  all_goals split at h <;> try contradiction
  all_goals first | exact goto_footprint h | exact next_footprint h

/-- Every internal step preserves both allocated blocks and all permissions,
    including both maximal and current permissions at every byte. -/
theorem step_footprint {ge : genv} {rs rs' : regset} {m m' : Mem} {t : Trace}
    (h : Step ge (.State rs m) t (.State rs' m')) : footprint m' = footprint m := by
  obtain ⟨_, _, _, _, _, _, _, _, _, he, heq⟩ := tick_internal h.2
  cases heq
  exact exec_footprint he

theorem star_footprint {ge : genv} {rs rs' : regset} {m m' : Mem} {t : Trace}
    (h : Smallstep.Star Step ge (.State rs m) t (.State rs' m')) : footprint m' = footprint m := by
  generalize ha : Asm.State.State rs m = a at h
  generalize hb : Asm.State.State rs' m' = b at h
  induction h generalizing rs m with
  | refl => cases ha.trans hb.symm; rfl
  | @step _ x _ _ _ _ h _ _ ih =>
    subst_vars
    cases x
    exact (ih rfl rfl).trans (step_footprint h)

/-- The high stack slot selected at startup belongs to the very same
    allocated block throughout a finite path. No execution can deallocate
    any part of this block or make it read-only. -/
theorem stack_invariant {p : Asm.program} {rs rs' : regset} {m m' : Mem} {t : Trace}
    (hstart : start p = some (.State rs m))
    (hpath : (semantics p).Star (.State rs m) t (.State rs' m')) :
    ∃ b, rs (.IR .RSP) = .Vptr b (POfs.repr (stackSize - 8)) ∧
      b.succ = m'.nextblock ∧
      ∀ o k perm, Mem.perm m' b o k perm ↔ 0 ≤ o ∧ o < stackSize := by
  cases hm : Genv.init_mem p with
  | none => simp [start, hm] at hstart
  | some m₀ =>
    rcases ha : Mem.alloc m₀ 0 stackSize with ⟨am, b⟩
    simp only [start, hm, ha, Option.bind_eq_bind, Option.bind_some] at hstart
    cases hs : Mem.storev Mptr am (.Vptr b (POfs.repr (stackSize - 8))) Vnullptr with
    | none => simp [hs] at hstart
    | some m₁ =>
      simp [hs] at hstart
      obtain ⟨rfl, rfl⟩ := hstart
      have hp := (star_footprint hpath).trans (storev_footprint hs)
      have hn : m'.nextblock = am.nextblock := congrArg Prod.fst hp
      have hac : m'.mem_access = am.mem_access := congrArg Prod.snd hp
      refine ⟨b, rfl, ?_, ?_⟩
      · rw [hn, Mem.nextblock_alloc _ _ _ _ _ ha, Mem.alloc_result _ _ _ _ _ ha]
      · intro o k perm
        unfold Mem.perm
        rw [hac]
        exact ⟨Mem.perm_alloc_3 _ _ _ _ _ ha o k perm,
          fun ho => Mem.perm_implies _ _ _ _ _ _ (Mem.perm_alloc_2 _ _ _ _ _ ha o k ho)
            (.perm_F_any _)⟩

/-- An expanded execution certified as final must have restored the
    original stack block, even when other memory blocks are accessible. -/
theorem balanced_exit {p : Asm.program} {rs rs' : regset} {m m' : Mem} {t : Trace} {r : Int32}
    (hs : start p = some (.State rs m))
    (hp : (semantics p).Star (.State rs m) t (.State rs' m'))
    (hf : exitResult (.State rs' m') = some r) :
    ∃ b, rs (.IR .RSP) = .Vptr b (POfs.repr (stackSize - 8)) ∧
      rs' (.IR .RSP) = .Vptr b (POfs.repr stackSize) := by
  obtain ⟨b, hsp, hn, _⟩ := stack_invariant hs hp
  simp only [exitResult] at hf
  split at hf <;> try contradiction
  rename_i b' o hsp'
  split at hf <;> try contradiction
  rename_i he
  have heq : b' = b := by
    have h := congrArg Pos.toNat (he.1.trans hn.symm)
    simp only [Pos.toNat_succ, Nat.add_right_cancel_iff] at h
    exact Pos.toNat_injective _ _ h
  exact ⟨b, hsp, by rw [hsp', heq, he.2]⟩

end LCC.AsmexpandProof
