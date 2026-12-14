/- Every successful machine receipt determines its own exact fuel threshold. -/
import LCC.X86.Binary.Loop

namespace LCC.Binary.Loop

theorem run_fuel {text fuel s pcs n} (h : run text fuel s = some (pcs,n)) (k : Nat) :
    run text k s = if pcs.length ≤ k then some (pcs,n) else none := by
  induction fuel generalizing s pcs k with
  | zero => simp [run] at h
  | succ fuel ih =>
    rw [run] at h
    split at h
    next last =>
      split at h
      · contradiction
      next =>
        obtain ⟨x,hx,he⟩ := Option.map_eq_some_iff.mp h
        cases he
        match k with
        | 0 => rfl
        | 1 => simp [run,last]
        | k+2 => simp [run,last,hx]
    next body =>
      split at h
      · contradiction
      next t ht =>
        obtain ⟨⟨ps,v⟩,hs,he⟩ := Option.map_eq_some_iff.mp h
        cases he
        cases k with
        | zero => simp [run]
        | succ k =>
          simp only [run,body,if_false,ht,ih hs k,List.length_cons,Nat.succ_le_succ_iff]
          split <;> rfl

theorem execute_fuel {fuel exe s pcs n} (h : execute fuel exe s = some (pcs,n)) (k : Nat) :
    execute k exe s = if pcs.length ≤ k then some (pcs,n) else none := by
  simp only [execute] at h ⊢
  split at h
  next head =>
    obtain ⟨⟨ps,v⟩,hr,he⟩ := Option.map_eq_some_iff.mp h
    cases he
    have positive : 0 < ps.length := by
      have hzero := run_fuel hr 0
      rw [run] at hzero
      split at hzero <;> first | contradiction | omega
    rw [if_pos head,run_fuel hr (k-3)]
    simp only [List.length_cons]
    by_cases enough : ps.length ≤ k-3
    · rw [if_pos enough,if_pos (by omega)]
      rfl
    · rw [if_neg enough,if_neg (by omega)]
      rfl
  next => contradiction

/-- The result and all relative PCs are stable with any sufficient fuel.
    Every smaller budget returns none, including when only RET is missing. -/
theorem evaluate_fuel {fuel name p obj exe pcs n}
    (h : evaluate fuel name p obj exe = some (pcs,n)) (k : Nat) :
    evaluate k name p obj exe = if pcs.length ≤ k then some (pcs,n) else none := by
  unfold evaluate at h ⊢
  split
  next valid =>
    rw [if_pos valid] at h
    split
    next s he =>
      simp only [he] at h
      exact execute_fuel h k
    next he => simp [he] at h
  next invalid => simp [invalid] at h

end LCC.Binary.Loop
