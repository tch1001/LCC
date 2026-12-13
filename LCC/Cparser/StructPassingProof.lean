/-
  LCC — Lean C Compiler
  Size and coverage of the ABI split-argument path.
-/
import LCC.Cparser.StructPassing

namespace LCC.Cparser.StructPassing

/-- The split is a word at each four-byte boundary, truncating only the
    final word to the remaining byte count. The bound is sufficient for
    every offset, including one past the end. -/
theorem loadWordsFuel_spec (fuel : Nat) (base : C.exp) (ofs size alignment : Nat)
    (bound : size ≤ ofs + 4 * fuel) :
    loadWordsFuel fuel base ofs size alignment =
      (List.range ((size - ofs + 3) / 4)).map (fun i =>
        loadWord base (ofs + 4 * i) (min 4 (size - (ofs + 4 * i))) alignment) := by
  induction fuel generalizing ofs with
  | zero =>
    rw [show (size - ofs + 3) / 4 = 0 by omega]
    rfl
  | succ fuel ih =>
    rw [loadWordsFuel]
    split
    · rw [show (size - ofs + 3) / 4 = 0 by omega]
      rfl
    split
    · rw [show (size - ofs + 3) / 4 = 1 by omega]
      simp [List.range_succ_eq_map, Nat.min_eq_right (show size - ofs ≤ 4 by omega)]
    · rw [ih _ (by omega), show (size - ofs + 3) / 4 =
        (size - (ofs + 4) + 3) / 4 + 1 by omega, List.range_succ_eq_map]
      simp only [List.map_cons, List.map_map, Nat.mul_zero, Nat.add_zero,
        Nat.min_eq_left (show 4 ≤ size - ofs by omega), List.cons.injEq, true_and]
      apply List.map_congr_left
      intro i _
      simp only [Function.comp_apply, show ofs + 4 * i.succ = ofs + 4 + 4 * i by omega]

theorem loadWords_spec (base : C.exp) (ofs size alignment : Nat) :
    loadWords base ofs size alignment =
      (List.range ((size - ofs + 3) / 4)).map (fun i =>
        loadWord base (ofs + 4 * i) (min 4 (size - (ofs + 4 * i))) alignment) :=
  loadWordsFuel_spec _ _ _ _ _ (by omega)

theorem loadWords_length (base : C.exp) (ofs size alignment : Nat) :
    (loadWords base ofs size alignment).length = (size - ofs + 3) / 4 := by
  simp [loadWords_spec]

theorem loadWords_at (base : C.exp) (size alignment i : Nat)
    (h : i < (loadWords base 0 size alignment).length) :
    (loadWords base 0 size alignment)[i] =
      loadWord base (4 * i) (min 4 (size - 4 * i)) alignment := by
  simp [loadWords_spec, List.getElem_map, List.getElem_range]

/-- Every source byte belongs to exactly one emitted load, including the
    tail beyond 256 words for a large argument. -/
theorem loadWords_coverage (base : C.exp) (size alignment j : Nat) (hj : j < size) :
    ∃ i, i < (loadWords base 0 size alignment).length ∧
      4 * i ≤ j ∧ j < 4 * i + min 4 (size - 4 * i) ∧
      ∀ k, 4 * k ≤ j → j < 4 * k + min 4 (size - 4 * k) → k = i := by
  rw [loadWords_length]
  exact ⟨j / 4, by omega, by omega, by omega, by intro k h₁ h₂; omega⟩

/-- The call-side load count agrees with the number of parameters requested
    by the ABI classifier. -/
theorem loadWords_classified (cfg : Config) (env : Env.t) (ty : C.typ)
    (count size alignment : Nat)
    (h : classifyParam cfg env ty = .flattened count size alignment)
    (base : C.exp) : (loadWords base 0 size alignment).length = count := by
  rw [loadWords_length, Nat.sub_zero]
  unfold classifyParam at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  cases h
  rfl

end LCC.Cparser.StructPassing
