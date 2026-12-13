/- LCC — scratch-register correctness of target-specific FP lowering.
   This theorem is over the homogeneous FP Expr, before text emission. -/
import LCC.RISCV.FloatLeaf

namespace LCC.RISCV.FP

theorem canonicalPolicy (t : Model) (ns : List Target.Payload) :
    t.target.choose_nan_32 ns = Archi.default_nan_32 ∧
    t.target.choose_nan_64 ns = Archi.default_nan_64 ∧
    t.target.float_conversion_default_nan = true := by
  cases t <;> exact ⟨rfl, rfl, rfl⟩

theorem run_append (t : Model) (p : Precision) (args : Bank p) (x y : Block) (rs : Bank p) :
    run t p args (x ++ y) rs = run t p args y (run t p args x rs) := by
  induction x generalizing rs with
  | nil => rfl
  | cons i x ih => simp only [List.cons_append, run, ih]

private theorem bind_some {α β : Type} {x : Option α} {f : α → Option β} {b : β} :
    (x >>= f) = some b ↔ ∃ a, x = some a ∧ f a = some b := Option.bind_eq_some_iff

private theorem outside {j d : Index} {free : List Index} (h : j ∉ d :: free) :
    j ≠ d ∧ j ∉ free := by simpa using h

theorem lower_correct (t : Model) (p : Precision) (args rs : Bank p) {e : Expr}
    {d : Index} {free : List Index} {code : Block}
    (nd : (d :: free).Nodup) (gen : lower e d free = some code) :
    run t p args code rs d = e.eval t p args ∧
    ∀ j, j ∉ d :: free → run t p args code rs j = rs j := by
  induction e generalizing rs d free code with
  | arg i =>
    simp [lower] at gen
    subst code
    simp [run, Expr.eval, Rhs.eval]
    intro j h _
    simp [h]
  | unary op a ih =>
    simp only [lower, bind_some, pure, Option.some.injEq] at gen
    obtain ⟨x, hx, rfl⟩ := gen
    obtain ⟨val, keep⟩ := ih rs nd hx
    simp only [run_append, run, Rhs.eval, if_true, Expr.eval, val]
    refine ⟨trivial, ?_⟩
    intro j h
    simp only [if_neg (outside h).1, keep j h]
  | binary op a b ih₁ ih₂ =>
    cases free with
    | nil => simp [lower] at gen
    | cons r free =>
      simp only [lower, bind_some, pure, Option.some.injEq] at gen
      obtain ⟨x, hx, y, hy, rfl⟩ := gen
      obtain ⟨vx, keepx⟩ := ih₁ rs nd hx
      obtain ⟨vy, keepy⟩ := ih₂ (run t p args x rs) (List.nodup_cons.mp nd).2 hy
      rw [run_append, run_append]
      constructor
      · simp only [run, if_true, Rhs.eval, vy, keepy d (List.nodup_cons.mp nd).1, vx, Expr.eval]
      · intro j h
        obtain ⟨ne, tail⟩ := outside h
        simp only [run, if_neg ne, keepy j tail, keepx j h]
  | fused op a b c ih₁ ih₂ ih₃ =>
    match free with
    | [] | [_] => simp [lower] at gen
    | r :: s :: free =>
      simp only [lower, bind_some, pure, Option.some.injEq] at gen
      obtain ⟨x, hx, y, hy, z, hz, rfl⟩ := gen
      obtain ⟨vx, keepx⟩ := ih₁ rs nd hx
      obtain ⟨hd, ndr⟩ := List.nodup_cons.mp nd
      obtain ⟨vy, keepy⟩ := ih₂ (run t p args x rs) ndr hy
      obtain ⟨hr, nds⟩ := List.nodup_cons.mp ndr
      obtain ⟨vz, keepz⟩ := ih₃ (run t p args y (run t p args x rs)) nds hz
      rw [run_append, run_append, run_append]
      constructor
      · simp only [run, if_true, Rhs.eval, vz, keepz r hr,
          keepz d (outside hd).2, keepy d hd, vy, vx, Expr.eval]
      · intro j h
        obtain ⟨ne, tail⟩ := outside h
        simp only [run, if_neg ne, keepz j (outside tail).2, keepy j tail, keepx j h]

theorem compile_correct (t : Model) (p : Precision) (args rs : Bank p) {e : Expr} {c : Block}
    (gen : compile e = some c) : run t p args c rs 0 = e.eval t p args :=
  (lower_correct t p args rs (d := 0) (free := [1, 2, 3, 4, 5, 6, 7]) (by decide) gen).1

end LCC.RISCV.FP
