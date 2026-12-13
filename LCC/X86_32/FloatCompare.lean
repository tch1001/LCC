/-
  LCC — Lean C Compiler
  SSE comparison flags, including unordered. The modeled flag maps
  below are definitionally equal to Asm.compare_floats and its single
  precision counterpart for the corresponding typed operands.
-/
import LCC.X86_32.Lower

namespace LCC.X86_32

private def fpFlags (o : Option Ordering) : Asm.regset :=
  let rs := Asm.Pregmap.set (.CR .ZF)
    (Val.of_bool (cmpOfComparison .Ceq o || !orderedOfComparison o)) (fun _ => .Vundef)
  let rs := Asm.Pregmap.set (.CR .CF) (Val.of_bool (!cmpOfComparison .Cge o)) rs
  let rs := Asm.Pregmap.set (.CR .PF) (Val.of_bool (!orderedOfComparison o)) rs
  let rs := Asm.Pregmap.set (.CR .SF) .Vundef rs
  Asm.Pregmap.set (.CR .OF) .Vundef rs

private theorem combine_correct (s : State) (c : Comparison) (o : Option Ordering) :
    ∃ r, exec (fpCombine c) {s with carry := none, comparison := some (fpFlags o)} = some r ∧
      r.stack = s.stack ∧ r.ax =
        flag (cmpOfComparison (if reverseFP c then swapComparison c else c) o) := by
  rcases o with _ | (_ | _ | _) <;> cases c
  all_goals
    refine ⟨_, rfl, rfl, ?_⟩
    simp only [Arithmetic.eval] <;> decide

theorem compare_double (s : State) (c : Comparison) (x y : Float)
    (hx : s.xmm0 = .Vfloat x) (hy : s.xmm1 = .Vfloat y) :
    ∃ r, exec (fpCompare false c) s = some r ∧ r.stack = s.stack ∧
      r.ax = flag (Float.cmp c x y) := by
  cases hr : reverseFP c with
  | false =>
    have h := combine_correct s c (Float.compare x y)
    rw [hr, if_neg (by decide)] at h
    simp only [fpCompare, hr, Bool.false_eq_true, if_false, exec, step, hx, hy]
    simp only [hx, hy] at h
    exact h
  | true =>
    have h := combine_correct s c (Float.compare y x)
    rw [hr, if_pos rfl] at h
    rw [← Float.cmp_swap c y x]
    simp only [fpCompare, hr, Bool.false_eq_true, if_false, if_true, exec, step, hx, hy]
    simp only [hx, hy] at h
    exact h

theorem compare_single (s : State) (c : Comparison) (x y : Float32')
    (hx : s.xmm0 = .Vsingle x) (hy : s.xmm1 = .Vsingle y) :
    ∃ r, exec (fpCompare true c) s = some r ∧ r.stack = s.stack ∧
      r.ax = flag (Float32'.cmp c x y) := by
  cases hr : reverseFP c with
  | false =>
    have h := combine_correct s c (Float32'.compare x y)
    rw [hr, if_neg (by decide)] at h
    simp only [fpCompare, hr, Bool.false_eq_true, if_false, if_true, exec, step, hx, hy]
    simp only [hx, hy] at h
    exact h
  | true =>
    have h := combine_correct s c (Float32'.compare y x)
    rw [hr, if_pos rfl] at h
    rw [← Float32'.cmp_swap c y x]
    simp only [fpCompare, hr, if_true, exec, step, hx, hy]
    simp only [hx, hy] at h
    exact h

end LCC.X86_32
