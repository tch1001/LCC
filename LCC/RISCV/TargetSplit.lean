/- Construct exact RV32 silent calls with paired machine inputs and outputs. -/
import LCC.RISCV.TargetEntry

namespace LCC.RISCV.SplitLong
open TargetCall Physical

variable {args : Arg → Int64} {vars : Vars} {env : Cminor.env}

private theorem integer_atom {e : Cminor.Expr} {a : Atom}
    (agree : Agree vars args env) (sel : selectAtom vars e = some a) : Integer env e := by
  cases e with
  | Evar id =>
    simp [selectAtom] at sel
    obtain ⟨i, get, _⟩ := sel
    exact .var (.long (args i)) (agree id i get)
  | Econst c =>
    cases c <;> simp [selectAtom] at sel
    exact .long _
  | _ => simp [selectAtom] at sel

private theorem integer_count {e : Cminor.Expr} {i : Fin 64}
    (sel : selectCount e = some i) : Integer env e := by
  cases e with
  | Econst c =>
    cases c <;> simp [selectCount] at sel
    exact .word _
  | _ => simp [selectCount] at sel

theorem selectExpr_integer {e : Cminor.Expr} {x : Expr}
    (agree : Agree vars args env) (sel : selectExpr vars e = some x) : Integer env e := by
  induction e using selectExpr.induct generalizing x with
  | case1 a ih =>
    rw [selectExpr.eq_1, Option.map_eq_some_iff] at sel
    obtain ⟨_, h, _⟩ := sel
    exact .unary rfl (ih h)
  | case2 a ih =>
    rw [selectExpr.eq_2, Option.map_eq_some_iff] at sel
    obtain ⟨_, h, _⟩ := sel
    exact .unary rfl (ih h)
  | case3 op a b ih =>
    rw [selectExpr.eq_3] at sel
    obtain ⟨_, hl, hs⟩ := Option.bind_eq_some_iff.mp sel
    cases he : selectShift op with
    | some sh =>
      simp only [he, Option.bind_eq_bind, Option.bind_eq_some_iff] at hs
      obtain ⟨_, hk, _⟩ := hs
      have intop : ∃ u, selectBinary op = some u := by
        cases op <;> simp [selectShift] at he <;> exact ⟨_, rfl⟩
      obtain ⟨_, hu⟩ := intop
      exact .binary hu (ih hl) (integer_count hk)
    | none =>
      simp only [he, Option.bind_eq_bind, Option.bind_eq_some_iff] at hs
      obtain ⟨_, hu, _, hr, _⟩ := hs
      have intop : ∃ u, selectBinary op = some u := by
        cases op <;> simp [selectOp] at hu <;> exact ⟨_, rfl⟩
      obtain ⟨_, hb⟩ := intop
      exact .binary hb (ih hl) (integer_atom agree hr)
  | case4 other h₁ h₂ h₃ =>
    rw [selectExpr.eq_4 _ _ h₁ h₂ h₃, Option.map_eq_some_iff] at sel
    obtain ⟨_, h, _⟩ := sel
    exact integer_atom agree h

theorem compileFunction_target {f : Cminor.Function} {vs : List Val}
    {code : Code} {name text : String} {hw : Physical.Bank .rv32}
    (gen : compileFunction f = some code) (printed : emitBlock .rv32 name code = some text)
    (actual : Arguments (readPair hw) (loc_arguments .rv32 f.fn_sig) vs)
    (eff : Target.Cminor.Effects) (ge : Cminor.genv) (m : Mem) (k : Cminor.Cont) :
    ∃ m', Smallstep.Star (Target.Cminor.step .rv32 eff) ge (.Callstate (.Internal f) vs k m) E0
      (.Returnstate (.Vlong (readPair (Physical.run .rv32 code hw) 0)) (Cminor.call_cont k) m') := by
  have typed (i : Arg) : (Target.Cminor.readValue .rv32 (.Vlong (readPair hw i))).isSome &&
      Target.Cminor.argType .rv32 (.Vlong (readPair hw i)) .Xlong := by
    have read : Target.Cminor.readValue .rv32 (.Vlong (readPair hw i)) =
        some (.long (readPair hw i)) := (Target.Cminor.readValue_iff ..).mpr rfl
    rw [read]
    rfl
  apply TargetCall.homogeneous pairIndex_location gen actual typed _ eff ge m k
  intro vars x env agrees compiled ge b mem
  obtain ⟨e, sel, eq⟩ := Option.map_eq_some_iff.mp compiled
  subst code
  have a : Agree vars (readPair hw) env := agrees
  have int := selectExpr_integer a sel
  rw [int.evalIn_iff, readPair_result printed (compile_correct e (readPair_incoming hw))]
  exact selectExpr_eval a sel

end LCC.RISCV.SplitLong
