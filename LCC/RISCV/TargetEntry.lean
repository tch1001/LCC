/- From execution of a target-indexed Cminor program to its exact XLEN
   integer result. Both RV32 and RV64 use their own initial memory. -/
import LCC.RISCV.TargetInteger
import LCC.RISCV.MachineCall

namespace LCC.RISCV.TargetCall
open Cminor Target.Cminor

variable {t : Model} {ge : genv} {n : Int32} {m' : Mem}

private theorem final_result {fuel : Nat} {v : Val} {m : Mem}
    (ret : runSilent t.target ge fuel (.Returnstate v .Kstop m) = some (n, m')) :
    v = .Vint n := by
  cases fuel <;> cases v <;> simp [runSilent, prepare, result] at ret
  all_goals exact congrArg Val.Vint ret.1

private theorem body_result {fuel : Nat} {st : Stmt} {x : Expr} {f : Function}
    {k : Cont} {sp : Val} {env : env} {m : Mem}
    (body : returnExpr st = some x) (stop : call_cont k = .Kstop)
    (exec : runSilent t.target ge fuel (.State f st k sp env m) = some (n, m')) :
    evalIn t.target ge sp env m x = some (.Vint n) := by
  induction st using returnExpr.induct generalizing k fuel with
  | case1 e =>
    rw [returnExpr.eq_1] at body
    cases body
    cases fuel with
    | zero => contradiction
    | succ fuel =>
      cases ev : evalIn t.target ge sp env m x with
      | none => simp [runSilent, prepare, result, ev] at exec
      | some v =>
        cases frame : popFrame m sp f.fn_stackspace with
        | none => simp [runSilent, prepare, result, ev, frame] at exec
        | some _ =>
          simp only [runSilent, prepare, ev, Option.bind_eq_bind, Option.bind_some, frame,
            stop] at exec
          exact congrArg some (final_result exec)
  | case2 rest ih =>
    rw [returnExpr.eq_2] at body
    cases fuel with
    | zero => contradiction
    | succ fuel =>
      cases fuel with
      | zero => contradiction
      | succ fuel => exact ih (fuel := fuel) body stop exec
  | case3 first ne ih =>
    rw [returnExpr.eq_3 first ne] at body
    cases fuel with
    | zero => contradiction
    | succ fuel => exact ih (k := .Kseq .Sskip k) (fuel := fuel) body stop exec
  | case4 st h₁ h₂ h₃ =>
    rw [returnExpr.eq_4 _ h₁ h₂ h₃] at body
    contradiction

private theorem call_result {fuel : Nat} {f : Function} {vs : List Val} {m : Mem} {x : Expr}
    (body : returnExpr f.fn_body = some x)
    (exec : runSilent t.target ge fuel (.Callstate (.Internal f) vs .Kstop m) = some (n, m')) :
    ∃ b m₁, evalIn t.target ge (.Vptr b POfs.zero)
      (set_locals f.fn_vars (set_params vs f.fn_params)) m₁ x = some (.Vint n) := by
  cases fuel with
  | zero => contradiction
  | succ fuel =>
    cases alloc : Mem.alloc m 0 f.fn_stackspace with
    | mk m₁ b =>
      cases arg : acceptArgs t.target vs f.fn_sig.sig_args with
      | false => simp [runSilent, prepare, result, arg] at exec
      | true =>
        simp only [runSilent, prepare, arg, if_true, alloc] at exec
        exact ⟨b, m₁, body_result body (k := .Kstop) rfl exec⟩

theorem compileLeaf_target {fuel : Nat} {f : Function} {code : Code}
    (gen : compileLeaf t f = some code) {rs : Regs} {vs : List Val}
    (args : Incoming rs (loc_arguments t f.fn_sig) vs) {m : Mem}
    (exec : runSilent t.target ge fuel (.Callstate (.Internal f) vs .Kstop m) = some (n, m')) :
    RISCV.run code rs (.arg 0) = .word n := by
  have original := gen
  simp only [compileLeaf, Option.bind_eq_bind, Option.bind_eq_some_iff] at gen
  obtain ⟨params, hp, _, _, x, body, _, _, c, hc, _⟩ := gen
  simp only [leafParams, Option.bind_eq_bind, Option.bind_eq_some_iff] at hp
  obtain ⟨_, guardOk, assigned⟩ := hp
  have empty : f.fn_vars = [] := by
    cases h : f.fn_vars with
    | nil => rfl
    | cons => simp [guard, h] at guardOk
  have integer : Integer (set_locals f.fn_vars (set_params vs f.fn_params)) x := by
    rw [empty, set_locals]
    exact translExpr_integer (assignParams_agree args assigned) hc
  obtain ⟨b, m₁, eval⟩ := call_result body exec
  have ev := (integer.evalIn_iff t ge b m₁ _).mp eval
  have eq := (compileLeaf_correct original args body ev).1
  cases hr : RISCV.run code rs (.arg 0) <;> simp [hr, Datum.toVal] at eq ⊢
  exact eq

/-- Only the selected target's whole-program execution and successful
    compilation and emission are premises. No input bits are specified. -/
theorem execute_entry {p : program} {fuel : Nat} {code : Code} {name text : String}
    (gen : compileEntry t p = some code) (printed : emitBlock t name code = some text)
    (exec : Target.Cminor.execute t.target p fuel = some (n, m')) (hw : Physical.Bank t) :
    Physical.run t code hw (.arg 0) = n.signExtend t.xlen := by
  obtain ⟨s, init, ran⟩ := Option.bind_eq_some_iff.mp exec
  simp only [initial, Option.bind_eq_bind, Option.bind_eq_some_iff] at init
  obtain ⟨m, _, b, sym, fd, fn, start⟩ := init
  split at start
  · rename_i sg
    cases start
    cases fd with
    | External => simp [compileEntry, sym, fn] at gen
    | Internal f =>
      change f.fn_sig = signature_main at sg
      simp [compileEntry, sym, fn, sg] at gen
      have args : Incoming (fun _ => .undef) (loc_arguments t f.fn_sig) [] := by
        rw [sg, loc_arguments_main]
        exact .nil
      have val := compileLeaf_target gen args ran
      have agree : Physical.agree t (fun _ => .undef) hw := fun _ => True.intro
      have h := Physical.run_correct printed agree (.arg 0)
      rw [val] at h
      exact h
  · contradiction

end LCC.RISCV.TargetCall
