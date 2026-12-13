/- AArch64 label transfer, jump tables and branch-on-zero semantics. -/
import LCC.AArch64.AsmLabels

namespace LCC.AArch64.Asmgen
open Asm Smallstep

theorem Agree.undef {rs : Regset} {ms : Mach.regset} (agree : Agree ms rs) (l : List Mreg) :
    Agree (Mach.undef_regs l ms) rs := by
  induction l with
  | nil => exact agree
  | cons a l ih =>
    intro r
    by_cases h : r = a
    · simp only [Mach.undef_regs, Mach.Regmap.set, h, if_true]
      exact .lessdef_undef _
    · simpa only [Mach.undef_regs, Mach.Regmap.set, if_neg h] using ih r

theorem Agree.next {rs : Regset} {ms : Mach.regset} (agree : Agree ms rs) :
    Agree ms (nextinstr rs) := by
  intro r
  simpa [nextinstr, Asm.set, (preg_not_reserved r).2.2.2.2] using agree r

theorem Agree.scratch {rs : Regset} {ms : Mach.regset} (agree : Agree ms rs) :
    Agree ms (Asm.set rs (.IR .X16) .Vundef) := by
  intro r
  simpa [Asm.set, (preg_not_reserved r).1] using agree r

theorem ZeroTest.eval {z : ZeroTest} {x x' : Val} {m : Mem} {target : Bool}
    (h : eval_condition z.cond [x] m = some target) (le : Val.lessdef x x') :
    (eval_testzero z.size x' m).map (fun b => b == z.eq) = some target := by
  rcases z with ⟨sz, u, e⟩
  cases le with
  | lessdef_undef =>
    cases sz <;> cases u <;> cases e <;> contradiction
  | lessdef_refl =>
    cases sz <;> cases u <;> cases e <;> cases x <;> try contradiction
    all_goals
      simp only [cond, eval_condition, eval_testzero, Val.cmp_bool, Val.cmpu_bool,
        Val.cmpl_bool, Val.cmplu_bool, LCC.Archi.ptr64, Bool.not_true, Bool.false_eq_true,
        if_false, if_true, I32.cmp, I32.cmpu, I64.cmp, I64.cmpu, Val.cmp_different_blocks,
        Option.map_some] at h ⊢
    all_goals first
      | rw [show ∀ v : Bool, (v == true) = v from by decide]; exact h
      | rw [show ∀ v : Bool, (v == false) = !v from by decide]; exact h
      | split at h <;> simp_all <;> rfl

theorem ZeroTest.extends_eval {z : ZeroTest} {x : Val} {m tm : Mem} {target : Bool}
    (ext : Mem.«extends» m tm) (h : eval_condition z.cond [x] m = some target) :
    eval_condition z.cond [x] tm = some target := by
  have mono : ∀ b ofs, Mem.valid_pointer m b ofs = true → Mem.valid_pointer tm b ofs = true :=
    fun _ _ hp => Mem.valid_pointer_extends ext hp
  rcases z with ⟨sz, u, e⟩
  cases sz <;> cases u <;> cases e <;> try exact h
  all_goals
    simp only [cond, eval_condition, if_true, if_false, Bool.false_eq_true] at h ⊢
    first
      | exact Val.cmpu_bool_lessdef _ _ _ _ _ _ _ _ mono (.lessdef_refl _) (.lessdef_refl _) h
      | exact Val.cmplu_bool_lessdef _ _ _ _ _ _ _ _ mono (.lessdef_refl _) (.lessdef_refl _) h

theorem ZeroTest.execute {z : ZeroTest} {x : Val} {r : Ireg} {rs : Regset}
    {m : Mem} {target : Bool} (h : eval_condition z.cond [x] m = some target)
    (le : Val.lessdef x (rs (.IR r))) (lbl : Label)
    (rel : Relocation) (ge : Asm.Genv) (tf : Asm.Function) :
    exec_instr rel ge tf (z.instr r lbl) rs m =
      if target then goto_label tf lbl rs m else .Next (nextinstr rs) m := by
  have eval := z.eval h le
  have hbranch : exec_instr rel ge tf (z.instr r lbl) rs m =
      branch tf lbl rs m z.eq (eval_testzero z.size (rs (.IR r)) m) := by
    rcases z with ⟨sz, u, e⟩
    cases e <;> rfl
  rw [hbranch]
  unfold branch
  cases ht : eval_testzero z.size (rs (.IR r)) m <;> simp only [ht, Option.map] at eval
  · contradiction
  · cases eval
    simp

/-- A branch must use the current function's code. Match its block with
    the source function and use the first matching label in that function. -/
theorem branch_step [ExternalCalls] (abi : Archi.AbiKind) (rel : Relocation)
    {syms : Symbols} {p : Mach.program} {tp : Asm.Program} {fb : Block} {f : Mach.Function}
    {i : Instruction} {k : Code} {rs temp : Regset} {ms : Mach.regset}
    {lbl : Label} {c : Mach.code} {m : Mem}
    (tr : match_prog syms p tp)
    (fn : LCC.Genv.find_funct_ptr (LCC.Genv.globalenv p) fb = some (.Internal f))
    (body : IntegerCode f.fn_code) (find : Mach.find_label lbl f.fn_code = some c)
    (loc : Located (LCC.Genv.globalenv tp) rs (i :: k)) (pc : InBlock rs fb)
    (tpc : temp .PC = rs .PC) (tsp : temp .SP = rs .SP) (agree : Agree ms temp)
    (fire : ∀ tf, exec_instr rel (LCC.Genv.globalenv tp) tf i rs m = goto_label tf lbl temp m) :
    ∃ t, Step abi rel (LCC.Genv.globalenv tp) (.State rs m) E0 (.State t m) ∧
      t .SP = rs .SP ∧ InBlock t fb ∧ Agree ms t ∧ IntegerCode c ∧
      ∃ before ac, transl_code syms f c before = .ok ac ∧
        Located (LCC.Genv.globalenv tp) t ac := by
  obtain ⟨b, tf, pre, lookup, bound, shape, here⟩ := loc
  obtain ⟨ofs, hpc⟩ := pc
  have hb : b = fb := (Val.Vptr.inj (here.symm.trans hpc)).1
  subst b
  obtain ⟨tf', lookup', ht⟩ := functions_translated tr fn
  rw [lookup] at lookup'
  cases lookup'
  have ht' : transf_function syms f = .ok tf := by
    unfold transf_fundef transf_partial_fundef at ht
    cases h : transf_function syms f <;> simp only [h, Res.bind_def, Res.bind, Res.pure_def] at ht
    · cases ht
      rfl
    · contradiction
  obtain ⟨good, before, ac, tac, post, full, label⟩ := resolve_function body ht' find
  let t := Asm.set temp .PC (.Vptr fb (POfs.repr (list_length_z post)))
  have run : exec_instr rel (LCC.Genv.globalenv tp) tf i rs m = .Next t m := by
    rw [fire, goto_label, label, tpc, here, Int.zero_add]
  have preBound : list_length_z pre ≤ POfs.max_unsigned := by
    rw [shape] at bound
    simp only [list_length_z, List.length_append, List.length_cons] at *
    omega
  have fetch : find_instr (POfs.unsigned (POfs.repr (list_length_z pre))) tf.fn_code = some i := by
    rw [show POfs.unsigned (POfs.repr (list_length_z pre)) = list_length_z pre from
      I64.unsigned_repr _ (by simp [list_length_z]) preBound, shape, find_instr_append]
  refine ⟨t, .exec_step_internal _ _ _ _ _ _ _ _ here lookup fetch run, tsp,
    ⟨_, rfl⟩, ?_, good, before, ac, tac, fb, tf, post, lookup, bound, full, rfl⟩
  intro r
  simpa [t, Asm.set, (preg_not_reserved r).2.2.2.2] using agree r

theorem table_instr {a : Mreg} {r : Ireg} {ms : Mach.regset} {rs : Regset}
    {tbl : List Label} {n : Int32} {lbl : Label}
    (ha : preg_of a = .IR r) (arg : ms a = .Vint n)
    (nth : list_nth_z tbl (I32.unsigned n) = some lbl) (agree : Agree ms rs)
    (rel : Relocation) (ge : Asm.Genv) (m : Mem) (tf : Asm.Function) :
    exec_instr rel ge tf (.Pbtbl r tbl) rs m =
      goto_label tf lbl (Asm.set rs (.IR .X16) .Vundef) m := by
  let temp := Asm.set rs (.IR .X16) .Vundef
  have h := agree.scratch a
  rw [ha, arg] at h
  have read : temp (.IR r) = .Vint n :=
    (show ∀ {v : Val}, Val.lessdef (.Vint n) v → v = .Vint n from
      fun {_} hv => by cases hv; rfl) h
  change (match temp (.IR r) with
    | .Vint x =>
      match list_nth_z tbl (I32.unsigned x) with
      | none => Outcome.Stuck
      | some l => goto_label tf l temp m
    | _ => .Stuck) = _
  rw [read]
  simp only [nth]
  rfl

end LCC.AArch64.Asmgen
