/- Executing the compare part of a branch, comparison or select. -/
import LCC.AArch64.AsmCondEval

namespace LCC.AArch64.Asmgen
open Asm Smallstep

structure FlagsOnly (rs t : Regset) : Prop where
  pc : t .PC = rs .PC
  sp : t .SP = rs .SP
  kept : ∀ r : Mreg, t (preg_of r) = rs (preg_of r)

theorem FlagsOnly.set (rs : Regset) (n z c v : Val) :
    FlagsOnly rs (set_flags rs n z c v) := by
  refine ⟨rfl, rfl, ?_⟩
  intro r
  cases r <;> rfl

theorem FlagsOnly.undef (rs : Regset) : FlagsOnly rs (undef_flags rs) := by
  refine ⟨rfl, rfl, ?_⟩
  intro r
  cases r <;> rfl

theorem FlagsOnly.float (rs : Regset) (x y : Val) : FlagsOnly rs (compare_float rs x y) := by
  unfold compare_float
  split
  · exact .set ..
  · exact .undef rs

theorem FlagsOnly.single (rs : Regset) (x y : Val) : FlagsOnly rs (compare_single rs x y) := by
  unfold compare_single
  split
  · exact .set ..
  · exact .undef rs

theorem eval_testcond_next (cc : Testcond) (t : Regset) :
    eval_testcond cc (nextinstr t) = eval_testcond cc t := by
  cases cc <;> rfl

inductive CondPlan (rel : Relocation) (ge : Asm.Genv) (m : Mem)
    (cc : Testcond) (v : Option Bool) (k : Code) : Code → Regset → Prop where
  | last {i rs t} (plain : ∀ l, i ≠ .Plabel l)
      (exec : ∀ f, exec_instr rel ge f i rs m = .Next (nextinstr t) m)
      (eff : FlagsOnly rs t) (correct : ∀ b, v = some b → eval_testcond cc t = some b) :
      CondPlan rel ge m cc v k (i :: k) rs
  | moves {c t rs rs' x} (run : Executes exec_move c rs t rs')
      (eff : Effect rs .X16 x rs') (tail : CondPlan rel ge m cc v k t rs') :
      CondPlan rel ge m cc v k c rs

theorem CondPlan.steps [ExternalCalls] (abi : Archi.AbiKind)
    {rel : Relocation} {ge : Asm.Genv} {m : Mem} {cc : Testcond} {v : Option Bool}
    {k ac : Code} {rs : Regset} (plan : CondPlan rel ge m cc v k ac rs)
    (loc : Located ge rs ac) :
    ∃ t, Plus (Step abi rel) ge (.State rs m) E0 (.State t m) ∧ Located ge t k ∧
      t .SP = rs .SP ∧ SameBlock rs t ∧ (∀ r, t (preg_of r) = rs (preg_of r)) ∧
      ∀ b, v = some b → eval_testcond cc t = some b := by
  induction plan with
  | @last i rs t _ exec eff correct =>
    have pc : nextinstr t .PC = Val.offset_ptr (rs .PC) POfs.one := by
      change Val.offset_ptr (t .PC) _ = _
      rw [eff.pc]
    refine ⟨_, plus_one _ (loc.step abi exec), loc.next pc, eff.sp, same_block_next pc, ?_, ?_⟩
    · intro r
      simp [nextinstr, Asm.set, (preg_not_reserved r).2.2.2.2, eff.kept]
    · rw [eval_testcond_next]
      exact correct
  | moves run eff _ ih =>
    obtain ⟨steps, next⟩ := run.steps abi rel m loc
    obtain ⟨t, tail, done, tsp, same, kept, correct⟩ := ih next
    exact ⟨t, star_plus_trans _ steps tail rfl, done, tsp.trans (eff.preserved _ (by decide) (by decide)),
      fun b h => same b (run.same_block b h), fun r =>
        (kept r).trans (eff.preserved _ (preg_not_reserved r).2.2.2.2 (preg_not_reserved r).1), correct⟩

section Immediates
variable (rel : Relocation) (ge : Asm.Genv) (m : Mem) (rs : Regset) (r : Ireg)
    (k : Code) (cc : Testcond) (v : Option Bool)

def compare_imm32 (r : Ireg) (n : Int32) (k : Code) : Code :=
  if is_arith_imm32 n then .Pcmpimm .W r (I32.unsigned n) :: k
  else if is_arith_imm32 (I32.neg n) then .Pcmnimm .W r (I32.unsigned (I32.neg n)) :: k
  else loadimm32 .X16 n (.Pcmp .W r .X16 .SOnone :: k)

theorem compare_imm32_plan (n : Int32) (safe : r ≠ .X16)
    (test : ∀ t b, v = some b → eval_testcond cc (compare_int t (rs (.IR r)) (.Vint n) m) = some b) :
    CondPlan rel ge m cc v k (compare_imm32 r n k) rs := by
  unfold compare_imm32
  split
  · refine .last (t := compare_int rs (rs (.IR r)) (.Vint n) m) (by simp) ?_
      (.set ..) (test rs)
    intro f
    change Outcome.Next (nextinstr (compare_int rs (rs (.IR r))
      (.Vint (I32.repr (I32.unsigned n))) m)) m = _
    rw [I32.repr_unsigned]
  split
  · refine .last (t := compare_int rs (rs (.IR r)) (.Vint n) m) (by simp) ?_
      (.set ..) (test rs)
    intro f
    change Outcome.Next (nextinstr (compare_int rs (rs (.IR r))
      (.Vint (I32.neg (I32.repr (I32.unsigned (I32.neg n))))) m)) m = _
    rw [I32.repr_unsigned, I32.neg_involutive]
  · obtain ⟨t, run, eff⟩ := loadimm32_correct .X16 n (.Pcmp .W r .X16 .SOnone :: k) rs
    refine .moves run eff (.last (t := compare_int t (rs (.IR r)) (.Vint n) m) (by simp) ?_
      (.set ..) (test t))
    intro f
    change Outcome.Next (nextinstr (compare_int t (t (.IR r)) (t (.IR .X16)) m)) m = _
    rw [eff.preserved _ (by simp) (by simp [safe]), eff.result]

def test_mask32 (r : Ireg) (n : Int32) (k : Code) : Code :=
  if is_logical_imm32 n then .Ptstimm .W r (I32.unsigned n) :: k
  else loadimm32 .X16 n (.Ptst .W r .X16 .SOnone :: k)

theorem test_mask32_plan (n : Int32) (safe : r ≠ .X16)
    (test : ∀ t b, v = some b → eval_testcond cc (compare_int t
      (Val.and (rs (.IR r)) (.Vint n)) (.Vint I32.zero) m) = some b) :
    CondPlan rel ge m cc v k (test_mask32 r n k) rs := by
  unfold test_mask32
  split
  · refine .last (t := compare_int rs (Val.and (rs (.IR r)) (.Vint n)) (.Vint I32.zero) m)
      (by simp) ?_ (.set ..) (test rs)
    intro f
    change Outcome.Next (nextinstr (compare_int rs
      (Val.and (rs (.IR r)) (.Vint (I32.repr (I32.unsigned n)))) (.Vint I32.zero) m)) m = _
    rw [I32.repr_unsigned]
  · obtain ⟨t, run, eff⟩ := loadimm32_correct .X16 n (.Ptst .W r .X16 .SOnone :: k) rs
    refine .moves run eff (.last (t := compare_int t (Val.and (rs (.IR r)) (.Vint n)) (.Vint I32.zero) m)
      (by simp) ?_ (.set ..) (test t))
    intro f
    change Outcome.Next (nextinstr (compare_int t
      (Val.and (t (.IR r)) (t (.IR .X16))) (.Vint I32.zero) m)) m = _
    rw [eff.preserved _ (by simp) (by simp [safe]), eff.result]

def compare_imm64 (r : Ireg) (n : Int64) (k : Code) : Code :=
  if is_arith_imm64 n then .Pcmpimm .X r (I64.unsigned n) :: k
  else if is_arith_imm64 (I64.neg n) then .Pcmnimm .X r (I64.unsigned (I64.neg n)) :: k
  else loadimm64 .X16 n (.Pcmp .X r .X16 .SOnone :: k)

theorem compare_imm64_plan (n : Int64) (safe : r ≠ .X16)
    (test : ∀ t b, v = some b → eval_testcond cc (compare_long t (rs (.IR r)) (.Vlong n) m) = some b) :
    CondPlan rel ge m cc v k (compare_imm64 r n k) rs := by
  unfold compare_imm64
  split
  · refine .last (t := compare_long rs (rs (.IR r)) (.Vlong n) m) (by simp) ?_
      (.set ..) (test rs)
    intro f
    change Outcome.Next (nextinstr (compare_long rs (rs (.IR r))
      (.Vlong (I64.repr (I64.unsigned n))) m)) m = _
    rw [I64.repr_unsigned]
  split
  · refine .last (t := compare_long rs (rs (.IR r)) (.Vlong n) m) (by simp) ?_
      (.set ..) (test rs)
    intro f
    change Outcome.Next (nextinstr (compare_long rs (rs (.IR r))
      (.Vlong (I64.neg (I64.repr (I64.unsigned (I64.neg n))))) m)) m = _
    rw [I64.repr_unsigned, I64.neg_involutive]
  · obtain ⟨t, run, eff⟩ := loadimm64_correct .X16 n (.Pcmp .X r .X16 .SOnone :: k) rs
    refine .moves run eff (.last (t := compare_long t (rs (.IR r)) (.Vlong n) m) (by simp) ?_
      (.set ..) (test t))
    intro f
    change Outcome.Next (nextinstr (compare_long t (t (.IR r)) (t (.IR .X16)) m)) m = _
    rw [eff.preserved _ (by simp) (by simp [safe]), eff.result]

def test_mask64 (r : Ireg) (n : Int64) (k : Code) : Code :=
  if is_logical_imm64 n then .Ptstimm .X r (I64.unsigned n) :: k
  else loadimm64 .X16 n (.Ptst .X r .X16 .SOnone :: k)

theorem test_mask64_plan (n : Int64) (safe : r ≠ .X16)
    (test : ∀ t b, v = some b → eval_testcond cc (compare_long t
      (Val.andl (rs (.IR r)) (.Vlong n)) (.Vlong I64.zero) m) = some b) :
    CondPlan rel ge m cc v k (test_mask64 r n k) rs := by
  unfold test_mask64
  split
  · refine .last (t := compare_long rs (Val.andl (rs (.IR r)) (.Vlong n)) (.Vlong I64.zero) m)
      (by simp) ?_ (.set ..) (test rs)
    intro f
    change Outcome.Next (nextinstr (compare_long rs
      (Val.andl (rs (.IR r)) (.Vlong (I64.repr (I64.unsigned n)))) (.Vlong I64.zero) m)) m = _
    rw [I64.repr_unsigned]
  · obtain ⟨t, run, eff⟩ := loadimm64_correct .X16 n (.Ptst .X r .X16 .SOnone :: k) rs
    refine .moves run eff (.last (t := compare_long t (Val.andl (rs (.IR r)) (.Vlong n)) (.Vlong I64.zero) m)
      (by simp) ?_ (.set ..) (test t))
    intro f
    change Outcome.Next (nextinstr (compare_long t
      (Val.andl (t (.IR r)) (t (.IR .X16))) (.Vlong I64.zero) m)) m = _
    rw [eff.preserved _ (by simp) (by simp [safe]), eff.result]

end Immediates


theorem condition_plan (rel : Relocation) (ge : Asm.Genv) (m : Mem) (rs : Regset)
    {c : Condition} {args : List Mreg} {k ac : Code}
    (tr : transl_cond c args k = .ok ac) :
    CondPlan rel ge m (cond_for_cond c)
      (eval_condition c (Mach.reglist (rs ∘ preg_of) args) m) k ac rs := by
  match args with
  | [] => cases c <;> contradiction
  | _ :: _ :: _ :: _ => cases c <;> contradiction
  | [a] =>
    cases c with
    | Ccompimm cmp n =>
      have eq : transl_cond (.Ccompimm cmp n) [a] k =
          Res.bind (ireg_of a) (fun r => .ok (compare_imm32 r n k)) := by
        by_cases h : is_arith_imm32 n = true <;>
            by_cases neg : is_arith_imm32 (I32.neg n) = true <;>
            simp only [transl_cond, compare_imm32, Res.bind_def, Res.pure_def, h, neg, Bool.false_eq_true, if_true, if_false]
      rw [eq] at tr
      obtain ⟨r, ha, tr⟩ := Res.bind_inversion tr
      cases tr
      simp only [Mach.reglist, List.map_cons, List.map_nil, Function.comp_apply, ireg_of_eq ha]
      exact compare_imm32_plan rel ge m rs r k _ _ n
        (fun e => (preg_not_reserved a).1 ((ireg_of_eq ha).trans (congrArg Preg.IR e)))
        (fun t _ ev => signed32_test cmp t m _ _ ev)
    | Ccompuimm cmp n =>
      have eq : transl_cond (.Ccompuimm cmp n) [a] k =
          Res.bind (ireg_of a) (fun r => .ok (compare_imm32 r n k)) := by
        by_cases h : is_arith_imm32 n = true <;>
            by_cases neg : is_arith_imm32 (I32.neg n) = true <;>
            simp only [transl_cond, compare_imm32, Res.bind_def, Res.pure_def, h, neg, Bool.false_eq_true, if_true, if_false]
      rw [eq] at tr
      obtain ⟨r, ha, tr⟩ := Res.bind_inversion tr
      cases tr
      simp only [Mach.reglist, List.map_cons, List.map_nil, Function.comp_apply, ireg_of_eq ha]
      exact compare_imm32_plan rel ge m rs r k _ _ n
        (fun e => (preg_not_reserved a).1 ((ireg_of_eq ha).trans (congrArg Preg.IR e)))
        (fun t _ ev => unsigned32_test cmp t m _ _ ev)
    | Cmaskzero n =>
      have eq : transl_cond (.Cmaskzero n) [a] k =
          Res.bind (ireg_of a) (fun r => .ok (test_mask32 r n k)) := by
        by_cases h : is_logical_imm32 n = true <;>
            simp only [transl_cond, test_mask32, Res.bind_def, Res.pure_def, h, Bool.false_eq_true, if_true, if_false]
      rw [eq] at tr
      obtain ⟨r, ha, tr⟩ := Res.bind_inversion tr
      cases tr
      simp only [Mach.reglist, List.map_cons, List.map_nil, Function.comp_apply, ireg_of_eq ha]
      exact test_mask32_plan rel ge m rs r k _ _ n
        (fun e => (preg_not_reserved a).1 ((ireg_of_eq ha).trans (congrArg Preg.IR e)))
        (fun t _ ev => signed32_test .Ceq t m _ _ ev)
    | Cmasknotzero n =>
      have eq : transl_cond (.Cmasknotzero n) [a] k =
          Res.bind (ireg_of a) (fun r => .ok (test_mask32 r n k)) := by
        by_cases h : is_logical_imm32 n = true <;>
            simp only [transl_cond, test_mask32, Res.bind_def, Res.pure_def, h, Bool.false_eq_true, if_true, if_false]
      rw [eq] at tr
      obtain ⟨r, ha, tr⟩ := Res.bind_inversion tr
      cases tr
      simp only [Mach.reglist, List.map_cons, List.map_nil, Function.comp_apply, ireg_of_eq ha]
      exact test_mask32_plan rel ge m rs r k _ _ n
        (fun e => (preg_not_reserved a).1 ((ireg_of_eq ha).trans (congrArg Preg.IR e)))
        (fun t _ ev => signed32_test .Cne t m _ _ ev)
    | Ccomplimm cmp n =>
      have eq : transl_cond (.Ccomplimm cmp n) [a] k =
          Res.bind (ireg_of a) (fun r => .ok (compare_imm64 r n k)) := by
        by_cases h : is_arith_imm64 n = true <;>
            by_cases neg : is_arith_imm64 (I64.neg n) = true <;>
            simp only [transl_cond, compare_imm64, Res.bind_def, Res.pure_def, h, neg, Bool.false_eq_true, if_true, if_false]
      rw [eq] at tr
      obtain ⟨r, ha, tr⟩ := Res.bind_inversion tr
      cases tr
      simp only [Mach.reglist, List.map_cons, List.map_nil, Function.comp_apply, ireg_of_eq ha]
      exact compare_imm64_plan rel ge m rs r k _ _ n
        (fun e => (preg_not_reserved a).1 ((ireg_of_eq ha).trans (congrArg Preg.IR e)))
        (fun t _ ev => signed64_test cmp t m _ _ ev)
    | Ccompluimm cmp n =>
      have eq : transl_cond (.Ccompluimm cmp n) [a] k =
          Res.bind (ireg_of a) (fun r => .ok (compare_imm64 r n k)) := by
        by_cases h : is_arith_imm64 n = true <;>
            by_cases neg : is_arith_imm64 (I64.neg n) = true <;>
            simp only [transl_cond, compare_imm64, Res.bind_def, Res.pure_def, h, neg, Bool.false_eq_true, if_true, if_false]
      rw [eq] at tr
      obtain ⟨r, ha, tr⟩ := Res.bind_inversion tr
      cases tr
      simp only [Mach.reglist, List.map_cons, List.map_nil, Function.comp_apply, ireg_of_eq ha]
      exact compare_imm64_plan rel ge m rs r k _ _ n
        (fun e => (preg_not_reserved a).1 ((ireg_of_eq ha).trans (congrArg Preg.IR e)))
        (fun t _ ev => unsigned64_test cmp t m _ _ ev)
    | Cmasklzero n =>
      have eq : transl_cond (.Cmasklzero n) [a] k =
          Res.bind (ireg_of a) (fun r => .ok (test_mask64 r n k)) := by
        by_cases h : is_logical_imm64 n = true <;>
            simp only [transl_cond, test_mask64, Res.bind_def, Res.pure_def, h, Bool.false_eq_true, if_true, if_false]
      rw [eq] at tr
      obtain ⟨r, ha, tr⟩ := Res.bind_inversion tr
      cases tr
      simp only [Mach.reglist, List.map_cons, List.map_nil, Function.comp_apply, ireg_of_eq ha]
      exact test_mask64_plan rel ge m rs r k _ _ n
        (fun e => (preg_not_reserved a).1 ((ireg_of_eq ha).trans (congrArg Preg.IR e)))
        (fun t _ ev => signed64_test .Ceq t m _ _ ev)
    | Cmasklnotzero n =>
      have eq : transl_cond (.Cmasklnotzero n) [a] k =
          Res.bind (ireg_of a) (fun r => .ok (test_mask64 r n k)) := by
        by_cases h : is_logical_imm64 n = true <;>
            simp only [transl_cond, test_mask64, Res.bind_def, Res.pure_def, h, Bool.false_eq_true, if_true, if_false]
      rw [eq] at tr
      obtain ⟨r, ha, tr⟩ := Res.bind_inversion tr
      cases tr
      simp only [Mach.reglist, List.map_cons, List.map_nil, Function.comp_apply, ireg_of_eq ha]
      exact test_mask64_plan rel ge m rs r k _ _ n
        (fun e => (preg_not_reserved a).1 ((ireg_of_eq ha).trans (congrArg Preg.IR e)))
        (fun t _ ev => signed64_test .Cne t m _ _ ev)
    | Ccompfzero cmp =>
      change Res.bind (freg_of a) (fun r => .ok (.Pfcmp0 .D r :: k)) = .ok ac at tr
      obtain ⟨r, ha, tr⟩ := Res.bind_inversion tr
      cases tr
      simp only [Mach.reglist, List.map_cons, List.map_nil, Function.comp_apply, freg_of_eq ha]
      exact .last (t := compare_float rs (rs (.FR r)) (.Vfloat Float.zero)) (by simp)
        (fun _ => rfl) (.float ..) (fun _ ev => (float_test cmp rs _ _).1.trans ev)
    | Cnotcompfzero cmp =>
      change Res.bind (freg_of a) (fun r => .ok (.Pfcmp0 .D r :: k)) = .ok ac at tr
      obtain ⟨r, ha, tr⟩ := Res.bind_inversion tr
      cases tr
      simp only [Mach.reglist, List.map_cons, List.map_nil, Function.comp_apply, freg_of_eq ha]
      exact .last (t := compare_float rs (rs (.FR r)) (.Vfloat Float.zero)) (by simp)
        (fun _ => rfl) (.float ..) (fun _ ev => (float_test cmp rs _ _).2.trans ev)
    | Ccompfszero cmp =>
      change Res.bind (freg_of a) (fun r => .ok (.Pfcmp0 .S r :: k)) = .ok ac at tr
      obtain ⟨r, ha, tr⟩ := Res.bind_inversion tr
      cases tr
      simp only [Mach.reglist, List.map_cons, List.map_nil, Function.comp_apply, freg_of_eq ha]
      exact .last (t := compare_single rs (rs (.FR r)) (.Vsingle Float32'.zero)) (by simp)
        (fun _ => rfl) (.single ..) (fun _ ev => (single_test cmp rs _ _).1.trans ev)
    | Cnotcompfszero cmp =>
      change Res.bind (freg_of a) (fun r => .ok (.Pfcmp0 .S r :: k)) = .ok ac at tr
      obtain ⟨r, ha, tr⟩ := Res.bind_inversion tr
      cases tr
      simp only [Mach.reglist, List.map_cons, List.map_nil, Function.comp_apply, freg_of_eq ha]
      exact .last (t := compare_single rs (rs (.FR r)) (.Vsingle Float32'.zero)) (by simp)
        (fun _ => rfl) (.single ..) (fun _ ev => (single_test cmp rs _ _).2.trans ev)
    | _ => contradiction
  | [a,b] =>
    cases c with
    | Ccomp cmp =>
      change Res.bind (ireg_of a) (fun r1 => Res.bind (ireg_of b)
        (fun r2 => .ok (.Pcmp .W r1 r2 .SOnone :: k))) = .ok ac at tr
      obtain ⟨r1, ha, tr⟩ := Res.bind_inversion tr
      obtain ⟨r2, hb, tr⟩ := Res.bind_inversion tr
      cases tr
      simp only [Mach.reglist, List.map_cons, List.map_nil, Function.comp_apply,
        ireg_of_eq ha, ireg_of_eq hb]
      refine .last (t := compare_int rs (rs (.IR r1)) (rs (.IR r2)) m) (by simp)
        ?_ (.set ..) (fun _ ev => signed32_test cmp rs m _ _ ev)
      intro tf <;> rfl
    | Ccompu cmp =>
      change Res.bind (ireg_of a) (fun r1 => Res.bind (ireg_of b)
        (fun r2 => .ok (.Pcmp .W r1 r2 .SOnone :: k))) = .ok ac at tr
      obtain ⟨r1, ha, tr⟩ := Res.bind_inversion tr
      obtain ⟨r2, hb, tr⟩ := Res.bind_inversion tr
      cases tr
      simp only [Mach.reglist, List.map_cons, List.map_nil, Function.comp_apply,
        ireg_of_eq ha, ireg_of_eq hb]
      refine .last (t := compare_int rs (rs (.IR r1)) (rs (.IR r2)) m) (by simp)
        ?_ (.set ..) (fun _ ev => unsigned32_test cmp rs m _ _ ev)
      intro tf <;> rfl
    | Ccompshift cmp s n =>
      change Res.bind (ireg_of a) (fun r1 => Res.bind (ireg_of b)
        (fun r2 => .ok (.Pcmp .W r1 r2 (transl_shift s n) :: k))) = .ok ac at tr
      obtain ⟨r1, ha, tr⟩ := Res.bind_inversion tr
      obtain ⟨r2, hb, tr⟩ := Res.bind_inversion tr
      cases tr
      simp only [Mach.reglist, List.map_cons, List.map_nil, Function.comp_apply,
        ireg_of_eq ha, ireg_of_eq hb]
      refine .last (t := compare_int rs (rs (.IR r1)) (eval_shift s (rs (.IR r2)) n) m) (by simp)
        ?_ (.set ..) (fun _ ev => signed32_test cmp rs m _ _ ev)
      cases s <;> intro tf <;> rfl
    | Ccompushift cmp s n =>
      change Res.bind (ireg_of a) (fun r1 => Res.bind (ireg_of b)
        (fun r2 => .ok (.Pcmp .W r1 r2 (transl_shift s n) :: k))) = .ok ac at tr
      obtain ⟨r1, ha, tr⟩ := Res.bind_inversion tr
      obtain ⟨r2, hb, tr⟩ := Res.bind_inversion tr
      cases tr
      simp only [Mach.reglist, List.map_cons, List.map_nil, Function.comp_apply,
        ireg_of_eq ha, ireg_of_eq hb]
      refine .last (t := compare_int rs (rs (.IR r1)) (eval_shift s (rs (.IR r2)) n) m) (by simp)
        ?_ (.set ..) (fun _ ev => unsigned32_test cmp rs m _ _ ev)
      cases s <;> intro tf <;> rfl
    | Ccompl cmp =>
      change Res.bind (ireg_of a) (fun r1 => Res.bind (ireg_of b)
        (fun r2 => .ok (.Pcmp .X r1 r2 .SOnone :: k))) = .ok ac at tr
      obtain ⟨r1, ha, tr⟩ := Res.bind_inversion tr
      obtain ⟨r2, hb, tr⟩ := Res.bind_inversion tr
      cases tr
      simp only [Mach.reglist, List.map_cons, List.map_nil, Function.comp_apply,
        ireg_of_eq ha, ireg_of_eq hb]
      refine .last (t := compare_long rs (rs (.IR r1)) (rs (.IR r2)) m) (by simp)
        ?_ (.set ..) (fun _ ev => signed64_test cmp rs m _ _ ev)
      intro tf <;> rfl
    | Ccomplu cmp =>
      change Res.bind (ireg_of a) (fun r1 => Res.bind (ireg_of b)
        (fun r2 => .ok (.Pcmp .X r1 r2 .SOnone :: k))) = .ok ac at tr
      obtain ⟨r1, ha, tr⟩ := Res.bind_inversion tr
      obtain ⟨r2, hb, tr⟩ := Res.bind_inversion tr
      cases tr
      simp only [Mach.reglist, List.map_cons, List.map_nil, Function.comp_apply,
        ireg_of_eq ha, ireg_of_eq hb]
      refine .last (t := compare_long rs (rs (.IR r1)) (rs (.IR r2)) m) (by simp)
        ?_ (.set ..) (fun _ ev => unsigned64_test cmp rs m _ _ ev)
      intro tf <;> rfl
    | Ccomplshift cmp s n =>
      change Res.bind (ireg_of a) (fun r1 => Res.bind (ireg_of b)
        (fun r2 => .ok (.Pcmp .X r1 r2 (transl_shift s n) :: k))) = .ok ac at tr
      obtain ⟨r1, ha, tr⟩ := Res.bind_inversion tr
      obtain ⟨r2, hb, tr⟩ := Res.bind_inversion tr
      cases tr
      simp only [Mach.reglist, List.map_cons, List.map_nil, Function.comp_apply,
        ireg_of_eq ha, ireg_of_eq hb]
      refine .last (t := compare_long rs (rs (.IR r1)) (eval_shiftl s (rs (.IR r2)) n) m) (by simp)
        ?_ (.set ..) (fun _ ev => signed64_test cmp rs m _ _ ev)
      cases s <;> intro tf <;> rfl
    | Ccomplushift cmp s n =>
      change Res.bind (ireg_of a) (fun r1 => Res.bind (ireg_of b)
        (fun r2 => .ok (.Pcmp .X r1 r2 (transl_shift s n) :: k))) = .ok ac at tr
      obtain ⟨r1, ha, tr⟩ := Res.bind_inversion tr
      obtain ⟨r2, hb, tr⟩ := Res.bind_inversion tr
      cases tr
      simp only [Mach.reglist, List.map_cons, List.map_nil, Function.comp_apply,
        ireg_of_eq ha, ireg_of_eq hb]
      refine .last (t := compare_long rs (rs (.IR r1)) (eval_shiftl s (rs (.IR r2)) n) m) (by simp)
        ?_ (.set ..) (fun _ ev => unsigned64_test cmp rs m _ _ ev)
      cases s <;> intro tf <;> rfl
    | Ccompf cmp =>
      change Res.bind (freg_of a) (fun r1 => Res.bind (freg_of b)
        (fun r2 => .ok (.Pfcmp .D r1 r2 :: k))) = .ok ac at tr
      obtain ⟨r1, ha, tr⟩ := Res.bind_inversion tr
      obtain ⟨r2, hb, tr⟩ := Res.bind_inversion tr
      cases tr
      simp only [Mach.reglist, List.map_cons, List.map_nil, Function.comp_apply,
        freg_of_eq ha, freg_of_eq hb]
      exact .last (t := compare_float rs (rs (.FR r1)) (rs (.FR r2))) (by simp)
        (fun _ => rfl) (.float ..) (fun _ ev => (float_test cmp rs _ _).1.trans ev)
    | Cnotcompf cmp =>
      change Res.bind (freg_of a) (fun r1 => Res.bind (freg_of b)
        (fun r2 => .ok (.Pfcmp .D r1 r2 :: k))) = .ok ac at tr
      obtain ⟨r1, ha, tr⟩ := Res.bind_inversion tr
      obtain ⟨r2, hb, tr⟩ := Res.bind_inversion tr
      cases tr
      simp only [Mach.reglist, List.map_cons, List.map_nil, Function.comp_apply,
        freg_of_eq ha, freg_of_eq hb]
      exact .last (t := compare_float rs (rs (.FR r1)) (rs (.FR r2))) (by simp)
        (fun _ => rfl) (.float ..) (fun _ ev => (float_test cmp rs _ _).2.trans ev)
    | Ccompfs cmp =>
      change Res.bind (freg_of a) (fun r1 => Res.bind (freg_of b)
        (fun r2 => .ok (.Pfcmp .S r1 r2 :: k))) = .ok ac at tr
      obtain ⟨r1, ha, tr⟩ := Res.bind_inversion tr
      obtain ⟨r2, hb, tr⟩ := Res.bind_inversion tr
      cases tr
      simp only [Mach.reglist, List.map_cons, List.map_nil, Function.comp_apply,
        freg_of_eq ha, freg_of_eq hb]
      exact .last (t := compare_single rs (rs (.FR r1)) (rs (.FR r2))) (by simp)
        (fun _ => rfl) (.single ..) (fun _ ev => (single_test cmp rs _ _).1.trans ev)
    | Cnotcompfs cmp =>
      change Res.bind (freg_of a) (fun r1 => Res.bind (freg_of b)
        (fun r2 => .ok (.Pfcmp .S r1 r2 :: k))) = .ok ac at tr
      obtain ⟨r1, ha, tr⟩ := Res.bind_inversion tr
      obtain ⟨r2, hb, tr⟩ := Res.bind_inversion tr
      cases tr
      simp only [Mach.reglist, List.map_cons, List.map_nil, Function.comp_apply,
        freg_of_eq ha, freg_of_eq hb]
      exact .last (t := compare_single rs (rs (.FR r1)) (rs (.FR r2))) (by simp)
        (fun _ => rfl) (.single ..) (fun _ ev => (single_test cmp rs _ _).2.trans ev)
    | _ => contradiction

end LCC.AArch64.Asmgen
