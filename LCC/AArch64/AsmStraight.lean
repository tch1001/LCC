/-
  Straight-line integer code with register reuse. Derive executions in
  both semantics from the same evaluation of the input Mach code.
-/
import LCC.AArch64.AsmBinary
import LCC.AArch64.Asmgen

namespace LCC.AArch64.Asmgen
open Asm Smallstep

/-- A straight-line Mach computation ending in an integer return. The
    constructors place no restrictions on aliasing or on temporary values. -/
inductive Computes : Mach.regset → Mach.code → Int32 → Prop where
  | ret {ms n} (h : ms Mreg.R0 = Val.Vint n) :
      Computes ms [.Mreturn] n
  | int {ms dst c n} (x : Int32)
      (tail : Computes (Mach.Regmap.set dst (.Vint x) ms) c n) :
      Computes ms (.Mop (.Ointconst x) [] dst :: c) n
  | long {ms dst c n} (x : Int64)
      (tail : Computes (Mach.Regmap.set dst (.Vlong x) ms) c n) :
      Computes ms (.Mop (.Olongconst x) [] dst :: c) n
  | bin {ms dst c n} (b : BinaryInt) (a1 a2 : Mreg)
      (tail : Computes (Mach.Regmap.set dst (b.eval (ms a1) (ms a2)) ms) c n) :
      Computes ms (.Mop b.op [a1, a2] dst :: c) n

theorem Computes.mach_steps [ExternalCalls] (abi : Archi.AbiKind)
    (ret : Mach.Function → Mach.code → Ptrofs → Prop) (ge : Mach.genv)
    (stack : List Mach.Stackframe) (fb : Block) (sp : Val) (m : Mem)
    {ms : Mach.regset} {c : Mach.code} {n : Int32} (h : Computes ms c n) :
    ∃ ms', Star (Mach.Step abi ret) ge (.State stack fb sp c ms m) E0
        (.State stack fb sp [.Mreturn] ms' m) ∧ ms' .R0 = .Vint n := by
  induction h with
  | ret h => exact ⟨_, .refl _, h⟩
  | int x _ ih =>
    obtain ⟨ms', run, res⟩ := ih
    exact ⟨ms', .step (.exec_Mop _ _ _ _ _ _ _ _ _ _ _ rfl rfl) run rfl, res⟩
  | long x _ ih =>
    obtain ⟨ms', run, res⟩ := ih
    exact ⟨ms', .step (.exec_Mop _ _ _ _ _ _ _ _ _ _ _ rfl rfl) run rfl, res⟩
  | bin b a1 a2 _ ih =>
    obtain ⟨ms', run, res⟩ := ih
    exact ⟨ms', .step (.exec_Mop _ _ _ _ _ _ _ _ _ _ _
      (b.eval_eq _ _ _ _ _) (by rw [b.destroyed]; rfl)) run rfl, res⟩

theorem transl_op_inv {syms : Symbols} {f : Mach.Function} {p : Bool}
    {op : Operation} {args : List Mreg} {dst : Mreg} {c : Mach.code} {ac : Code}
    (tr : transl_code syms f (.Mop op args dst :: c) p = .ok ac) :
    ∃ k, transl_code syms f c (it1_is_parent p (.Mop op args dst)) = .ok k ∧
      transl_op syms.relocatable op args dst k = .ok ac := by
  simp only [transl_code, Res.bind_def] at tr
  cases ht : transl_code syms f c (it1_is_parent p (.Mop op args dst)) <;>
    simp only [ht, Res.bind] at tr <;> try contradiction
  exact ⟨_, rfl, tr⟩

theorem Computes.asm_steps [ExternalCalls] (abi : Archi.AbiKind) (rel : Relocation)
    (m : Mem) {ge : Asm.Genv} {syms : Symbols} {f : Mach.Function}
    {ms : Mach.regset} {c : Mach.code} {n : Int32} (h : Computes ms c n)
    {rs : Regset} {ac : Code} {p : Bool} (agree : Agree ms rs)
    (tr : transl_code syms f c p = .ok ac) (loc : Located ge rs ac) :
    ∃ rs', Star (Step abi rel) ge (.State rs m) E0 (.State rs' m) ∧
      Located ge rs' (make_epilogue f [.Pret .X30]) ∧ rs' .SP = rs .SP ∧
      rs' (.IR .X0) = .Vint n := by
  induction h generalizing rs ac p with
  | @ret ms n h =>
    change Res.ok (make_epilogue f [.Pret .X30]) = .ok ac at tr
    cases tr
    refine ⟨rs, .refl _, loc, rfl, ?_⟩
    have hr := agree .R0
    rw [h] at hr
    exact (show ∀ {v : Val}, Val.lessdef (.Vint n) v → v = .Vint n from
      fun {_} hv => by cases hv; rfl) hr
  | @int ms dst c n x tail ih =>
    obtain ⟨k, hk, hx⟩ := transl_op_inv tr
    change Res.bind (ireg_of dst) (fun rd => .ok (loadimm32 rd x k)) = .ok ac at hx
    cases hd : ireg_of dst <;> simp only [hd, Res.bind] at hx <;> try contradiction
    cases hx
    obtain ⟨t, steps, next, _, eff⟩ := loadimm32_steps abi rel m loc
    obtain ⟨u, rest, done, sp, result⟩ :=
      ih (agree.set (ireg_of_eq hd) eff (.lessdef_refl _)) hk next
    exact ⟨u, star_trans _ (plus_star _ steps) rest rfl, done,
      sp.trans (eff.preserved _ (by decide) (by simp)), result⟩
  | @long ms dst c n x tail ih =>
    obtain ⟨k, hk, hx⟩ := transl_op_inv tr
    change Res.bind (ireg_of dst) (fun rd => .ok (loadimm64 rd x k)) = .ok ac at hx
    cases hd : ireg_of dst <;> simp only [hd, Res.bind] at hx <;> try contradiction
    cases hx
    obtain ⟨t, steps, next, _, eff⟩ := loadimm64_steps abi rel m loc
    obtain ⟨u, rest, done, sp, result⟩ :=
      ih (agree.set (ireg_of_eq hd) eff (.lessdef_refl _)) hk next
    exact ⟨u, star_trans _ (plus_star _ steps) rest rfl, done,
      sp.trans (eff.preserved _ (by decide) (by simp)), result⟩
  | bin b a1 a2 _ ih =>
    obtain ⟨k, hk, hx⟩ := transl_op_inv tr
    obtain ⟨t, step, next, hsp, _, _, agree'⟩ := b.steps abi rel m hx loc agree
    obtain ⟨u, rest, done, sp, result⟩ := ih agree' hk next
    exact ⟨u, .step step rest rfl, done, sp.trans hsp, result⟩

end LCC.AArch64.Asmgen
