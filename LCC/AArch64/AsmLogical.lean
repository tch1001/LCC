/- Logical immediates. Constants that cannot use the AArch64 mask
   encoding are loaded in X16 before the register form is executed. -/
import LCC.AArch64.AsmShift

namespace LCC.AArch64.Asmgen
open Asm

inductive Logical : Operation → List Mreg → Prop where
  | Oandimm (n : Int32) (a : Mreg) : Logical (.Oandimm n) [a]
  | Oorimm (n : Int32) (a : Mreg) : Logical (.Oorimm n) [a]
  | Oxorimm (n : Int32) (a : Mreg) : Logical (.Oxorimm n) [a]
  | Oandlimm (n : Int64) (a : Mreg) : Logical (.Oandlimm n) [a]
  | Oorlimm (n : Int64) (a : Mreg) : Logical (.Oorlimm n) [a]
  | Oxorlimm (n : Int64) (a : Mreg) : Logical (.Oxorlimm n) [a]

theorem Logical.destroyed {op : Operation} {args : List Mreg} (ok : Logical op args) :
    destroyed_by_op op = [] := by cases ok <;> rfl

theorem Logical.lessdef {op : Operation} {args : List Mreg} (ok : Logical op args)
    {sg : Mach.genv} {ge : Asm.Genv} {ms : Mach.regset} {rs : Regset} {m : Mem} {sp x : Val}
    (agree : Agree ms rs) (eval : eval_operation sg sp op (Mach.reglist ms args) m = some x) :
    Val.lessdef x (register_value ge rs op args) := by
  cases ok with
  | Oandimm n a => cases eval; exact BinaryInt.eval_lessdef .Oand (agree a) (.lessdef_refl _)
  | Oorimm n a => cases eval; exact BinaryInt.eval_lessdef .Oor (agree a) (.lessdef_refl _)
  | Oxorimm n a => cases eval; exact BinaryInt.eval_lessdef .Oxor (agree a) (.lessdef_refl _)
  | Oandlimm n a => cases eval; exact BinaryInt.eval_lessdef .Oandl (agree a) (.lessdef_refl _)
  | Oorlimm n a => cases eval; exact BinaryInt.eval_lessdef .Oorl (agree a) (.lessdef_refl _)
  | Oxorlimm n a => cases eval; exact BinaryInt.eval_lessdef .Oxorl (agree a) (.lessdef_refl _)

private theorem logical_plan (rel : Relocation) (ge : Asm.Genv) (rs : Regset)
    (rd ra : Ireg) (k : Code) (safe : ra ≠ .X16)
    (test : Bool) (load : Code → Code) (imm reg : Instruction) (x : Val) (f : Val → Val → Val)
    (moves : ∀ tail, ∃ t, Executes exec_move (load tail) rs tail t ∧ Effect rs .X16 x t)
    (plain₁ : ∀ l, imm ≠ .Plabel l) (plain₂ : ∀ l, reg ≠ .Plabel l)
    (immediate : ∀ tf m, exec_instr rel ge tf imm rs m =
      .Next (write rs (.IR rd) (f (rs (.IR ra)) x)) m)
    (register : ∀ t tf m, exec_instr rel ge tf reg t m =
      .Next (write t (.IR rd) (f (t (.IR ra)) (t (.IR .X16)))) m) :
    Writes rel ge (.IR rd) (f (rs (.IR ra)) x) k
      (if test then imm :: k else load (reg :: k)) rs := by
  split
  · exact .last plain₁ immediate
  · obtain ⟨t, run, eff⟩ := moves (reg :: k)
    refine .moves run eff (.last plain₂ ?_)
    intro tf m
    rw [register, eff.preserved _ (by simp) (by simp [safe]), eff.result]

theorem Logical.plan {op : Operation} {args : List Mreg} (ok : Logical op args)
    (rel : Relocation) (ge : Asm.Genv) (rs : Regset) {reloc : Ident → Bool}
    {dst : Mreg} {k ac : Code} (tr : transl_op reloc op args dst k = .ok ac) :
    Writes rel ge (preg_of dst) (register_value ge rs op args) k ac rs := by
  cases ok
  case Oandimm n a =>
    change Res.bind (ireg_of dst) (fun rd => Res.bind (ireg_of a) (fun ra =>
      .ok (logicalimm32 (Instruction.Pandimm .W) (Instruction.Pand .W) rd ra n k))) = .ok ac at tr
    obtain ⟨rd, hd, h⟩ := Res.bind_inversion tr
    obtain ⟨ra, ha, h⟩ := Res.bind_inversion h
    cases h
    change Writes _ _ _ (Val.and (rs (preg_of a)) (.Vint n)) _ _ _
    rw [ireg_of_eq hd, ireg_of_eq ha]
    refine logical_plan rel ge rs rd ra k ?_ (is_logical_imm32 n) (loadimm32 .X16 n)
      (.Pandimm .W rd ra (I32.unsigned n)) (.Pand .W rd ra .X16 .SOnone)
      (.Vint n) Val.and (fun t => loadimm32_correct .X16 n t rs) (by simp) (by simp) ?_ (by intros; rfl)
    · exact fun e => (preg_not_reserved a).1 ((ireg_of_eq ha).trans (congrArg Preg.IR e))
    · intro tf m
      change Outcome.Next (write rs (.IR rd) (Val.and (rs (.IR ra)) (.Vint (I32.repr (I32.unsigned n))))) m = _
      rw [I32.repr_unsigned]
  case Oorimm n a =>
    change Res.bind (ireg_of dst) (fun rd => Res.bind (ireg_of a) (fun ra =>
      .ok (logicalimm32 (Instruction.Porrimm .W) (Instruction.Porr .W) rd ra n k))) = .ok ac at tr
    obtain ⟨rd, hd, h⟩ := Res.bind_inversion tr
    obtain ⟨ra, ha, h⟩ := Res.bind_inversion h
    cases h
    change Writes _ _ _ (Val.or (rs (preg_of a)) (.Vint n)) _ _ _
    rw [ireg_of_eq hd, ireg_of_eq ha]
    refine logical_plan rel ge rs rd ra k ?_ (is_logical_imm32 n) (loadimm32 .X16 n)
      (.Porrimm .W rd ra (I32.unsigned n)) (.Porr .W rd ra .X16 .SOnone)
      (.Vint n) Val.or (fun t => loadimm32_correct .X16 n t rs) (by simp) (by simp) ?_ (by intros; rfl)
    · exact fun e => (preg_not_reserved a).1 ((ireg_of_eq ha).trans (congrArg Preg.IR e))
    · intro tf m
      change Outcome.Next (write rs (.IR rd) (Val.or (rs (.IR ra)) (.Vint (I32.repr (I32.unsigned n))))) m = _
      rw [I32.repr_unsigned]
  case Oxorimm n a =>
    change Res.bind (ireg_of dst) (fun rd => Res.bind (ireg_of a) (fun ra =>
      .ok (logicalimm32 (Instruction.Peorimm .W) (Instruction.Peor .W) rd ra n k))) = .ok ac at tr
    obtain ⟨rd, hd, h⟩ := Res.bind_inversion tr
    obtain ⟨ra, ha, h⟩ := Res.bind_inversion h
    cases h
    change Writes _ _ _ (Val.xor (rs (preg_of a)) (.Vint n)) _ _ _
    rw [ireg_of_eq hd, ireg_of_eq ha]
    refine logical_plan rel ge rs rd ra k ?_ (is_logical_imm32 n) (loadimm32 .X16 n)
      (.Peorimm .W rd ra (I32.unsigned n)) (.Peor .W rd ra .X16 .SOnone)
      (.Vint n) Val.xor (fun t => loadimm32_correct .X16 n t rs) (by simp) (by simp) ?_ (by intros; rfl)
    · exact fun e => (preg_not_reserved a).1 ((ireg_of_eq ha).trans (congrArg Preg.IR e))
    · intro tf m
      change Outcome.Next (write rs (.IR rd) (Val.xor (rs (.IR ra)) (.Vint (I32.repr (I32.unsigned n))))) m = _
      rw [I32.repr_unsigned]
  case Oandlimm n a =>
    change Res.bind (ireg_of dst) (fun rd => Res.bind (ireg_of a) (fun ra =>
      .ok (logicalimm64 (Instruction.Pandimm .X) (Instruction.Pand .X) rd ra n k))) = .ok ac at tr
    obtain ⟨rd, hd, h⟩ := Res.bind_inversion tr
    obtain ⟨ra, ha, h⟩ := Res.bind_inversion h
    cases h
    change Writes _ _ _ (Val.andl (rs (preg_of a)) (.Vlong n)) _ _ _
    rw [ireg_of_eq hd, ireg_of_eq ha]
    refine logical_plan rel ge rs rd ra k ?_ (is_logical_imm64 n) (loadimm64 .X16 n)
      (.Pandimm .X rd ra (I64.unsigned n)) (.Pand .X rd ra .X16 .SOnone)
      (.Vlong n) Val.andl (fun t => loadimm64_correct .X16 n t rs) (by simp) (by simp) ?_ (by intros; rfl)
    · exact fun e => (preg_not_reserved a).1 ((ireg_of_eq ha).trans (congrArg Preg.IR e))
    · intro tf m
      change Outcome.Next (write rs (.IR rd) (Val.andl (rs (.IR ra)) (.Vlong (I64.repr (I64.unsigned n))))) m = _
      rw [I64.repr_unsigned]
  case Oorlimm n a =>
    change Res.bind (ireg_of dst) (fun rd => Res.bind (ireg_of a) (fun ra =>
      .ok (logicalimm64 (Instruction.Porrimm .X) (Instruction.Porr .X) rd ra n k))) = .ok ac at tr
    obtain ⟨rd, hd, h⟩ := Res.bind_inversion tr
    obtain ⟨ra, ha, h⟩ := Res.bind_inversion h
    cases h
    change Writes _ _ _ (Val.orl (rs (preg_of a)) (.Vlong n)) _ _ _
    rw [ireg_of_eq hd, ireg_of_eq ha]
    refine logical_plan rel ge rs rd ra k ?_ (is_logical_imm64 n) (loadimm64 .X16 n)
      (.Porrimm .X rd ra (I64.unsigned n)) (.Porr .X rd ra .X16 .SOnone)
      (.Vlong n) Val.orl (fun t => loadimm64_correct .X16 n t rs) (by simp) (by simp) ?_ (by intros; rfl)
    · exact fun e => (preg_not_reserved a).1 ((ireg_of_eq ha).trans (congrArg Preg.IR e))
    · intro tf m
      change Outcome.Next (write rs (.IR rd) (Val.orl (rs (.IR ra)) (.Vlong (I64.repr (I64.unsigned n))))) m = _
      rw [I64.repr_unsigned]
  case Oxorlimm n a =>
    change Res.bind (ireg_of dst) (fun rd => Res.bind (ireg_of a) (fun ra =>
      .ok (logicalimm64 (Instruction.Peorimm .X) (Instruction.Peor .X) rd ra n k))) = .ok ac at tr
    obtain ⟨rd, hd, h⟩ := Res.bind_inversion tr
    obtain ⟨ra, ha, h⟩ := Res.bind_inversion h
    cases h
    change Writes _ _ _ (Val.xorl (rs (preg_of a)) (.Vlong n)) _ _ _
    rw [ireg_of_eq hd, ireg_of_eq ha]
    refine logical_plan rel ge rs rd ra k ?_ (is_logical_imm64 n) (loadimm64 .X16 n)
      (.Peorimm .X rd ra (I64.unsigned n)) (.Peor .X rd ra .X16 .SOnone)
      (.Vlong n) Val.xorl (fun t => loadimm64_correct .X16 n t rs) (by simp) (by simp) ?_ (by intros; rfl)
    · exact fun e => (preg_not_reserved a).1 ((ireg_of_eq ha).trans (congrArg Preg.IR e))
    · intro tf m
      change Outcome.Next (write rs (.IR rd) (Val.xorl (rs (.IR ra)) (.Vlong (I64.repr (I64.unsigned n))))) m = _
      rw [I64.repr_unsigned]

end LCC.AArch64.Asmgen
