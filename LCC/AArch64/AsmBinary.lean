/- Semantic correctness for AArch64 register-register integer instructions. -/
import LCC.AArch64.AsmExecution

namespace LCC.AArch64.Asmgen
open Asm Smallstep

/-- Machine registers may be more defined after code generation.
    In particular X15 can contain a parent frame pointer at function entry. -/
def Agree (ms : Mach.regset) (rs : Regset) : Prop :=
  ∀ r, Val.lessdef (ms r) (rs (preg_of r))

theorem Agree.set {ms : Mach.regset} {rs rs' : Regset} {r : Mreg} {rd : Ireg} {x y : Val}
    (agree : Agree ms rs) (h : preg_of r = .IR rd) (eff : Effect rs rd y rs')
    (le : Val.lessdef x y) : Agree (Mach.Regmap.set r x ms) rs' := by
  intro r'
  by_cases he : r' = r
  · subst r'
    simpa [Mach.Regmap.set, h, eff.result] using le
  · have hp : preg_of r' ≠ .IR rd := fun e => he (preg_of_injective (e.trans h.symm))
    rw [eff.preserved _ (preg_not_reserved r').2.2.2.2 hp]
    simpa [Mach.Regmap.set, he] using agree r'

theorem effect_keeps {rs t : Regset} {rd : Ireg} {v : Val} {dst : Mreg}
    (h : preg_of dst = .IR rd) (eff : Effect rs rd v t) :
    ∀ r, r ≠ dst → t (preg_of r) = rs (preg_of r) := by
  intro r ne
  exact eff.preserved _ (preg_not_reserved r).2.2.2.2
    (fun e => ne (preg_of_injective (e.trans h.symm)))

theorem ireg_of_eq {r : Mreg} {rd : Ireg} (h : ireg_of r = .ok rd) : preg_of r = .IR rd := by
  unfold ireg_of at h
  split at h <;> simp_all

/-- The total two-input integer operations that lower to a single instruction.
    The index also provides a finite description of the covered fragment. -/
inductive BinaryInt where
  | Oadd | Osub | Omul | Oand | Oor | Oxor
  | Obic | Oorn | Oeqv | Oshl | Oshr | Oshru
  | Oaddl | Osubl | Omull | Omullhs | Omullhu | Oandl
  | Oorl | Oxorl | Obicl | Oornl | Oeqvl | Oshll
  | Oshrl | Oshrlu

namespace BinaryInt

def op : BinaryInt → Operation
  | .Oadd => .Oadd
  | .Osub => .Osub
  | .Omul => .Omul
  | .Oand => .Oand
  | .Oor => .Oor
  | .Oxor => .Oxor
  | .Obic => .Obic
  | .Oorn => .Oorn
  | .Oeqv => .Oeqv
  | .Oshl => .Oshl
  | .Oshr => .Oshr
  | .Oshru => .Oshru
  | .Oaddl => .Oaddl
  | .Osubl => .Osubl
  | .Omull => .Omull
  | .Omullhs => .Omullhs
  | .Omullhu => .Omullhu
  | .Oandl => .Oandl
  | .Oorl => .Oorl
  | .Oxorl => .Oxorl
  | .Obicl => .Obicl
  | .Oornl => .Oornl
  | .Oeqvl => .Oeqvl
  | .Oshll => .Oshll
  | .Oshrl => .Oshrl
  | .Oshrlu => .Oshrlu

def eval (b : BinaryInt) (x y : Val) : Val :=
  match b with
  | .Oadd => Val.add x y
  | .Osub => Val.sub x y
  | .Omul => Val.mul x y
  | .Oand => Val.and x y
  | .Oor => Val.or x y
  | .Oxor => Val.xor x y
  | .Obic => Val.and x (Val.notint y)
  | .Oorn => Val.or x (Val.notint y)
  | .Oeqv => Val.xor x (Val.notint y)
  | .Oshl => Val.shl x y
  | .Oshr => Val.shr x y
  | .Oshru => Val.shru x y
  | .Oaddl => Val.addl x y
  | .Osubl => Val.subl x y
  | .Omull => Val.mull x y
  | .Omullhs => Val.mullhs x y
  | .Omullhu => Val.mullhu x y
  | .Oandl => Val.andl x y
  | .Oorl => Val.orl x y
  | .Oxorl => Val.xorl x y
  | .Obicl => Val.andl x (Val.notl y)
  | .Oornl => Val.orl x (Val.notl y)
  | .Oeqvl => Val.xorl x (Val.notl y)
  | .Oshll => Val.shll x y
  | .Oshrl => Val.shrl x y
  | .Oshrlu => Val.shrlu x y

def instr (b : BinaryInt) (rd r1 r2 : Ireg) : Instruction :=
  match b with
  | .Oadd => .Padd .W rd r1 r2 .SOnone
  | .Osub => .Psub .W rd r1 r2 .SOnone
  | .Omul => .Pmadd .W rd r1 r2 .XZR
  | .Oand => .Pand .W rd r1 r2 .SOnone
  | .Oor => .Porr .W rd r1 r2 .SOnone
  | .Oxor => .Peor .W rd r1 r2 .SOnone
  | .Obic => .Pbic .W rd r1 r2 .SOnone
  | .Oorn => .Porn .W rd r1 r2 .SOnone
  | .Oeqv => .Peon .W rd r1 r2 .SOnone
  | .Oshl => .Plslv .W rd r1 r2
  | .Oshr => .Pasrv .W rd r1 r2
  | .Oshru => .Plsrv .W rd r1 r2
  | .Oaddl => .Padd .X rd r1 r2 .SOnone
  | .Osubl => .Psub .X rd r1 r2 .SOnone
  | .Omull => .Pmadd .X rd r1 r2 .XZR
  | .Omullhs => .Psmulh rd r1 r2
  | .Omullhu => .Pumulh rd r1 r2
  | .Oandl => .Pand .X rd r1 r2 .SOnone
  | .Oorl => .Porr .X rd r1 r2 .SOnone
  | .Oxorl => .Peor .X rd r1 r2 .SOnone
  | .Obicl => .Pbic .X rd r1 r2 .SOnone
  | .Oornl => .Porn .X rd r1 r2 .SOnone
  | .Oeqvl => .Peon .X rd r1 r2 .SOnone
  | .Oshll => .Plslv .X rd r1 r2
  | .Oshrl => .Pasrv .X rd r1 r2
  | .Oshrlu => .Plsrv .X rd r1 r2

theorem eval_eq (b : BinaryInt) {F V : Type} (ge : LCC.Genv.T F V)
    (sp x y : Val) (m : Mem) :
    eval_operation ge sp b.op [x, y] m = some (b.eval x y) := by
  cases b <;> rfl

theorem destroyed (b : BinaryInt) : destroyed_by_op b.op = [] := by
  cases b <;> rfl

theorem transl (b : BinaryInt) (reloc : Ident → Bool) (a1 a2 dst : Mreg) (k : Code) :
    transl_op reloc b.op [a1, a2] dst k = (do
      let rd ← ireg_of dst
      let r1 ← ireg_of a1
      let r2 ← ireg_of a2
      return b.instr rd r1 r2 :: k) := by
  cases b <;> rfl

theorem eval_lessdef (b : BinaryInt) {x x' y y' : Val}
    (hx : Val.lessdef x x') (hy : Val.lessdef y y') :
    Val.lessdef (b.eval x y) (b.eval x' y') := by
  cases hx with
  | lessdef_refl =>
    cases hy with
    | lessdef_refl => exact .lessdef_refl _
    | lessdef_undef =>
      have h : b.eval x .Vundef = .Vundef := by cases b <;> cases x <;> rfl
      rw [h]
      exact .lessdef_undef _
  | lessdef_undef =>
    have h : b.eval .Vundef y = .Vundef := by cases b <;> cases y <;> rfl
    rw [h]
    exact .lessdef_undef _

private theorem madd_zero (x y : Val) : Val.add (.Vint 0) (Val.mul x y) = Val.mul x y := by
  cases x <;> cases y <;> try rfl
  simp [Val.mul, Val.add, I32.add]

private theorem madd_zero_long (x y : Val) : Val.addl (.Vlong 0) (Val.mull x y) = Val.mull x y := by
  cases x <;> cases y <;> try rfl
  simp [Val.mull, Val.addl, I64.add]

set_option maxHeartbeats 1000000 in
theorem execute (b : BinaryInt) (rel : Relocation) (ge : Asm.Genv) (f : Asm.Function)
    (rd r1 r2 : Ireg) (rs : Regset) (m : Mem) :
    exec_instr rel ge f (b.instr rd r1 r2) rs m =
      .Next (write rs (.IR rd) (b.eval (rs (.IR r1)) (rs (.IR r2)))) m := by
  cases b <;> try rfl
  · change Outcome.Next (write rs (.IR rd)
      (Val.add (.Vint 0) (Val.mul (rs (.IR r1)) (rs (.IR r2))))) m = _
    rw [madd_zero]
    rfl
  · change Outcome.Next (write rs (.IR rd)
      (Val.addl (.Vlong 0) (Val.mull (rs (.IR r1)) (rs (.IR r2))))) m = _
    rw [madd_zero_long]
    rfl

theorem steps [ExternalCalls] (b : BinaryInt) (abi : Archi.AbiKind) (rel : Relocation)
    (m : Mem) {ge : Asm.Genv} {ms : Mach.regset} {rs : Regset}
    {reloc : Ident → Bool} {a1 a2 dst : Mreg} {c k : Code}
    (tr : transl_op reloc b.op [a1, a2] dst k = .ok c)
    (loc : Located ge rs c) (agree : Agree ms rs) :
    ∃ rs', Step abi rel ge (.State rs m) E0 (.State rs' m) ∧ Located ge rs' k ∧
      rs' .SP = rs .SP ∧ SameBlock rs rs' ∧ (∀ r, r ≠ dst → rs' (preg_of r) = rs (preg_of r)) ∧
      Agree (Mach.Regmap.set dst (b.eval (ms a1) (ms a2)) ms) rs' := by
  rw [transl] at tr
  simp only [Res.bind_def, Res.pure_def] at tr
  cases hd : ireg_of dst <;> simp only [hd, Res.bind] at tr <;> try contradiction
  cases h1 : ireg_of a1 <;> simp only [h1] at tr <;> try contradiction
  cases h2 : ireg_of a2 <;> simp only [h2] at tr <;> try contradiction
  cases tr
  refine ⟨_, loc.step abi (fun f => b.execute rel ge f _ _ _ rs m), loc.next rfl, rfl, same_block_next rfl,
    effect_keeps (ireg_of_eq hd) (write_effect _ _ _), ?_⟩
  apply agree.set (ireg_of_eq hd) (write_effect _ _ _)
  have h := b.eval_lessdef (agree a1) (agree a2)
  rw [ireg_of_eq h1, ireg_of_eq h2] at h
  exact h

end BinaryInt

end LCC.AArch64.Asmgen
