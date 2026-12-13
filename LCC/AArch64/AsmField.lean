/- AArch64 bitfield insert/extract lowering. -/
import LCC.AArch64.AsmLogical
import LCC.AArch64.Bitfield

namespace LCC.AArch64.Asmgen
open Asm

inductive Field where
  | Ozext (s : Int)
  | Oshlzext (s : Int) (a : Amount32)
  | Ozextshr (a : Amount32) (s : Int)
  | Osext (s : Int)
  | Oshlsext (s : Int) (a : Amount32)
  | Osextshr (a : Amount32) (s : Int)
  | Ozextl (s : Int)
  | Oshllzext (s : Int) (a : Amount64)
  | Ozextshrl (a : Amount64) (s : Int)
  | Osextl (s : Int)
  | Oshllsext (s : Int) (a : Amount64)
  | Osextshrl (a : Amount64) (s : Int)

namespace Field

def op : Field → Operation
  | .Ozext s => .Ozext s
  | .Oshlzext s a => .Oshlzext s a
  | .Ozextshr a s => .Ozextshr a s
  | .Osext s => .Osext s
  | .Oshlsext s a => .Oshlsext s a
  | .Osextshr a s => .Osextshr a s
  | .Ozextl s => .Ozextl s
  | .Oshllzext s a => .Oshllzext s a
  | .Ozextshrl a s => .Ozextshrl a s
  | .Osextl s => .Osextl s
  | .Oshllsext s a => .Oshllsext s a
  | .Osextshrl a s => .Osextshrl a s

def instr (rd ra : Ireg) : Field → Instruction
  | .Ozext s => .Pubfiz .W rd ra I32.zero s
  | .Oshlzext s a => .Pubfiz .W rd ra a (min s (32 - I32.unsigned a))
  | .Ozextshr a s => .Pubfx .W rd ra a (min s (32 - I32.unsigned a))
  | .Osext s => .Psbfiz .W rd ra I32.zero s
  | .Oshlsext s a => .Psbfiz .W rd ra a (min s (32 - I32.unsigned a))
  | .Osextshr a s => .Psbfx .W rd ra a (min s (32 - I32.unsigned a))
  | .Ozextl s => .Pubfiz .X rd ra I32.zero s
  | .Oshllzext s a => .Pubfiz .X rd ra a (min s (64 - I32.unsigned a))
  | .Ozextshrl a s => .Pubfx .X rd ra a (min s (64 - I32.unsigned a))
  | .Osextl s => .Psbfiz .X rd ra I32.zero s
  | .Oshllsext s a => .Psbfiz .X rd ra a (min s (64 - I32.unsigned a))
  | .Osextshrl a s => .Psbfx .X rd ra a (min s (64 - I32.unsigned a))

def eval (x : Val) : Field → Val
  | .Ozext s => Val.zero_ext s.toNat x
  | .Oshlzext s a => Val.shl (Val.zero_ext s.toNat x) (.Vint a)
  | .Ozextshr a s => Val.zero_ext s.toNat (Val.shru x (.Vint a))
  | .Osext s => Val.sign_ext s.toNat x
  | .Oshlsext s a => Val.shl (Val.sign_ext s.toNat x) (.Vint a)
  | .Osextshr a s => Val.sign_ext s.toNat (Val.shr x (.Vint a))
  | .Ozextl s => Val.zero_ext_l s.toNat x
  | .Oshllzext s a => Val.shll (Val.zero_ext_l s.toNat x) (.Vint a)
  | .Ozextshrl a s => Val.zero_ext_l s.toNat (Val.shrlu x (.Vint a))
  | .Osextl s => Val.sign_ext_l s.toNat x
  | .Oshllsext s a => Val.shll (Val.sign_ext_l s.toNat x) (.Vint a)
  | .Osextshrl a s => Val.sign_ext_l s.toNat (Val.shrl x (.Vint a))

def effect (x : Val) : Field → Val
  | .Ozext s => Val.shl (Val.zero_ext s.toNat x) (.Vint I32.zero)
  | .Oshlzext s a => Val.shl (Val.zero_ext (min s (32 - I32.unsigned a)).toNat x) (.Vint a)
  | .Ozextshr a s => Val.zero_ext (min s (32 - I32.unsigned a)).toNat (Val.shru x (.Vint a))
  | .Osext s => Val.shl (Val.sign_ext s.toNat x) (.Vint I32.zero)
  | .Oshlsext s a => Val.shl (Val.sign_ext (min s (32 - I32.unsigned a)).toNat x) (.Vint a)
  | .Osextshr a s => Val.sign_ext (min s (32 - I32.unsigned a)).toNat (Val.shr x (.Vint a))
  | .Ozextl s => Val.shll (Val.zero_ext_l s.toNat x) (.Vint I32.zero)
  | .Oshllzext s a => Val.shll (Val.zero_ext_l (min s (64 - I32.unsigned a)).toNat x) (.Vint a)
  | .Ozextshrl a s => Val.zero_ext_l (min s (64 - I32.unsigned a)).toNat (Val.shrlu x (.Vint a))
  | .Osextl s => Val.shll (Val.sign_ext_l s.toNat x) (.Vint I32.zero)
  | .Oshllsext s a => Val.shll (Val.sign_ext_l (min s (64 - I32.unsigned a)).toNat x) (.Vint a)
  | .Osextshrl a s => Val.sign_ext_l (min s (64 - I32.unsigned a)).toNat (Val.shrl x (.Vint a))

private theorem range32 (a : Amount32) : I32.ltu a I32.iwordsize = true := by
  rw [I32.ltu, BitVec.ult_eq_decide]
  exact decide_eq_true a.property

private theorem range64 (a : Amount64) : I32.ltu a I64.iwordsize' = true := by
  rw [I32.ltu, BitVec.ult_eq_decide]
  exact decide_eq_true a.property

private theorem zero32 : I32.ltu I32.zero I32.iwordsize = true := by decide
private theorem zero64 : I32.ltu I32.zero I64.iwordsize' = true := by decide

private theorem width32 (s : Int) (a : Amount32) :
    (min s (32 - I32.unsigned a)).toNat = min s.toNat (32 - a.val.toNat) := by
  unfold I32.unsigned
  omega

private theorem width64 (s : Int) (a : Amount64) :
    (min s (64 - I32.unsigned a)).toNat = min s.toNat (64 - a.val.toNat) := by
  unfold I32.unsigned
  omega

private theorem mixed (n : Int32) : (I64.repr (I32.unsigned n)).toNat = n.toNat := by
  simp only [I64.repr, I32.unsigned, BitVec.toNat_ofInt]
  rw [Int.emod_eq_of_lt (by omega)
    (by norm_cast; exact Nat.lt_of_lt_of_le n.isLt (by omega)), Int.toNat_natCast]

theorem effect_eq (f : Field) (x : Val) : effect x f = eval x f := by
  cases f with
  | Ozext s =>
    cases x <;> try rfl
    simp only [effect, eval, Val.zero_ext, Val.shl, zero32, if_true, I32.shl_zero]
  | Oshlzext s a =>
    cases x <;> try rfl
    simp only [effect, eval, Val.zero_ext, Val.shl, range32, if_true,
      I32.zero_ext, I32.shl, BitVec.shiftLeft_eq']
    rw [width32 s a, Bitfield.shl_zero _ _ _ a.property]
  | Ozextshr a s =>
    cases x <;> try rfl
    simp only [effect, eval, Val.zero_ext, Val.shru, range32, if_true,
      I32.zero_ext, I32.shru, BitVec.ushiftRight_eq']
    rw [width32 s a, Bitfield.zero_shru _ _ _]
  | Osext s =>
    cases x <;> try rfl
    simp only [effect, eval, Val.sign_ext, Val.shl, zero32, if_true, I32.shl_zero]
  | Oshlsext s a =>
    cases x <;> try rfl
    simp only [effect, eval, Val.sign_ext, Val.shl, range32, if_true,
      I32.sign_ext, I32.shl, BitVec.shiftLeft_eq']
    rw [width32 s a, Bitfield.shl_sign _ _ _ a.property]
  | Osextshr a s =>
    cases x <;> try rfl
    simp only [effect, eval, Val.sign_ext, Val.shr, range32, if_true,
      I32.sign_ext, I32.shr, BitVec.sshiftRight_eq']
    rw [width32 s a, Bitfield.sign_shr _ _ _ a.property]
  | Ozextl s =>
    cases x <;> try rfl
    simp only [effect, eval, Val.zero_ext_l, Val.shll, zero64, if_true, I64.shl'_zero]
  | Oshllzext s a =>
    cases x <;> try rfl
    simp only [effect, eval, Val.zero_ext_l, Val.shll, range64, if_true,
      I64.zero_ext, I64.shl', I64.shl, BitVec.shiftLeft_eq', mixed]
    rw [width64 s a, Bitfield.shl_zero _ _ _ a.property]
  | Ozextshrl a s =>
    cases x <;> try rfl
    simp only [effect, eval, Val.zero_ext_l, Val.shrlu, range64, if_true,
      I64.zero_ext, I64.shru', I64.shru, BitVec.ushiftRight_eq', mixed]
    rw [width64 s a, Bitfield.zero_shru _ _ _]
  | Osextl s =>
    cases x <;> try rfl
    simp only [effect, eval, Val.sign_ext_l, Val.shll, zero64, if_true, I64.shl'_zero]
  | Oshllsext s a =>
    cases x <;> try rfl
    simp only [effect, eval, Val.sign_ext_l, Val.shll, range64, if_true,
      I64.sign_ext, I64.shl', I64.shl, BitVec.shiftLeft_eq', mixed]
    rw [width64 s a, Bitfield.shl_sign _ _ _ a.property]
  | Osextshrl a s =>
    cases x <;> try rfl
    simp only [effect, eval, Val.sign_ext_l, Val.shrl, range64, if_true,
      I64.sign_ext, I64.shr', I64.shr, BitVec.sshiftRight_eq', mixed]
    rw [width64 s a, Bitfield.sign_shr _ _ _ a.property]

theorem eval_eq (f : Field) {F V : Type} (ge : LCC.Genv.T F V) (sp x : Val) (m : Mem) :
    eval_operation ge sp f.op [x] m = some (eval x f) := by
  cases f <;> rfl

theorem transl (f : Field) (reloc : Ident → Bool) (a dst : Mreg) (k : Code) :
    transl_op reloc f.op [a] dst k = Res.bind (ireg_of dst) (fun rd =>
      Res.bind (ireg_of a) (fun ra => .ok (instr rd ra f :: k))) := by
  cases f <;> rfl

theorem exec (f : Field) (rel : Relocation) (ge : Asm.Genv) (rs : Regset)
    (rd ra : Ireg) (tf : Asm.Function) (m : Mem) :
    exec_instr rel ge tf (instr rd ra f) rs m =
      .Next (write rs (.IR rd) (eval (rs (.IR ra)) f)) m := by
  rw [← effect_eq]
  cases f <;> rfl

theorem value (f : Field) (ge : Asm.Genv) (rs : Regset) (a : Mreg) :
    register_value ge rs f.op [a] = eval (rs (preg_of a)) f := by
  cases f <;> rfl

theorem lessdef (f : Field) {sg : Mach.genv} {ge : Asm.Genv} {ms : Mach.regset}
    {rs : Regset} {m : Mem} {sp x : Val} {a : Mreg} (agree : Agree ms rs)
    (ev : eval_operation sg sp f.op (Mach.reglist ms [a]) m = some x) :
    Val.lessdef x (register_value ge rs f.op [a]) := by
  rw [value]
  change eval_operation sg sp f.op [ms a] m = some x at ev
  rw [eval_eq] at ev
  cases ev
  exact unary_le (fun x => eval x f) (by cases f <;> rfl) (agree a)

theorem plan (f : Field) (rel : Relocation) (ge : Asm.Genv) (rs : Regset)
    {reloc : Ident → Bool} {a dst : Mreg} {k ac : Code}
    (tr : transl_op reloc f.op [a] dst k = .ok ac) :
    Writes rel ge (preg_of dst) (register_value ge rs f.op [a]) k ac rs := by
  rw [transl] at tr
  obtain ⟨rd, hd, h⟩ := Res.bind_inversion tr
  obtain ⟨ra, ha, h⟩ := Res.bind_inversion h
  cases h
  rw [value, ireg_of_eq hd, ireg_of_eq ha]
  exact .last (by cases f <;> simp [instr]) (f.exec rel ge rs rd ra)

end Field
end LCC.AArch64.Asmgen
