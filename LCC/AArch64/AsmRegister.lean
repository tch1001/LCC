/- Address, move, truncation and add-immediate operations. -/
import LCC.AArch64.AsmExtended

namespace LCC.AArch64.Asmgen
open Asm Smallstep

inductive RegisterOp : Operation → List Mreg → Prop where
  | field (f : Field) (r : Mreg) : RegisterOp f.op [r]
  | extend (ext : Extension) (n : Amount64) (r : Mreg) : RegisterOp (.Oextend ext n) [r]
  | addext (ext : Extension) (n : Amount64) (a b : Mreg) : RegisterOp (.Oaddlext ext n) [a, b]
  | subext (ext : Extension) (n : Amount64) (a b : Mreg) : RegisterOp (.Osublext ext n) [a, b]
  | logical {op args} (ok : Logical op args) : RegisterOp op args
  | shifted {op args} (ok : Shifted op args) : RegisterOp op args
  | scalar {op args} (ok : ScalarOp op args) : RegisterOp op args
  | float (f : Float) : RegisterOp (.Ofloatconst f) []
  | single (f : Float32') : RegisterOp (.Osingleconst f) []
  | move (r : Mreg) : RegisterOp .Omove [r]
  | low (r : Mreg) : RegisterOp .Olowlong [r]
  | add (n : Int32) (r : Mreg) : RegisterOp (.Oaddimm n) [r]
  | addl (n : Int64) (r : Mreg) : RegisterOp (.Oaddlimm n) [r]
  | stack (ofs : Ptrofs) : RegisterOp (.Oaddrstack ofs) []
  | symbol (id : Ident) (ofs : Ptrofs) : RegisterOp (.Oaddrsymbol id ofs) []

theorem RegisterOp.destroyed {op : Operation} {args : List Mreg} (ok : RegisterOp op args) :
    destroyed_by_op op = [] := by
  cases ok with
  | field f => cases f <;> rfl
  | logical ok => exact ok.destroyed
  | shifted ok => exact ok.destroyed
  | scalar ok => exact ok.destroyed
  | _ => rfl

theorem RegisterOp.lessdef {op : Operation} {args : List Mreg} (ok : RegisterOp op args)
    {sg : Mach.genv} {ge : Asm.Genv} {ms : Mach.regset} {rs : Regset} {m : Mem} {sp x : Val}
    (sym : ∀ id, LCC.Genv.find_symbol ge id = LCC.Genv.find_symbol sg id)
    (agree : Agree ms rs) (hsp : rs .SP = sp)
    (eval : eval_operation sg sp op (Mach.reglist ms args) m = some x) :
    Val.lessdef x (register_value ge rs op args) := by
  cases ok with
  | field f => exact f.lessdef agree eval
  | extend ext n r => cases eval; exact extend_le ext n (agree r)
  | addext ext n a b =>
    cases eval
    exact BinaryInt.eval_lessdef .Oaddl (agree a) (extend_le ext n (agree b))
  | subext ext n a b =>
    cases eval
    exact BinaryInt.eval_lessdef .Osubl (agree a) (extend_le ext n (agree b))
  | logical ok => exact ok.lessdef agree eval
  | shifted ok => exact ok.lessdef agree eval
  | scalar ok => exact ok.lessdef agree eval
  | float | single => cases eval; exact .lessdef_refl _
  | move r => cases eval; exact agree r
  | low r => cases eval; exact Val.loword_lessdef _ _ (agree r)
  | add n r => cases eval; exact Val.add_lessdef _ _ _ _ (agree r) (.lessdef_refl _)
  | addl n r => cases eval; exact Val.addl_lessdef _ _ _ _ (agree r) (.lessdef_refl _)
  | stack | symbol =>
    unfold register_value
    rw [eval_operation_preserved sg ge sym, hsp]
    cases eval
    exact .lessdef_refl _

set_option maxHeartbeats 500000 in
theorem RegisterOp.plan {op : Operation} {args : List Mreg} (ok : RegisterOp op args)
    (rel : Relocation) (ge : Asm.Genv) (rs : Regset) {b : Block} {p : Ptrofs}
    (sp : rs .SP = .Vptr b p) {reloc : Ident → Bool} {dst : Mreg} {k ac : Code}
    (tr : transl_op reloc op args dst k = .ok ac) :
    Writes rel ge (preg_of dst) (register_value ge rs op args) k ac rs := by
  cases ok with
  | field f => exact f.plan rel ge rs tr
  | extend ext n a =>
    change Res.bind (ireg_of dst) (fun rd => Res.bind (ireg_of a)
      (fun ra => .ok (move_extended rd ra ext n k))) = .ok ac at tr
    obtain ⟨rd, hd, h⟩ := Res.bind_inversion tr
    obtain ⟨ra, ha, h⟩ := Res.bind_inversion h
    cases h
    change Writes _ _ _ (AArch64.eval_extend ext (rs (preg_of a)) n) _ _ _
    rw [ireg_of_eq hd, ireg_of_eq ha]
    exact move_extended_plan rel ge rs rd ext n k ra
  | addext ext n a b =>
    change Res.bind (ireg_of dst) (fun rd => Res.bind (ireg_of a) (fun ra =>
      Res.bind (ireg_of b) (fun rb => .ok
        (arith_extended Instruction.Paddext (Instruction.Padd .X) rd ra rb ext n k)))) = .ok ac at tr
    obtain ⟨rd, hd, h⟩ := Res.bind_inversion tr
    obtain ⟨ra, ha, h⟩ := Res.bind_inversion h
    obtain ⟨rb, hb, h⟩ := Res.bind_inversion h
    cases h
    change Writes _ _ _ (Val.addl (rs (preg_of a)) (AArch64.eval_extend ext (rs (preg_of b)) n)) _ _ _
    rw [ireg_of_eq hd, ireg_of_eq ha, ireg_of_eq hb]
    exact arith_extended_plan rel ge rs rd ext n k ra rb
      (fun e => (preg_not_reserved a).1 ((ireg_of_eq ha).trans (congrArg Preg.IR e))) false
  | subext ext n a b =>
    change Res.bind (ireg_of dst) (fun rd => Res.bind (ireg_of a) (fun ra =>
      Res.bind (ireg_of b) (fun rb => .ok
        (arith_extended Instruction.Psubext (Instruction.Psub .X) rd ra rb ext n k)))) = .ok ac at tr
    obtain ⟨rd, hd, h⟩ := Res.bind_inversion tr
    obtain ⟨ra, ha, h⟩ := Res.bind_inversion h
    obtain ⟨rb, hb, h⟩ := Res.bind_inversion h
    cases h
    change Writes _ _ _ (Val.subl (rs (preg_of a)) (AArch64.eval_extend ext (rs (preg_of b)) n)) _ _ _
    rw [ireg_of_eq hd, ireg_of_eq ha, ireg_of_eq hb]
    exact arith_extended_plan rel ge rs rd ext n k ra rb
      (fun e => (preg_not_reserved a).1 ((ireg_of_eq ha).trans (congrArg Preg.IR e))) true
  | logical ok => exact ok.plan rel ge rs tr
  | shifted ok => exact ok.plan rel ge rs tr
  | scalar ok => exact ok.plan rel ge rs tr
  | float f =>
    change Res.bind (freg_of dst) (fun rd => .ok
      ((if f = Float.zero then Instruction.Pfmovi .D rd .XZR else .Pfmovimmd rd f) :: k)) = .ok ac at tr
    obtain ⟨rd, hd, tr⟩ := Res.bind_inversion tr
    cases tr
    rw [freg_of_eq hd]
    split
    next he => subst f; exact .last (by simp) (fun _ _ => rfl)
    next => exact .literal (by simp) (fun _ _ => rfl)
  | single f =>
    change Res.bind (freg_of dst) (fun rd => .ok
      ((if f = Float32'.zero then Instruction.Pfmovi .S rd .XZR else .Pfmovimms rd f) :: k)) = .ok ac at tr
    obtain ⟨rd, hd, tr⟩ := Res.bind_inversion tr
    cases tr
    rw [freg_of_eq hd]
    split
    next he => subst f; exact .last (by simp) (fun _ _ => rfl)
    next => exact .literal (by simp) (fun _ _ => rfl)
  | move r =>
    change Writes _ _ _ (rs (preg_of r)) _ _ _
    change (match preg_of dst, preg_of r with
      | .IR rd, .IR ra => Res.ok (Instruction.Pmov rd ra :: k)
      | .FR rd, .FR ra => Res.ok (Instruction.Pfmov rd ra :: k)
      | _, _ => Res.error (msg "Asmgen.Omove")) = .ok ac at tr
    cases hd : preg_of dst <;> cases hr : preg_of r <;>
      simp only [hd, hr] at tr <;> try contradiction
    all_goals cases tr; exact .last (by simp) (fun _ _ => rfl)
  | low r =>
    change Res.bind (ireg_of dst) (fun rd => Res.bind (ireg_of r) (fun ra =>
      if rd ≠ ra then Res.assertionFailed else .ok (.Pcvtx2w rd :: k))) = .ok ac at tr
    cases hd : ireg_of dst <;> simp only [hd, Res.bind] at tr <;> try contradiction
    cases hr : ireg_of r <;> simp only [hr] at tr <;> try contradiction
    split at tr
    · contradiction
    next he =>
      have := Classical.byContradiction he
      subst_vars
      cases tr
      change Writes _ _ _ (Val.loword (rs (preg_of r))) _ _ _
      rw [ireg_of_eq hd, ireg_of_eq hr]
      exact .last (by simp) (fun _ _ => rfl)
  | add n r =>
    change Writes _ _ _ (Val.add (rs (preg_of r)) (.Vint n)) _ _ _
    change Res.bind (ireg_of dst) (fun rd => Res.bind (ireg_of r)
      (fun ra => .ok (addimm32 rd ra n k))) = .ok ac at tr
    cases hd : ireg_of dst <;> simp only [hd, Res.bind] at tr <;> try contradiction
    cases hr : ireg_of r <;> simp only [hr] at tr <;> try contradiction
    cases tr
    rw [ireg_of_eq hd, ireg_of_eq hr]
    exact addimm32_plan rel ge _ k rs _ n
      (fun h => (preg_not_reserved r).1 ((ireg_of_eq hr).trans (congrArg Preg.IR h)))
  | addl n r =>
    change Writes _ _ _ (Val.addl (rs (preg_of r)) (.Vlong n)) _ _ _
    change Res.bind (ireg_of dst) (fun rd => Res.bind (ireg_of r)
      (fun ra => .ok (addimm64 rd ra n k))) = .ok ac at tr
    cases hd : ireg_of dst <;> simp only [hd, Res.bind] at tr <;> try contradiction
    cases hr : ireg_of r <;> simp only [hr] at tr <;> try contradiction
    cases tr
    rename_i rd src
    rw [ireg_of_eq hd, ireg_of_eq hr]
    exact addimm64_plan rel ge rd k rs src n
      (fun h => (preg_not_reserved r).1 ((ireg_of_eq hr).trans h))
  | stack ofs =>
    change Writes _ _ _ (Val.offset_ptr (rs .SP) ofs) _ _ _
    change Res.bind (ireg_of dst) (fun rd =>
      .ok (addimm64 rd .XSP (POfs.to_int64 ofs) k)) = .ok ac at tr
    cases hd : ireg_of dst <;> simp only [hd, Res.bind] at tr <;> try contradiction
    cases tr
    rename_i rd
    rw [ireg_of_eq hd, POfs.to_int64_eq]
    have h := addimm64_plan rel ge rd k rs .XSP ofs (by decide)
    simpa only [preg_of_iregsp, sp, Val.offset_ptr, Val.addl, LCC.Archi.ptr64, POfs.of_int64_eq,
      if_true] using h
  | symbol id ofs =>
    change Writes _ _ _ (LCC.Genv.symbol_address ge id ofs) _ _ _
    change Res.bind (ireg_of dst) (fun rd =>
      .ok (loadsymbol reloc rd id ofs k)) = .ok ac at tr
    cases hd : ireg_of dst <;> simp only [hd, Res.bind] at tr <;> try contradiction
    cases tr
    rw [ireg_of_eq hd]
    exact loadsymbol_plan rel ge _ k rs _ id ofs
      (fun h => (preg_not_reserved dst).1 ((ireg_of_eq hd).trans (congrArg Preg.IR h)))

end LCC.AArch64.Asmgen
