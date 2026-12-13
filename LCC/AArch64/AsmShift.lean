/- Shifted operands and integer negation/complement. -/
import LCC.AArch64.AsmScalar

namespace LCC.AArch64.Asmgen
open Asm

theorem shift_le (s : Shift) (n : Amount32) {x y : Val} (le : Val.lessdef x y) :
    Val.lessdef (eval_shift s x n) (eval_shift s y n) := by
  cases le
  · exact .lessdef_refl _
  · cases s <;> exact .lessdef_undef _

theorem shiftl_le (s : Shift) (n : Amount64) {x y : Val} (le : Val.lessdef x y) :
    Val.lessdef (eval_shiftl s x n) (eval_shiftl s y n) := by
  cases le
  · exact .lessdef_refl _
  · cases s <;> exact .lessdef_undef _

theorem eval_transl_shift (s : Shift) (n : Amount32) (x : Val) :
    eval_shift_op_int x (transl_shift s n) = eval_shift s x n := by cases s <;> rfl

theorem eval_transl_shiftl (s : Shift) (n : Amount64) (x : Val) :
    eval_shift_op_long x (transl_shift s n) = eval_shiftl s x n := by cases s <;> rfl

private theorem shift_zero_or (s : Shift) (n : Amount32) (x : Val) :
    Val.or (.Vint I32.zero) (eval_shift s x n) = eval_shift s x n := by
  cases x <;> cases s <;> try rfl
  all_goals
    simp [eval_shift, Val.shl, Val.shru, Val.shr, Val.ror]
    try split
    all_goals simp [Val.or, I32.or, show I32.zero = 0 from rfl]

private theorem shiftl_zero_or (s : Shift) (n : Amount64) (x : Val) :
    Val.orl (.Vlong I64.zero) (eval_shiftl s x n) = eval_shiftl s x n := by
  cases x <;> cases s <;> try rfl
  all_goals
    simp [eval_shiftl, Val.shll, Val.shrlu, Val.shrl, Val.rorl]
    try split
    all_goals simp [Val.orl, I64.or, show I64.zero = 0 from rfl]

private theorem zero_orn (x : Val) :
    Val.or (.Vint I32.zero) (Val.notint x) = Val.notint x := by
  cases x <;> try rfl
  simp [Val.or, Val.notint, I32.or, show I32.zero = 0 from rfl]

private theorem zero_ornl (x : Val) :
    Val.orl (.Vlong I64.zero) (Val.notl x) = Val.notl x := by
  cases x <;> try rfl
  simp [Val.orl, Val.notl, I64.or, show I64.zero = 0 from rfl]

private theorem zero_sub (x : Val) : Val.sub (.Vint I32.zero) x = Val.negint x :=
  Val.sub_zero_r x

private theorem zero_subl (x : Val) : Val.subl (.Vlong I64.zero) x = Val.negl x := by
  cases x <;> rfl

inductive Shifted : Operation → List Mreg → Prop where
  | Oaddshift (s : Shift) (n : Amount32) (a b : Mreg) : Shifted (.Oaddshift s n) [a, b]
  | Osubshift (s : Shift) (n : Amount32) (a b : Mreg) : Shifted (.Osubshift s n) [a, b]
  | Oandshift (s : Shift) (n : Amount32) (a b : Mreg) : Shifted (.Oandshift s n) [a, b]
  | Oorshift (s : Shift) (n : Amount32) (a b : Mreg) : Shifted (.Oorshift s n) [a, b]
  | Oxorshift (s : Shift) (n : Amount32) (a b : Mreg) : Shifted (.Oxorshift s n) [a, b]
  | Obicshift (s : Shift) (n : Amount32) (a b : Mreg) : Shifted (.Obicshift s n) [a, b]
  | Oornshift (s : Shift) (n : Amount32) (a b : Mreg) : Shifted (.Oornshift s n) [a, b]
  | Oeqvshift (s : Shift) (n : Amount32) (a b : Mreg) : Shifted (.Oeqvshift s n) [a, b]
  | Oshift (s : Shift) (n : Amount32) (a : Mreg) : Shifted (.Oshift s n) [a]
  | Onot (a : Mreg) : Shifted (.Onot) [a]
  | Onotshift (s : Shift) (n : Amount32) (a : Mreg) : Shifted (.Onotshift s n) [a]
  | Oneg (a : Mreg) : Shifted (.Oneg) [a]
  | Onegshift (s : Shift) (n : Amount32) (a : Mreg) : Shifted (.Onegshift s n) [a]
  | Oaddlshift (s : Shift) (n : Amount64) (a b : Mreg) : Shifted (.Oaddlshift s n) [a, b]
  | Osublshift (s : Shift) (n : Amount64) (a b : Mreg) : Shifted (.Osublshift s n) [a, b]
  | Oandlshift (s : Shift) (n : Amount64) (a b : Mreg) : Shifted (.Oandlshift s n) [a, b]
  | Oorlshift (s : Shift) (n : Amount64) (a b : Mreg) : Shifted (.Oorlshift s n) [a, b]
  | Oxorlshift (s : Shift) (n : Amount64) (a b : Mreg) : Shifted (.Oxorlshift s n) [a, b]
  | Obiclshift (s : Shift) (n : Amount64) (a b : Mreg) : Shifted (.Obiclshift s n) [a, b]
  | Oornlshift (s : Shift) (n : Amount64) (a b : Mreg) : Shifted (.Oornlshift s n) [a, b]
  | Oeqvlshift (s : Shift) (n : Amount64) (a b : Mreg) : Shifted (.Oeqvlshift s n) [a, b]
  | Oshiftl (s : Shift) (n : Amount64) (a : Mreg) : Shifted (.Oshiftl s n) [a]
  | Onotl (a : Mreg) : Shifted (.Onotl) [a]
  | Onotlshift (s : Shift) (n : Amount64) (a : Mreg) : Shifted (.Onotlshift s n) [a]
  | Onegl (a : Mreg) : Shifted (.Onegl) [a]
  | Oneglshift (s : Shift) (n : Amount64) (a : Mreg) : Shifted (.Oneglshift s n) [a]

theorem Shifted.destroyed {op : Operation} {args : List Mreg} (ok : Shifted op args) :
    destroyed_by_op op = [] := by cases ok <;> rfl

theorem Shifted.lessdef {op : Operation} {args : List Mreg} (ok : Shifted op args)
    {sg : Mach.genv} {ge : Asm.Genv} {ms : Mach.regset} {rs : Regset} {m : Mem} {sp x : Val}
    (agree : Agree ms rs) (eval : eval_operation sg sp op (Mach.reglist ms args) m = some x) :
    Val.lessdef x (register_value ge rs op args) := by
  have source : x = Val.maketotal (eval_operation sg sp op (Mach.reglist ms args) m) := by
    rw [eval]; rfl
  rw [source]
  cases ok with
  | Oaddshift s n a b => exact BinaryInt.eval_lessdef .Oadd (agree a) (shift_le s n (agree b))
  | Osubshift s n a b => exact BinaryInt.eval_lessdef .Osub (agree a) (shift_le s n (agree b))
  | Oandshift s n a b => exact BinaryInt.eval_lessdef .Oand (agree a) (shift_le s n (agree b))
  | Oorshift s n a b => exact BinaryInt.eval_lessdef .Oor (agree a) (shift_le s n (agree b))
  | Oxorshift s n a b => exact BinaryInt.eval_lessdef .Oxor (agree a) (shift_le s n (agree b))
  | Obicshift s n a b => exact BinaryInt.eval_lessdef .Obic (agree a) (shift_le s n (agree b))
  | Oornshift s n a b => exact BinaryInt.eval_lessdef .Oorn (agree a) (shift_le s n (agree b))
  | Oeqvshift s n a b => exact BinaryInt.eval_lessdef .Oeqv (agree a) (shift_le s n (agree b))
  | Oshift s n a => exact shift_le s n (agree a)
  | Onot a => exact unary_le Val.notint rfl (agree a)
  | Onotshift s n a => exact unary_le Val.notint rfl (shift_le s n (agree a))
  | Oneg a => exact unary_le Val.negint rfl (agree a)
  | Onegshift s n a => exact unary_le Val.negint rfl (shift_le s n (agree a))
  | Oaddlshift s n a b => exact BinaryInt.eval_lessdef .Oaddl (agree a) (shiftl_le s n (agree b))
  | Osublshift s n a b => exact BinaryInt.eval_lessdef .Osubl (agree a) (shiftl_le s n (agree b))
  | Oandlshift s n a b => exact BinaryInt.eval_lessdef .Oandl (agree a) (shiftl_le s n (agree b))
  | Oorlshift s n a b => exact BinaryInt.eval_lessdef .Oorl (agree a) (shiftl_le s n (agree b))
  | Oxorlshift s n a b => exact BinaryInt.eval_lessdef .Oxorl (agree a) (shiftl_le s n (agree b))
  | Obiclshift s n a b => exact BinaryInt.eval_lessdef .Obicl (agree a) (shiftl_le s n (agree b))
  | Oornlshift s n a b => exact BinaryInt.eval_lessdef .Oornl (agree a) (shiftl_le s n (agree b))
  | Oeqvlshift s n a b => exact BinaryInt.eval_lessdef .Oeqvl (agree a) (shiftl_le s n (agree b))
  | Oshiftl s n a => exact shiftl_le s n (agree a)
  | Onotl a => exact unary_le Val.notl rfl (agree a)
  | Onotlshift s n a => exact unary_le Val.notl rfl (shiftl_le s n (agree a))
  | Onegl a => exact unary_le Val.negl rfl (agree a)
  | Oneglshift s n a => exact unary_le Val.negl rfl (shiftl_le s n (agree a))

set_option maxHeartbeats 1500000 in
theorem Shifted.plan {op : Operation} {args : List Mreg} (ok : Shifted op args)
    (rel : Relocation) (ge : Asm.Genv) (rs : Regset) {reloc : Ident → Bool}
    {dst : Mreg} {k ac : Code} (tr : transl_op reloc op args dst k = .ok ac) :
    Writes rel ge (preg_of dst) (register_value ge rs op args) k ac rs := by
  cases ok
  case' Oaddshift s n a b =>
    change Res.bind (ireg_of dst) (fun rd => Res.bind (ireg_of a) (fun r1 =>
      Res.bind (ireg_of b) (fun r2 => .ok (.Padd .W rd r1 r2 (transl_shift s n) :: k)))) = .ok ac at tr
  case' Osubshift s n a b =>
    change Res.bind (ireg_of dst) (fun rd => Res.bind (ireg_of a) (fun r1 =>
      Res.bind (ireg_of b) (fun r2 => .ok (.Psub .W rd r1 r2 (transl_shift s n) :: k)))) = .ok ac at tr
  case' Oandshift s n a b =>
    change Res.bind (ireg_of dst) (fun rd => Res.bind (ireg_of a) (fun r1 =>
      Res.bind (ireg_of b) (fun r2 => .ok (.Pand .W rd r1 r2 (transl_shift s n) :: k)))) = .ok ac at tr
  case' Oorshift s n a b =>
    change Res.bind (ireg_of dst) (fun rd => Res.bind (ireg_of a) (fun r1 =>
      Res.bind (ireg_of b) (fun r2 => .ok (.Porr .W rd r1 r2 (transl_shift s n) :: k)))) = .ok ac at tr
  case' Oxorshift s n a b =>
    change Res.bind (ireg_of dst) (fun rd => Res.bind (ireg_of a) (fun r1 =>
      Res.bind (ireg_of b) (fun r2 => .ok (.Peor .W rd r1 r2 (transl_shift s n) :: k)))) = .ok ac at tr
  case' Obicshift s n a b =>
    change Res.bind (ireg_of dst) (fun rd => Res.bind (ireg_of a) (fun r1 =>
      Res.bind (ireg_of b) (fun r2 => .ok (.Pbic .W rd r1 r2 (transl_shift s n) :: k)))) = .ok ac at tr
  case' Oornshift s n a b =>
    change Res.bind (ireg_of dst) (fun rd => Res.bind (ireg_of a) (fun r1 =>
      Res.bind (ireg_of b) (fun r2 => .ok (.Porn .W rd r1 r2 (transl_shift s n) :: k)))) = .ok ac at tr
  case' Oeqvshift s n a b =>
    change Res.bind (ireg_of dst) (fun rd => Res.bind (ireg_of a) (fun r1 =>
      Res.bind (ireg_of b) (fun r2 => .ok (.Peon .W rd r1 r2 (transl_shift s n) :: k)))) = .ok ac at tr
  case Oshift s n a =>
    change Res.bind (ireg_of dst) (fun rd => Res.bind (ireg_of a)
      (fun ra => .ok (.Porr .W rd .XZR ra (transl_shift s n) :: k))) = .ok ac at tr
    obtain ⟨rd, hd, ha⟩ := Res.bind_inversion tr
    obtain ⟨ra, hr, h⟩ := Res.bind_inversion ha
    cases h
    simp only [register_value, Mach.reglist, List.map_cons, List.map_nil, Function.comp_apply,
      ireg_of_eq hd, ireg_of_eq hr]
    refine .last (by simp) ?_
    intro tf m
    change Outcome.Next (write rs (.IR rd) (Val.or (.Vint I32.zero)
      (eval_shift_op_int (rs (.IR ra)) (transl_shift s n)))) m = _
    rw [eval_transl_shift, shift_zero_or]
    rfl
  case Onot a =>
    change Res.bind (ireg_of dst) (fun rd => Res.bind (ireg_of a)
      (fun ra => .ok (.Porn .W rd .XZR ra .SOnone :: k))) = .ok ac at tr
    obtain ⟨rd, hd, ha⟩ := Res.bind_inversion tr
    obtain ⟨ra, hr, h⟩ := Res.bind_inversion ha
    cases h
    simp only [register_value, Mach.reglist, List.map_cons, List.map_nil, Function.comp_apply,
      ireg_of_eq hd, ireg_of_eq hr]
    refine .last (by simp) ?_
    intro tf m
    change Outcome.Next (write rs (.IR rd) (Val.or (.Vint I32.zero)
      (Val.notint (rs (.IR ra))))) m = _
    rw [zero_orn]
    rfl
  case Onotshift s n a =>
    change Res.bind (ireg_of dst) (fun rd => Res.bind (ireg_of a)
      (fun ra => .ok (.Porn .W rd .XZR ra (transl_shift s n) :: k))) = .ok ac at tr
    obtain ⟨rd, hd, ha⟩ := Res.bind_inversion tr
    obtain ⟨ra, hr, h⟩ := Res.bind_inversion ha
    cases h
    simp only [register_value, Mach.reglist, List.map_cons, List.map_nil, Function.comp_apply,
      ireg_of_eq hd, ireg_of_eq hr]
    refine .last (by simp) ?_
    intro tf m
    change Outcome.Next (write rs (.IR rd) (Val.or (.Vint I32.zero)
      (Val.notint (eval_shift_op_int (rs (.IR ra)) (transl_shift s n))))) m = _
    rw [eval_transl_shift, zero_orn]
    rfl
  case Oneg a =>
    change Res.bind (ireg_of dst) (fun rd => Res.bind (ireg_of a)
      (fun ra => .ok (.Psub .W rd .XZR ra .SOnone :: k))) = .ok ac at tr
    obtain ⟨rd, hd, ha⟩ := Res.bind_inversion tr
    obtain ⟨ra, hr, h⟩ := Res.bind_inversion ha
    cases h
    simp only [register_value, Mach.reglist, List.map_cons, List.map_nil, Function.comp_apply,
      ireg_of_eq hd, ireg_of_eq hr]
    refine .last (by simp) ?_
    intro tf m
    change Outcome.Next (write rs (.IR rd) (Val.sub (.Vint I32.zero)
      (rs (.IR ra)))) m = _
    rw [zero_sub]
    rfl
  case Onegshift s n a =>
    change Res.bind (ireg_of dst) (fun rd => Res.bind (ireg_of a)
      (fun ra => .ok (.Psub .W rd .XZR ra (transl_shift s n) :: k))) = .ok ac at tr
    obtain ⟨rd, hd, ha⟩ := Res.bind_inversion tr
    obtain ⟨ra, hr, h⟩ := Res.bind_inversion ha
    cases h
    simp only [register_value, Mach.reglist, List.map_cons, List.map_nil, Function.comp_apply,
      ireg_of_eq hd, ireg_of_eq hr]
    refine .last (by simp) ?_
    intro tf m
    change Outcome.Next (write rs (.IR rd) (Val.sub (.Vint I32.zero)
      (eval_shift_op_int (rs (.IR ra)) (transl_shift s n)))) m = _
    rw [eval_transl_shift, zero_sub]
    rfl
  case' Oaddlshift s n a b =>
    change Res.bind (ireg_of dst) (fun rd => Res.bind (ireg_of a) (fun r1 =>
      Res.bind (ireg_of b) (fun r2 => .ok (.Padd .X rd r1 r2 (transl_shift s n) :: k)))) = .ok ac at tr
  case' Osublshift s n a b =>
    change Res.bind (ireg_of dst) (fun rd => Res.bind (ireg_of a) (fun r1 =>
      Res.bind (ireg_of b) (fun r2 => .ok (.Psub .X rd r1 r2 (transl_shift s n) :: k)))) = .ok ac at tr
  case' Oandlshift s n a b =>
    change Res.bind (ireg_of dst) (fun rd => Res.bind (ireg_of a) (fun r1 =>
      Res.bind (ireg_of b) (fun r2 => .ok (.Pand .X rd r1 r2 (transl_shift s n) :: k)))) = .ok ac at tr
  case' Oorlshift s n a b =>
    change Res.bind (ireg_of dst) (fun rd => Res.bind (ireg_of a) (fun r1 =>
      Res.bind (ireg_of b) (fun r2 => .ok (.Porr .X rd r1 r2 (transl_shift s n) :: k)))) = .ok ac at tr
  case' Oxorlshift s n a b =>
    change Res.bind (ireg_of dst) (fun rd => Res.bind (ireg_of a) (fun r1 =>
      Res.bind (ireg_of b) (fun r2 => .ok (.Peor .X rd r1 r2 (transl_shift s n) :: k)))) = .ok ac at tr
  case' Obiclshift s n a b =>
    change Res.bind (ireg_of dst) (fun rd => Res.bind (ireg_of a) (fun r1 =>
      Res.bind (ireg_of b) (fun r2 => .ok (.Pbic .X rd r1 r2 (transl_shift s n) :: k)))) = .ok ac at tr
  case' Oornlshift s n a b =>
    change Res.bind (ireg_of dst) (fun rd => Res.bind (ireg_of a) (fun r1 =>
      Res.bind (ireg_of b) (fun r2 => .ok (.Porn .X rd r1 r2 (transl_shift s n) :: k)))) = .ok ac at tr
  case' Oeqvlshift s n a b =>
    change Res.bind (ireg_of dst) (fun rd => Res.bind (ireg_of a) (fun r1 =>
      Res.bind (ireg_of b) (fun r2 => .ok (.Peon .X rd r1 r2 (transl_shift s n) :: k)))) = .ok ac at tr
  case Oshiftl s n a =>
    change Res.bind (ireg_of dst) (fun rd => Res.bind (ireg_of a)
      (fun ra => .ok (.Porr .X rd .XZR ra (transl_shift s n) :: k))) = .ok ac at tr
    obtain ⟨rd, hd, ha⟩ := Res.bind_inversion tr
    obtain ⟨ra, hr, h⟩ := Res.bind_inversion ha
    cases h
    simp only [register_value, Mach.reglist, List.map_cons, List.map_nil, Function.comp_apply,
      ireg_of_eq hd, ireg_of_eq hr]
    refine .last (by simp) ?_
    intro tf m
    change Outcome.Next (write rs (.IR rd) (Val.orl (.Vlong I64.zero)
      (eval_shift_op_long (rs (.IR ra)) (transl_shift s n)))) m = _
    rw [eval_transl_shiftl, shiftl_zero_or]
    rfl
  case Onotl a =>
    change Res.bind (ireg_of dst) (fun rd => Res.bind (ireg_of a)
      (fun ra => .ok (.Porn .X rd .XZR ra .SOnone :: k))) = .ok ac at tr
    obtain ⟨rd, hd, ha⟩ := Res.bind_inversion tr
    obtain ⟨ra, hr, h⟩ := Res.bind_inversion ha
    cases h
    simp only [register_value, Mach.reglist, List.map_cons, List.map_nil, Function.comp_apply,
      ireg_of_eq hd, ireg_of_eq hr]
    refine .last (by simp) ?_
    intro tf m
    change Outcome.Next (write rs (.IR rd) (Val.orl (.Vlong I64.zero)
      (Val.notl (rs (.IR ra))))) m = _
    rw [zero_ornl]
    rfl
  case Onotlshift s n a =>
    change Res.bind (ireg_of dst) (fun rd => Res.bind (ireg_of a)
      (fun ra => .ok (.Porn .X rd .XZR ra (transl_shift s n) :: k))) = .ok ac at tr
    obtain ⟨rd, hd, ha⟩ := Res.bind_inversion tr
    obtain ⟨ra, hr, h⟩ := Res.bind_inversion ha
    cases h
    simp only [register_value, Mach.reglist, List.map_cons, List.map_nil, Function.comp_apply,
      ireg_of_eq hd, ireg_of_eq hr]
    refine .last (by simp) ?_
    intro tf m
    change Outcome.Next (write rs (.IR rd) (Val.orl (.Vlong I64.zero)
      (Val.notl (eval_shift_op_long (rs (.IR ra)) (transl_shift s n))))) m = _
    rw [eval_transl_shiftl, zero_ornl]
    rfl
  case Onegl a =>
    change Res.bind (ireg_of dst) (fun rd => Res.bind (ireg_of a)
      (fun ra => .ok (.Psub .X rd .XZR ra .SOnone :: k))) = .ok ac at tr
    obtain ⟨rd, hd, ha⟩ := Res.bind_inversion tr
    obtain ⟨ra, hr, h⟩ := Res.bind_inversion ha
    cases h
    simp only [register_value, Mach.reglist, List.map_cons, List.map_nil, Function.comp_apply,
      ireg_of_eq hd, ireg_of_eq hr]
    refine .last (by simp) ?_
    intro tf m
    change Outcome.Next (write rs (.IR rd) (Val.subl (.Vlong I64.zero)
      (rs (.IR ra)))) m = _
    rw [zero_subl]
    rfl
  case Oneglshift s n a =>
    change Res.bind (ireg_of dst) (fun rd => Res.bind (ireg_of a)
      (fun ra => .ok (.Psub .X rd .XZR ra (transl_shift s n) :: k))) = .ok ac at tr
    obtain ⟨rd, hd, ha⟩ := Res.bind_inversion tr
    obtain ⟨ra, hr, h⟩ := Res.bind_inversion ha
    cases h
    simp only [register_value, Mach.reglist, List.map_cons, List.map_nil, Function.comp_apply,
      ireg_of_eq hd, ireg_of_eq hr]
    refine .last (by simp) ?_
    intro tf m
    change Outcome.Next (write rs (.IR rd) (Val.subl (.Vlong I64.zero)
      (eval_shift_op_long (rs (.IR ra)) (transl_shift s n)))) m = _
    rw [eval_transl_shiftl, zero_subl]
    rfl
  all_goals
    obtain ⟨_, hd, h⟩ := Res.bind_inversion tr
    obtain ⟨_, ha, h⟩ := Res.bind_inversion h
    obtain ⟨_, hb, h⟩ := Res.bind_inversion h
    cases h
    simp only [register_value, Mach.reglist, List.map_cons, List.map_nil, Function.comp_apply,
      ireg_of_eq hd, ireg_of_eq ha, ireg_of_eq hb]
    cases s <;> exact .last (by simp) (fun _ _ => rfl)

end LCC.AArch64.Asmgen
