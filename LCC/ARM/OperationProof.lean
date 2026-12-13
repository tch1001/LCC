/- Straight-line Mach operations and agreement of the resulting registers. -/
import LCC.ARM.CallProof

namespace LCC.ARM.Asmgen

open Asm Asm.Preg Asm.Ireg Asm.Instruction Asm.ShiftOp

variable {cfg : Config} {ge : Mach.genv} {te : Genv Asm.Fundef}
  {ms : Mach.regset} {rs : Regset} {sp v v' : Val} {dst : Mreg}
  {syms : Symbols} {vp : ValidPtr} {k tc : Asm.Code} {i : Asm.Instruction}

theorem freg_of_ok {r : Mreg} {i : Freg} (h : freg_of r = .ok i) : preg_of r = FR i := by
  unfold freg_of at h
  split at h <;> simp_all

theorem Agree.integer (ag : Agree ms sp rs) {r : Mreg} {a : Ireg}
    (h : ireg_of r = .ok a) : Lessdef (ms r) (rs (IR a)) := by
  rw [← ireg_of_ok h]; exact ag.data _

theorem Agree.floating (ag : Agree ms sp rs) {r : Mreg} {a : Freg}
    (h : freg_of r = .ok a) : Lessdef (ms r) (rs (FR a)) := by
  rw [← freg_of_ok h]; exact ag.data _

/-- Every data register other than the destination and LR is preserved.
    Undefined results may be refined by execution. -/
def RegWrites (cfg : Config) (syms : Symbols) (vp : ValidPtr) (rs : Regset)
    (k : Code) (dst : Mreg) (v : Val) (c : Code) : Prop :=
  ∃ out, Straight cfg syms vp c rs k out ∧ Lessdef v (out (preg_of dst)) ∧
    ∀ t, t ≠ preg_of dst → t ≠ IR RA → if_preg t = true → out t = rs t

theorem RegWrites.integer {d : Ireg} (hd : preg_of dst = IR d)
    (hw : Writes cfg syms vp rs k d v' tc) (hl : Lessdef v v') :
    RegWrites cfg syms vp rs k dst v tc := by
  obtain ⟨out, steps, res, keep⟩ := hw
  refine ⟨out, steps, ?_, ?_⟩
  · rw [hd, res]; exact hl
  · rw [hd]; exact fun t ne _ => keep t ne

theorem RegWrites.floating {d : Freg} (hd : preg_of dst = FR d)
    (hw : exec_data cfg syms vp i rs = some (nextinstr (set rs (FR d) v')))
    (hl : Lessdef v v') : RegWrites cfg syms vp rs k dst v (i :: k) := by
  refine ⟨_, .one hw rfl, ?_, ?_⟩
  · rw [hd, nextinstr, set_other _ _ _ _ (by simp), set_same]; exact hl
  · rw [hd]; intro t ne _ ok
    cases t <;> first | contradiction | exact set_other rs (FR d) v' _ ne

theorem RegWrites.scratch {d : Preg} (hd : preg_of dst = d)
    (z : Val) (hw : exec_data cfg syms vp i rs =
      some (nextinstr (set (set rs (IR RA) z) d v')))
    (hl : Lessdef v v') : RegWrites cfg syms vp rs k dst v (i :: k) := by
  have ne := (preg_of_data dst).1
  rw [hd] at ne
  refine ⟨_, .one hw ?_, ?_, ?_⟩
  · rw [nextinstr, set_same, set_other _ _ _ _ (Ne.symm ne)]; rfl
  · rw [hd, nextinstr, set_other _ _ _ _ ne, set_same]; exact hl
  · rw [hd]; intro t nt nr ok
    have hp : t ≠ PC := by intro e; subst t; contradiction
    rw [nextinstr, set_other _ _ _ _ hp, set_other _ _ _ _ nt, set_other _ _ _ _ nr]

/-- A syntax-only class of straight-line operators and their operand lists. -/
inductive CoreOp : Operation → List Mreg → Prop where
  | move (a) : CoreOp .Omove [a]
  | intconst (n) : CoreOp (.Ointconst n) []
  | floatconst (n) : CoreOp (.Ofloatconst n) []
  | singleconst (n) : CoreOp (.Osingleconst n) []
  | symbol (id n) : CoreOp (.Oaddrsymbol id n) []
  | stack (n) : CoreOp (.Oaddrstack n) []
  | addimm (n a) : CoreOp (.Oaddimm n) [a]
  | rsubimm (n a) : CoreOp (.Orsubimm n) [a]
  | andimm (n a) : CoreOp (.Oandimm n) [a]
  | orimm (n a) : CoreOp (.Oorimm n) [a]
  | xorimm (n a) : CoreOp (.Oxorimm n) [a]
  | add (a b) : CoreOp .Oadd [a,b]
  | sub (a b) : CoreOp .Osub [a,b]
  | and (a b) : CoreOp .Oand [a,b]
  | or (a b) : CoreOp .Oor [a,b]
  | xor (a b) : CoreOp .Oxor [a,b]
  | bic (a b) : CoreOp .Obic [a,b]
  | shl (a b) : CoreOp .Oshl [a,b]
  | shr (a b) : CoreOp .Oshr [a,b]
  | shru (a b) : CoreOp .Oshru [a,b]
  | mul (a b) : CoreOp .Omul [a,b]
  | mulhs (a b) : CoreOp .Omulhs [a,b]
  | mulhu (a b) : CoreOp .Omulhu [a,b]
  | mla (a b c) : CoreOp .Omla [a,b,c]
  | not (a) : CoreOp .Onot [a]
  | shift (s a) : CoreOp (.Oshift s) [a]
  | notshift (s a) : CoreOp (.Onotshift s) [a]
  | addshift (s a b) : CoreOp (.Oaddshift s) [a,b]
  | subshift (s a b) : CoreOp (.Osubshift s) [a,b]
  | rsubshift (s a b) : CoreOp (.Orsubshift s) [a,b]
  | andshift (s a b) : CoreOp (.Oandshift s) [a,b]
  | orshift (s a b) : CoreOp (.Oorshift s) [a,b]
  | xorshift (s a b) : CoreOp (.Oxorshift s) [a,b]
  | bicshift (s a b) : CoreOp (.Obicshift s) [a,b]
  | addf (a b) : CoreOp .Oaddf [a,b]
  | subf (a b) : CoreOp .Osubf [a,b]
  | mulf (a b) : CoreOp .Omulf [a,b]
  | divf (a b) : CoreOp .Odivf [a,b]
  | addfs (a b) : CoreOp .Oaddfs [a,b]
  | subfs (a b) : CoreOp .Osubfs [a,b]
  | mulfs (a b) : CoreOp .Omulfs [a,b]
  | divfs (a b) : CoreOp .Odivfs [a,b]
  | negf (a) : CoreOp .Onegf [a]
  | absf (a) : CoreOp .Oabsf [a]
  | negfs (a) : CoreOp .Onegfs [a]
  | absfs (a) : CoreOp .Oabsfs [a]
  | singleoffloat (a) : CoreOp .Osingleoffloat [a]
  | floatofsingle (a) : CoreOp .Ofloatofsingle [a]

variable {op : Operation} {args : List Mreg}

set_option maxHeartbeats 3000000 in
theorem CoreOp.correct (ok : CoreOp op args) (ag : Agree ms sp rs)
    (tr : transl_op cfg op args dst k = .ok tc)
    (ev : eval_operation cfg syms sp op (Mach.reglist ms args) vp = some v) :
    RegWrites cfg syms vp rs k dst v tc := by
  cases ok <;> simp only [Mach.reglist, List.map_cons, List.map_nil, eval_operation,
    Option.some.injEq] at ev <;> subst v <;> simp only [transl_op] at tr
  case move a =>
    split at tr <;> try contradiction
    next d x hd hx =>
      cases tr
      apply RegWrites.integer hd
      · apply writes_nf; rfl
      · rw [show eval_shift_op (SOreg x) rs = rs (IR x) by rfl, ← hx]
        exact ag.data a
    next d x hd hx =>
      cases tr
      apply RegWrites.floating hd
      · rfl
      · rw [← hx]; exact ag.data a
  all_goals obtain ⟨d, hd, h1⟩ := Res.bind_inversion tr
  case intconst n =>
    cases h1
    exact .integer (ireg_of_ok hd) (loadimm_correct ..) (.inr rfl)
  case floatconst n =>
    cases h1
    exact .scratch (freg_of_ok hd) Vundef rfl (.inr rfl)
  case singleconst n =>
    cases h1
    exact .floating (freg_of_ok hd) rfl (.inr rfl)
  case symbol id n =>
    cases h1
    apply RegWrites.integer (ireg_of_ok hd)
    · apply writes_plain; rfl
    · exact .inr rfl
  case stack n =>
    cases h1
    refine .integer (ireg_of_ok hd) (addimm_correct ..) ?_
    rw [show rs (IR IR13) = sp from ag.stack]
    cases sp <;> first | exact .inl rfl | exact .inr rfl
  all_goals obtain ⟨x, hx, h2⟩ := Res.bind_inversion h1
  case addimm n a | rsubimm n a | andimm n a | orimm n a | xorimm n a =>
    cases h2
    apply RegWrites.integer (ireg_of_ok hd)
    · first | apply addimm_correct | apply rsubimm_correct | apply andimm_correct |
        apply orimm_correct | apply xorimm_correct
    · obtain e|e := ag.integer hx
      · rw [e]; exact .inl rfl
      · rw [e]; exact .inr rfl
  case not a =>
    cases h2
    apply RegWrites.integer (ireg_of_ok hd)
    · apply writes_nf; rfl
    · obtain e|e := ag.integer hx
      · rw [e]; exact .inl rfl
      · rw [e]; exact .inr rfl
  case shift s a | notshift s a =>
    cases h2
    apply RegWrites.integer (ireg_of_ok hd)
    · apply writes_nf; rfl
    · obtain e|e := ag.integer hx
      · rw [e]; left; cases s <;> rfl
      · rw [e]; right; cases s <;> rfl
  case negf a | absf a | negfs a | absfs a | singleoffloat a | floatofsingle a =>
    cases h2
    apply RegWrites.floating (freg_of_ok hd)
    · rfl
    · obtain e|e := ag.floating hx
      · rw [e]; exact .inl rfl
      · rw [e]; exact .inr rfl
  all_goals
    obtain ⟨y, hy, h3⟩ := Res.bind_inversion h2
  case mla a b c =>
    obtain ⟨z, hz, h4⟩ := Res.bind_inversion h3
    cases h4
    apply RegWrites.integer (ireg_of_ok hd)
    · apply writes_plain; rfl
    · obtain ex|ex := ag.integer hx
      · rw [ex]; exact .inl rfl
      · obtain ey|ey := ag.integer hy
        · rw [ey]; left; cases ms a <;> rfl
        · obtain ez|ez := ag.integer hz
          · rw [ez]; left; cases Val.mul (ms a) (ms b) <;> rfl
          · rw [ex,ey,ez]; exact .inr rfl
  all_goals cases h3
  case mulhs a b | mulhu a b =>
    apply RegWrites.scratch (ireg_of_ok hd) (Val.mul (rs (IR x)) (rs (IR y)))
    · rfl
    · obtain ex|ex := ag.integer hx
      · rw [ex]; exact .inl rfl
      · obtain ey|ey := ag.integer hy
        · rw [ey]; left; cases ms a <;> rfl
        · rw [ex,ey]; exact .inr rfl
  case addshift s a b | subshift s a b | rsubshift s a b | andshift s a b |
      orshift s a b | xorshift s a b | bicshift s a b =>
    apply RegWrites.integer (ireg_of_ok hd)
    · apply writes_nf; rfl
    · obtain ex|ex := ag.integer hx
      · rw [ex]; left; first | rfl | cases eval_shift s (ms b) <;> rfl
      · obtain ey|ey := ag.integer hy
        · rw [ey, show eval_shift s Vundef = Vundef by cases s <;> rfl]
          left; cases ms a <;> rfl
        · rw [ex,ey]; right; cases s <;> rfl
  case add a b | sub a b | and a b | or a b | xor a b | bic a b | shl a b | shr a b |
      shru a b | mul a b =>
    apply RegWrites.integer (ireg_of_ok hd)
    · first | apply writes_nf; rfl | apply writes_plain; rfl
    · obtain ex|ex := ag.integer hx
      · rw [ex]; exact .inl rfl
      · obtain ey|ey := ag.integer hy
        · rw [ey]; left; cases ms a <;> rfl
        · rw [ex, ey]; exact .inr rfl
  all_goals
    apply RegWrites.floating (freg_of_ok hd)
    · rfl
    · obtain ex|ex := ag.floating hx
      · rw [ex]; exact .inl rfl
      · obtain ey|ey := ag.floating hy
        · rw [ey, ex]; left; cases rs (FR x) <;> rfl
        · rw [ex, ey]; exact .inr rfl

end LCC.ARM.Asmgen
