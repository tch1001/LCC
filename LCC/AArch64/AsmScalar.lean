/- Scalar arithmetic instructions, including partial operations, floating
   arithmetic, precision changes and conversions to and from integers. -/
import LCC.AArch64.AsmImmediate

namespace LCC.AArch64.Asmgen
open Asm

def register_value (ge : Asm.Genv) (rs : Regset) (op : Operation) (args : List Mreg) :=
  Val.maketotal (eval_operation ge (rs .SP) op (Mach.reglist (rs ∘ preg_of) args) Mem.empty)

theorem freg_of_eq {r : Mreg} {rd : Freg} (h : freg_of r = .ok rd) : preg_of r = .FR rd := by
  unfold freg_of at h
  split at h <;> simp_all

inductive ScalarOp : Operation → List Mreg → Prop where
  | Odiv (a b : Mreg) : ScalarOp .Odiv [a, b]
  | Odivu (a b : Mreg) : ScalarOp .Odivu [a, b]
  | Odivl (a b : Mreg) : ScalarOp .Odivl [a, b]
  | Odivlu (a b : Mreg) : ScalarOp .Odivlu [a, b]
  | Omuladd (a b c : Mreg) : ScalarOp .Omuladd [a, b, c]
  | Omulsub (a b c : Mreg) : ScalarOp .Omulsub [a, b, c]
  | Omulladd (a b c : Mreg) : ScalarOp .Omulladd [a, b, c]
  | Omullsub (a b c : Mreg) : ScalarOp .Omullsub [a, b, c]
  | Onegf (a : Mreg) : ScalarOp .Onegf [a]
  | Oabsf (a : Mreg) : ScalarOp .Oabsf [a]
  | Oaddf (a b : Mreg) : ScalarOp .Oaddf [a, b]
  | Osubf (a b : Mreg) : ScalarOp .Osubf [a, b]
  | Omulf (a b : Mreg) : ScalarOp .Omulf [a, b]
  | Odivf (a b : Mreg) : ScalarOp .Odivf [a, b]
  | Onegfs (a : Mreg) : ScalarOp .Onegfs [a]
  | Oabsfs (a : Mreg) : ScalarOp .Oabsfs [a]
  | Oaddfs (a b : Mreg) : ScalarOp .Oaddfs [a, b]
  | Osubfs (a b : Mreg) : ScalarOp .Osubfs [a, b]
  | Omulfs (a b : Mreg) : ScalarOp .Omulfs [a, b]
  | Odivfs (a b : Mreg) : ScalarOp .Odivfs [a, b]
  | Osingleoffloat (a : Mreg) : ScalarOp .Osingleoffloat [a]
  | Ofloatofsingle (a : Mreg) : ScalarOp .Ofloatofsingle [a]
  | Ointoffloat (a : Mreg) : ScalarOp .Ointoffloat [a]
  | Ointuoffloat (a : Mreg) : ScalarOp .Ointuoffloat [a]
  | Ofloatofint (a : Mreg) : ScalarOp .Ofloatofint [a]
  | Ofloatofintu (a : Mreg) : ScalarOp .Ofloatofintu [a]
  | Ointofsingle (a : Mreg) : ScalarOp .Ointofsingle [a]
  | Ointuofsingle (a : Mreg) : ScalarOp .Ointuofsingle [a]
  | Osingleofint (a : Mreg) : ScalarOp .Osingleofint [a]
  | Osingleofintu (a : Mreg) : ScalarOp .Osingleofintu [a]
  | Olongoffloat (a : Mreg) : ScalarOp .Olongoffloat [a]
  | Olonguoffloat (a : Mreg) : ScalarOp .Olonguoffloat [a]
  | Ofloatoflong (a : Mreg) : ScalarOp .Ofloatoflong [a]
  | Ofloatoflongu (a : Mreg) : ScalarOp .Ofloatoflongu [a]
  | Olongofsingle (a : Mreg) : ScalarOp .Olongofsingle [a]
  | Olonguofsingle (a : Mreg) : ScalarOp .Olonguofsingle [a]
  | Osingleoflong (a : Mreg) : ScalarOp .Osingleoflong [a]
  | Osingleoflongu (a : Mreg) : ScalarOp .Osingleoflongu [a]

theorem ScalarOp.destroyed {op : Operation} {args : List Mreg} (ok : ScalarOp op args) :
    destroyed_by_op op = [] := by cases ok <;> rfl

private theorem unary_le (f : Val → Val) (undef : f .Vundef = .Vundef)
    {a b : Val} (h : Val.lessdef a b) : Val.lessdef (f a) (f b) := by
  cases h
  · exact .lessdef_refl _
  · rw [undef]
    exact .lessdef_undef _

private theorem binary_le (f : Val → Val → Val)
    (left : ∀ v, f .Vundef v = .Vundef) (right : ∀ v, f v .Vundef = .Vundef)
    {a b c d : Val} (h : Val.lessdef a b) (k : Val.lessdef c d) : Val.lessdef (f a c) (f b d) := by
  cases h
  · exact unary_le _ (right _) k
  · rw [left]
    exact .lessdef_undef _

private theorem ternary_le (f : Val → Val → Val → Val)
    (left : ∀ v w, f .Vundef v w = .Vundef) (mid : ∀ v w, f v .Vundef w = .Vundef)
    (right : ∀ v w, f v w .Vundef = .Vundef)
    {a b c d e g : Val} (h : Val.lessdef a b) (k : Val.lessdef c d) (l : Val.lessdef e g) :
    Val.lessdef (f a c e) (f b d g) := by
  cases h
  · exact binary_le _ (mid _) (right _) k l
  · rw [left]
    exact .lessdef_undef _

set_option maxHeartbeats 1500000 in
theorem ScalarOp.lessdef {op : Operation} {args : List Mreg} (ok : ScalarOp op args)
    {sg : Mach.genv} {ge : Asm.Genv} {ms : Mach.regset} {rs : Regset} {m : Mem} {sp x : Val}
    (agree : Agree ms rs) (eval : eval_operation sg sp op (Mach.reglist ms args) m = some x) :
    Val.lessdef x (register_value ge rs op args) := by
  have source : x = Val.maketotal (eval_operation sg sp op (Mach.reglist ms args) m) := by
    rw [eval]; rfl
  rw [source]
  cases ok with
  | Odiv a b =>
    refine binary_le (fun x y => Val.maketotal (eval_operation sg sp .Odiv [x, y] m))
      ?_ ?_ (agree a) (agree b)
    all_goals intro v; cases v <;> rfl
  | Odivu a b =>
    refine binary_le (fun x y => Val.maketotal (eval_operation sg sp .Odivu [x, y] m))
      ?_ ?_ (agree a) (agree b)
    all_goals intro v; cases v <;> rfl
  | Odivl a b =>
    refine binary_le (fun x y => Val.maketotal (eval_operation sg sp .Odivl [x, y] m))
      ?_ ?_ (agree a) (agree b)
    all_goals intro v; cases v <;> rfl
  | Odivlu a b =>
    refine binary_le (fun x y => Val.maketotal (eval_operation sg sp .Odivlu [x, y] m))
      ?_ ?_ (agree a) (agree b)
    all_goals intro v; cases v <;> rfl
  | Omuladd a b c =>
    refine ternary_le (fun x y z => Val.maketotal (eval_operation sg sp .Omuladd [x, y, z] m))
      ?_ ?_ ?_ (agree a) (agree b) (agree c)
    all_goals intro v w; cases v <;> cases w <;> rfl
  | Omulsub a b c =>
    refine ternary_le (fun x y z => Val.maketotal (eval_operation sg sp .Omulsub [x, y, z] m))
      ?_ ?_ ?_ (agree a) (agree b) (agree c)
    all_goals intro v w; cases v <;> cases w <;> rfl
  | Omulladd a b c =>
    refine ternary_le (fun x y z => Val.maketotal (eval_operation sg sp .Omulladd [x, y, z] m))
      ?_ ?_ ?_ (agree a) (agree b) (agree c)
    all_goals intro v w; cases v <;> cases w <;> rfl
  | Omullsub a b c =>
    refine ternary_le (fun x y z => Val.maketotal (eval_operation sg sp .Omullsub [x, y, z] m))
      ?_ ?_ ?_ (agree a) (agree b) (agree c)
    all_goals intro v w; cases v <;> cases w <;> rfl
  | Onegf a =>
    refine unary_le (fun x => Val.maketotal (eval_operation sg sp .Onegf [x] m))
      ?_ (agree a)
    rfl
  | Oabsf a =>
    refine unary_le (fun x => Val.maketotal (eval_operation sg sp .Oabsf [x] m))
      ?_ (agree a)
    rfl
  | Oaddf a b =>
    refine binary_le (fun x y => Val.maketotal (eval_operation sg sp .Oaddf [x, y] m))
      ?_ ?_ (agree a) (agree b)
    all_goals intro v; cases v <;> rfl
  | Osubf a b =>
    refine binary_le (fun x y => Val.maketotal (eval_operation sg sp .Osubf [x, y] m))
      ?_ ?_ (agree a) (agree b)
    all_goals intro v; cases v <;> rfl
  | Omulf a b =>
    refine binary_le (fun x y => Val.maketotal (eval_operation sg sp .Omulf [x, y] m))
      ?_ ?_ (agree a) (agree b)
    all_goals intro v; cases v <;> rfl
  | Odivf a b =>
    refine binary_le (fun x y => Val.maketotal (eval_operation sg sp .Odivf [x, y] m))
      ?_ ?_ (agree a) (agree b)
    all_goals intro v; cases v <;> rfl
  | Onegfs a =>
    refine unary_le (fun x => Val.maketotal (eval_operation sg sp .Onegfs [x] m))
      ?_ (agree a)
    rfl
  | Oabsfs a =>
    refine unary_le (fun x => Val.maketotal (eval_operation sg sp .Oabsfs [x] m))
      ?_ (agree a)
    rfl
  | Oaddfs a b =>
    refine binary_le (fun x y => Val.maketotal (eval_operation sg sp .Oaddfs [x, y] m))
      ?_ ?_ (agree a) (agree b)
    all_goals intro v; cases v <;> rfl
  | Osubfs a b =>
    refine binary_le (fun x y => Val.maketotal (eval_operation sg sp .Osubfs [x, y] m))
      ?_ ?_ (agree a) (agree b)
    all_goals intro v; cases v <;> rfl
  | Omulfs a b =>
    refine binary_le (fun x y => Val.maketotal (eval_operation sg sp .Omulfs [x, y] m))
      ?_ ?_ (agree a) (agree b)
    all_goals intro v; cases v <;> rfl
  | Odivfs a b =>
    refine binary_le (fun x y => Val.maketotal (eval_operation sg sp .Odivfs [x, y] m))
      ?_ ?_ (agree a) (agree b)
    all_goals intro v; cases v <;> rfl
  | Osingleoffloat a =>
    refine unary_le (fun x => Val.maketotal (eval_operation sg sp .Osingleoffloat [x] m))
      ?_ (agree a)
    rfl
  | Ofloatofsingle a =>
    refine unary_le (fun x => Val.maketotal (eval_operation sg sp .Ofloatofsingle [x] m))
      ?_ (agree a)
    rfl
  | Ointoffloat a =>
    refine unary_le (fun x => Val.maketotal (eval_operation sg sp .Ointoffloat [x] m))
      ?_ (agree a)
    rfl
  | Ointuoffloat a =>
    refine unary_le (fun x => Val.maketotal (eval_operation sg sp .Ointuoffloat [x] m))
      ?_ (agree a)
    rfl
  | Ofloatofint a =>
    refine unary_le (fun x => Val.maketotal (eval_operation sg sp .Ofloatofint [x] m))
      ?_ (agree a)
    rfl
  | Ofloatofintu a =>
    refine unary_le (fun x => Val.maketotal (eval_operation sg sp .Ofloatofintu [x] m))
      ?_ (agree a)
    rfl
  | Ointofsingle a =>
    refine unary_le (fun x => Val.maketotal (eval_operation sg sp .Ointofsingle [x] m))
      ?_ (agree a)
    rfl
  | Ointuofsingle a =>
    refine unary_le (fun x => Val.maketotal (eval_operation sg sp .Ointuofsingle [x] m))
      ?_ (agree a)
    rfl
  | Osingleofint a =>
    refine unary_le (fun x => Val.maketotal (eval_operation sg sp .Osingleofint [x] m))
      ?_ (agree a)
    rfl
  | Osingleofintu a =>
    refine unary_le (fun x => Val.maketotal (eval_operation sg sp .Osingleofintu [x] m))
      ?_ (agree a)
    rfl
  | Olongoffloat a =>
    refine unary_le (fun x => Val.maketotal (eval_operation sg sp .Olongoffloat [x] m))
      ?_ (agree a)
    rfl
  | Olonguoffloat a =>
    refine unary_le (fun x => Val.maketotal (eval_operation sg sp .Olonguoffloat [x] m))
      ?_ (agree a)
    rfl
  | Ofloatoflong a =>
    refine unary_le (fun x => Val.maketotal (eval_operation sg sp .Ofloatoflong [x] m))
      ?_ (agree a)
    rfl
  | Ofloatoflongu a =>
    refine unary_le (fun x => Val.maketotal (eval_operation sg sp .Ofloatoflongu [x] m))
      ?_ (agree a)
    rfl
  | Olongofsingle a =>
    refine unary_le (fun x => Val.maketotal (eval_operation sg sp .Olongofsingle [x] m))
      ?_ (agree a)
    rfl
  | Olonguofsingle a =>
    refine unary_le (fun x => Val.maketotal (eval_operation sg sp .Olonguofsingle [x] m))
      ?_ (agree a)
    rfl
  | Osingleoflong a =>
    refine unary_le (fun x => Val.maketotal (eval_operation sg sp .Osingleoflong [x] m))
      ?_ (agree a)
    rfl
  | Osingleoflongu a =>
    refine unary_le (fun x => Val.maketotal (eval_operation sg sp .Osingleoflongu [x] m))
      ?_ (agree a)
    rfl

set_option maxHeartbeats 1500000 in
theorem ScalarOp.plan {op : Operation} {args : List Mreg} (ok : ScalarOp op args)
    (rel : Relocation) (ge : Asm.Genv) (rs : Regset) {reloc : Ident → Bool}
    {dst : Mreg} {k ac : Code} (tr : transl_op reloc op args dst k = .ok ac) :
    Writes rel ge (preg_of dst) (register_value ge rs op args) k ac rs := by
  cases ok
  case' Odiv a b =>
    change Res.bind (ireg_of dst) (fun rd => Res.bind (ireg_of a) (fun r1 =>
      Res.bind (ireg_of b) (fun r2 => .ok (.Psdiv .W rd r1 r2 :: k)))) = .ok ac at tr
  case' Odivu a b =>
    change Res.bind (ireg_of dst) (fun rd => Res.bind (ireg_of a) (fun r1 =>
      Res.bind (ireg_of b) (fun r2 => .ok (.Pudiv .W rd r1 r2 :: k)))) = .ok ac at tr
  case' Odivl a b =>
    change Res.bind (ireg_of dst) (fun rd => Res.bind (ireg_of a) (fun r1 =>
      Res.bind (ireg_of b) (fun r2 => .ok (.Psdiv .X rd r1 r2 :: k)))) = .ok ac at tr
  case' Odivlu a b =>
    change Res.bind (ireg_of dst) (fun rd => Res.bind (ireg_of a) (fun r1 =>
      Res.bind (ireg_of b) (fun r2 => .ok (.Pudiv .X rd r1 r2 :: k)))) = .ok ac at tr
  case' Omuladd a b c =>
    change Res.bind (ireg_of dst) (fun rd => Res.bind (ireg_of a) (fun r1 =>
      Res.bind (ireg_of b) (fun r2 => Res.bind (ireg_of c) (fun r3 =>
      .ok (.Pmadd .W rd r2 r3 r1 :: k))))) = .ok ac at tr
  case' Omulsub a b c =>
    change Res.bind (ireg_of dst) (fun rd => Res.bind (ireg_of a) (fun r1 =>
      Res.bind (ireg_of b) (fun r2 => Res.bind (ireg_of c) (fun r3 =>
      .ok (.Pmsub .W rd r2 r3 r1 :: k))))) = .ok ac at tr
  case' Omulladd a b c =>
    change Res.bind (ireg_of dst) (fun rd => Res.bind (ireg_of a) (fun r1 =>
      Res.bind (ireg_of b) (fun r2 => Res.bind (ireg_of c) (fun r3 =>
      .ok (.Pmadd .X rd r2 r3 r1 :: k))))) = .ok ac at tr
  case' Omullsub a b c =>
    change Res.bind (ireg_of dst) (fun rd => Res.bind (ireg_of a) (fun r1 =>
      Res.bind (ireg_of b) (fun r2 => Res.bind (ireg_of c) (fun r3 =>
      .ok (.Pmsub .X rd r2 r3 r1 :: k))))) = .ok ac at tr
  case' Onegf a =>
    change Res.bind (freg_of dst) (fun rd => Res.bind (freg_of a) (fun r1 => .ok (.Pfneg .D rd r1 :: k))) = .ok ac at tr
  case' Oabsf a =>
    change Res.bind (freg_of dst) (fun rd => Res.bind (freg_of a) (fun r1 => .ok (.Pfabs .D rd r1 :: k))) = .ok ac at tr
  case' Oaddf a b =>
    change Res.bind (freg_of dst) (fun rd => Res.bind (freg_of a) (fun r1 =>
      Res.bind (freg_of b) (fun r2 => .ok (.Pfadd .D rd r1 r2 :: k)))) = .ok ac at tr
  case' Osubf a b =>
    change Res.bind (freg_of dst) (fun rd => Res.bind (freg_of a) (fun r1 =>
      Res.bind (freg_of b) (fun r2 => .ok (.Pfsub .D rd r1 r2 :: k)))) = .ok ac at tr
  case' Omulf a b =>
    change Res.bind (freg_of dst) (fun rd => Res.bind (freg_of a) (fun r1 =>
      Res.bind (freg_of b) (fun r2 => .ok (.Pfmul .D rd r1 r2 :: k)))) = .ok ac at tr
  case' Odivf a b =>
    change Res.bind (freg_of dst) (fun rd => Res.bind (freg_of a) (fun r1 =>
      Res.bind (freg_of b) (fun r2 => .ok (.Pfdiv .D rd r1 r2 :: k)))) = .ok ac at tr
  case' Onegfs a =>
    change Res.bind (freg_of dst) (fun rd => Res.bind (freg_of a) (fun r1 => .ok (.Pfneg .S rd r1 :: k))) = .ok ac at tr
  case' Oabsfs a =>
    change Res.bind (freg_of dst) (fun rd => Res.bind (freg_of a) (fun r1 => .ok (.Pfabs .S rd r1 :: k))) = .ok ac at tr
  case' Oaddfs a b =>
    change Res.bind (freg_of dst) (fun rd => Res.bind (freg_of a) (fun r1 =>
      Res.bind (freg_of b) (fun r2 => .ok (.Pfadd .S rd r1 r2 :: k)))) = .ok ac at tr
  case' Osubfs a b =>
    change Res.bind (freg_of dst) (fun rd => Res.bind (freg_of a) (fun r1 =>
      Res.bind (freg_of b) (fun r2 => .ok (.Pfsub .S rd r1 r2 :: k)))) = .ok ac at tr
  case' Omulfs a b =>
    change Res.bind (freg_of dst) (fun rd => Res.bind (freg_of a) (fun r1 =>
      Res.bind (freg_of b) (fun r2 => .ok (.Pfmul .S rd r1 r2 :: k)))) = .ok ac at tr
  case' Odivfs a b =>
    change Res.bind (freg_of dst) (fun rd => Res.bind (freg_of a) (fun r1 =>
      Res.bind (freg_of b) (fun r2 => .ok (.Pfdiv .S rd r1 r2 :: k)))) = .ok ac at tr
  case' Osingleoffloat a =>
    change Res.bind (freg_of dst) (fun rd => Res.bind (freg_of a) (fun r1 => .ok (.Pfcvtsd rd r1 :: k))) = .ok ac at tr
  case' Ofloatofsingle a =>
    change Res.bind (freg_of dst) (fun rd => Res.bind (freg_of a) (fun r1 => .ok (.Pfcvtds rd r1 :: k))) = .ok ac at tr
  case' Ointoffloat a =>
    change Res.bind (ireg_of dst) (fun rd => Res.bind (freg_of a) (fun r1 => .ok (.Pfcvtzs .W .D rd r1 :: k))) = .ok ac at tr
  case' Ointuoffloat a =>
    change Res.bind (ireg_of dst) (fun rd => Res.bind (freg_of a) (fun r1 => .ok (.Pfcvtzu .W .D rd r1 :: k))) = .ok ac at tr
  case' Ofloatofint a =>
    change Res.bind (freg_of dst) (fun rd => Res.bind (ireg_of a) (fun r1 => .ok (.Pscvtf .D .W rd r1 :: k))) = .ok ac at tr
  case' Ofloatofintu a =>
    change Res.bind (freg_of dst) (fun rd => Res.bind (ireg_of a) (fun r1 => .ok (.Pucvtf .D .W rd r1 :: k))) = .ok ac at tr
  case' Ointofsingle a =>
    change Res.bind (ireg_of dst) (fun rd => Res.bind (freg_of a) (fun r1 => .ok (.Pfcvtzs .W .S rd r1 :: k))) = .ok ac at tr
  case' Ointuofsingle a =>
    change Res.bind (ireg_of dst) (fun rd => Res.bind (freg_of a) (fun r1 => .ok (.Pfcvtzu .W .S rd r1 :: k))) = .ok ac at tr
  case' Osingleofint a =>
    change Res.bind (freg_of dst) (fun rd => Res.bind (ireg_of a) (fun r1 => .ok (.Pscvtf .S .W rd r1 :: k))) = .ok ac at tr
  case' Osingleofintu a =>
    change Res.bind (freg_of dst) (fun rd => Res.bind (ireg_of a) (fun r1 => .ok (.Pucvtf .S .W rd r1 :: k))) = .ok ac at tr
  case' Olongoffloat a =>
    change Res.bind (ireg_of dst) (fun rd => Res.bind (freg_of a) (fun r1 => .ok (.Pfcvtzs .X .D rd r1 :: k))) = .ok ac at tr
  case' Olonguoffloat a =>
    change Res.bind (ireg_of dst) (fun rd => Res.bind (freg_of a) (fun r1 => .ok (.Pfcvtzu .X .D rd r1 :: k))) = .ok ac at tr
  case' Ofloatoflong a =>
    change Res.bind (freg_of dst) (fun rd => Res.bind (ireg_of a) (fun r1 => .ok (.Pscvtf .D .X rd r1 :: k))) = .ok ac at tr
  case' Ofloatoflongu a =>
    change Res.bind (freg_of dst) (fun rd => Res.bind (ireg_of a) (fun r1 => .ok (.Pucvtf .D .X rd r1 :: k))) = .ok ac at tr
  case' Olongofsingle a =>
    change Res.bind (ireg_of dst) (fun rd => Res.bind (freg_of a) (fun r1 => .ok (.Pfcvtzs .X .S rd r1 :: k))) = .ok ac at tr
  case' Olonguofsingle a =>
    change Res.bind (ireg_of dst) (fun rd => Res.bind (freg_of a) (fun r1 => .ok (.Pfcvtzu .X .S rd r1 :: k))) = .ok ac at tr
  case' Osingleoflong a =>
    change Res.bind (freg_of dst) (fun rd => Res.bind (ireg_of a) (fun r1 => .ok (.Pscvtf .S .X rd r1 :: k))) = .ok ac at tr
  case' Osingleoflongu a =>
    change Res.bind (freg_of dst) (fun rd => Res.bind (ireg_of a) (fun r1 => .ok (.Pucvtf .S .X rd r1 :: k))) = .ok ac at tr
  all_goals
    simp only [register_value, Mach.reglist, List.map_cons, List.map_nil, Function.comp_apply]
    repeat
      obtain ⟨_, h, tr⟩ := Res.bind_inversion tr
      first | rw [ireg_of_eq h] | rw [freg_of_eq h]
    cases tr
    exact .last (by simp) (fun _ _ => rfl)

end LCC.AArch64.Asmgen
