/- Result type soundness for every non-move operation in aarch64/Op.v. -/
import LCC.AArch64.Eval

namespace LCC.AArch64
open Typ
universe u

private def Has (t : Typ) (result : Option Val) := ∀ v, result = some v → Val.has_type v t

private theorem has_some {t : Typ} {x : Val} (h : Val.has_type x t) :
    Has t (some x) := by
  rintro v e
  exact Option.some.inj e ▸ h

private theorem has_nullary {t : Typ} {x : Val} {vs : List Val} (h : Val.has_type x t) :
    Has t (nullary x vs) := by
  cases vs
  · exact has_some h
  · intro v e; contradiction

private theorem has_unary {t : Typ} {f : Val → Option Val} {vs : List Val}
    (h : ∀ x, Has t (f x)) : Has t (unary f vs) := by
  rcases vs with _ | ⟨x, _ | xs⟩ <;> first | exact h _ | intro v e; contradiction

private theorem has_binary {t : Typ} {f : Val → Val → Option Val} {vs : List Val}
    (h : ∀ x y, Has t (f x y)) : Has t (binary f vs) := by
  rcases vs with _ | ⟨x, _ | ⟨y, _ | xs⟩⟩ <;> first | exact h _ _ | intro v e; contradiction

private theorem has_ternary {t : Typ} {f : Val → Val → Val → Option Val} {vs : List Val}
    (h : ∀ x y z, Has t (f x y z)) : Has t (ternary f vs) := by
  rcases vs with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | xs⟩⟩⟩ <;>
    first | exact h _ _ _ | intro v e; contradiction

private theorem has_cmp (b : Option Bool) : Val.has_type (Val.of_optbool b) Tint := by
  rcases b with _ | (_ | _) <;> trivial

private theorem has_sel (b : Option Bool) (x y : Val) (t : Typ) :
    Val.has_type (Val.select b x y t) t := by
  cases b with
  | none => trivial
  | some b => exact Val.normalize_type _ _

private theorem has_add (x y : Val) : Val.has_type (Val.add x y) Tint := by
  unfold Val.add
  repeat' first | trivial | rfl | split

private theorem has_sub (x y : Val) : Val.has_type (Val.sub x y) Tint := by
  unfold Val.sub
  repeat' first | trivial | rfl | split

private theorem has_mul (x y : Val) : Val.has_type (Val.mul x y) Tint := by
  unfold Val.mul
  repeat' first | trivial | rfl | split

private theorem has_and (x y : Val) : Val.has_type (Val.and x y) Tint := by
  unfold Val.and
  repeat' first | trivial | rfl | split

private theorem has_or (x y : Val) : Val.has_type (Val.or x y) Tint := by
  unfold Val.or
  repeat' first | trivial | rfl | split

private theorem has_xor (x y : Val) : Val.has_type (Val.xor x y) Tint := by
  unfold Val.xor
  repeat' first | trivial | rfl | split

private theorem has_shl (x y : Val) : Val.has_type (Val.shl x y) Tint := by
  unfold Val.shl
  repeat' first | trivial | rfl | split

private theorem has_shr (x y : Val) : Val.has_type (Val.shr x y) Tint := by
  unfold Val.shr
  repeat' first | trivial | rfl | split

private theorem has_shru (x y : Val) : Val.has_type (Val.shru x y) Tint := by
  unfold Val.shru
  repeat' first | trivial | rfl | split

private theorem has_ror (x y : Val) : Val.has_type (Val.ror x y) Tint := by
  unfold Val.ror
  repeat' first | trivial | rfl | split

private theorem has_addl (x y : Val) : Val.has_type (Val.addl x y) Tlong := by
  unfold Val.addl
  repeat' first | trivial | rfl | split

private theorem has_subl (x y : Val) : Val.has_type (Val.subl x y) Tlong := by
  unfold Val.subl
  repeat' first | trivial | rfl | split

private theorem has_mull (x y : Val) : Val.has_type (Val.mull x y) Tlong := by
  unfold Val.mull
  repeat' first | trivial | rfl | split

private theorem has_mullhs (x y : Val) : Val.has_type (Val.mullhs x y) Tlong := by
  unfold Val.mullhs
  repeat' first | trivial | rfl | split

private theorem has_mullhu (x y : Val) : Val.has_type (Val.mullhu x y) Tlong := by
  unfold Val.mullhu
  repeat' first | trivial | rfl | split

private theorem has_longofwords (x y : Val) : Val.has_type (Val.longofwords x y) Tlong := by
  unfold Val.longofwords
  repeat' first | trivial | rfl | split

private theorem has_andl (x y : Val) : Val.has_type (Val.andl x y) Tlong := by
  unfold Val.andl
  repeat' first | trivial | rfl | split

private theorem has_orl (x y : Val) : Val.has_type (Val.orl x y) Tlong := by
  unfold Val.orl
  repeat' first | trivial | rfl | split

private theorem has_xorl (x y : Val) : Val.has_type (Val.xorl x y) Tlong := by
  unfold Val.xorl
  repeat' first | trivial | rfl | split

private theorem has_shll (x y : Val) : Val.has_type (Val.shll x y) Tlong := by
  unfold Val.shll
  repeat' first | trivial | rfl | split

private theorem has_shrl (x y : Val) : Val.has_type (Val.shrl x y) Tlong := by
  unfold Val.shrl
  repeat' first | trivial | rfl | split

private theorem has_shrlu (x y : Val) : Val.has_type (Val.shrlu x y) Tlong := by
  unfold Val.shrlu
  repeat' first | trivial | rfl | split

private theorem has_rorl (x y : Val) : Val.has_type (Val.rorl x y) Tlong := by
  unfold Val.rorl
  repeat' first | trivial | rfl | split


private theorem has_shift (s : Shift) (v : Val) (n : Amount32) :
    Val.has_type (eval_shift s v n) Tint := by
  cases s <;> first | apply has_shl | apply has_shr | apply has_shru | apply has_ror

private theorem has_shiftl (s : Shift) (v : Val) (n : Amount64) :
    Val.has_type (eval_shiftl s v n) Tlong := by
  cases s <;> first | apply has_shll | apply has_shrl | apply has_shrlu | apply has_rorl

private theorem has_extend (x : Extension) (v : Val) (n : Amount64) :
    Val.has_type (eval_extend x v n) Tlong := has_shll _ _

private theorem has_negint (x : Val) : Val.has_type (Val.negint x) Tint := by
  cases x <;> trivial

private theorem has_notint (x : Val) : Val.has_type (Val.notint x) Tint := by
  cases x <;> trivial

private theorem has_loword (x : Val) : Val.has_type (Val.loword x) Tint := by
  cases x <;> trivial

private theorem has_hiword (x : Val) : Val.has_type (Val.hiword x) Tint := by
  cases x <;> trivial

private theorem has_negl (x : Val) : Val.has_type (Val.negl x) Tlong := by
  cases x <;> trivial

private theorem has_notl (x : Val) : Val.has_type (Val.notl x) Tlong := by
  cases x <;> trivial

private theorem has_negf (x : Val) : Val.has_type (Val.negf x) Tfloat := by
  cases x <;> trivial

private theorem has_absf (x : Val) : Val.has_type (Val.absf x) Tfloat := by
  cases x <;> trivial

private theorem has_floatofsingle (x : Val) : Val.has_type (floatofsingle x) Tfloat := by
  cases x <;> trivial

private theorem has_negfs (x : Val) : Val.has_type (Val.negfs x) Tsingle := by
  cases x <;> trivial

private theorem has_absfs (x : Val) : Val.has_type (Val.absfs x) Tsingle := by
  cases x <;> trivial

private theorem has_singleoffloat (x : Val) : Val.has_type (singleoffloat x) Tsingle := by
  cases x <;> trivial

private theorem has_zero_ext (w : Nat) (x : Val) : Val.has_type (Val.zero_ext w x) Tint := by
  cases x <;> trivial

private theorem has_sign_ext (w : Nat) (x : Val) : Val.has_type (Val.sign_ext w x) Tint := by
  cases x <;> trivial

private theorem has_zero_ext_l (w : Nat) (x : Val) : Val.has_type (Val.zero_ext_l w x) Tlong := by
  cases x <;> trivial

private theorem has_sign_ext_l (w : Nat) (x : Val) : Val.has_type (Val.sign_ext_l w x) Tlong := by
  cases x <;> trivial


private theorem has_lift64 (f : Float → Float → Float) (x y : Val) :
    Val.has_type (FP64.lift f x y) Tfloat := by unfold FP64.lift; split <;> trivial

private theorem has_lift32 (f : Float32' → Float32' → Float32') (x y : Val) :
    Val.has_type (FP32.lift f x y) Tsingle := by unfold FP32.lift; split <;> trivial

set_option maxHeartbeats 1200000 in
private theorem has_eval {F V : Type u} (ge : Genv.T F V) (sp : Val)
    (op : Operation) (vs : List Val) (m : Mem) (hne : op ≠ .Omove) :
    Has (type_of_operation op).2 (eval_operation ge sp op vs m) := by
  cases op with
  | Omove => contradiction
  | Ointconst | Olongconst | Osingleconst | Ofloatconst => exact has_nullary trivial
  | Oaddrsymbol =>
      apply has_nullary
      unfold Genv.symbol_address
      split <;> first | trivial | rfl
  | Oaddrstack => apply has_nullary; cases sp <;> first | trivial | rfl
  | Ocmp => exact has_some (has_cmp _)
  | Osel =>
      rcases vs with _ | ⟨x, _ | ⟨y, ys⟩⟩ <;>
        first | exact has_some (has_sel _ _ _ _) | intro v e; contradiction
  | Oshift => exact has_unary (fun _ => has_some (has_shift _ _ _))
  | Oadd => exact has_binary (fun _ _ => has_some (has_add _ _))
  | Oaddshift => exact has_binary (fun _ _ => has_some (has_add _ _))
  | Oaddimm => exact has_unary (fun _ => has_some (has_add _ _))
  | Oneg => exact has_unary (fun _ => has_some (has_negint _))
  | Onegshift => exact has_unary (fun _ => has_some (has_negint _))
  | Osub => exact has_binary (fun _ _ => has_some (has_sub _ _))
  | Osubshift => exact has_binary (fun _ _ => has_some (has_sub _ _))
  | Omul => exact has_binary (fun _ _ => has_some (has_mul _ _))
  | Omuladd => exact has_ternary (fun _ _ _ => has_some (has_add _ _))
  | Omulsub => exact has_ternary (fun _ _ _ => has_some (has_sub _ _))
  | Odiv =>
      apply has_binary
      intro v1 v2 v e
      unfold Val.divs at e
      split at e <;> first | contradiction | (split at e <;> first | contradiction | cases e; trivial) |
        (obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp e; trivial) | (cases e; trivial)
  | Odivu =>
      apply has_binary
      intro v1 v2 v e
      unfold Val.divu at e
      split at e <;> first | contradiction | (split at e <;> first | contradiction | cases e; trivial) |
        (obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp e; trivial) | (cases e; trivial)
  | Oand => exact has_binary (fun _ _ => has_some (has_and _ _))
  | Oandshift => exact has_binary (fun _ _ => has_some (has_and _ _))
  | Oandimm => exact has_unary (fun _ => has_some (has_and _ _))
  | Oor => exact has_binary (fun _ _ => has_some (has_or _ _))
  | Oorshift => exact has_binary (fun _ _ => has_some (has_or _ _))
  | Oorimm => exact has_unary (fun _ => has_some (has_or _ _))
  | Oxor => exact has_binary (fun _ _ => has_some (has_xor _ _))
  | Oxorshift => exact has_binary (fun _ _ => has_some (has_xor _ _))
  | Oxorimm => exact has_unary (fun _ => has_some (has_xor _ _))
  | Onot => exact has_unary (fun _ => has_some (has_notint _))
  | Onotshift => exact has_unary (fun _ => has_some (has_notint _))
  | Obic => exact has_binary (fun _ _ => has_some (has_and _ _))
  | Obicshift => exact has_binary (fun _ _ => has_some (has_and _ _))
  | Oorn => exact has_binary (fun _ _ => has_some (has_or _ _))
  | Oornshift => exact has_binary (fun _ _ => has_some (has_or _ _))
  | Oeqv => exact has_binary (fun _ _ => has_some (has_xor _ _))
  | Oeqvshift => exact has_binary (fun _ _ => has_some (has_xor _ _))
  | Oshl => exact has_binary (fun _ _ => has_some (has_shl _ _))
  | Oshr => exact has_binary (fun _ _ => has_some (has_shr _ _))
  | Oshru => exact has_binary (fun _ _ => has_some (has_shru _ _))
  | Oshrximm =>
      apply has_unary
      intro v1 v e
      unfold Val.shrx at e
      split at e <;> first | contradiction | (split at e <;> first | contradiction | cases e; trivial) |
        (obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp e; trivial) | (cases e; trivial)
  | Ozext => exact has_unary (fun _ => has_some (has_zero_ext _ _))
  | Osext => exact has_unary (fun _ => has_some (has_sign_ext _ _))
  | Oshlzext => exact has_unary (fun _ => has_some (has_shl _ _))
  | Oshlsext => exact has_unary (fun _ => has_some (has_shl _ _))
  | Ozextshr => exact has_unary (fun _ => has_some (has_zero_ext _ _))
  | Osextshr => exact has_unary (fun _ => has_some (has_sign_ext _ _))
  | Oshiftl => exact has_unary (fun _ => has_some (has_shiftl _ _ _))
  | Oextend => exact has_unary (fun _ => has_some (has_extend _ _ _))
  | Omakelong => exact has_binary (fun _ _ => has_some (has_longofwords _ _))
  | Olowlong => exact has_unary (fun _ => has_some (has_loword _))
  | Ohighlong => exact has_unary (fun _ => has_some (has_hiword _))
  | Oaddl => exact has_binary (fun _ _ => has_some (has_addl _ _))
  | Oaddlshift => exact has_binary (fun _ _ => has_some (has_addl _ _))
  | Oaddlext => exact has_binary (fun _ _ => has_some (has_addl _ _))
  | Oaddlimm => exact has_unary (fun _ => has_some (has_addl _ _))
  | Onegl => exact has_unary (fun _ => has_some (has_negl _))
  | Oneglshift => exact has_unary (fun _ => has_some (has_negl _))
  | Osubl => exact has_binary (fun _ _ => has_some (has_subl _ _))
  | Osublshift => exact has_binary (fun _ _ => has_some (has_subl _ _))
  | Osublext => exact has_binary (fun _ _ => has_some (has_subl _ _))
  | Omull => exact has_binary (fun _ _ => has_some (has_mull _ _))
  | Omulladd => exact has_ternary (fun _ _ _ => has_some (has_addl _ _))
  | Omullsub => exact has_ternary (fun _ _ _ => has_some (has_subl _ _))
  | Omullhs => exact has_binary (fun _ _ => has_some (has_mullhs _ _))
  | Omullhu => exact has_binary (fun _ _ => has_some (has_mullhu _ _))
  | Odivl =>
      apply has_binary
      intro v1 v2 v e
      unfold Val.divls at e
      split at e <;> first | contradiction | (split at e <;> first | contradiction | cases e; trivial) |
        (obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp e; trivial) | (cases e; trivial)
  | Odivlu =>
      apply has_binary
      intro v1 v2 v e
      unfold Val.divlu at e
      split at e <;> first | contradiction | (split at e <;> first | contradiction | cases e; trivial) |
        (obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp e; trivial) | (cases e; trivial)
  | Oandl => exact has_binary (fun _ _ => has_some (has_andl _ _))
  | Oandlshift => exact has_binary (fun _ _ => has_some (has_andl _ _))
  | Oandlimm => exact has_unary (fun _ => has_some (has_andl _ _))
  | Oorl => exact has_binary (fun _ _ => has_some (has_orl _ _))
  | Oorlshift => exact has_binary (fun _ _ => has_some (has_orl _ _))
  | Oorlimm => exact has_unary (fun _ => has_some (has_orl _ _))
  | Oxorl => exact has_binary (fun _ _ => has_some (has_xorl _ _))
  | Oxorlshift => exact has_binary (fun _ _ => has_some (has_xorl _ _))
  | Oxorlimm => exact has_unary (fun _ => has_some (has_xorl _ _))
  | Onotl => exact has_unary (fun _ => has_some (has_notl _))
  | Onotlshift => exact has_unary (fun _ => has_some (has_notl _))
  | Obicl => exact has_binary (fun _ _ => has_some (has_andl _ _))
  | Obiclshift => exact has_binary (fun _ _ => has_some (has_andl _ _))
  | Oornl => exact has_binary (fun _ _ => has_some (has_orl _ _))
  | Oornlshift => exact has_binary (fun _ _ => has_some (has_orl _ _))
  | Oeqvl => exact has_binary (fun _ _ => has_some (has_xorl _ _))
  | Oeqvlshift => exact has_binary (fun _ _ => has_some (has_xorl _ _))
  | Oshll => exact has_binary (fun _ _ => has_some (has_shll _ _))
  | Oshrl => exact has_binary (fun _ _ => has_some (has_shrl _ _))
  | Oshrlu => exact has_binary (fun _ _ => has_some (has_shrlu _ _))
  | Oshrlximm =>
      apply has_unary
      intro v1 v e
      unfold Val.shrxl at e
      split at e <;> first | contradiction | (split at e <;> first | contradiction | cases e; trivial) |
        (obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp e; trivial) | (cases e; trivial)
  | Ozextl => exact has_unary (fun _ => has_some (has_zero_ext_l _ _))
  | Osextl => exact has_unary (fun _ => has_some (has_sign_ext_l _ _))
  | Oshllzext => exact has_unary (fun _ => has_some (has_shll _ _))
  | Oshllsext => exact has_unary (fun _ => has_some (has_shll _ _))
  | Ozextshrl => exact has_unary (fun _ => has_some (has_zero_ext_l _ _))
  | Osextshrl => exact has_unary (fun _ => has_some (has_sign_ext_l _ _))
  | Onegf => exact has_unary (fun _ => has_some (has_negf _))
  | Oabsf => exact has_unary (fun _ => has_some (has_absf _))
  | Oaddf => exact has_binary (fun _ _ => has_some (has_lift64 _ _ _))
  | Osubf => exact has_binary (fun _ _ => has_some (has_lift64 _ _ _))
  | Omulf => exact has_binary (fun _ _ => has_some (has_lift64 _ _ _))
  | Odivf => exact has_binary (fun _ _ => has_some (has_lift64 _ _ _))
  | Onegfs => exact has_unary (fun _ => has_some (has_negfs _))
  | Oabsfs => exact has_unary (fun _ => has_some (has_absfs _))
  | Oaddfs => exact has_binary (fun _ _ => has_some (has_lift32 _ _ _))
  | Osubfs => exact has_binary (fun _ _ => has_some (has_lift32 _ _ _))
  | Omulfs => exact has_binary (fun _ _ => has_some (has_lift32 _ _ _))
  | Odivfs => exact has_binary (fun _ _ => has_some (has_lift32 _ _ _))
  | Osingleoffloat => exact has_unary (fun _ => has_some (has_singleoffloat _))
  | Ofloatofsingle => exact has_unary (fun _ => has_some (has_floatofsingle _))
  | Ointoffloat =>
      apply has_unary
      intro v1 v e
      unfold Val.intoffloat at e
      split at e <;> first | contradiction | (split at e <;> first | contradiction | cases e; trivial) |
        (obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp e; trivial) | (cases e; trivial)
  | Ointuoffloat =>
      apply has_unary
      intro v1 v e
      unfold Val.intuoffloat at e
      split at e <;> first | contradiction | (split at e <;> first | contradiction | cases e; trivial) |
        (obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp e; trivial) | (cases e; trivial)
  | Ofloatofint =>
      apply has_unary
      intro v1 v e
      unfold Val.floatofint at e
      split at e <;> first | contradiction | (split at e <;> first | contradiction | cases e; trivial) |
        (obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp e; trivial) | (cases e; trivial)
  | Ofloatofintu =>
      apply has_unary
      intro v1 v e
      unfold Val.floatofintu at e
      split at e <;> first | contradiction | (split at e <;> first | contradiction | cases e; trivial) |
        (obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp e; trivial) | (cases e; trivial)
  | Ointofsingle =>
      apply has_unary
      intro v1 v e
      unfold Val.intofsingle at e
      split at e <;> first | contradiction | (split at e <;> first | contradiction | cases e; trivial) |
        (obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp e; trivial) | (cases e; trivial)
  | Ointuofsingle =>
      apply has_unary
      intro v1 v e
      unfold Val.intuofsingle at e
      split at e <;> first | contradiction | (split at e <;> first | contradiction | cases e; trivial) |
        (obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp e; trivial) | (cases e; trivial)
  | Osingleofint =>
      apply has_unary
      intro v1 v e
      unfold Val.singleofint at e
      split at e <;> first | contradiction | (split at e <;> first | contradiction | cases e; trivial) |
        (obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp e; trivial) | (cases e; trivial)
  | Osingleofintu =>
      apply has_unary
      intro v1 v e
      unfold Val.singleofintu at e
      split at e <;> first | contradiction | (split at e <;> first | contradiction | cases e; trivial) |
        (obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp e; trivial) | (cases e; trivial)
  | Olongoffloat =>
      apply has_unary
      intro v1 v e
      unfold Val.longoffloat at e
      split at e <;> first | contradiction | (split at e <;> first | contradiction | cases e; trivial) |
        (obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp e; trivial) | (cases e; trivial)
  | Olonguoffloat =>
      apply has_unary
      intro v1 v e
      unfold Val.longuoffloat at e
      split at e <;> first | contradiction | (split at e <;> first | contradiction | cases e; trivial) |
        (obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp e; trivial) | (cases e; trivial)
  | Ofloatoflong =>
      apply has_unary
      intro v1 v e
      unfold Val.floatoflong at e
      split at e <;> first | contradiction | (split at e <;> first | contradiction | cases e; trivial) |
        (obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp e; trivial) | (cases e; trivial)
  | Ofloatoflongu =>
      apply has_unary
      intro v1 v e
      unfold Val.floatoflongu at e
      split at e <;> first | contradiction | (split at e <;> first | contradiction | cases e; trivial) |
        (obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp e; trivial) | (cases e; trivial)
  | Olongofsingle =>
      apply has_unary
      intro v1 v e
      unfold Val.longofsingle at e
      split at e <;> first | contradiction | (split at e <;> first | contradiction | cases e; trivial) |
        (obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp e; trivial) | (cases e; trivial)
  | Olonguofsingle =>
      apply has_unary
      intro v1 v e
      unfold Val.longuofsingle at e
      split at e <;> first | contradiction | (split at e <;> first | contradiction | cases e; trivial) |
        (obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp e; trivial) | (cases e; trivial)
  | Osingleoflong =>
      apply has_unary
      intro v1 v e
      unfold Val.singleoflong at e
      split at e <;> first | contradiction | (split at e <;> first | contradiction | cases e; trivial) |
        (obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp e; trivial) | (cases e; trivial)
  | Osingleoflongu =>
      apply has_unary
      intro v1 v e
      unfold Val.singleoflongu at e
      split at e <;> first | contradiction | (split at e <;> first | contradiction | cases e; trivial) |
        (obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp e; trivial) | (cases e; trivial)

theorem type_of_operation_sound {F V : Type u} (ge : Genv.T F V) (sp : Val)
    (op : Operation) (vs : List Val) (v : Val) (m : Mem) (hne : op ≠ .Omove)
    (h : eval_operation ge sp op vs m = some v) :
    Val.has_type v (type_of_operation op).2 :=
  has_eval ge sp op vs m hne v h

end LCC.AArch64
