/- Every accepted operation is translated to plain instructions. -/
import LCC.AArch64.ExpandShape

namespace LCC.AArch64.Expand
open Asm Asmgen

section Shapes
variable {A B C D : Type}

private theorem one {x : Res A} {G : A → Code → Code} (h : ∀ a, Prefix (G a)) :
    Emits (fun k => Res.bind x (fun a => Res.ok (G a k))) := .bind fun a => .ok (h a)

private theorem two {x : Res A} {y : Res B} {G : A → B → Code → Code} (h : ∀ a b, Prefix (G a b)) :
    Emits (fun k => Res.bind x (fun a => Res.bind y (fun b => Res.ok (G a b k)))) :=
  .bind fun a => .bind fun b => .ok (h a b)

private theorem three {x : Res A} {y : Res B} {z : Res C} {G : A → B → C → Code → Code}
    (h : ∀ a b c, Prefix (G a b c)) :
    Emits (fun k => Res.bind x (fun a => Res.bind y (fun b => Res.bind z (fun c =>
      Res.ok (G a b c k))))) :=
  .bind fun a => .bind fun b => .bind fun c => .ok (h a b c)

private theorem four {x : Res A} {y : Res B} {z : Res C} {w : Res D} {G : A → B → C → D → Code → Code}
    (h : ∀ a b c d, Prefix (G a b c d)) :
    Emits (fun k => Res.bind x (fun a => Res.bind y (fun b => Res.bind z (fun c =>
      Res.bind w (fun d => Res.ok (G a b c d k)))))) :=
  .bind fun a => .bind fun b => .bind fun c => .bind fun d => .ok (h a b c d)

end Shapes

private theorem emits_nullary (reloc : Ident → Bool) (op : Operation) (res : Mreg)
    (h : ∀ c, op ≠ .Ocmp c) : Emits (transl_op reloc op [] res) := by
  cases op
  case Ocmp c => exact absurd rfl (h c)
  case Ointconst => exact one (fun _ => prefix_loadimm32 _ _)
  case Olongconst => exact one (fun _ => prefix_loadimm64 _ _)
  case Ofloatconst f =>
    refine one (fun _ => .cons ?_ .id)
    split <;> rfl
  case Osingleconst f =>
    refine one (fun _ => .cons ?_ .id)
    split <;> rfl
  case Oaddrsymbol => exact one (fun _ => prefix_loadsymbol _ _ _ _)
  case Oaddrstack => exact one (fun _ => prefix_addimm64 _ _ _)
  all_goals exact .error

/-- Conditional selection shares its translation between arities. -/
private theorem emits_select (reloc : Ident → Bool) (c : Condition) (ty : Typ) (a b : Mreg)
    (args : List Mreg) (res : Mreg) : Emits (transl_op reloc (.Osel c ty) (a :: b :: args) res) := by
  show Emits (fun k => match preg_of res with
    | .IR r => Res.bind (ireg_of a) fun r1 => Res.bind (ireg_of b) fun r2 =>
      if r1 = r2 then Res.ok (.Pmov r r1 :: k)
      else transl_cond c args (.Pcsel r r1 r2 (cond_for_cond c) :: k)
    | .FR r => Res.bind (freg_of a) fun r1 => Res.bind (freg_of b) fun r2 =>
      if r1 = r2 then Res.ok (.Pfmov r r1 :: k)
      else transl_cond c args (.Pfsel r r1 r2 (cond_for_cond c) :: k)
    | _ => .error (msg "Asmgen.Osel"))
  split
  · refine .bind fun _ => .bind fun _ => ?_
    split
    · exact .ok (.cons rfl .id)
    · exact .comp (emits_cond _ _) (.cons rfl .id)
  · refine .bind fun _ => .bind fun _ => ?_
    split
    · exact .ok (.cons rfl .id)
    · exact .comp (emits_cond _ _) (.cons rfl .id)
  · exact .error

private theorem emits_unary (reloc : Ident → Bool) (op : Operation) (a res : Mreg)
    (h : ∀ c, op ≠ .Ocmp c) : Emits (transl_op reloc op [a] res) := by
  cases op
  case Ocmp c => exact absurd rfl (h c)
  case Omove =>
    show Emits (fun k => match preg_of res, preg_of a with
      | .IR rd, .IR ra => Res.ok (.Pmov rd ra :: k)
      | .FR rd, .FR ra => Res.ok (.Pfmov rd ra :: k)
      | _, _ => .error (msg "Asmgen.Omove"))
    split
    · exact .ok (.cons rfl .id)
    · exact .ok (.cons rfl .id)
    · exact .error
  case Olowlong =>
    show Emits (fun k => Res.bind (ireg_of res) fun rd => Res.bind (ireg_of a) fun r1 =>
      if rd ≠ r1 then Res.assertionFailed else Res.ok (.Pcvtx2w rd :: k))
    refine .bind fun _ => .bind fun _ => ?_
    split
    · exact .error
    · exact .ok (.cons rfl .id)
  case Oshift | Oneg | Onegshift | Onot | Onotshift | Ozext | Osext | Oshlzext | Oshlsext |
      Ozextshr | Osextshr | Oshiftl | Onegl | Oneglshift | Onotl | Onotlshift | Ozextl | Osextl |
      Oshllzext | Oshllsext | Ozextshrl | Osextshrl | Onegf | Oabsf | Onegfs | Oabsfs |
      Osingleoffloat | Ofloatofsingle | Ointoffloat | Ointuoffloat | Ofloatofint | Ofloatofintu |
      Ointofsingle | Ointuofsingle | Osingleofint | Osingleofintu | Olongoffloat |
      Olonguoffloat | Ofloatoflong | Ofloatoflongu | Olongofsingle | Olonguofsingle |
      Osingleoflong | Osingleoflongu =>
    exact two (fun _ _ => .cons rfl .id)
  case Oaddimm =>
    exact two (fun _ _ => prefix_addimm32 _ _ _)
  case Oandimm | Oorimm | Oxorimm =>
    exact two (fun _ _ => prefix_logicalimm32 _ _ _ (fun _ _ _ => rfl) (fun _ _ _ _ => rfl))
  case Oshrximm =>
    exact two (fun _ _ => prefix_shrx32 _ _ _)
  case Oextend =>
    exact two (fun _ _ => prefix_move_extended _ _ _ _)
  case Oaddlimm =>
    exact two (fun _ _ => prefix_addimm64 _ _ _)
  case Oandlimm | Oorlimm | Oxorlimm =>
    exact two (fun _ _ => prefix_logicalimm64 _ _ _ (fun _ _ _ => rfl) (fun _ _ _ _ => rfl))
  case Oshrlximm =>
    exact two (fun _ _ => prefix_shrx64 _ _ _)
  all_goals exact .error

private theorem emits_binary (reloc : Ident → Bool) (op : Operation) (a b res : Mreg)
    (h : ∀ c, op ≠ .Ocmp c) : Emits (transl_op reloc op [a, b] res) := by
  cases op
  case Ocmp c => exact absurd rfl (h c)
  case Osel => exact emits_select _ _ _ _ _ _ _
  case Oadd | Oaddshift | Osub | Osubshift | Omul | Odiv | Odivu | Oand | Oandshift | Oor |
      Oorshift | Oxor | Oxorshift | Obic | Obicshift | Oorn | Oornshift | Oeqv | Oeqvshift |
      Oshl | Oshr | Oshru | Oaddl | Oaddlshift | Osubl | Osublshift | Omull | Omullhs | Omullhu |
      Odivl | Odivlu | Oandl | Oandlshift | Oorl | Oorlshift | Oxorl | Oxorlshift | Obicl |
      Obiclshift | Oornl | Oornlshift | Oeqvl | Oeqvlshift | Oshll | Oshrl | Oshrlu | Oaddf |
      Osubf | Omulf | Odivf | Oaddfs | Osubfs | Omulfs | Odivfs =>
    exact three (fun _ _ _ => .cons rfl .id)
  case Oaddlext | Osublext =>
    exact three (fun _ _ _ => prefix_arith_extended _ _ _ _ _ (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl))
  all_goals exact .error

private theorem emits_ternary (reloc : Ident → Bool) (op : Operation) (a b c res : Mreg)
    (h : ∀ c, op ≠ .Ocmp c) : Emits (transl_op reloc op [a, b, c] res) := by
  cases op
  case Ocmp c => exact absurd rfl (h c)
  case Osel => exact emits_select _ _ _ _ _ _ _
  case Omuladd | Omulsub | Omulladd | Omullsub =>
    exact four (fun _ _ _ _ => .cons rfl .id)
  all_goals exact .error

theorem emits_op (reloc : Ident → Bool) (op : Operation) (args : List Mreg) (res : Mreg) :
    Emits (transl_op reloc op args res) := by
  by_cases h : ∀ c, op ≠ .Ocmp c
  · match args with
    | [] => exact emits_nullary _ _ _ h
    | [a] => exact emits_unary _ _ _ _ h
    | [a, b] => exact emits_binary _ _ _ _ _ h
    | [a, b, c] => exact emits_ternary _ _ _ _ _ _ h
    | a :: b :: c :: d :: rest =>
      cases op
      case Ocmp c => exact absurd rfl (h c)
      case Osel => exact emits_select _ _ _ _ _ _ _
      all_goals exact .error
  · obtain ⟨c, hc⟩ := Classical.not_forall.mp h
    obtain rfl := Classical.not_not.mp hc
    exact .bind (fun _ => .comp (emits_cond c args) (.cons rfl .id))

end LCC.AArch64.Expand
