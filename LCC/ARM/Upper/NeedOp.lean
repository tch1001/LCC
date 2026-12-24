/-
  LCC — Lean C Compiler
  Port of CompCert `arm/NeedOp.v`: neededness analysis for the ARM operators.
-/
import LCC.ARM.Upper.NeedDomain
import LCC.ARM.Upper.Op

namespace LCC.ARM.Upper

variable [Conf]
set_option linter.unusedSectionVars false

namespace NeedOp

open NeedDomain

/-- `NeedOp.needs_of_shift`. -/
def needs_of_shift (s : Shift) (nv : nval) : nval :=
  match s with
  | .Slsl x => shlimm nv x.s_amount
  | .Slsr x => shruimm nv x.s_amount
  | .Sasr x => shrimm nv x.s_amount
  | .Sror x => ror nv x.s_amount

def op1 (nv : nval) : List nval := [nv]
def op2 (nv : nval) : List nval := [nv, nv]
def op2shift (s : Shift) (nv : nval) : List nval := [nv, needs_of_shift s nv]

/-- `NeedOp.needs_of_condition`. -/
def needs_of_condition (_cond : Condition) : List nval := []

/-- `NeedOp.needs_of_operation`. -/
def needs_of_operation (op : Operation) (nv : nval) : List nval :=
  match op with
  | .Omove => [nv]
  | .Ointconst _ | .Ofloatconst _ | .Osingleconst _ => []
  | .Oaddrsymbol _ _ | .Oaddrstack _ => []
  | .Ocast8signed => op1 (sign_ext 8 nv)
  | .Ocast16signed => op1 (sign_ext 16 nv)
  | .Oadd => op2 (modarith nv)
  | .Oaddshift s => op2shift s (modarith nv)
  | .Oaddimm _ => op1 (modarith nv)
  | .Osub => op2 (default nv)
  | .Osubshift s | .Orsubshift s => op2shift s (default nv)
  | .Orsubimm _ => op1 (default nv)
  | .Omul => op2 (modarith nv)
  | .Omla => [modarith (modarith nv), modarith (modarith nv), modarith nv]
  | .Omulhu | .Omulhs | .Odiv | .Odivu => op2 (default nv)
  | .Oand | .Oor | .Oxor => op2 (bitwise nv)
  | .Oandshift s | .Oorshift s | .Oxorshift s => op2shift s (bitwise nv)
  | .Oandimm n => op1 (andimm nv n)
  | .Oorimm n => op1 (orimm nv n)
  | .Oxorimm _ => op1 (bitwise nv)
  | .Obic => [bitwise nv, bitwise (bitwise nv)]
  | .Obicshift s => [bitwise nv, needs_of_shift s (bitwise (bitwise nv))]
  | .Onot => op1 (bitwise nv)
  | .Onotshift s => op1 (needs_of_shift s (bitwise nv))
  | .Oshl | .Oshr | .Oshru => op2 (default nv)
  | .Oshift s => op1 (needs_of_shift s nv)
  | .Oshrximm _ => op1 (default nv)
  | .Onegf | .Oabsf => op1 (default nv)
  | .Oaddf | .Osubf | .Omulf | .Odivf => op2 (default nv)
  | .Onegfs | .Oabsfs => op1 (default nv)
  | .Oaddfs | .Osubfs | .Omulfs | .Odivfs => op2 (default nv)
  | .Ofloatofsingle | .Osingleoffloat => op1 (default nv)
  | .Ointoffloat | .Ointuoffloat | .Ofloatofint | .Ofloatofintu => op1 (default nv)
  | .Ointofsingle | .Ointuofsingle | .Osingleofint | .Osingleofintu => op1 (default nv)
  | .Omakelong => [makelong_hi nv, makelong_lo nv]
  | .Olowlong => op1 (loword nv)
  | .Ohighlong => op1 (hiword nv)
  | .Ocmp c => needs_of_condition c
  | .Osel c _ => nv :: nv :: needs_of_condition c

/-- `NeedOp.operation_is_redundant`. -/
def operation_is_redundant (op : Operation) (nv : nval) : Bool :=
  match op with
  | .Ocast8signed => sign_ext_redundant 8 nv
  | .Ocast16signed => sign_ext_redundant 16 nv
  | .Oandimm n => andimm_redundant nv n
  | .Oorimm n => orimm_redundant nv n
  | _ => false

/-! ## Shifts and subtraction -/

/-- `NeedOp.needs_of_shift_sound`. -/
theorem shift_sound {v w : Val} (s : Shift) {x : nval}
    (h : vagree v w (needs_of_shift s x)) :
    vagree (eval_shift s v) (eval_shift s w) x := by
  cases s
  · exact shlimm_sound h
  · exact shruimm_sound h
  · exact shrimm_sound h
  · exact ror_sound h

/-- `NeedOp.val_sub_lessdef`. -/
theorem val_sub_lessdef {v₁ v₁' v₂ v₂' : Val} (h₁ : Val.lessdef v₁ v₁') (h₂ : Val.lessdef v₂ v₂') :
    Val.lessdef (Val.sub v₁ v₂) (Val.sub v₁' v₂') := by
  cases h₁ with
  | lessdef_undef => exact .lessdef_undef _
  | lessdef_refl =>
    cases h₂ with
    | lessdef_refl => exact .lessdef_refl _
    | lessdef_undef => cases v₁ <;> exact .lessdef_undef _

/-- On a target with 32-bit pointers a subtraction needs all bits of its operands. -/
private theorem sub_default {v₁ w₁ v₂ w₂ : Val} {x : nval}
    (h₁ : vagree v₁ w₁ (default x)) (h₂ : vagree v₂ w₂ (default x)) :
    vagree (Val.sub v₁ v₂) (Val.sub w₁ w₂) x := by
  cases x with
  | Nothing => trivial
  | _ => exact vagree_lessdef _ (val_sub_lessdef (lessdef_vagree h₁) (lessdef_vagree h₂))

/-! ## Operators of a fixed arity -/

section Arity

variable {ge : RTL.genv} {sp : Val} {m m' : Mem}

private theorem unary_sound {op : Operation} (f : Val → Val)
    (h₀ : ∀ l m, l.length ≠ 1 → eval_operation ge sp op l m = none)
    (h₁ : ∀ x m, eval_operation ge sp op [x] m = some (f x))
    {args args' : List Val} {v : Val} {n₁ nv : nval}
    (heval : eval_operation ge sp op args m = some v) (hargs : vagree_list args args' [n₁])
    (hf : ∀ {x x'}, vagree x x' n₁ →
      vagree (f x) (f x') nv) :
    ∃ v', eval_operation ge sp op args' m' = some v' ∧ vagree v v' nv := by
  match args, heval, hargs with
  | [x], heval, hargs =>
    cases Option.some.inj ((h₁ _ _).symm.trans heval)
    cases hargs with
    | cons a₁ hargs =>
      cases hargs
      exact ⟨_, h₁ _ _, hf a₁⟩
  | [], heval, _ => cases (h₀ _ _ (by simp)).symm.trans heval
  | _ :: _ :: _, heval, _ => cases (h₀ _ _ (by simp)).symm.trans heval

private theorem binary_sound {op : Operation} (f : Val → Val → Val)
    (h₀ : ∀ l m, l.length ≠ 2 → eval_operation ge sp op l m = none)
    (h₁ : ∀ x y m, eval_operation ge sp op [x, y] m = some (f x y))
    {args args' : List Val} {v : Val} {n₁ n₂ nv : nval}
    (heval : eval_operation ge sp op args m = some v) (hargs : vagree_list args args' [n₁, n₂])
    (hf : ∀ {x x' y y'}, vagree x x' n₁ → vagree y y' n₂ →
      vagree (f x y) (f x' y') nv) :
    ∃ v', eval_operation ge sp op args' m' = some v' ∧ vagree v v' nv := by
  match args, heval, hargs with
  | [x, y], heval, hargs =>
    cases Option.some.inj ((h₁ _ _ _).symm.trans heval)
    cases hargs with
    | cons a₁ hargs =>
      cases hargs with
      | cons a₂ hargs =>
        cases hargs
        exact ⟨_, h₁ _ _ _, hf a₁ a₂⟩
  | [], heval, _ => cases (h₀ _ _ (by simp)).symm.trans heval
  | [_], heval, _ => cases (h₀ _ _ (by simp)).symm.trans heval
  | _ :: _ :: _ :: _, heval, _ => cases (h₀ _ _ (by simp)).symm.trans heval

private theorem ternary_sound {op : Operation} (f : Val → Val → Val → Val)
    (h₀ : ∀ l m, l.length ≠ 3 → eval_operation ge sp op l m = none)
    (h₁ : ∀ x y z m, eval_operation ge sp op [x, y, z] m = some (f x y z))
    {args args' : List Val} {v : Val} {n₁ n₂ n₃ nv : nval}
    (heval : eval_operation ge sp op args m = some v) (hargs : vagree_list args args' [n₁, n₂, n₃])
    (hf : ∀ {x x' y y' z z'}, vagree x x' n₁ → vagree y y' n₂ → vagree z z' n₃ →
      vagree (f x y z) (f x' y' z') nv) :
    ∃ v', eval_operation ge sp op args' m' = some v' ∧ vagree v v' nv := by
  match args, heval, hargs with
  | [x, y, z], heval, hargs =>
    cases Option.some.inj ((h₁ _ _ _ _).symm.trans heval)
    cases hargs with
    | cons a₁ hargs =>
      cases hargs with
      | cons a₂ hargs =>
        cases hargs with
        | cons a₃ hargs =>
          cases hargs
          exact ⟨_, h₁ _ _ _ _, hf a₁ a₂ a₃⟩
  | [], heval, _ => cases (h₀ _ _ (by simp)).symm.trans heval
  | [_], heval, _ => cases (h₀ _ _ (by simp)).symm.trans heval
  | [_, _], heval, _ => cases (h₀ _ _ (by simp)).symm.trans heval
  | _ :: _ :: _ :: _ :: _, heval, _ => cases (h₀ _ _ (by simp)).symm.trans heval

end Arity

section Soundness

variable (ge : RTL.genv) (sp : Block) (m m' : Mem)
variable (perm : ∀ b ofs k p, Mem.perm m b ofs k p → Mem.perm m' b ofs k p)

include perm in
/-- `NeedOp.needs_of_condition_sound`. -/
theorem needs_of_condition_sound (cond : Condition) (args : List Val) (b : Bool)
    (args' : List Val) (heval : eval_condition cond args m = some b)
    (hargs : vagree_list args args' (needs_of_condition cond)) :
    eval_condition cond args' m' = some b :=
  default_needs_of_condition_sound m m' perm heval hargs

/-- An operator has no value for another number of arguments. -/
local macro "none_of" : tactic => `(tactic| (
  intro l m hl
  rcases l with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩ <;> first | rfl | exact (hl rfl).elim))

include perm in
/-- `NeedOp.needs_of_operation_sound`. -/
theorem needs_of_operation_sound (op : Operation) (args : List Val) (v : Val)
    (nv : nval) (args' : List Val)
    (heval : eval_operation ge (.Vptr sp POfs.zero) op args m = some v)
    (hargs : vagree_list args args' (needs_of_operation op nv)) (hnv : nv ≠ .Nothing) :
    ∃ v', eval_operation ge (.Vptr sp POfs.zero) op args' m' = some v' ∧ vagree v v' nv := by
  have standard := fun h =>
    default_needs_of_operation_sound (args₂ := args') ge sp m m' perm heval h hnv
  cases op with
  | Ocmp c =>
    have hv : Val.of_optbool (eval_condition c args m) = v := Option.some.inj heval
    subst hv
    refine ⟨_, rfl, ?_⟩
    show vagree _ (Val.of_optbool (eval_condition c args' m')) nv
    cases hc : eval_condition c args m with
    | none => exact vagree_lessdef nv (.lessdef_undef _)
    | some b =>
      rw [needs_of_condition_sound m m' perm c args b args' hc hargs]
      exact vagree_same _ _
  | Osel c ty =>
    match args, heval, hargs with
    | [], heval, _ => cases heval
    | [_], heval, _ => cases heval
    | x :: y :: rest, heval, hargs =>
      cases hargs with
      | cons h₁ t => cases t with
        | cons h₂ t =>
          have hv : Val.select (eval_condition c rest m) x y ty = v := Option.some.inj heval
          subst hv
          refine ⟨_, rfl, ?_⟩
          show vagree _ (Val.select (eval_condition c _ m') _ _ ty) nv
          cases hc : eval_condition c rest m with
          | none => exact vagree_lessdef nv (.lessdef_undef _)
          | some b =>
            rw [needs_of_condition_sound m m' perm c rest b _ hc t]
            exact select_sound (some b) ty h₁ h₂
  | Omove =>
    exact unary_sound id (by none_of) (fun _ _ => rfl) heval hargs id
  | Ocast8signed =>
    exact unary_sound (Val.sign_ext 8) (by none_of) (fun _ _ => rfl) heval hargs
      fun h => sign_ext_sound 8 h (by decide)
  | Ocast16signed =>
    exact unary_sound (Val.sign_ext 16) (by none_of) (fun _ _ => rfl) heval hargs
      fun h => sign_ext_sound 16 h (by decide)
  | Oadd =>
    exact binary_sound Val.add (by none_of) (fun _ _ _ => rfl) heval hargs add_sound
  | Oaddshift s =>
    exact binary_sound (fun x y => Val.add x (eval_shift s y)) (by none_of)
      (fun _ _ _ => rfl) heval hargs fun h₁ h₂ => add_sound h₁ (shift_sound s h₂)
  | Oaddimm n =>
    exact unary_sound (fun x => Val.add x (.Vint n)) (by none_of) (fun _ _ => rfl)
      heval hargs fun h => add_sound h (vagree_same _ _)
  | Osubshift s =>
    exact binary_sound (fun x y => Val.sub x (eval_shift s y)) (by none_of)
      (fun _ _ _ => rfl) heval hargs fun h₁ h₂ => sub_default h₁ (shift_sound s h₂)
  | Orsubshift s =>
    exact binary_sound (fun x y => Val.sub (eval_shift s y) x) (by none_of)
      (fun _ _ _ => rfl) heval hargs fun h₁ h₂ => sub_default (shift_sound s h₂) h₁
  | Omul =>
    exact binary_sound Val.mul (by none_of) (fun _ _ _ => rfl) heval hargs mul_sound
  | Omla =>
    exact ternary_sound (fun x y z => Val.add (Val.mul x y) z) (by none_of)
      (fun _ _ _ _ => rfl) heval hargs fun h₁ h₂ h₃ => add_sound (mul_sound h₁ h₂) h₃
  | Oand =>
    exact binary_sound Val.and (by none_of) (fun _ _ _ => rfl) heval hargs and_sound
  | Oandshift s =>
    exact binary_sound (fun x y => Val.and x (eval_shift s y)) (by none_of)
      (fun _ _ _ => rfl) heval hargs fun h₁ h₂ => and_sound h₁ (shift_sound s h₂)
  | Oandimm n =>
    exact unary_sound (fun x => Val.and x (.Vint n)) (by none_of) (fun _ _ => rfl)
      heval hargs andimm_sound
  | Oor =>
    exact binary_sound Val.or (by none_of) (fun _ _ _ => rfl) heval hargs or_sound
  | Oorshift s =>
    exact binary_sound (fun x y => Val.or x (eval_shift s y)) (by none_of)
      (fun _ _ _ => rfl) heval hargs fun h₁ h₂ => or_sound h₁ (shift_sound s h₂)
  | Oorimm n =>
    exact unary_sound (fun x => Val.or x (.Vint n)) (by none_of) (fun _ _ => rfl)
      heval hargs orimm_sound
  | Oxor =>
    exact binary_sound Val.xor (by none_of) (fun _ _ _ => rfl) heval hargs xor_sound
  | Oxorshift s =>
    exact binary_sound (fun x y => Val.xor x (eval_shift s y)) (by none_of)
      (fun _ _ _ => rfl) heval hargs fun h₁ h₂ => xor_sound h₁ (shift_sound s h₂)
  | Oxorimm n =>
    exact unary_sound (fun x => Val.xor x (.Vint n)) (by none_of) (fun _ _ => rfl)
      heval hargs fun h => xor_sound h (vagree_same _ _)
  | Obic =>
    exact binary_sound (fun x y => Val.and x (Val.notint y)) (by none_of)
      (fun _ _ _ => rfl) heval hargs fun h₁ h₂ => and_sound h₁ (notint_sound h₂)
  | Obicshift s =>
    exact binary_sound (fun x y => Val.and x (Val.notint (eval_shift s y))) (by none_of)
      (fun _ _ _ => rfl) heval hargs fun h₁ h₂ => and_sound h₁ (notint_sound (shift_sound s h₂))
  | Onot =>
    exact unary_sound Val.notint (by none_of) (fun _ _ => rfl) heval hargs notint_sound
  | Onotshift s =>
    exact unary_sound (fun x => Val.notint (eval_shift s x)) (by none_of)
      (fun _ _ => rfl) heval hargs fun h => notint_sound (shift_sound s h)
  | Oshift s =>
    exact unary_sound (eval_shift s) (by none_of) (fun _ _ => rfl) heval hargs (shift_sound s)
  | Omakelong =>
    exact binary_sound Val.longofwords (by none_of) (fun _ _ _ => rfl) heval hargs makelong_sound
  | Olowlong =>
    exact unary_sound Val.loword (by none_of) (fun _ _ => rfl) heval hargs loword_sound
  | Ohighlong =>
    exact unary_sound Val.hiword (by none_of) (fun _ _ => rfl) heval hargs hiword_sound
  | _ =>
    first
      | exact standard (.inl hargs)
      | exact standard (.inr (.inl hargs))
      | exact standard (.inr (.inr (.inl hargs)))

/-- `NeedOp.operation_is_redundant_sound`. -/
theorem operation_is_redundant_sound (op : Operation) (nv : nval)
    (arg₁ : Val) (args : List Val) (v arg₁' : Val) (args' : List Val)
    (hredundant : operation_is_redundant op nv = true)
    (heval : eval_operation ge (.Vptr sp POfs.zero) op (arg₁ :: args) m = some v)
    (hargs : vagree_list (arg₁ :: args) (arg₁' :: args') (needs_of_operation op nv)) :
    vagree v arg₁' nv := by
  cases op with
  | Ocast8signed | Ocast16signed | Oandimm n | Oorimm n =>
    match args, heval, hargs with
    | _ :: _, heval, _ => cases heval
    | [], heval, hargs =>
      cases Option.some.inj heval
      cases hargs with
      | cons h t =>
        first
          | exact andimm_redundant_sound hredundant h
          | exact orimm_redundant_sound hredundant h
          | exact sign_ext_redundant_sound hredundant h (by decide)
  | _ => contradiction

end Soundness

end NeedOp
end LCC.ARM.Upper
