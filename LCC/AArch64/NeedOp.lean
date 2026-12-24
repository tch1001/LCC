/-
  Port of aarch64/NeedOp.v: neededness analysis for the AArch64 operators.
-/
import LCC.AArch64.NeedDomain

namespace LCC.AArch64
namespace NeedOp

open NeedDomain

def needs_of_shift (s : Shift) (a : Amount32) (nv : nval) : nval :=
  match s with
  | .Slsl => shlimm nv a.val
  | .Sasr => shrimm nv a.val
  | .Slsr => shruimm nv a.val
  | .Sror => ror nv a.val

def needs_of_shiftl (s : Shift) (a : Amount64) (nv : nval) : nval :=
  match s with
  | .Slsl => shllimm nv a.val
  | .Sasr => shrlimm nv a.val
  | .Slsr => shrluimm nv a.val
  | .Sror => rorl nv a.val

def needs_of_extend (x : Extension) (a : Amount64) (nv : nval) : nval :=
  match x with
  | .Xuns32 => longofintu (shllimm nv a.val)
  | .Xsgn32 => longofint (shllimm nv a.val)

/-- `NeedOp.zero_ext'`. -/
def zero_ext' (s : Int) (nv : nval) : nval :=
  if 0 ≤ s then zero_ext s.toNat nv else default nv

/-- `NeedOp.sign_ext'`. -/
def sign_ext' (s : Int) (nv : nval) : nval :=
  if 0 < s then sign_ext s.toNat nv else default nv

def op1 (nv : nval) : List nval := [nv]
def op2 (nv : nval) : List nval := [nv, nv]
def op3 (nv : nval) : List nval := [nv, nv, nv]

/-- `NeedOp.needs_of_condition`. -/
def needs_of_condition (_cond : Condition) : List nval := []

/-- `NeedOp.needs_of_operation`. -/
def needs_of_operation (op : Operation) (nv : nval) : List nval :=
  match op with
  | .Omove => [nv]
  | .Ointconst _ | .Olongconst _ | .Ofloatconst _ | .Osingleconst _ => []
  | .Oaddrsymbol _ _ | .Oaddrstack _ => []
  | .Oshift s a => [needs_of_shift s a nv]
  | .Oadd | .Osub | .Omul => op2 (modarith nv)
  | .Oaddshift s a | .Osubshift s a => [modarith nv, needs_of_shift s a (modarith nv)]
  | .Oaddimm _ => op1 (modarith nv)
  | .Oneg => op1 (modarith nv)
  | .Onegshift s a => [needs_of_shift s a (modarith nv)]
  | .Omuladd | .Omulsub => op3 (modarith nv)
  | .Odiv | .Odivu => op2 (default nv)
  | .Oand | .Oor | .Oxor => op2 (bitwise nv)
  | .Oandshift s a | .Oorshift s a | .Oxorshift s a =>
      [bitwise nv, needs_of_shift s a (bitwise nv)]
  | .Oandimm n => op1 (andimm nv n)
  | .Oorimm n => op1 (orimm nv n)
  | .Oxorimm _ => op1 (bitwise nv)
  | .Onot => op1 (bitwise nv)
  | .Onotshift s a => [needs_of_shift s a (bitwise nv)]
  | .Obic | .Oorn | .Oeqv => [bitwise nv, bitwise (bitwise nv)]
  | .Obicshift s a | .Oornshift s a | .Oeqvshift s a =>
      [bitwise nv, needs_of_shift s a (bitwise (bitwise nv))]
  | .Oshl | .Oshr | .Oshru => op2 (default nv)
  | .Oshrximm _ => op1 (default nv)
  | .Ozext s => op1 (zero_ext' s nv)
  | .Osext s => op1 (sign_ext' s nv)
  | .Oshlzext s a => op1 (zero_ext' s (shlimm nv a.val))
  | .Oshlsext s a => op1 (sign_ext' s (shlimm nv a.val))
  | .Ozextshr a s => op1 (shruimm (zero_ext' s nv) a.val)
  | .Osextshr a s => op1 (shrimm (sign_ext' s nv) a.val)
  | .Oshiftl s a => [needs_of_shiftl s a nv]
  | .Oextend x a => op1 (needs_of_extend x a nv)
  | .Omakelong => [makelong_hi nv, makelong_lo nv]
  | .Olowlong => op1 (loword nv)
  | .Ohighlong => op1 (hiword nv)
  | .Oaddl | .Omull => op2 (modarith nv)
  | .Osubl => op2 (default nv)
  | .Oaddlshift s a => [modarith nv, needs_of_shiftl s a (modarith nv)]
  | .Oaddlext x a => [modarith nv, needs_of_extend x a (modarith nv)]
  | .Osublshift _ _ | .Osublext _ _ => op2 (default nv)
  | .Oaddlimm _ => op1 (modarith nv)
  | .Onegl => op1 (modarith nv)
  | .Oneglshift s a => [needs_of_shiftl s a (modarith nv)]
  | .Omulladd => op3 (modarith nv)
  -- As in CompCert, Omullsub has no entry for its third argument, which means `All`.
  | .Omullsub | .Omullhs | .Omullhu | .Odivl | .Odivlu => op2 (default nv)
  | .Oandl | .Oorl | .Oxorl | .Obicl | .Oornl | .Oeqvl => op2 (bitwise nv)
  | .Oandlshift s a | .Oorlshift s a | .Oxorlshift s a =>
      [bitwise nv, needs_of_shiftl s a (bitwise nv)]
  | .Obiclshift s a | .Oornlshift s a | .Oeqvlshift s a =>
      [bitwise nv, needs_of_shiftl s a (bitwise (bitwise nv))]
  | .Oandlimm n => op1 (andlimm nv n)
  | .Oorlimm n => op1 (orlimm nv n)
  | .Oxorlimm _ => op1 (bitwise nv)
  | .Onotl => op1 (bitwise nv)
  | .Onotlshift s a => [needs_of_shiftl s a (bitwise nv)]
  | .Oshll | .Oshrl | .Oshrlu => op2 (default nv)
  | .Oshrlximm _ => op1 (default nv)
  | .Ozextl _ | .Osextl _ => op1 (default nv)
  | .Oshllzext _ _ | .Oshllsext _ _ | .Ozextshrl _ _ | .Osextshrl _ _ => op1 (default nv)
  | .Onegf | .Oabsf => op1 (default nv)
  | .Oaddf | .Osubf | .Omulf | .Odivf => op2 (default nv)
  | .Onegfs | .Oabsfs => op1 (default nv)
  | .Oaddfs | .Osubfs | .Omulfs | .Odivfs => op2 (default nv)
  | .Ofloatofsingle | .Osingleoffloat => op1 (default nv)
  | .Ointoffloat | .Ointuoffloat | .Ofloatofint | .Ofloatofintu => op1 (default nv)
  | .Olongoffloat | .Olonguoffloat | .Ofloatoflong | .Ofloatoflongu => op1 (default nv)
  | .Ointofsingle | .Ointuofsingle | .Osingleofint | .Osingleofintu => op1 (default nv)
  | .Olongofsingle | .Olonguofsingle | .Osingleoflong | .Osingleoflongu => op1 (default nv)
  | .Ocmp c => needs_of_condition c
  | .Osel c _ => nv :: nv :: needs_of_condition c

/-- `NeedOp.operation_is_redundant`. -/
def operation_is_redundant (op : Operation) (nv : nval) : Bool :=
  match op with
  | .Ozext s => decide (0 ≤ s) && zero_ext_redundant s.toNat nv
  | .Osext s => decide (0 < s) && sign_ext_redundant s.toNat nv
  | .Oandimm n => andimm_redundant nv n
  | .Oorimm n => orimm_redundant nv n
  | .Oandlimm n => andlimm_redundant nv n
  | .Oorlimm n => orlimm_redundant nv n
  | _ => false

/-! ## Shifts and extensions -/

theorem shift_sound {v w : Val} (s : Shift) (a : Amount32) {x : nval}
    (h : vagree v w (needs_of_shift s a x)) :
    vagree (eval_shift s v a) (eval_shift s w a) x := by
  cases s
  · exact shlimm_sound h
  · exact shruimm_sound h
  · exact shrimm_sound h
  · exact ror_sound h

theorem shiftl_sound {v w : Val} (s : Shift) (a : Amount64) {x : nval}
    (h : vagree v w (needs_of_shiftl s a x)) :
    vagree (eval_shiftl s v a) (eval_shiftl s w a) x := by
  cases s
  · exact shllimm_sound h
  · exact shrluimm_sound h
  · exact shrlimm_sound h
  · exact rorl_sound h

theorem extend_sound {v w : Val} (e : Extension) (a : Amount64) {x : nval}
    (h : vagree v w (needs_of_extend e a x)) :
    vagree (eval_extend e v a) (eval_extend e w a) x := by
  cases e
  · exact shllimm_sound (longofint_sound h)
  · exact shllimm_sound (longofintu_sound h)

/-- An operator that is monotone for `Val.lessdef`, with the default need. -/
private theorem default_sound {f : Val → Val} (hf : f .Vundef = .Vundef) {v w : Val} {x : nval}
    (h : vagree v w (default x)) : vagree (f v) (f w) x := by
  cases x with
  | Nothing => trivial
  | _ =>
    apply vagree_lessdef
    cases lessdef_vagree h with
    | lessdef_refl => exact .lessdef_refl _
    | lessdef_undef => rw [hf]; exact .lessdef_undef _

theorem zero_ext'_sound {v w : Val} {x : nval} (n : Int) (h : vagree v w (zero_ext' n x)) :
    vagree (Val.zero_ext n.toNat v) (Val.zero_ext n.toNat w) x := by
  unfold zero_ext' at h
  split at h
  · exact zero_ext_sound _ h
  · exact default_sound (f := Val.zero_ext n.toNat) rfl h

theorem sign_ext'_sound {v w : Val} {x : nval} (n : Int) (h : vagree v w (sign_ext' n x)) :
    vagree (Val.sign_ext n.toNat v) (Val.sign_ext n.toNat w) x := by
  unfold sign_ext' at h
  split at h
  · exact sign_ext_sound _ h (by omega)
  · exact default_sound (f := Val.sign_ext n.toNat) rfl h

/-! ## Operators of a fixed arity -/

private theorem unary_sound {f : Val → Val} {args args' : List Val} {v : Val} {n nv : nval}
    (heval : unary (fun x => some (f x)) args = some v) (hargs : vagree_list args args' [n])
    (hf : ∀ {x y}, vagree x y n → vagree (f x) (f y) nv) :
    ∃ v', unary (fun x => some (f x)) args' = some v' ∧ vagree v v' nv := by
  unfold unary at heval
  split at heval
  · cases heval
    cases hargs with
    | cons h t => cases t; exact ⟨_, rfl, hf h⟩
  · cases heval

private theorem binary_sound {f : Val → Val → Val} {args args' : List Val} {v : Val}
    {n₁ n₂ nv : nval}
    (heval : binary (fun x y => some (f x y)) args = some v)
    (hargs : vagree_list args args' [n₁, n₂])
    (hf : ∀ {x x' y y'}, vagree x x' n₁ → vagree y y' n₂ → vagree (f x y) (f x' y') nv) :
    ∃ v', binary (fun x y => some (f x y)) args' = some v' ∧ vagree v v' nv := by
  unfold binary at heval
  split at heval
  · cases heval
    cases hargs with
    | cons h₁ t => cases t with
      | cons h₂ t => cases t; exact ⟨_, rfl, hf h₁ h₂⟩
  · cases heval

private theorem ternary_sound {f : Val → Val → Val → Val} {args args' : List Val} {v : Val}
    {n₁ n₂ n₃ nv : nval}
    (heval : ternary (fun x y z => some (f x y z)) args = some v)
    (hargs : vagree_list args args' [n₁, n₂, n₃])
    (hf : ∀ {x x' y y' z z'}, vagree x x' n₁ → vagree y y' n₂ → vagree z z' n₃ →
      vagree (f x y z) (f x' y' z') nv) :
    ∃ v', ternary (fun x y z => some (f x y z)) args' = some v' ∧ vagree v v' nv := by
  unfold ternary at heval
  split at heval
  · cases heval
    cases hargs with
    | cons h₁ t => cases t with
      | cons h₂ t => cases t with
        | cons h₃ t => cases t; exact ⟨_, rfl, hf h₁ h₂ h₃⟩
  · cases heval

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

private theorem ptr64 : LCC.Archi.ptr64 = true := rfl

/-- One step of the Coq hints. -/
local macro "agree" : tactic => `(tactic| with_reducible first
  | assumption
  | apply vagree_same
  | apply ptr64
  | apply shift_sound | apply shiftl_sound | apply extend_sound
  | apply zero_ext'_sound | apply sign_ext'_sound
  | apply add_sound | apply sub_sound | apply mul_sound | apply neg_sound
  | apply andimm_sound | apply orimm_sound | apply andlimm_sound | apply orlimm_sound
  | apply and_sound | apply or_sound | apply xor_sound | apply notint_sound
  | apply shlimm_sound | apply shruimm_sound | apply shrimm_sound
  | apply addl_sound | apply mull_sound | apply negl_sound
  | apply andl_sound | apply orl_sound | apply xorl_sound | apply notl_sound
  | apply makelong_sound | apply loword_sound | apply hiword_sound
  | (rw [modarith_idem]) | (rw [bitwise_idem]))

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
    refine ⟨_, rfl, ?_⟩
    cases heval
    cases hc : eval_condition c args m with
    | none => exact vagree_lessdef nv (.lessdef_undef _)
    | some b =>
      rw [needs_of_condition_sound m m' perm c args b args' hc hargs]
      exact vagree_same _ _
  | Osel c ty =>
    simp only [eval_operation] at heval ⊢
    split at heval
    · rename_i rest
      cases heval
      cases hargs with
      | cons h₁ t => cases t with
        | cons h₂ t =>
          refine ⟨_, rfl, ?_⟩
          cases hc : eval_condition c rest m with
          | none => exact vagree_lessdef nv (.lessdef_undef _)
          | some b =>
            rw [needs_of_condition_sound m m' perm c rest b _ hc t]
            exact select_sound (some b) ty h₁ h₂
    · cases heval
  | _ =>
    first
      | exact standard (.inl hargs)
      | exact standard (.inr (.inl hargs))
      | exact standard (.inr (.inr (.inl hargs)))
      | exact unary_sound heval hargs (by intros; repeat agree)
      | exact binary_sound heval hargs (by intros; repeat agree)
      | exact ternary_sound heval hargs (by intros; repeat agree)

/-- `NeedOp.operation_is_redundant_sound`. -/
theorem operation_is_redundant_sound (op : Operation) (nv : nval)
    (arg₁ : Val) (args : List Val) (v arg₁' : Val) (args' : List Val)
    (hredundant : operation_is_redundant op nv = true)
    (heval : eval_operation ge (.Vptr sp POfs.zero) op (arg₁ :: args) m = some v)
    (hargs : vagree_list (arg₁ :: args) (arg₁' :: args') (needs_of_operation op nv)) :
    vagree v arg₁' nv := by
  cases op with
  | Ozext s | Osext s | Oandimm n | Oorimm n | Oandlimm n | Oorlimm n =>
    simp only [eval_operation, unary] at heval
    split at heval
    · rename_i h
      cases h
      cases heval
      cases hargs with
      | cons h t =>
        simp only [operation_is_redundant, Bool.and_eq_true, decide_eq_true_eq] at hredundant
        first
          | exact andimm_redundant_sound hredundant h
          | exact orimm_redundant_sound hredundant h
          | exact andlimm_redundant_sound hredundant h
          | exact orlimm_redundant_sound hredundant h
          | (rw [zero_ext', if_pos hredundant.1] at h
             exact zero_ext_redundant_sound hredundant.2 h)
          | (rw [sign_ext', if_pos hredundant.1] at h
             exact sign_ext_redundant_sound hredundant.2 h (by omega))
    · cases heval
  | _ => contradiction

end Soundness

end NeedOp
end LCC.AArch64
