/-
  LCC — Lean C Compiler
  Port of CompCert `aarch64/SelectOp.vp`: smart constructors for the 32-bit
  integer, floating-point and address operations of AArch64.

  The Coq file is written with `Nondetfunction`, whose cases are tried in
  order.  The cases below keep that order.  Coq's `?? arith_shift s` guards
  become calls of `arithShift?`, which are placed between the cases that come
  before and after them.
-/
import LCC.AArch64.CminorSel
import LCC.AArch64.Eval

namespace LCC.AArch64
namespace SelectOp

open CminorSel

/-- `Zbits.Z_is_power2`. -/
def Z_is_power2 (x : Int) : Option Int :=
  if 0 < x ∧ x.toNat = 2 ^ x.toNat.log2 then some (x.toNat.log2 : Int) else none

/-- `Zbits.Z_is_power2m1`: `x = 2 ^ i - 1`. -/
def Z_is_power2m1 (x : Int) : Option Int := Z_is_power2 (x + 1)

/-- `SelectOp.arith_shift`: rotated operands are not supported by arithmetic
    operations. -/
def arith_shift : Shift → Bool
  | .Sror => false
  | _ => true

/-- The pattern `Eop (Oshift s a) (t:::Enil) ?? arith_shift s`. -/
def arithShift? : Expr → Option (Shift × Amount32 × Expr)
  | .Eop (.Oshift s a) (t ::: .Enil) =>
      if arith_shift s then some (s, a, t) else none
  | _ => none

/-! ## Constants and addresses -/

/-- The parameter `SelectOp.symbol_is_relocatable`: symbols, such as external
    ones on macOS, that the `Aglobal` addressing mode cannot reach. -/
class SymbolRelocationOracle : Type where
  symbol_is_relocatable : Ident → Bool

/-- `SelectOp.symbol_is_relocatable`. -/
def symbol_is_relocatable [oracle : SymbolRelocationOracle] (id : Ident) : Bool :=
  oracle.symbol_is_relocatable id

/-- `SelectOp.addrsymbol`. -/
def addrsymbol (id : Ident) (ofs : Ptrofs) : Expr := .Eop (.Oaddrsymbol id ofs) .Enil

/-- `SelectOp.addrstack`. -/
def addrstack (ofs : Ptrofs) : Expr := .Eop (.Oaddrstack ofs) .Enil

/-! ## Integer addition -/

/-- `SelectOp.addimm`. -/
def addimm (n : Int32) (e : Expr) : Expr :=
  if I32.eq n I32.zero then e else
  match e with
  | .Eop (.Ointconst m) .Enil => .Eop (.Ointconst (I32.add n m)) .Enil
  | .Eop (.Oaddimm m) (t ::: .Enil) => .Eop (.Oaddimm (I32.add n m)) (t ::: .Enil)
  | _ => .Eop (.Oaddimm n) (e ::: .Enil)

/-- `SelectOp.add`. -/
def add (e₁ e₂ : Expr) : Expr :=
  match e₁, e₂ with
  | .Eop (.Ointconst n₁) .Enil, t₂ => addimm n₁ t₂
  | t₁, .Eop (.Ointconst n₂) .Enil => addimm n₂ t₁
  | .Eop (.Oaddimm n₁) (t₁ ::: .Enil), .Eop (.Oaddimm n₂) (t₂ ::: .Enil) =>
      addimm (I32.add n₁ n₂) (.Eop .Oadd (t₁ ::: t₂ ::: .Enil))
  | .Eop (.Oaddimm n₁) (t₁ ::: .Enil), t₂ =>
      addimm n₁ (.Eop .Oadd (t₁ ::: t₂ ::: .Enil))
  | t₁, .Eop (.Oaddimm n₂) (t₂ ::: .Enil) =>
      addimm n₂ (.Eop .Oadd (t₁ ::: t₂ ::: .Enil))
  | _, _ =>
  match arithShift? e₁, arithShift? e₂ with
  | some (s, a, t₁), _ => .Eop (.Oaddshift s a) (e₂ ::: t₁ ::: .Enil)
  | none, some (s, a, t₂) => .Eop (.Oaddshift s a) (e₁ ::: t₂ ::: .Enil)
  | none, none =>
  match e₁, e₂ with
  | .Eop .Omul (t₁ ::: t₂ ::: .Enil), t₃ =>
      .Eop .Omuladd (t₃ ::: t₁ ::: t₂ ::: .Enil)
  | t₁, .Eop .Omul (t₂ ::: t₃ ::: .Enil) =>
      .Eop .Omuladd (t₁ ::: t₂ ::: t₃ ::: .Enil)
  | _, _ => .Eop .Oadd (e₁ ::: e₂ ::: .Enil)

/-! ## Opposite -/

/-- `SelectOp.negint`. -/
def negint (e : Expr) : Expr :=
  match e with
  | .Eop (.Ointconst n) .Enil => .Eop (.Ointconst (I32.neg n)) .Enil
  | _ =>
  match arithShift? e with
  | some (s, a, t₁) => .Eop (.Onegshift s a) (t₁ ::: .Enil)
  | none => .Eop .Oneg (e ::: .Enil)

/-! ## Integer and pointer subtraction -/

/-- `SelectOp.sub`. -/
def sub (e₁ e₂ : Expr) : Expr :=
  match e₁, e₂ with
  | t₁, .Eop (.Ointconst n₂) .Enil => addimm (I32.neg n₂) t₁
  | .Eop (.Oaddimm n₁) (t₁ ::: .Enil), .Eop (.Oaddimm n₂) (t₂ ::: .Enil) =>
      addimm (I32.sub n₁ n₂) (.Eop .Osub (t₁ ::: t₂ ::: .Enil))
  | .Eop (.Oaddimm n₁) (t₁ ::: .Enil), t₂ =>
      addimm n₁ (.Eop .Osub (t₁ ::: t₂ ::: .Enil))
  | t₁, .Eop (.Oaddimm n₂) (t₂ ::: .Enil) =>
      addimm (I32.neg n₂) (.Eop .Osub (t₁ ::: t₂ ::: .Enil))
  | _, _ =>
  match arithShift? e₂ with
  | some (s, a, t₂) => .Eop (.Osubshift s a) (e₁ ::: t₂ ::: .Enil)
  | none =>
  match e₂ with
  | .Eop .Omul (t₂ ::: t₃ ::: .Enil) => .Eop .Omulsub (e₁ ::: t₂ ::: t₃ ::: .Enil)
  | _ => .Eop .Osub (e₁ ::: e₂ ::: .Enil)

/-! ## Immediate shifts -/

/-- `SelectOp.shlimm_base`. -/
def shlimm_base (e₁ : Expr) (n : Int32) : Expr :=
  .Eop (.Oshift .Slsl (mk_amount32 n)) (e₁ ::: .Enil)

/-- `SelectOp.shlimm`. -/
def shlimm (e₁ : Expr) (n : Int32) : Expr :=
  if I32.eq n I32.zero then e₁
  else if !I32.ltu n I32.iwordsize then
    .Eop .Oshl (e₁ ::: .Eop (.Ointconst n) .Enil ::: .Enil)
  else match e₁ with
    | .Eop (.Ointconst n₁) .Enil => .Eop (.Ointconst (I32.shl n₁ n)) .Enil
    | .Eop (.Oshift .Slsl a) (t₁ ::: .Enil) =>
        if I32.ltu (I32.add a n) I32.iwordsize
        then shlimm_base t₁ (I32.add a n)
        else shlimm_base e₁ n
    | .Eop (.Ozext s) (t₁ ::: .Enil) =>
        .Eop (.Oshlzext s (mk_amount32 n)) (t₁ ::: .Enil)
    | .Eop (.Osext s) (t₁ ::: .Enil) =>
        .Eop (.Oshlsext s (mk_amount32 n)) (t₁ ::: .Enil)
    | .Eop (.Oshlzext s a) (t₁ ::: .Enil) =>
        if I32.ltu (I32.add a n) I32.iwordsize
        then .Eop (.Oshlzext s (mk_amount32 (I32.add a n))) (t₁ ::: .Enil)
        else shlimm_base e₁ n
    | .Eop (.Oshlsext s a) (t₁ ::: .Enil) =>
        if I32.ltu (I32.add a n) I32.iwordsize
        then .Eop (.Oshlsext s (mk_amount32 (I32.add a n))) (t₁ ::: .Enil)
        else shlimm_base e₁ n
    | _ => shlimm_base e₁ n

/-- `SelectOp.shruimm_base`. -/
def shruimm_base (e₁ : Expr) (n : Int32) : Expr :=
  .Eop (.Oshift .Slsr (mk_amount32 n)) (e₁ ::: .Enil)

/-- `SelectOp.shruimm`. -/
def shruimm (e₁ : Expr) (n : Int32) : Expr :=
  if I32.eq n I32.zero then e₁
  else if !I32.ltu n I32.iwordsize then
    .Eop .Oshru (e₁ ::: .Eop (.Ointconst n) .Enil ::: .Enil)
  else match e₁ with
    | .Eop (.Ointconst n₁) .Enil => .Eop (.Ointconst (I32.shru n₁ n)) .Enil
    | .Eop (.Oshift .Slsl a) (t₁ ::: .Enil) =>
        if I32.ltu n a
        then .Eop (.Oshlzext (I32.wordsize - I32.unsigned a) (mk_amount32 (I32.sub a n)))
          (t₁ ::: .Enil)
        else .Eop (.Ozextshr (mk_amount32 (I32.sub n a)) (I32.wordsize - I32.unsigned n))
          (t₁ ::: .Enil)
    | .Eop (.Oshift .Slsr a) (t₁ ::: .Enil) =>
        if I32.ltu (I32.add a n) I32.iwordsize
        then shruimm_base t₁ (I32.add a n)
        else shruimm_base e₁ n
    | .Eop (.Ozext s) (t₁ ::: .Enil) =>
        if I32.unsigned n < s
        then .Eop (.Ozextshr (mk_amount32 n) (s - I32.unsigned n)) (t₁ ::: .Enil)
        else .Eop (.Ointconst I32.zero) .Enil
    | _ => shruimm_base e₁ n

/-- `SelectOp.shrimm_base`. -/
def shrimm_base (e₁ : Expr) (n : Int32) : Expr :=
  .Eop (.Oshift .Sasr (mk_amount32 n)) (e₁ ::: .Enil)

/-- `SelectOp.shrimm`. -/
def shrimm (e₁ : Expr) (n : Int32) : Expr :=
  if I32.eq n I32.zero then e₁
  else if !I32.ltu n I32.iwordsize then
    .Eop .Oshr (e₁ ::: .Eop (.Ointconst n) .Enil ::: .Enil)
  else match e₁ with
    | .Eop (.Ointconst n₁) .Enil => .Eop (.Ointconst (I32.shr n₁ n)) .Enil
    | .Eop (.Oshift .Slsl a) (t₁ ::: .Enil) =>
        if I32.ltu n a
        then .Eop (.Oshlsext (I32.wordsize - I32.unsigned a) (mk_amount32 (I32.sub a n)))
          (t₁ ::: .Enil)
        else .Eop (.Osextshr (mk_amount32 (I32.sub n a)) (I32.wordsize - I32.unsigned n))
          (t₁ ::: .Enil)
    | .Eop (.Oshift .Sasr a) (t₁ ::: .Enil) =>
        if I32.ltu (I32.add a n) I32.iwordsize
        then shrimm_base t₁ (I32.add a n)
        else shrimm_base e₁ n
    | .Eop (.Osext s) (t₁ ::: .Enil) =>
        if I32.unsigned n < s ∧ s < I32.wordsize
        then .Eop (.Osextshr (mk_amount32 n) (s - I32.unsigned n)) (t₁ ::: .Enil)
        else shrimm_base e₁ n
    | _ => shrimm_base e₁ n

/-! ## Integer multiply -/

/-- `SelectOp.mulimm_base`. -/
def mulimm_base (n₁ : Int32) (e₂ : Expr) : Expr :=
  match I32.one_bits n₁ with
  | [i] => shlimm e₂ i
  | [i, j] => .Elet e₂ (add (shlimm (.Eletvar 0) i) (shlimm (.Eletvar 0) j))
  | _ => .Eop .Omul (.Eop (.Ointconst n₁) .Enil ::: e₂ ::: .Enil)

/-- `SelectOp.mulimm`. -/
def mulimm (n₁ : Int32) (e₂ : Expr) : Expr :=
  if I32.eq n₁ I32.zero then .Eop (.Ointconst I32.zero) .Enil
  else if I32.eq n₁ I32.one then e₂
  else match e₂ with
  | .Eop (.Ointconst n₂) .Enil => .Eop (.Ointconst (I32.mul n₁ n₂)) .Enil
  | .Eop (.Oaddimm n₂) (t₂ ::: .Enil) => addimm (I32.mul n₁ n₂) (mulimm_base n₁ t₂)
  | _ => mulimm_base n₁ e₂

/-- `SelectOp.mul`. -/
def mul (e₁ e₂ : Expr) : Expr :=
  match e₁, e₂ with
  | .Eop (.Ointconst n₁) .Enil, t₂ => mulimm n₁ t₂
  | t₁, .Eop (.Ointconst n₂) .Enil => mulimm n₂ t₁
  | _, _ => .Eop .Omul (e₁ ::: e₂ ::: .Enil)

/-- `SelectOp.mulhs`. -/
def mulhs (e₁ e₂ : Expr) : Expr :=
  .Eop .Olowlong
    (.Eop (.Oshiftl .Sasr (mk_amount64 (I32.repr 32)))
       (.Eop .Omull (.Eop (.Oextend .Xsgn32 (mk_amount64 I32.zero)) (e₁ ::: .Enil) :::
                     .Eop (.Oextend .Xsgn32 (mk_amount64 I32.zero)) (e₂ ::: .Enil) :::
                     .Enil) ::: .Enil)
      ::: .Enil)

/-- `SelectOp.mulhu`. -/
def mulhu (e₁ e₂ : Expr) : Expr :=
  .Eop .Olowlong
    (.Eop (.Oshiftl .Slsr (mk_amount64 (I32.repr 32)))
       (.Eop .Omull (.Eop (.Oextend .Xuns32 (mk_amount64 I32.zero)) (e₁ ::: .Enil) :::
                     .Eop (.Oextend .Xuns32 (mk_amount64 I32.zero)) (e₂ ::: .Enil) :::
                     .Enil) ::: .Enil)
      ::: .Enil)

/-! ## Integer conversions -/

/-- `SelectOp.zero_ext`. -/
def zero_ext (sz : Int) (e : Expr) : Expr :=
  match e with
  | .Eop (.Ointconst n) .Enil => .Eop (.Ointconst (I32.zero_ext sz.toNat n)) .Enil
  | .Eop (.Oshift .Slsr a) (t₁ ::: .Enil) => .Eop (.Ozextshr a sz) (t₁ ::: .Enil)
  | .Eop (.Oshift .Slsl a) (t₁ ::: .Enil) =>
      if I32.unsigned a < sz
      then .Eop (.Oshlzext (sz - I32.unsigned a) a) (t₁ ::: .Enil)
      else .Eop (.Ozext sz) (e ::: .Enil)
  | _ => .Eop (.Ozext sz) (e ::: .Enil)

/-- `SelectOp.sign_ext`. -/
def sign_ext (sz : Int) (e : Expr) : Expr :=
  match e with
  | .Eop (.Ointconst n) .Enil => .Eop (.Ointconst (I32.sign_ext sz.toNat n)) .Enil
  | .Eop (.Oshift .Sasr a) (t₁ ::: .Enil) => .Eop (.Osextshr a sz) (t₁ ::: .Enil)
  | .Eop (.Oshift .Slsl a) (t₁ ::: .Enil) =>
      if I32.unsigned a < sz
      then .Eop (.Oshlsext (sz - I32.unsigned a) a) (t₁ ::: .Enil)
      else .Eop (.Osext sz) (e ::: .Enil)
  | _ => .Eop (.Osext sz) (e ::: .Enil)

/-- `SelectOp.cast8unsigned`. -/
def cast8unsigned (e : Expr) : Expr := zero_ext 8 e
/-- `SelectOp.cast8signed`. -/
def cast8signed (e : Expr) : Expr := sign_ext 8 e
/-- `SelectOp.cast16unsigned`. -/
def cast16unsigned (e : Expr) : Expr := zero_ext 16 e
/-- `SelectOp.cast16signed`. -/
def cast16signed (e : Expr) : Expr := sign_ext 16 e

/-! ## Bitwise operators -/

/-- `SelectOp.notint`. -/
def notint (e : Expr) : Expr :=
  match e with
  | .Eop (.Ointconst n) .Enil => .Eop (.Ointconst (I32.not n)) .Enil
  | .Eop (.Oshift s a) (t₁ ::: .Enil) => .Eop (.Onotshift s a) (t₁ ::: .Enil)
  | .Eop .Onot (t₁ ::: .Enil) => t₁
  | .Eop (.Onotshift s a) (t₁ ::: .Enil) => .Eop (.Oshift s a) (t₁ ::: .Enil)
  | .Eop .Obic (t₁ ::: t₂ ::: .Enil) => .Eop .Oorn (t₂ ::: t₁ ::: .Enil)
  | .Eop .Oorn (t₁ ::: t₂ ::: .Enil) => .Eop .Obic (t₂ ::: t₁ ::: .Enil)
  | .Eop .Oxor (t₁ ::: t₂ ::: .Enil) => .Eop .Oeqv (t₁ ::: t₂ ::: .Enil)
  | .Eop .Oeqv (t₁ ::: t₂ ::: .Enil) => .Eop .Oxor (t₁ ::: t₂ ::: .Enil)
  | _ => .Eop .Onot (e ::: .Enil)

/-- `SelectOp.andimm_base`. -/
def andimm_base (n₁ : Int32) (e₂ : Expr) : Expr :=
  if I32.eq n₁ I32.zero then .Eop (.Ointconst I32.zero) .Enil else
  if I32.eq n₁ I32.mone then e₂ else
  match Z_is_power2m1 (I32.unsigned n₁) with
  | some s => zero_ext s e₂
  | none => .Eop (.Oandimm n₁) (e₂ ::: .Enil)

/-- `SelectOp.andimm`. -/
def andimm (n₁ : Int32) (e₂ : Expr) : Expr :=
  match e₂ with
  | .Eop (.Ointconst n₂) .Enil => .Eop (.Ointconst (I32.and n₁ n₂)) .Enil
  | .Eop (.Oandimm n₂) (t₂ ::: .Enil) => andimm_base (I32.and n₁ n₂) t₂
  | .Eop (.Ozext s) (t₂ ::: .Enil) =>
      if 0 ≤ s
      then andimm_base (I32.and n₁ (I32.repr ((2 ^ s.toNat - 1 : Nat) : Int))) t₂
      else andimm_base n₁ e₂
  | _ => andimm_base n₁ e₂

/-- `SelectOp.and`. -/
def and (e₁ e₂ : Expr) : Expr :=
  match e₁, e₂ with
  | .Eop (.Ointconst n₁) .Enil, t₂ => andimm n₁ t₂
  | t₁, .Eop (.Ointconst n₂) .Enil => andimm n₂ t₁
  | .Eop .Onot (t₁ ::: .Enil), t₂ => .Eop .Obic (t₂ ::: t₁ ::: .Enil)
  | t₁, .Eop .Onot (t₂ ::: .Enil) => .Eop .Obic (t₁ ::: t₂ ::: .Enil)
  | .Eop (.Onotshift s a) (t₁ ::: .Enil), t₂ => .Eop (.Obicshift s a) (t₂ ::: t₁ ::: .Enil)
  | t₁, .Eop (.Onotshift s a) (t₂ ::: .Enil) => .Eop (.Obicshift s a) (t₁ ::: t₂ ::: .Enil)
  | .Eop (.Oshift s a) (t₁ ::: .Enil), t₂ => .Eop (.Oandshift s a) (t₂ ::: t₁ ::: .Enil)
  | t₁, .Eop (.Oshift s a) (t₂ ::: .Enil) => .Eop (.Oandshift s a) (t₁ ::: t₂ ::: .Enil)
  | _, _ => .Eop .Oand (e₁ ::: e₂ ::: .Enil)

/-- `SelectOp.orimm`. -/
def orimm (n₁ : Int32) (e₂ : Expr) : Expr :=
  if I32.eq n₁ I32.zero then e₂
  else if I32.eq n₁ I32.mone then .Eop (.Ointconst I32.mone) .Enil
  else match e₂ with
  | .Eop (.Ointconst n₂) .Enil => .Eop (.Ointconst (I32.or n₁ n₂)) .Enil
  | .Eop (.Oorimm n₂) (t₂ ::: .Enil) => .Eop (.Oorimm (I32.or n₁ n₂)) (t₂ ::: .Enil)
  | _ => .Eop (.Oorimm n₁) (e₂ ::: .Enil)

/-- `SelectOp.same_expr_pure`. -/
def same_expr_pure : Expr → Expr → Bool
  | .Evar v₁, .Evar v₂ => decide (v₁ = v₂)
  | _, _ => false

/-- `SelectOp.or`. -/
def or (e₁ e₂ : Expr) : Expr :=
  match e₁, e₂ with
  | .Eop (.Ointconst n₁) .Enil, t₂ => orimm n₁ t₂
  | t₁, .Eop (.Ointconst n₂) .Enil => orimm n₂ t₁
  | .Eop .Onot (t₁ ::: .Enil), t₂ => .Eop .Oorn (t₂ ::: t₁ ::: .Enil)
  | t₁, .Eop .Onot (t₂ ::: .Enil) => .Eop .Oorn (t₁ ::: t₂ ::: .Enil)
  | .Eop (.Onotshift s a) (t₁ ::: .Enil), t₂ => .Eop (.Oornshift s a) (t₂ ::: t₁ ::: .Enil)
  | t₁, .Eop (.Onotshift s a) (t₂ ::: .Enil) => .Eop (.Oornshift s a) (t₁ ::: t₂ ::: .Enil)
  | .Eop (.Oshift .Slsl a₁) (t₁ ::: .Enil), .Eop (.Oshift .Slsr a₂) (t₂ ::: .Enil) =>
      if I32.eq (I32.add a₁ a₂) I32.iwordsize && same_expr_pure t₁ t₂
      then .Eop (.Oshift .Sror a₂) (t₂ ::: .Enil)
      else .Eop (.Oorshift .Slsr a₂)
        (.Eop (.Oshift .Slsl a₁) (t₁ ::: .Enil) ::: t₂ ::: .Enil)
  | .Eop (.Oshift .Slsr a₁) (t₁ ::: .Enil), .Eop (.Oshift .Slsl a₂) (t₂ ::: .Enil) =>
      if I32.eq (I32.add a₂ a₁) I32.iwordsize && same_expr_pure t₁ t₂
      then .Eop (.Oshift .Sror a₁) (t₁ ::: .Enil)
      else .Eop (.Oorshift .Slsl a₂)
        (.Eop (.Oshift .Slsr a₁) (t₁ ::: .Enil) ::: t₂ ::: .Enil)
  | .Eop (.Oshift s a) (t₁ ::: .Enil), t₂ => .Eop (.Oorshift s a) (t₂ ::: t₁ ::: .Enil)
  | t₁, .Eop (.Oshift s a) (t₂ ::: .Enil) => .Eop (.Oorshift s a) (t₁ ::: t₂ ::: .Enil)
  | _, _ => .Eop .Oor (e₁ ::: e₂ ::: .Enil)

/-- `SelectOp.xorimm_base`. -/
def xorimm_base (n₁ : Int32) (e₂ : Expr) : Expr :=
  if I32.eq n₁ I32.zero then e₂ else
  if I32.eq n₁ I32.mone then notint e₂ else
  .Eop (.Oxorimm n₁) (e₂ ::: .Enil)

/-- `SelectOp.xorimm`. -/
def xorimm (n₁ : Int32) (e₂ : Expr) : Expr :=
  match e₂ with
  | .Eop (.Ointconst n₂) .Enil => .Eop (.Ointconst (I32.xor n₁ n₂)) .Enil
  | .Eop (.Oxorimm n₂) (t₂ ::: .Enil) => xorimm_base (I32.xor n₁ n₂) t₂
  | _ => xorimm_base n₁ e₂

/-- `SelectOp.xor`. -/
def xor (e₁ e₂ : Expr) : Expr :=
  match e₁, e₂ with
  | .Eop (.Ointconst n₁) .Enil, t₂ => xorimm n₁ t₂
  | t₁, .Eop (.Ointconst n₂) .Enil => xorimm n₂ t₁
  | .Eop .Onot (t₁ ::: .Enil), t₂ => .Eop .Oeqv (t₂ ::: t₁ ::: .Enil)
  | t₁, .Eop .Onot (t₂ ::: .Enil) => .Eop .Oeqv (t₁ ::: t₂ ::: .Enil)
  | .Eop (.Onotshift s a) (t₁ ::: .Enil), t₂ => .Eop (.Oeqvshift s a) (t₂ ::: t₁ ::: .Enil)
  | t₁, .Eop (.Onotshift s a) (t₂ ::: .Enil) => .Eop (.Oeqvshift s a) (t₁ ::: t₂ ::: .Enil)
  | .Eop (.Oshift s a) (t₁ ::: .Enil), t₂ => .Eop (.Oxorshift s a) (t₂ ::: t₁ ::: .Enil)
  | t₁, .Eop (.Oshift s a) (t₂ ::: .Enil) => .Eop (.Oxorshift s a) (t₁ ::: t₂ ::: .Enil)
  | _, _ => .Eop .Oxor (e₁ ::: e₂ ::: .Enil)

/-! ## Integer division and modulus -/

/-- `SelectOp.mod_aux`. -/
def mod_aux (divop : Operation) (e₁ e₂ : Expr) : Expr :=
  .Elet e₁
    (.Elet (lift e₂)
      (.Eop .Omulsub (.Eletvar 1 :::
                      .Eop divop (.Eletvar 1 ::: .Eletvar 0 ::: .Enil) :::
                      .Eletvar 0 ::: .Enil)))

/-- `SelectOp.divs_base`. -/
def divs_base (e₁ e₂ : Expr) : Expr := .Eop .Odiv (e₁ ::: e₂ ::: .Enil)
/-- `SelectOp.mods_base`. -/
def mods_base (e₁ e₂ : Expr) : Expr := mod_aux .Odiv e₁ e₂
/-- `SelectOp.divu_base`. -/
def divu_base (e₁ e₂ : Expr) : Expr := .Eop .Odivu (e₁ ::: e₂ ::: .Enil)
/-- `SelectOp.modu_base`. -/
def modu_base (e₁ e₂ : Expr) : Expr := mod_aux .Odivu e₁ e₂

/-- `SelectOp.shrximm`. -/
def shrximm (e₁ : Expr) (n₂ : Int32) : Expr :=
  if I32.eq n₂ I32.zero then e₁ else .Eop (.Oshrximm n₂) (e₁ ::: .Enil)

/-! ## General shifts -/

/-- `SelectOp.shl`. -/
def shl (e₁ e₂ : Expr) : Expr :=
  match e₂ with
  | .Eop (.Ointconst n₂) .Enil => shlimm e₁ n₂
  | _ => .Eop .Oshl (e₁ ::: e₂ ::: .Enil)

/-- `SelectOp.shr`. -/
def shr (e₁ e₂ : Expr) : Expr :=
  match e₂ with
  | .Eop (.Ointconst n₂) .Enil => shrimm e₁ n₂
  | _ => .Eop .Oshr (e₁ ::: e₂ ::: .Enil)

/-- `SelectOp.shru`. -/
def shru (e₁ e₂ : Expr) : Expr :=
  match e₂ with
  | .Eop (.Ointconst n₂) .Enil => shruimm e₁ n₂
  | _ => .Eop .Oshru (e₁ ::: e₂ ::: .Enil)

/-! ## Floating-point arithmetic -/

def negf (e : Expr) : Expr := .Eop .Onegf (e ::: .Enil)
def absf (e : Expr) : Expr := .Eop .Oabsf (e ::: .Enil)
def addf (e₁ e₂ : Expr) : Expr := .Eop .Oaddf (e₁ ::: e₂ ::: .Enil)
def subf (e₁ e₂ : Expr) : Expr := .Eop .Osubf (e₁ ::: e₂ ::: .Enil)
def mulf (e₁ e₂ : Expr) : Expr := .Eop .Omulf (e₁ ::: e₂ ::: .Enil)

def negfs (e : Expr) : Expr := .Eop .Onegfs (e ::: .Enil)
def absfs (e : Expr) : Expr := .Eop .Oabsfs (e ::: .Enil)
def addfs (e₁ e₂ : Expr) : Expr := .Eop .Oaddfs (e₁ ::: e₂ ::: .Enil)
def subfs (e₁ e₂ : Expr) : Expr := .Eop .Osubfs (e₁ ::: e₂ ::: .Enil)
def mulfs (e₁ e₂ : Expr) : Expr := .Eop .Omulfs (e₁ ::: e₂ ::: .Enil)

/-! ## Comparisons -/

/-- `SelectOp.compimm`. -/
def compimm (default : Comparison → Int32 → Condition)
    (sem : Comparison → Int32 → Int32 → Bool)
    (c : Comparison) (e₁ : Expr) (n₂ : Int32) : Expr :=
  match c, e₁ with
  | c, .Eop (.Ointconst n₁) .Enil =>
      .Eop (.Ointconst (if sem c n₁ n₂ then I32.one else I32.zero)) .Enil
  | .Ceq, .Eop (.Ocmp c) el =>
      if n₂ = I32.zero then .Eop (.Ocmp (negate_condition c)) el
      else if n₂ = I32.one then .Eop (.Ocmp c) el
      else .Eop (.Ointconst I32.zero) .Enil
  | .Cne, .Eop (.Ocmp c) el =>
      if n₂ = I32.zero then .Eop (.Ocmp c) el
      else if n₂ = I32.one then .Eop (.Ocmp (negate_condition c)) el
      else .Eop (.Ointconst I32.one) .Enil
  | .Ceq, .Eop (.Oandimm m) (t₁ ::: .Enil) =>
      if I32.eq n₂ I32.zero then .Eop (.Ocmp (.Cmaskzero m)) (t₁ ::: .Enil)
      else .Eop (.Ocmp (default .Ceq n₂)) (e₁ ::: .Enil)
  | .Cne, .Eop (.Oandimm m) (t₁ ::: .Enil) =>
      if I32.eq n₂ I32.zero then .Eop (.Ocmp (.Cmasknotzero m)) (t₁ ::: .Enil)
      else .Eop (.Ocmp (default .Cne n₂)) (e₁ ::: .Enil)
  | c, _ => .Eop (.Ocmp (default c n₂)) (e₁ ::: .Enil)

/-- `SelectOp.comp`. -/
def comp (c : Comparison) (e₁ e₂ : Expr) : Expr :=
  match e₁, e₂ with
  | .Eop (.Ointconst n₁) .Enil, t₂ =>
      compimm Condition.Ccompimm I32.cmp (swapComparison c) t₂ n₁
  | t₁, .Eop (.Ointconst n₂) .Enil => compimm Condition.Ccompimm I32.cmp c t₁ n₂
  | _, _ =>
  match arithShift? e₁, arithShift? e₂ with
  | some (s, a, t₁), _ =>
      .Eop (.Ocmp (.Ccompshift (swapComparison c) s a)) (e₂ ::: t₁ ::: .Enil)
  | none, some (s, a, t₂) => .Eop (.Ocmp (.Ccompshift c s a)) (e₁ ::: t₂ ::: .Enil)
  | none, none => .Eop (.Ocmp (.Ccomp c)) (e₁ ::: e₂ ::: .Enil)

/-- `SelectOp.compu`. -/
def compu (c : Comparison) (e₁ e₂ : Expr) : Expr :=
  match e₁, e₂ with
  | .Eop (.Ointconst n₁) .Enil, t₂ =>
      compimm Condition.Ccompuimm I32.cmpu (swapComparison c) t₂ n₁
  | t₁, .Eop (.Ointconst n₂) .Enil => compimm Condition.Ccompuimm I32.cmpu c t₁ n₂
  | _, _ =>
  match arithShift? e₁, arithShift? e₂ with
  | some (s, a, t₁), _ =>
      .Eop (.Ocmp (.Ccompushift (swapComparison c) s a)) (e₂ ::: t₁ ::: .Enil)
  | none, some (s, a, t₂) => .Eop (.Ocmp (.Ccompushift c s a)) (e₁ ::: t₂ ::: .Enil)
  | none, none => .Eop (.Ocmp (.Ccompu c)) (e₁ ::: e₂ ::: .Enil)

/-- `SelectOp.compf`. -/
def compf (c : Comparison) (e₁ e₂ : Expr) : Expr :=
  .Eop (.Ocmp (.Ccompf c)) (e₁ ::: e₂ ::: .Enil)

/-- `SelectOp.compfs`. -/
def compfs (c : Comparison) (e₁ e₂ : Expr) : Expr :=
  .Eop (.Ocmp (.Ccompfs c)) (e₁ ::: e₂ ::: .Enil)

/-! ## Floating-point conversions -/

def intoffloat (e : Expr) : Expr := .Eop .Ointoffloat (e ::: .Enil)
def intuoffloat (e : Expr) : Expr := .Eop .Ointuoffloat (e ::: .Enil)

/-- `SelectOp.floatofintu`. -/
def floatofintu (e : Expr) : Expr :=
  match e with
  | .Eop (.Ointconst n) .Enil => .Eop (.Ofloatconst (Float.of_intu n)) .Enil
  | _ => .Eop .Ofloatofintu (e ::: .Enil)

/-- `SelectOp.floatofint`. -/
def floatofint (e : Expr) : Expr :=
  match e with
  | .Eop (.Ointconst n) .Enil => .Eop (.Ofloatconst (Float.of_int n)) .Enil
  | _ => .Eop .Ofloatofint (e ::: .Enil)

def intofsingle (e : Expr) : Expr := .Eop .Ointofsingle (e ::: .Enil)
def intuofsingle (e : Expr) : Expr := .Eop .Ointuofsingle (e ::: .Enil)

/-- `SelectOp.singleofint`. -/
def singleofint (e : Expr) : Expr :=
  match e with
  | .Eop (.Ointconst n) .Enil => .Eop (.Osingleconst (Float32'.of_int n)) .Enil
  | _ => .Eop .Osingleofint (e ::: .Enil)

/-- `SelectOp.singleofintu`. -/
def singleofintu (e : Expr) : Expr :=
  match e with
  | .Eop (.Ointconst n) .Enil => .Eop (.Osingleconst (Float32'.of_intu n)) .Enil
  | _ => .Eop .Osingleofintu (e ::: .Enil)

def singleoffloat (e : Expr) : Expr := .Eop .Osingleoffloat (e ::: .Enil)
def floatofsingle (e : Expr) : Expr := .Eop .Ofloatofsingle (e ::: .Enil)

/-! ## Conditional selection -/

/-- `SelectOp.select_supported`. -/
def select_supported : Typ → Bool
  | .Tint | .Tlong | .Tfloat | .Tsingle => true
  | _ => false

/-- `SelectOp.select`. -/
def select (ty : Typ) (cond : Condition) (args : ExprList) (e₁ e₂ : Expr) : Expr :=
  .Eop (.Osel cond ty) (e₁ ::: e₂ ::: args)

/-! ## Addressing modes -/

/-- `SelectOp.addressing`.  As in CompCert, the access chunk is not used. -/
def addressing [SymbolRelocationOracle] (_chunk : MemoryChunk) (e : Expr) :
    Addressing × ExprList :=
  match e with
  | .Eop (.Oaddrstack n) .Enil => (.Ainstack n, .Enil)
  | .Eop (.Oaddrsymbol id ofs) .Enil =>
      if symbol_is_relocatable id
      then (.Aindexed (POfs.to_int64 ofs), .Eop (.Oaddrsymbol id POfs.zero) .Enil ::: .Enil)
      else (.Aglobal id ofs, .Enil)
  | .Eop (.Oaddlimm n) (e₁ ::: .Enil) => (.Aindexed n, e₁ ::: .Enil)
  | .Eop (.Oaddlshift .Slsl a) (e₁ ::: e₂ ::: .Enil) =>
      (.Aindexed2shift a, e₁ ::: e₂ ::: .Enil)
  | .Eop (.Oaddlext x a) (e₁ ::: e₂ ::: .Enil) => (.Aindexed2ext x a, e₁ ::: e₂ ::: .Enil)
  | .Eop .Oaddl (e₁ ::: e₂ ::: .Enil) => (.Aindexed2, e₁ ::: e₂ ::: .Enil)
  | _ => (.Aindexed I64.zero, e ::: .Enil)

/-! ## Arguments of builtins -/

/-- `SelectOp.builtin_arg`. -/
def builtin_arg (e : Expr) : BuiltinArg Expr :=
  match e with
  | .Eop (.Ointconst n) .Enil => .BA_int n
  | .Eop (.Olongconst n) .Enil => .BA_long n
  | .Eop (.Oaddrsymbol id ofs) .Enil => .BA_addrglobal id ofs
  | .Eop (.Oaddrstack ofs) .Enil => .BA_addrstack ofs
  | .Eload chunk (.Ainstack ofs) .Enil => .BA_loadstack chunk ofs
  | .Eop (.Oaddlimm n) (e₁ ::: .Enil) => .BA_addptr (.BA e₁) (.BA_long n)
  | _ => .BA e

end SelectOp
end LCC.AArch64
