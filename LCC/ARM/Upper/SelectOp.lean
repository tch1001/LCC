/-
  LCC — Lean C Compiler
  Port of CompCert `arm/SelectOp.vp`: smart constructors for the 32-bit
  integer, floating-point and address operations of ARM.

  The Coq file is written with `Nondetfunction`, whose cases are tried in
  order.  The cases below keep that order.
-/
import LCC.ARM.Upper.CminorSel

namespace LCC.ARM.Upper
namespace SelectOp

open CminorSel

/-! ## Constants and addresses -/

/-- `SelectOp.addrsymbol`. -/
def addrsymbol (id : Ident) (ofs : Ptrofs) : Expr := .Eop (.Oaddrsymbol id ofs) .Enil

/-- `SelectOp.addrstack`. -/
def addrstack (ofs : Ptrofs) : Expr := .Eop (.Oaddrstack ofs) .Enil

/-! ## Integer logical negation -/

/-- `SelectOp.notint`. -/
def notint (e : Expr) : Expr :=
  match e with
  | .Eop (.Ointconst n) .Enil => .Eop (.Ointconst (I32.not n)) .Enil
  | .Eop (.Oshift s) (t₁ ::: .Enil) => .Eop (.Onotshift s) (t₁ ::: .Enil)
  | .Eop .Onot (t₁ ::: .Enil) => t₁
  | .Eop (.Onotshift s) (t₁ ::: .Enil) => .Eop (.Oshift s) (t₁ ::: .Enil)
  | .Eop (.Oxorimm n) (t₁ ::: .Enil) => .Eop (.Oxorimm (I32.not n)) (t₁ ::: .Enil)
  | _ => .Eop .Onot (e ::: .Enil)

/-! ## Integer addition and pointer addition -/

/-- `SelectOp.addimm`. -/
def addimm (n : Int32) (e : Expr) : Expr :=
  if I32.eq n I32.zero then e else
  match e with
  | .Eop (.Ointconst m) .Enil => .Eop (.Ointconst (I32.add n m)) .Enil
  | .Eop (.Oaddrsymbol s m) .Enil =>
      .Eop (.Oaddrsymbol s (POfs.add (POfs.of_int n) m)) .Enil
  | .Eop (.Oaddrstack m) .Enil => .Eop (.Oaddrstack (POfs.add (POfs.of_int n) m)) .Enil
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
  | .Eop (.Oshift s) (t₁ ::: .Enil), t₂ => .Eop (.Oaddshift s) (t₂ ::: t₁ ::: .Enil)
  | t₁, .Eop (.Oshift s) (t₂ ::: .Enil) => .Eop (.Oaddshift s) (t₁ ::: t₂ ::: .Enil)
  | .Eop .Omul (t₁ ::: t₂ ::: .Enil), t₃ => .Eop .Omla (t₁ ::: t₂ ::: t₃ ::: .Enil)
  | t₁, .Eop .Omul (t₂ ::: t₃ ::: .Enil) => .Eop .Omla (t₂ ::: t₃ ::: t₁ ::: .Enil)
  | _, _ => .Eop .Oadd (e₁ ::: e₂ ::: .Enil)

/-! ## Integer and pointer subtraction -/

/-- `SelectOp.rsubimm`. -/
def rsubimm (n : Int32) (e : Expr) : Expr :=
  match e with
  | .Eop (.Ointconst m) .Enil => .Eop (.Ointconst (I32.sub n m)) .Enil
  | .Eop (.Oaddimm m) (t ::: .Enil) => .Eop (.Orsubimm (I32.sub n m)) (t ::: .Enil)
  | .Eop (.Orsubimm m) (t ::: .Enil) => .Eop (.Oaddimm (I32.sub n m)) (t ::: .Enil)
  | _ => .Eop (.Orsubimm n) (e ::: .Enil)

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
  | .Eop (.Ointconst n₁) .Enil, t₂ => rsubimm n₁ t₂
  | .Eop (.Oshift s) (t₁ ::: .Enil), t₂ => .Eop (.Orsubshift s) (t₂ ::: t₁ ::: .Enil)
  | t₁, .Eop (.Oshift s) (t₂ ::: .Enil) => .Eop (.Osubshift s) (t₁ ::: t₂ ::: .Enil)
  | _, _ => .Eop .Osub (e₁ ::: e₂ ::: .Enil)

/-- `SelectOp.negint`. -/
def negint (e : Expr) : Expr := rsubimm I32.zero e

/-! ## Immediate shifts -/

/-- `SelectOp.shlimm`. -/
def shlimm (e₁ : Expr) (n : Int32) : Expr :=
  if I32.eq n I32.zero then e₁
  else if !I32.ltu n I32.iwordsize then
    .Eop .Oshl (e₁ ::: .Eop (.Ointconst n) .Enil ::: .Enil)
  else match e₁ with
    | .Eop (.Ointconst n₁) .Enil => .Eop (.Ointconst (I32.shl n₁ n)) .Enil
    | .Eop (.Oshift (.Slsl a)) (t₁ ::: .Enil) =>
        if I32.ltu (I32.add n a.s_amount) I32.iwordsize
        then .Eop (.Oshift (.Slsl (mk_shift_amount (I32.add n a.s_amount)))) (t₁ ::: .Enil)
        else .Eop (.Oshift (.Slsl (mk_shift_amount n))) (e₁ ::: .Enil)
    | _ => .Eop (.Oshift (.Slsl (mk_shift_amount n))) (e₁ ::: .Enil)

/-- `SelectOp.shruimm`. -/
def shruimm (e₁ : Expr) (n : Int32) : Expr :=
  if I32.eq n I32.zero then e₁
  else if !I32.ltu n I32.iwordsize then
    .Eop .Oshru (e₁ ::: .Eop (.Ointconst n) .Enil ::: .Enil)
  else match e₁ with
    | .Eop (.Ointconst n₁) .Enil => .Eop (.Ointconst (I32.shru n₁ n)) .Enil
    | .Eop (.Oshift (.Slsr a)) (t₁ ::: .Enil) =>
        if I32.ltu (I32.add n a.s_amount) I32.iwordsize
        then .Eop (.Oshift (.Slsr (mk_shift_amount (I32.add n a.s_amount)))) (t₁ ::: .Enil)
        else .Eop (.Oshift (.Slsr (mk_shift_amount n))) (e₁ ::: .Enil)
    | _ => .Eop (.Oshift (.Slsr (mk_shift_amount n))) (e₁ ::: .Enil)

/-- `SelectOp.shrimm`. -/
def shrimm (e₁ : Expr) (n : Int32) : Expr :=
  if I32.eq n I32.zero then e₁
  else if !I32.ltu n I32.iwordsize then
    .Eop .Oshr (e₁ ::: .Eop (.Ointconst n) .Enil ::: .Enil)
  else match e₁ with
    | .Eop (.Ointconst n₁) .Enil => .Eop (.Ointconst (I32.shr n₁ n)) .Enil
    | .Eop (.Oshift (.Sasr a)) (t₁ ::: .Enil) =>
        if I32.ltu (I32.add n a.s_amount) I32.iwordsize
        then .Eop (.Oshift (.Sasr (mk_shift_amount (I32.add n a.s_amount)))) (t₁ ::: .Enil)
        else .Eop (.Oshift (.Sasr (mk_shift_amount n))) (e₁ ::: .Enil)
    | _ => .Eop (.Oshift (.Sasr (mk_shift_amount n))) (e₁ ::: .Enil)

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
def mulhs (e₁ e₂ : Expr) : Expr := .Eop .Omulhs (e₁ ::: e₂ ::: .Enil)

/-- `SelectOp.mulhu`. -/
def mulhu (e₁ e₂ : Expr) : Expr := .Eop .Omulhu (e₁ ::: e₂ ::: .Enil)

/-! ## Bitwise and, or, xor -/

/-- `SelectOp.andimm`. -/
def andimm (n₁ : Int32) (e₂ : Expr) : Expr :=
  if I32.eq n₁ I32.zero then .Eop (.Ointconst I32.zero) .Enil
  else if I32.eq n₁ I32.mone then e₂
  else match e₂ with
  | .Eop (.Ointconst n₂) .Enil => .Eop (.Ointconst (I32.and n₁ n₂)) .Enil
  | .Eop (.Oandimm n₂) (t₂ ::: .Enil) => .Eop (.Oandimm (I32.and n₁ n₂)) (t₂ ::: .Enil)
  | _ => .Eop (.Oandimm n₁) (e₂ ::: .Enil)

/-- `SelectOp.and`. -/
def and (e₁ e₂ : Expr) : Expr :=
  match e₁, e₂ with
  | .Eop (.Ointconst n₁) .Enil, t₂ => andimm n₁ t₂
  | t₁, .Eop (.Ointconst n₂) .Enil => andimm n₂ t₁
  | .Eop (.Oshift s) (t₁ ::: .Enil), t₂ => .Eop (.Oandshift s) (t₂ ::: t₁ ::: .Enil)
  | t₁, .Eop (.Oshift s) (t₂ ::: .Enil) => .Eop (.Oandshift s) (t₁ ::: t₂ ::: .Enil)
  | .Eop (.Onotshift s) (t₁ ::: .Enil), t₂ => .Eop (.Obicshift s) (t₂ ::: t₁ ::: .Enil)
  | t₁, .Eop (.Onotshift s) (t₂ ::: .Enil) => .Eop (.Obicshift s) (t₁ ::: t₂ ::: .Enil)
  | .Eop .Onot (t₁ ::: .Enil), t₂ => .Eop .Obic (t₂ ::: t₁ ::: .Enil)
  | t₁, .Eop .Onot (t₂ ::: .Enil) => .Eop .Obic (t₁ ::: t₂ ::: .Enil)
  | _, _ => .Eop .Oand (e₁ ::: e₂ ::: .Enil)

/-- `SelectOp.same_expr_pure`. -/
def same_expr_pure (e₁ e₂ : Expr) : Bool :=
  match e₁, e₂ with
  | .Evar v₁, .Evar v₂ => decide (v₁ = v₂)
  | _, _ => false

/-- `SelectOp.orimm`. -/
def orimm (n₁ : Int32) (e₂ : Expr) : Expr :=
  if I32.eq n₁ I32.zero then e₂
  else if I32.eq n₁ I32.mone then .Eop (.Ointconst I32.mone) .Enil
  else match e₂ with
  | .Eop (.Ointconst n₂) .Enil => .Eop (.Ointconst (I32.or n₁ n₂)) .Enil
  | .Eop (.Oorimm n₂) (t₂ ::: .Enil) => .Eop (.Oorimm (I32.or n₁ n₂)) (t₂ ::: .Enil)
  | _ => .Eop (.Oorimm n₁) (e₂ ::: .Enil)

/-- `SelectOp.or`. -/
def or (e₁ e₂ : Expr) : Expr :=
  match e₁, e₂ with
  | .Eop (.Ointconst n₁) .Enil, t₂ => orimm n₁ t₂
  | t₁, .Eop (.Ointconst n₂) .Enil => orimm n₂ t₁
  | .Eop (.Oshift (.Slsl n₁)) (t₁ ::: .Enil), .Eop (.Oshift (.Slsr n₂)) (t₂ ::: .Enil) =>
      if I32.eq (I32.add n₁.s_amount n₂.s_amount) I32.iwordsize && same_expr_pure t₁ t₂
      then .Eop (.Oshift (.Sror n₂)) (t₁ ::: .Enil)
      else .Eop (.Oorshift (.Slsr n₂)) (e₁ ::: t₂ ::: .Enil)
  | .Eop (.Oshift (.Slsr n₁)) (t₁ ::: .Enil), .Eop (.Oshift (.Slsl n₂)) (t₂ ::: .Enil) =>
      if I32.eq (I32.add n₂.s_amount n₁.s_amount) I32.iwordsize && same_expr_pure t₁ t₂
      then .Eop (.Oshift (.Sror n₁)) (t₁ ::: .Enil)
      else .Eop (.Oorshift (.Slsl n₂)) (e₁ ::: t₂ ::: .Enil)
  | .Eop (.Oshift s) (t₁ ::: .Enil), t₂ => .Eop (.Oorshift s) (t₂ ::: t₁ ::: .Enil)
  | t₁, .Eop (.Oshift s) (t₂ ::: .Enil) => .Eop (.Oorshift s) (t₁ ::: t₂ ::: .Enil)
  | _, _ => .Eop .Oor (e₁ ::: e₂ ::: .Enil)

/-- `SelectOp.xorimm`. -/
def xorimm (n₁ : Int32) (e₂ : Expr) : Expr :=
  if I32.eq n₁ I32.zero then e₂
  else if I32.eq n₁ I32.mone then notint e₂
  else match e₂ with
  | .Eop (.Ointconst n₂) .Enil => .Eop (.Ointconst (I32.xor n₁ n₂)) .Enil
  | .Eop (.Oxorimm n₂) (t₂ ::: .Enil) => .Eop (.Oxorimm (I32.xor n₁ n₂)) (t₂ ::: .Enil)
  | .Eop .Onot (t₂ ::: .Enil) => .Eop (.Oxorimm (I32.not n₁)) (t₂ ::: .Enil)
  | _ => .Eop (.Oxorimm n₁) (e₂ ::: .Enil)

/-- `SelectOp.xor`. -/
def xor (e₁ e₂ : Expr) : Expr :=
  match e₁, e₂ with
  | .Eop (.Ointconst n₁) .Enil, t₂ => xorimm n₁ t₂
  | t₁, .Eop (.Ointconst n₂) .Enil => xorimm n₂ t₁
  | .Eop (.Oshift s) (t₁ ::: .Enil), t₂ => .Eop (.Oxorshift s) (t₂ ::: t₁ ::: .Enil)
  | t₁, .Eop (.Oshift s) (t₂ ::: .Enil) => .Eop (.Oxorshift s) (t₁ ::: t₂ ::: .Enil)
  | _, _ => .Eop .Oxor (e₁ ::: e₂ ::: .Enil)

/-! ## Integer division and modulus -/

/-- `SelectOp.mod_aux`. -/
def mod_aux (divop : Operation) (e₁ e₂ : Expr) : Expr :=
  .Elet e₁ (.Elet (lift e₂)
    (.Eop .Osub (.Eletvar 1 :::
      .Eop .Omul (.Eop divop (.Eletvar 1 ::: .Eletvar 0 ::: .Enil) ::: .Eletvar 0 ::: .Enil) :::
      .Enil)))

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
    (sem : Comparison → Int32 → Int32 → Bool) (c : Comparison) (e₁ : Expr) (n₂ : Int32) :
    Expr :=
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
  | _, _ => .Eop (.Ocmp (default c n₂)) (e₁ ::: .Enil)

/-- `SelectOp.comp`. -/
def comp (c : Comparison) (e₁ e₂ : Expr) : Expr :=
  match e₁, e₂ with
  | .Eop (.Ointconst n₁) .Enil, t₂ => compimm .Ccompimm I32.cmp (swapComparison c) t₂ n₁
  | t₁, .Eop (.Ointconst n₂) .Enil => compimm .Ccompimm I32.cmp c t₁ n₂
  | _, _ => .Eop (.Ocmp (.Ccomp c)) (e₁ ::: e₂ ::: .Enil)

/-- `SelectOp.compu`. -/
def compu (c : Comparison) (e₁ e₂ : Expr) : Expr :=
  match e₁, e₂ with
  | .Eop (.Ointconst n₁) .Enil, t₂ => compimm .Ccompuimm I32.cmpu (swapComparison c) t₂ n₁
  | t₁, .Eop (.Ointconst n₂) .Enil => compimm .Ccompuimm I32.cmpu c t₁ n₂
  | _, _ => .Eop (.Ocmp (.Ccompu c)) (e₁ ::: e₂ ::: .Enil)

/-- `SelectOp.compf`. -/
def compf (c : Comparison) (e₁ e₂ : Expr) : Expr :=
  .Eop (.Ocmp (.Ccompf c)) (e₁ ::: e₂ ::: .Enil)

/-- `SelectOp.compfs`. -/
def compfs (c : Comparison) (e₁ e₂ : Expr) : Expr :=
  .Eop (.Ocmp (.Ccompfs c)) (e₁ ::: e₂ ::: .Enil)

/-! ## Conditional selection -/

/-- `SelectOp.select_supported`. -/
def select_supported : Typ → Bool
  | .Tint | .Tfloat | .Tsingle => true
  | _ => false

/-- `SelectOp.select`. -/
def select (ty : Typ) (cond : Condition) (args : ExprList) (e₁ e₂ : Expr) : Expr :=
  .Eop (.Osel cond ty) (e₁ ::: e₂ ::: args)

/-! ## Integer conversions -/

/-- `SelectOp.cast8unsigned`. -/
def cast8unsigned (e : Expr) : Expr := andimm (I32.repr 255) e

/-- `SelectOp.cast8signed`. -/
def cast8signed (e : Expr) : Expr :=
  match e with
  | .Eop (.Ointconst n) .Enil => .Eop (.Ointconst (I32.sign_ext 8 n)) .Enil
  | _ => .Eop .Ocast8signed (e ::: .Enil)

/-- `SelectOp.cast16unsigned`. -/
def cast16unsigned (e : Expr) : Expr := andimm (I32.repr 65535) e

/-- `SelectOp.cast16signed`. -/
def cast16signed (e : Expr) : Expr :=
  match e with
  | .Eop (.Ointconst n) .Enil => .Eop (.Ointconst (I32.sign_ext 16 n)) .Enil
  | _ => .Eop .Ocast16signed (e ::: .Enil)

/-! ## Floating-point conversions -/

def singleoffloat (e : Expr) : Expr := .Eop .Osingleoffloat (e ::: .Enil)
def floatofsingle (e : Expr) : Expr := .Eop .Ofloatofsingle (e ::: .Enil)
def intoffloat (e : Expr) : Expr := .Eop .Ointoffloat (e ::: .Enil)
def intuoffloat (e : Expr) : Expr := .Eop .Ointuoffloat (e ::: .Enil)

/-- `SelectOp.floatofint`. -/
def floatofint (e : Expr) : Expr :=
  match e with
  | .Eop (.Ointconst n) .Enil => .Eop (.Ofloatconst (Float.of_int n)) .Enil
  | _ => .Eop .Ofloatofint (e ::: .Enil)

/-- `SelectOp.floatofintu`. -/
def floatofintu (e : Expr) : Expr :=
  match e with
  | .Eop (.Ointconst n) .Enil => .Eop (.Ofloatconst (Float.of_intu n)) .Enil
  | _ => .Eop .Ofloatofintu (e ::: .Enil)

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

/-! ## Addressing modes -/

/-- `SelectOp.can_use_Aindexed2`: the hardware has no such mode for
    floating-point registers. -/
def can_use_Aindexed2 : MemoryChunk → Bool
  | .Mint64 | .Mfloat32 | .Mfloat64 | .Many64 => false
  | _ => true

/-- `SelectOp.can_use_Aindexed2shift`: nor for halfwords and signed bytes with
    a shift; Thumb-2 restricts the shift. -/
def can_use_Aindexed2shift [Conf] (chunk : MemoryChunk) (s : Shift) : Bool :=
  (match chunk with
    | .Mint8unsigned | .Mint32 | .Many32 => true
    | _ => false) &&
  (if Conf.cfg.thumb then
    match s with
    | .Slsl a => I32.ltu a.s_amount (I32.repr 4)
    | _ => false
   else true)

/-- `SelectOp.addressing`. -/
def addressing [Conf] (chunk : MemoryChunk) (e : Expr) : Addressing × ExprList :=
  match e with
  | .Eop (.Oaddrstack n) .Enil => (.Ainstack n, .Enil)
  | .Eop (.Oaddimm n) (e₁ ::: .Enil) => (.Aindexed n, e₁ ::: .Enil)
  | .Eop (.Oaddshift s) (e₁ ::: e₂ ::: .Enil) =>
      if can_use_Aindexed2shift chunk s then (.Aindexed2shift s, e₁ ::: e₂ ::: .Enil)
      else (.Aindexed I32.zero, .Eop (.Oaddshift s) (e₁ ::: e₂ ::: .Enil) ::: .Enil)
  | .Eop .Oadd (e₁ ::: e₂ ::: .Enil) =>
      if can_use_Aindexed2 chunk then (.Aindexed2, e₁ ::: e₂ ::: .Enil)
      else (.Aindexed I32.zero, .Eop .Oadd (e₁ ::: e₂ ::: .Enil) ::: .Enil)
  | _ => (.Aindexed I32.zero, e ::: .Enil)

/-! ## Arguments of builtins -/

/-- `SelectOp.builtin_arg`. -/
def builtin_arg (e : Expr) : BuiltinArg Expr :=
  match e with
  | .Eop (.Ointconst n) .Enil => .BA_int n
  | .Eop (.Oaddrsymbol id ofs) .Enil => .BA_addrglobal id ofs
  | .Eop (.Oaddrstack ofs) .Enil => .BA_addrstack ofs
  | .Eop .Omakelong (.Eop (.Ointconst h) .Enil ::: .Eop (.Ointconst l) .Enil ::: .Enil) =>
      .BA_long (I64.ofwords h l)
  | .Eop .Omakelong (h ::: l ::: .Enil) => .BA_splitlong (.BA h) (.BA l)
  | .Eload chunk (.Ainstack ofs) .Enil => .BA_loadstack chunk ofs
  | .Eload chunk (.Aindexed ofs₁) (.Eop (.Oaddrsymbol id ofs) .Enil ::: .Enil) =>
      .BA_loadglobal chunk id (POfs.add ofs (POfs.of_int ofs₁))
  | .Eop (.Oaddimm n) (e₁ ::: .Enil) => .BA_addptr (.BA e₁) (.BA_int n)
  | _ => .BA e

/-- `SelectOp.platform_builtin`: ARM has none. -/
def platform_builtin (_ : Upper.platform_builtin) (_ : ExprList) : Option Expr := none

end SelectOp
end LCC.ARM.Upper
