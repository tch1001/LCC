/-
  LCC — Lean C Compiler
  Port of CompCert `aarch64/SelectLong.vp`: smart constructors for the 64-bit
  integer operations of AArch64.  The cases of each `Nondetfunction` are kept
  in order; see `LCC/AArch64/SelectOp.lean` for the treatment of the guards.
-/
import LCC.AArch64.SelectOp

namespace LCC.AArch64
namespace SelectLong

open CminorSel

/-- The pattern `Eop (Oshiftl s a) (t:::Enil) ?? arith_shift s`. -/
def arithShiftl? : Expr → Option (Shift × Amount64 × Expr)
  | .Eop (.Oshiftl s a) (t ::: .Enil) =>
      if SelectOp.arith_shift s then some (s, a, t) else none
  | _ => none

/-- The pattern `Eop (Oextend x a) (t:::Enil)`. -/
def extend? : Expr → Option (Extension × Amount64 × Expr)
  | .Eop (.Oextend x a) (t ::: .Enil) => some (x, a, t)
  | _ => none

/-! ## Constants and conversions -/

/-- `SelectLong.longconst`. -/
def longconst (n : Int64) : Expr := .Eop (.Olongconst n) .Enil

/-- `SelectLong.intoflong`. -/
def intoflong (e : Expr) : Expr :=
  match e with
  | .Eop (.Olongconst n) .Enil => .Eop (.Ointconst (I32.repr (I64.unsigned n))) .Enil
  | _ => .Eop .Olowlong (e ::: .Enil)

/-- `SelectLong.longofint`. -/
def longofint (e : Expr) : Expr :=
  match e with
  | .Eop (.Ointconst n) .Enil => longconst (I64.repr (I32.signed n))
  | _ => .Eop (.Oextend .Xsgn32 (mk_amount64 I32.zero)) (e ::: .Enil)

/-- `SelectLong.longofintu`. -/
def longofintu (e : Expr) : Expr :=
  match e with
  | .Eop (.Ointconst n) .Enil => longconst (I64.repr (I32.unsigned n))
  | _ => .Eop (.Oextend .Xuns32 (mk_amount64 I32.zero)) (e ::: .Enil)

/-! ## Integer addition and pointer addition -/

/-- `SelectLong.addlimm`. -/
def addlimm (n : Int64) (e : Expr) : Expr :=
  if I64.eq n I64.zero then e else
  match e with
  | .Eop (.Olongconst m) .Enil => longconst (I64.add n m)
  | .Eop (.Oaddrsymbol s m) .Enil =>
      .Eop (.Oaddrsymbol s (POfs.add (POfs.of_int64 n) m)) .Enil
  | .Eop (.Oaddrstack m) .Enil => .Eop (.Oaddrstack (POfs.add (POfs.of_int64 n) m)) .Enil
  | .Eop (.Oaddlimm m) (t ::: .Enil) => .Eop (.Oaddlimm (I64.add n m)) (t ::: .Enil)
  | _ => .Eop (.Oaddlimm n) (e ::: .Enil)

/-- `SelectLong.addl`. -/
def addl (e₁ e₂ : Expr) : Expr :=
  match e₁, e₂ with
  | .Eop (.Olongconst n₁) .Enil, t₂ => addlimm n₁ t₂
  | t₁, .Eop (.Olongconst n₂) .Enil => addlimm n₂ t₁
  | .Eop (.Oaddlimm n₁) (t₁ ::: .Enil), .Eop (.Oaddlimm n₂) (t₂ ::: .Enil) =>
      addlimm (I64.add n₁ n₂) (.Eop .Oaddl (t₁ ::: t₂ ::: .Enil))
  | .Eop (.Oaddlimm n₁) (t₁ ::: .Enil), .Eop (.Oaddrstack n₂) .Enil =>
      .Eop .Oaddl (.Eop (.Oaddrstack (POfs.add (POfs.of_int64 n₁) n₂)) .Enil ::: t₁ ::: .Enil)
  | .Eop (.Oaddrstack n₁) .Enil, .Eop (.Oaddlimm n₂) (t₂ ::: .Enil) =>
      .Eop .Oaddl (.Eop (.Oaddrstack (POfs.add n₁ (POfs.of_int64 n₂))) .Enil ::: t₂ ::: .Enil)
  | .Eop (.Oaddlimm n₁) (t₁ ::: .Enil), t₂ =>
      addlimm n₁ (.Eop .Oaddl (t₁ ::: t₂ ::: .Enil))
  | t₁, .Eop (.Oaddlimm n₂) (t₂ ::: .Enil) =>
      addlimm n₂ (.Eop .Oaddl (t₁ ::: t₂ ::: .Enil))
  | _, _ =>
  match arithShiftl? e₁, arithShiftl? e₂ with
  | some (s, a, t₁), _ => .Eop (.Oaddlshift s a) (e₂ ::: t₁ ::: .Enil)
  | none, some (s, a, t₂) => .Eop (.Oaddlshift s a) (e₁ ::: t₂ ::: .Enil)
  | none, none =>
  match extend? e₁, extend? e₂ with
  | some (x, a, t₁), _ => .Eop (.Oaddlext x a) (e₂ ::: t₁ ::: .Enil)
  | none, some (x, a, t₂) => .Eop (.Oaddlext x a) (e₁ ::: t₂ ::: .Enil)
  | none, none =>
  match e₁, e₂ with
  | .Eop .Omull (t₁ ::: t₂ ::: .Enil), t₃ =>
      .Eop .Omulladd (t₃ ::: t₁ ::: t₂ ::: .Enil)
  | t₁, .Eop .Omull (t₂ ::: t₃ ::: .Enil) =>
      .Eop .Omulladd (t₁ ::: t₂ ::: t₃ ::: .Enil)
  | _, _ => .Eop .Oaddl (e₁ ::: e₂ ::: .Enil)

/-! ## Opposite and subtraction -/

/-- `SelectLong.negl`. -/
def negl (e : Expr) : Expr :=
  match e with
  | .Eop (.Olongconst n) .Enil => .Eop (.Olongconst (I64.neg n)) .Enil
  | _ =>
  match arithShiftl? e with
  | some (s, a, t₁) => .Eop (.Oneglshift s a) (t₁ ::: .Enil)
  | none => .Eop .Onegl (e ::: .Enil)

/-- `SelectLong.subl`. -/
def subl (e₁ e₂ : Expr) : Expr :=
  match e₁, e₂ with
  | t₁, .Eop (.Olongconst n₂) .Enil => addlimm (I64.neg n₂) t₁
  | .Eop (.Oaddlimm n₁) (t₁ ::: .Enil), .Eop (.Oaddlimm n₂) (t₂ ::: .Enil) =>
      addlimm (I64.sub n₁ n₂) (.Eop .Osubl (t₁ ::: t₂ ::: .Enil))
  | .Eop (.Oaddlimm n₁) (t₁ ::: .Enil), t₂ =>
      addlimm n₁ (.Eop .Osubl (t₁ ::: t₂ ::: .Enil))
  | t₁, .Eop (.Oaddlimm n₂) (t₂ ::: .Enil) =>
      addlimm (I64.neg n₂) (.Eop .Osubl (t₁ ::: t₂ ::: .Enil))
  | _, _ =>
  match arithShiftl? e₂ with
  | some (s, a, t₂) => .Eop (.Osublshift s a) (e₁ ::: t₂ ::: .Enil)
  | none =>
  match e₂ with
  | .Eop (.Oextend x a) (t₂ ::: .Enil) => .Eop (.Osublext x a) (e₁ ::: t₂ ::: .Enil)
  | .Eop .Omull (t₂ ::: t₃ ::: .Enil) => .Eop .Omullsub (e₁ ::: t₂ ::: t₃ ::: .Enil)
  | _ => .Eop .Osubl (e₁ ::: e₂ ::: .Enil)

/-! ## Immediate shifts -/

/-- `SelectLong.shllimm_base`. -/
def shllimm_base (e₁ : Expr) (n : Int32) : Expr :=
  .Eop (.Oshiftl .Slsl (mk_amount64 n)) (e₁ ::: .Enil)

/-- `SelectLong.shllimm`. -/
def shllimm (e₁ : Expr) (n : Int32) : Expr :=
  if I32.eq n I32.zero then e₁
  else if !I32.ltu n I64.iwordsize' then
    .Eop .Oshll (e₁ ::: .Eop (.Ointconst n) .Enil ::: .Enil)
  else match e₁ with
    | .Eop (.Olongconst n₁) .Enil => .Eop (.Olongconst (I64.shl' n₁ n)) .Enil
    | .Eop (.Oshiftl .Slsl a) (t₁ ::: .Enil) =>
        if I32.ltu (I32.add a n) I64.iwordsize'
        then shllimm_base t₁ (I32.add a n)
        else shllimm_base e₁ n
    | .Eop (.Ozextl s) (t₁ ::: .Enil) =>
        .Eop (.Oshllzext s (mk_amount64 n)) (t₁ ::: .Enil)
    | .Eop (.Osextl s) (t₁ ::: .Enil) =>
        .Eop (.Oshllsext s (mk_amount64 n)) (t₁ ::: .Enil)
    | .Eop (.Oshllzext s a) (t₁ ::: .Enil) =>
        if I32.ltu (I32.add a n) I64.iwordsize'
        then .Eop (.Oshllzext s (mk_amount64 (I32.add a n))) (t₁ ::: .Enil)
        else shllimm_base e₁ n
    | .Eop (.Oshllsext s a) (t₁ ::: .Enil) =>
        if I32.ltu (I32.add a n) I64.iwordsize'
        then .Eop (.Oshllsext s (mk_amount64 (I32.add a n))) (t₁ ::: .Enil)
        else shllimm_base e₁ n
    | .Eop (.Oextend x a) (t₁ ::: .Enil) =>
        if I32.ltu (I32.add a n) I64.iwordsize'
        then .Eop (.Oextend x (mk_amount64 (I32.add a n))) (t₁ ::: .Enil)
        else shllimm_base e₁ n
    | _ => shllimm_base e₁ n

/-- `SelectLong.shrluimm_base`. -/
def shrluimm_base (e₁ : Expr) (n : Int32) : Expr :=
  .Eop (.Oshiftl .Slsr (mk_amount64 n)) (e₁ ::: .Enil)

/-- `SelectLong.shrluimm`. -/
def shrluimm (e₁ : Expr) (n : Int32) : Expr :=
  if I32.eq n I32.zero then e₁
  else if !I32.ltu n I64.iwordsize' then
    .Eop .Oshrlu (e₁ ::: .Eop (.Ointconst n) .Enil ::: .Enil)
  else match e₁ with
    | .Eop (.Olongconst n₁) .Enil => .Eop (.Olongconst (I64.shru' n₁ n)) .Enil
    | .Eop (.Oshiftl .Slsl a) (t₁ ::: .Enil) =>
        if I32.ltu n a
        then .Eop (.Oshllzext (I64.wordsize - I32.unsigned a) (mk_amount64 (I32.sub a n)))
          (t₁ ::: .Enil)
        else .Eop (.Ozextshrl (mk_amount64 (I32.sub n a)) (I64.wordsize - I32.unsigned n))
          (t₁ ::: .Enil)
    | .Eop (.Oshiftl .Slsr a) (t₁ ::: .Enil) =>
        if I32.ltu (I32.add a n) I64.iwordsize'
        then shrluimm_base t₁ (I32.add a n)
        else shrluimm_base e₁ n
    | .Eop (.Ozextl s) (t₁ ::: .Enil) =>
        if I32.unsigned n < s
        then .Eop (.Ozextshrl (mk_amount64 n) (s - I32.unsigned n)) (t₁ ::: .Enil)
        else .Eop (.Olongconst I64.zero) .Enil
    | _ => shrluimm_base e₁ n

/-- `SelectLong.shrlimm_base`. -/
def shrlimm_base (e₁ : Expr) (n : Int32) : Expr :=
  .Eop (.Oshiftl .Sasr (mk_amount64 n)) (e₁ ::: .Enil)

/-- `SelectLong.shrlimm`. -/
def shrlimm (e₁ : Expr) (n : Int32) : Expr :=
  if I32.eq n I32.zero then e₁
  else if !I32.ltu n I64.iwordsize' then
    .Eop .Oshrl (e₁ ::: .Eop (.Ointconst n) .Enil ::: .Enil)
  else match e₁ with
    | .Eop (.Olongconst n₁) .Enil => .Eop (.Olongconst (I64.shr' n₁ n)) .Enil
    | .Eop (.Oshiftl .Slsl a) (t₁ ::: .Enil) =>
        if I32.ltu n a
        then .Eop (.Oshllsext (I64.wordsize - I32.unsigned a) (mk_amount64 (I32.sub a n)))
          (t₁ ::: .Enil)
        else .Eop (.Osextshrl (mk_amount64 (I32.sub n a)) (I64.wordsize - I32.unsigned n))
          (t₁ ::: .Enil)
    | .Eop (.Oshiftl .Sasr a) (t₁ ::: .Enil) =>
        if I32.ltu (I32.add a n) I64.iwordsize'
        then shrlimm_base t₁ (I32.add a n)
        else shrlimm_base e₁ n
    | .Eop (.Osextl s) (t₁ ::: .Enil) =>
        if I32.unsigned n < s ∧ s < I64.wordsize
        then .Eop (.Osextshrl (mk_amount64 n) (s - I32.unsigned n)) (t₁ ::: .Enil)
        else shrlimm_base e₁ n
    | _ => shrlimm_base e₁ n

/-! ## Integer multiply -/

/-- `SelectLong.mullimm_base`. -/
def mullimm_base (n₁ : Int64) (e₂ : Expr) : Expr :=
  match I64.one_bits' n₁ with
  | [i] => shllimm e₂ i
  | [i, j] => .Elet e₂ (addl (shllimm (.Eletvar 0) i) (shllimm (.Eletvar 0) j))
  | _ => .Eop .Omull (.Eop (.Olongconst n₁) .Enil ::: e₂ ::: .Enil)

/-- `SelectLong.mullimm`. -/
def mullimm (n₁ : Int64) (e₂ : Expr) : Expr :=
  if I64.eq n₁ I64.zero then .Eop (.Olongconst I64.zero) .Enil
  else if I64.eq n₁ I64.one then e₂
  else match e₂ with
  | .Eop (.Olongconst n₂) .Enil => .Eop (.Olongconst (I64.mul n₁ n₂)) .Enil
  | .Eop (.Oaddlimm n₂) (t₂ ::: .Enil) => addlimm (I64.mul n₁ n₂) (mullimm_base n₁ t₂)
  | _ => mullimm_base n₁ e₂

/-- `SelectLong.mull`. -/
def mull (e₁ e₂ : Expr) : Expr :=
  match e₁, e₂ with
  | .Eop (.Olongconst n₁) .Enil, t₂ => mullimm n₁ t₂
  | t₁, .Eop (.Olongconst n₂) .Enil => mullimm n₂ t₁
  | _, _ => .Eop .Omull (e₁ ::: e₂ ::: .Enil)

/-- `SelectLong.mullhs`. -/
def mullhs (e₁ : Expr) (n₂ : Int64) : Expr := .Eop .Omullhs (e₁ ::: longconst n₂ ::: .Enil)

/-- `SelectLong.mullhu`. -/
def mullhu (e₁ : Expr) (n₂ : Int64) : Expr := .Eop .Omullhu (e₁ ::: longconst n₂ ::: .Enil)

/-! ## Integer conversions -/

/-- `SelectLong.zero_ext_l`. -/
def zero_ext_l (sz : Int) (e : Expr) : Expr :=
  match e with
  | .Eop (.Olongconst n) .Enil => .Eop (.Olongconst (I64.zero_ext sz.toNat n)) .Enil
  | .Eop (.Oshiftl .Slsr a) (t₁ ::: .Enil) => .Eop (.Ozextshrl a sz) (t₁ ::: .Enil)
  | .Eop (.Oshiftl .Slsl a) (t₁ ::: .Enil) =>
      if I32.unsigned a < sz
      then .Eop (.Oshllzext (sz - I32.unsigned a) a) (t₁ ::: .Enil)
      else .Eop (.Ozextl sz) (e ::: .Enil)
  | _ => .Eop (.Ozextl sz) (e ::: .Enil)

/-! ## Bitwise operators -/

/-- `SelectLong.notl`. -/
def notl (e : Expr) : Expr :=
  match e with
  | .Eop (.Olongconst n) .Enil => .Eop (.Olongconst (I64.not n)) .Enil
  | .Eop (.Oshiftl s a) (t₁ ::: .Enil) => .Eop (.Onotlshift s a) (t₁ ::: .Enil)
  | .Eop .Onotl (t₁ ::: .Enil) => t₁
  | .Eop (.Onotlshift s a) (t₁ ::: .Enil) => .Eop (.Oshiftl s a) (t₁ ::: .Enil)
  | .Eop .Obicl (t₁ ::: t₂ ::: .Enil) => .Eop .Oornl (t₂ ::: t₁ ::: .Enil)
  | .Eop .Oornl (t₁ ::: t₂ ::: .Enil) => .Eop .Obicl (t₂ ::: t₁ ::: .Enil)
  | .Eop .Oxorl (t₁ ::: t₂ ::: .Enil) => .Eop .Oeqvl (t₁ ::: t₂ ::: .Enil)
  | .Eop .Oeqvl (t₁ ::: t₂ ::: .Enil) => .Eop .Oxorl (t₁ ::: t₂ ::: .Enil)
  | _ => .Eop .Onotl (e ::: .Enil)

/-- `SelectLong.andlimm_base`. -/
def andlimm_base (n₁ : Int64) (e₂ : Expr) : Expr :=
  if I64.eq n₁ I64.zero then .Eop (.Olongconst I64.zero) .Enil else
  if I64.eq n₁ I64.mone then e₂ else
  match SelectOp.Z_is_power2m1 (I64.unsigned n₁) with
  | some s => zero_ext_l s e₂
  | none => .Eop (.Oandlimm n₁) (e₂ ::: .Enil)

/-- `SelectLong.andlimm`. -/
def andlimm (n₁ : Int64) (e₂ : Expr) : Expr :=
  match e₂ with
  | .Eop (.Olongconst n₂) .Enil => .Eop (.Olongconst (I64.and n₁ n₂)) .Enil
  | .Eop (.Oandlimm n₂) (t₂ ::: .Enil) => andlimm_base (I64.and n₁ n₂) t₂
  | .Eop (.Ozextl s) (t₂ ::: .Enil) =>
      if 0 ≤ s
      then andlimm_base (I64.and n₁ (I64.repr ((2 ^ s.toNat - 1 : Nat) : Int))) t₂
      else andlimm_base n₁ e₂
  | _ => andlimm_base n₁ e₂

/-- `SelectLong.andl`. -/
def andl (e₁ e₂ : Expr) : Expr :=
  match e₁, e₂ with
  | .Eop (.Olongconst n₁) .Enil, t₂ => andlimm n₁ t₂
  | t₁, .Eop (.Olongconst n₂) .Enil => andlimm n₂ t₁
  | .Eop .Onotl (t₁ ::: .Enil), t₂ => .Eop .Obicl (t₂ ::: t₁ ::: .Enil)
  | t₁, .Eop .Onotl (t₂ ::: .Enil) => .Eop .Obicl (t₁ ::: t₂ ::: .Enil)
  | .Eop (.Onotlshift s a) (t₁ ::: .Enil), t₂ => .Eop (.Obiclshift s a) (t₂ ::: t₁ ::: .Enil)
  | t₁, .Eop (.Onotlshift s a) (t₂ ::: .Enil) => .Eop (.Obiclshift s a) (t₁ ::: t₂ ::: .Enil)
  | .Eop (.Oshiftl s a) (t₁ ::: .Enil), t₂ => .Eop (.Oandlshift s a) (t₂ ::: t₁ ::: .Enil)
  | t₁, .Eop (.Oshiftl s a) (t₂ ::: .Enil) => .Eop (.Oandlshift s a) (t₁ ::: t₂ ::: .Enil)
  | _, _ => .Eop .Oandl (e₁ ::: e₂ ::: .Enil)

/-- `SelectLong.orlimm`. -/
def orlimm (n₁ : Int64) (e₂ : Expr) : Expr :=
  if I64.eq n₁ I64.zero then e₂
  else if I64.eq n₁ I64.mone then .Eop (.Olongconst I64.mone) .Enil
  else match e₂ with
  | .Eop (.Olongconst n₂) .Enil => .Eop (.Olongconst (I64.or n₁ n₂)) .Enil
  | .Eop (.Oorlimm n₂) (t₂ ::: .Enil) => .Eop (.Oorlimm (I64.or n₁ n₂)) (t₂ ::: .Enil)
  | _ => .Eop (.Oorlimm n₁) (e₂ ::: .Enil)

/-- `SelectLong.orl`. -/
def orl (e₁ e₂ : Expr) : Expr :=
  match e₁, e₂ with
  | .Eop (.Olongconst n₁) .Enil, t₂ => orlimm n₁ t₂
  | t₁, .Eop (.Olongconst n₂) .Enil => orlimm n₂ t₁
  | .Eop .Onotl (t₁ ::: .Enil), t₂ => .Eop .Oornl (t₂ ::: t₁ ::: .Enil)
  | t₁, .Eop .Onotl (t₂ ::: .Enil) => .Eop .Oornl (t₁ ::: t₂ ::: .Enil)
  | .Eop (.Onotlshift s a) (t₁ ::: .Enil), t₂ => .Eop (.Oornlshift s a) (t₂ ::: t₁ ::: .Enil)
  | t₁, .Eop (.Onotlshift s a) (t₂ ::: .Enil) => .Eop (.Oornlshift s a) (t₁ ::: t₂ ::: .Enil)
  | .Eop (.Oshiftl .Slsl a₁) (t₁ ::: .Enil), .Eop (.Oshiftl .Slsr a₂) (t₂ ::: .Enil) =>
      if I32.eq (I32.add a₁ a₂) I64.iwordsize' && SelectOp.same_expr_pure t₁ t₂
      then .Eop (.Oshiftl .Sror a₂) (t₂ ::: .Enil)
      else .Eop (.Oorlshift .Slsr a₂)
        (.Eop (.Oshiftl .Slsl a₁) (t₁ ::: .Enil) ::: t₂ ::: .Enil)
  | .Eop (.Oshiftl .Slsr a₁) (t₁ ::: .Enil), .Eop (.Oshiftl .Slsl a₂) (t₂ ::: .Enil) =>
      if I32.eq (I32.add a₂ a₁) I64.iwordsize' && SelectOp.same_expr_pure t₁ t₂
      then .Eop (.Oshiftl .Sror a₁) (t₁ ::: .Enil)
      else .Eop (.Oorlshift .Slsl a₂)
        (.Eop (.Oshiftl .Slsr a₁) (t₁ ::: .Enil) ::: t₂ ::: .Enil)
  | .Eop (.Oshiftl s a) (t₁ ::: .Enil), t₂ => .Eop (.Oorlshift s a) (t₂ ::: t₁ ::: .Enil)
  | t₁, .Eop (.Oshiftl s a) (t₂ ::: .Enil) => .Eop (.Oorlshift s a) (t₁ ::: t₂ ::: .Enil)
  | _, _ => .Eop .Oorl (e₁ ::: e₂ ::: .Enil)

/-- `SelectLong.xorlimm_base`. -/
def xorlimm_base (n₁ : Int64) (e₂ : Expr) : Expr :=
  if I64.eq n₁ I64.zero then e₂ else
  if I64.eq n₁ I64.mone then notl e₂ else
  .Eop (.Oxorlimm n₁) (e₂ ::: .Enil)

/-- `SelectLong.xorlimm`. -/
def xorlimm (n₁ : Int64) (e₂ : Expr) : Expr :=
  match e₂ with
  | .Eop (.Olongconst n₂) .Enil => .Eop (.Olongconst (I64.xor n₁ n₂)) .Enil
  | .Eop (.Oxorlimm n₂) (t₂ ::: .Enil) => xorlimm_base (I64.xor n₁ n₂) t₂
  | _ => xorlimm_base n₁ e₂

/-- `SelectLong.xorl`. -/
def xorl (e₁ e₂ : Expr) : Expr :=
  match e₁, e₂ with
  | .Eop (.Olongconst n₁) .Enil, t₂ => xorlimm n₁ t₂
  | t₁, .Eop (.Olongconst n₂) .Enil => xorlimm n₂ t₁
  | .Eop .Onotl (t₁ ::: .Enil), t₂ => .Eop .Oeqvl (t₂ ::: t₁ ::: .Enil)
  | t₁, .Eop .Onotl (t₂ ::: .Enil) => .Eop .Oeqvl (t₁ ::: t₂ ::: .Enil)
  | .Eop (.Onotlshift s a) (t₁ ::: .Enil), t₂ => .Eop (.Oeqvlshift s a) (t₂ ::: t₁ ::: .Enil)
  | t₁, .Eop (.Onotlshift s a) (t₂ ::: .Enil) => .Eop (.Oeqvlshift s a) (t₁ ::: t₂ ::: .Enil)
  | .Eop (.Oshiftl s a) (t₁ ::: .Enil), t₂ => .Eop (.Oxorlshift s a) (t₂ ::: t₁ ::: .Enil)
  | t₁, .Eop (.Oshiftl s a) (t₂ ::: .Enil) => .Eop (.Oxorlshift s a) (t₁ ::: t₂ ::: .Enil)
  | _, _ => .Eop .Oxorl (e₁ ::: e₂ ::: .Enil)

/-! ## Integer division and modulus -/

/-- `SelectLong.modl_aux`. -/
def modl_aux (divop : Operation) (e₁ e₂ : Expr) : Expr :=
  .Elet e₁
    (.Elet (lift e₂)
      (.Eop .Omullsub (.Eletvar 1 :::
                      .Eop divop (.Eletvar 1 ::: .Eletvar 0 ::: .Enil) :::
                      .Eletvar 0 ::: .Enil)))

/-- `SelectLong.divls_base`. -/
def divls_base (e₁ e₂ : Expr) : Expr := .Eop .Odivl (e₁ ::: e₂ ::: .Enil)
/-- `SelectLong.modls_base`. -/
def modls_base (e₁ e₂ : Expr) : Expr := modl_aux .Odivl e₁ e₂
/-- `SelectLong.divlu_base`. -/
def divlu_base (e₁ e₂ : Expr) : Expr := .Eop .Odivlu (e₁ ::: e₂ ::: .Enil)
/-- `SelectLong.modlu_base`. -/
def modlu_base (e₁ e₂ : Expr) : Expr := modl_aux .Odivlu e₁ e₂

/-- `SelectLong.shrxlimm`. -/
def shrxlimm (e₁ : Expr) (n₂ : Int32) : Expr :=
  if I32.eq n₂ I32.zero then e₁ else .Eop (.Oshrlximm n₂) (e₁ ::: .Enil)

/-! ## General shifts -/

/-- `SelectLong.shll`. -/
def shll (e₁ e₂ : Expr) : Expr :=
  match e₂ with
  | .Eop (.Ointconst n₂) .Enil => shllimm e₁ n₂
  | _ => .Eop .Oshll (e₁ ::: e₂ ::: .Enil)

/-- `SelectLong.shrl`. -/
def shrl (e₁ e₂ : Expr) : Expr :=
  match e₂ with
  | .Eop (.Ointconst n₂) .Enil => shrlimm e₁ n₂
  | _ => .Eop .Oshrl (e₁ ::: e₂ ::: .Enil)

/-- `SelectLong.shrlu`. -/
def shrlu (e₁ e₂ : Expr) : Expr :=
  match e₂ with
  | .Eop (.Ointconst n₂) .Enil => shrluimm e₁ n₂
  | _ => .Eop .Oshrlu (e₁ ::: e₂ ::: .Enil)

/-! ## Comparisons -/

/-- `SelectLong.complimm`. -/
def complimm (default : Comparison → Int64 → Condition)
    (sem : Comparison → Int64 → Int64 → Bool)
    (c : Comparison) (e₁ : Expr) (n₂ : Int64) : Expr :=
  match c, e₁ with
  | c, .Eop (.Olongconst n₁) .Enil =>
      .Eop (.Ointconst (if sem c n₁ n₂ then I32.one else I32.zero)) .Enil
  | .Ceq, .Eop (.Oandlimm m) (t₁ ::: .Enil) =>
      if I64.eq n₂ I64.zero then .Eop (.Ocmp (.Cmasklzero m)) (t₁ ::: .Enil)
      else .Eop (.Ocmp (default .Ceq n₂)) (e₁ ::: .Enil)
  | .Cne, .Eop (.Oandlimm m) (t₁ ::: .Enil) =>
      if I64.eq n₂ I64.zero then .Eop (.Ocmp (.Cmasklnotzero m)) (t₁ ::: .Enil)
      else .Eop (.Ocmp (default .Cne n₂)) (e₁ ::: .Enil)
  | c, _ => .Eop (.Ocmp (default c n₂)) (e₁ ::: .Enil)

/-- `SelectLong.cmpl`. -/
def cmpl (c : Comparison) (e₁ e₂ : Expr) : Expr :=
  match e₁, e₂ with
  | .Eop (.Olongconst n₁) .Enil, t₂ =>
      complimm Condition.Ccomplimm I64.cmp (swapComparison c) t₂ n₁
  | t₁, .Eop (.Olongconst n₂) .Enil => complimm Condition.Ccomplimm I64.cmp c t₁ n₂
  | _, _ =>
  match arithShiftl? e₁, arithShiftl? e₂ with
  | some (s, a, t₁), _ =>
      .Eop (.Ocmp (.Ccomplshift (swapComparison c) s a)) (e₂ ::: t₁ ::: .Enil)
  | none, some (s, a, t₂) => .Eop (.Ocmp (.Ccomplshift c s a)) (e₁ ::: t₂ ::: .Enil)
  | none, none => .Eop (.Ocmp (.Ccompl c)) (e₁ ::: e₂ ::: .Enil)

/-- `SelectLong.cmplu`. -/
def cmplu (c : Comparison) (e₁ e₂ : Expr) : Expr :=
  match e₁, e₂ with
  | .Eop (.Olongconst n₁) .Enil, t₂ =>
      complimm Condition.Ccompluimm I64.cmpu (swapComparison c) t₂ n₁
  | t₁, .Eop (.Olongconst n₂) .Enil => complimm Condition.Ccompluimm I64.cmpu c t₁ n₂
  | _, _ =>
  match arithShiftl? e₁, arithShiftl? e₂ with
  | some (s, a, t₁), _ =>
      .Eop (.Ocmp (.Ccomplushift (swapComparison c) s a)) (e₂ ::: t₁ ::: .Enil)
  | none, some (s, a, t₂) => .Eop (.Ocmp (.Ccomplushift c s a)) (e₁ ::: t₂ ::: .Enil)
  | none, none => .Eop (.Ocmp (.Ccomplu c)) (e₁ ::: e₂ ::: .Enil)

/-! ## Floating-point conversions -/

def longoffloat (e : Expr) : Expr := .Eop .Olongoffloat (e ::: .Enil)
def longuoffloat (e : Expr) : Expr := .Eop .Olonguoffloat (e ::: .Enil)
def floatoflong (e : Expr) : Expr := .Eop .Ofloatoflong (e ::: .Enil)
def floatoflongu (e : Expr) : Expr := .Eop .Ofloatoflongu (e ::: .Enil)
def longofsingle (e : Expr) : Expr := .Eop .Olongofsingle (e ::: .Enil)
def longuofsingle (e : Expr) : Expr := .Eop .Olonguofsingle (e ::: .Enil)
def singleoflong (e : Expr) : Expr := .Eop .Osingleoflong (e ::: .Enil)
def singleoflongu (e : Expr) : Expr := .Eop .Osingleoflongu (e ::: .Enil)

end SelectLong
end LCC.AArch64
