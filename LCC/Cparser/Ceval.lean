/-
  LCC — Lean C Compiler
  Port of `cparser/Ceval.ml` — compile-time evaluation and recognition of
  C constant expressions.

  CompCert stores the bit-pattern of an OCaml `int64` in its constant values.
  Lean uses `Int`, so this file explicitly re-establishes signed 64-bit
  normalization at the boundaries where the OCaml implementation relies on
  `Int64` wraparound.
-/
import LCC.Cparser.C
import LCC.Cparser.Cutil
import LCC.Cparser.Env
import LCC.Cparser.Machine

namespace LCC.Cparser.Ceval

open LCC.C
open LCC.Cparser

/-! ## Int64 arithmetic -/

private def modulus64 : Int := 18446744073709551616
private def half64 : Int := 9223372036854775808

private def signed64 (n : Int) : Int :=
  let r := n % modulus64
  if r >= half64 then r - modulus64 else r

private def unsigned64 (n : Int) : Int :=
  let r := signed64 n
  if r < 0 then r + modulus64 else r

private def unsignedCompare (x y : Int) : Int :=
  match compare (unsigned64 x) (unsigned64 y) with
  | .lt => -1
  | .eq => 0
  | .gt => 1

private def unsignedDiv (n d : Int) : Int :=
  signed64 (unsigned64 n / unsigned64 d)

private def unsignedMod (n d : Int) : Int :=
  signed64 (unsigned64 n % unsigned64 d)

/-- Two's-complement bitwise operation on the 64-bit window this file works
    in.  Both operands are first reduced to their unsigned 64-bit
    representative (`0 ≤ · < 2^64`, so `Int.toNat` is exact), the core
    `Nat` operation is applied, and the result is renormalized.  This is
    what OCaml's `Int64.logand`/`logor`/`logxor` compute; it replaces
    `Mathlib.Data.Int.Bitwise`, which is not in the executable's closure. -/
private def bitwise64 (f : Nat → Nat → Nat) (n1 n2 : Int) : Int :=
  signed64 (Int.ofNat (f (unsigned64 n1).toNat (unsigned64 n2).toNat))

/-! ## Values and integer normalization -/

inductive value : Type where
  | I (n : Int)
  | S (s : String)
  | WS (chars : List Int) (ik : ikind)
deriving Repr, DecidableEq

def normalize_int (n : Int) (ik : ikind) : Int :=
  if ik == .IBool then
    if n == 0 then 0 else 1
  else
    let bits := Cutil.sizeof_ikind ik * 8
    if bits >= 64 then signed64 n
    else
      let modulus : Int := 2 ^ bits
      let r := n % modulus
      if Cutil.is_signed_ikind ik && r >= 2 ^ (bits - 1) then r - modulus else r

private def booleanValue : value → Bool
  | .I n => n != 0
  | .S _ | .WS _ _ => true

private def ofConstant : constant → Option value
  | .CInt n ik _ => some (.I (normalize_int n ik))
  | .CFloat _ _ => none
  | .CStr s => some (.S s)
  | .CWStr chars ik => some (.WS chars ik)
  | .CEnum _ n => some (.I (signed64 n))

private def isSigned (env : Env.t) (ty : typ) : Bool :=
  match Cutil.unroll env ty with
  | .TInt ik _ => Cutil.is_signed_ikind ik
  | .TEnum _ _ => Cutil.is_signed_ikind Cutil.enum_ikind
  | _ => false

private def intBitSize (env : Env.t) (ty : typ) : Int :=
  let bytes := match Cutil.unroll env ty with
    | .TInt ik _ => Cutil.sizeof_ikind ik
    | .TEnum _ _ => Cutil.sizeof_ikind Cutil.enum_ikind
    | _ => 0
  Int.ofNat (bytes * 8)

private def castValue (env : Env.t) (tyTo : typ) (v : value) : Option value :=
  match Cutil.unroll env tyTo, v with
  | .TInt .IBool _, _ => some (.I (if booleanValue v then 1 else 0))
  | .TInt ik _, .I n => some (.I (normalize_int n ik))
  | .TInt ik _, .S _ =>
      if Cutil.sizeof_ikind ik >= Machine.config.sizeof_ptr then some v else none
  | .TInt ik _, .WS _ _ =>
      if Cutil.sizeof_ikind ik >= Machine.config.sizeof_ptr then some v else none
  | .TPtr _ _, .I n => some (.I (normalize_int n (Cutil.ptr_t_ikind ())))
  | .TArray _ _ _, .S _ => some v
  | .TArray _ _ _, .WS _ _ => some v
  | .TPtr _ _, .S _ => some v
  | .TPtr _ _, .WS _ _ => some v
  | .TEnum _ _, .I n => some (.I (normalize_int n Cutil.enum_ikind))
  | _, _ => none

private def unop (env : Env.t) (op : unary_operator) (tyRes _ty : typ)
    (v : value) : Option value :=
  let res? : Option value := match op, Cutil.unroll env tyRes, v with
    | .Ominus, .TInt _ _, .I n => some (.I (signed64 (-n)))
    | .Oplus, .TInt _ _, .I n => some (.I n)
    | .Olognot, _, _ => some (.I (if booleanValue v then 0 else 1))
    | .Onot, _, .I n => some (.I (signed64 (-n - 1)))
    | _, _, _ => none
  res?.bind (castValue env tyRes)

private def relation (env : Env.t) (tyOp : typ) (rel : Int → Int → Bool)
    (unsignedRel : Int → Int → Bool) (v1 v2 : value) (ptraction : Option Bool) :
    Option value :=
  match v1, v2 with
  | .I n1, .I n2 =>
      let r := if isSigned env tyOp then rel n1 n2 else unsignedRel n1 n2
      some (.I (if r then 1 else 0))
  | .S _, .I 0 => ptraction.map (fun b => value.I (if b then 1 else 0))
  | .WS _ _, .I 0 => ptraction.map (fun b => value.I (if b then 1 else 0))
  | .I 0, .S _ => ptraction.map (fun b => value.I (if b then 1 else 0))
  | .I 0, .WS _ _ => ptraction.map (fun b => value.I (if b then 1 else 0))
  | _, _ => none

private def binop (env : Env.t) (op : binary_operator) (tyOp tyRes ty1 ty2 : typ)
    (v1 v2 : value) : Option value := do
  let v1 ← castValue env tyOp v1
  let v2 ← castValue env tyOp v2
  let res ← match op with
    | .Oadd =>
        if Cutil.is_arith_type env ty1 && Cutil.is_arith_type env ty2 then
          match v1, v2 with
          | .I n1, .I n2 => some (.I (signed64 (n1 + n2)))
          | _, _ => none
        else none
    | .Osub =>
        if Cutil.is_arith_type env ty1 && Cutil.is_arith_type env ty2 then
          match v1, v2 with
          | .I n1, .I n2 => some (.I (signed64 (n1 - n2)))
          | _, _ => none
        else none
    | .Omul =>
        match v1, v2 with
        | .I n1, .I n2 => some (.I (signed64 (n1 * n2)))
        | _, _ => none
    | .Odiv =>
        match v1, v2 with
        | .I n1, .I n2 =>
            if n2 == 0 then none
            else if isSigned env tyOp then some (.I (signed64 (Int.tdiv n1 n2)))
            else some (.I (unsignedDiv n1 n2))
        | _, _ => none
    | .Omod =>
        match v1, v2 with
        | .I n1, .I n2 =>
            if n2 == 0 then none
            else if isSigned env tyOp then some (.I (signed64 (Int.tmod n1 n2)))
            else some (.I (unsignedMod n1 n2))
        | _, _ => none
    | .Oand =>
        match v1, v2 with
        | .I n1, .I n2 => some (.I (bitwise64 Nat.land n1 n2))
        | _, _ => none
    | .Oor =>
        match v1, v2 with
        | .I n1, .I n2 => some (.I (bitwise64 Nat.lor n1 n2))
        | _, _ => none
    | .Oxor =>
        match v1, v2 with
        | .I n1, .I n2 => some (.I (bitwise64 Nat.xor n1 n2))
        | _, _ => none
    | .Oshl =>
        match v1, v2 with
        | .I n1, .I n2 =>
            if n2 >= 0 && n2 < intBitSize env tyOp then
              some (.I (signed64 (n1 * (2 ^ n2.toNat))))
            else none
        | _, _ => none
    | .Oshr =>
        match v1, v2 with
        | .I n1, .I n2 =>
            if n2 >= 0 && n2 < intBitSize env tyOp then
              let divisor : Int := 2 ^ n2.toNat
              if isSigned env tyOp then some (.I (signed64 (n1 / divisor)))
              else some (.I (signed64 (unsigned64 n1 / divisor)))
            else none
        | _, _ => none
    | .Oeq => relation env tyOp (· == ·) (fun x y => unsignedCompare x y == 0) v1 v2 (some false)
    | .One => relation env tyOp (· != ·) (fun x y => unsignedCompare x y != 0) v1 v2 (some true)
    | .Olt => relation env tyOp (· < ·) (fun x y => unsignedCompare x y < 0) v1 v2 none
    | .Ogt => relation env tyOp (· > ·) (fun x y => unsignedCompare x y > 0) v1 v2 none
    | .Ole => relation env tyOp (· ≤ ·) (fun x y => unsignedCompare x y ≤ 0) v1 v2 none
    | .Oge => relation env tyOp (· ≥ ·) (fun x y => unsignedCompare x y ≥ 0) v1 v2 none
    | .Ologand => some (.I (if booleanValue v1 && booleanValue v2 then 1 else 0))
    | .Ologor => some (.I (if booleanValue v1 || booleanValue v2 then 1 else 0))
    | _ => none
  castValue env tyRes res

private def exprFuel : Nat → Env.t → exp → Option value
  | 0, _, _ => none
  | fuel + 1, env, e =>
      match e.edesc with
      | .EConst c => ofConstant c
      | .ESizeof ty => (Cutil.sizeof env ty).map (fun n => .I (Int.ofNat n))
      | .EAlignof ty => (Cutil.alignof env ty).map (fun n => .I (Int.ofNat n))
      | .EVar _ => none
      | .EUnop op e1 =>
          (exprFuel fuel env e1).bind (unop env op e.etyp e1.etyp)
      | .EBinop op e1 e2 ty =>
          (exprFuel fuel env e1).bind fun v1 =>
            (exprFuel fuel env e2).bind fun v2 =>
              binop env op ty e.etyp e1.etyp e2.etyp v1 v2
      | .EConditional c e1 e2 =>
          (exprFuel fuel env c).bind fun vc =>
            if booleanValue vc then
              (exprFuel fuel env e1).bind (castValue env e.etyp)
            else
              (exprFuel fuel env e2).bind (castValue env e.etyp)
      | .ECast ty e1 => (exprFuel fuel env e1).bind (castValue env ty)
      | .ECompound _ _ => none
      | .ECall _ _ => none

private def expr (env : Env.t) (e : exp) : Option value := exprFuel 256 env e

def integer_expr (env : Env.t) (e : exp) : Option Int :=
  match (expr env e).bind (castValue env (.TInt .ILongLong [])) with
  | some (.I n) => some n
  | _ => none

def constant_expr (env : Env.t) (ty : typ) (e : exp) : Option constant :=
  match (expr env e).bind (castValue env ty), Cutil.unroll env ty with
  | some (.I n), .TInt ik _ => some (.CInt n ik "")
  | some (.I n), .TPtr _ _ => some (.CInt n (Cutil.ptr_t_ikind ()) "")
  | some (.S s), .TArray _ _ _ => some (.CStr s)
  | some (.S s), .TPtr _ _ => some (.CStr s)
  | some (.WS chars ik), .TArray _ _ _ => some (.CWStr chars ik)
  | some (.WS chars ik), .TPtr _ _ => some (.CWStr chars ik)
  | some (.I n), .TEnum _ _ => some (.CInt n Cutil.enum_ikind "")
  | _, _ => none

/-! ## ISO C constant-expression recognition -/

mutual

  private def isConstantInitFuel : Nat → Env.t → init → Bool
    | 0, _, _ => false
    | fuel + 1, env, .Init_single e => isConstantExprFuel fuel env e
    | fuel + 1, env, .Init_array il => il.all (isConstantInitFuel fuel env)
    | fuel + 1, env, .Init_struct _ fields =>
        fields.all (fun (_, i) => isConstantInitFuel fuel env i)
    | fuel + 1, env, .Init_union _ _ i => isConstantInitFuel fuel env i

  private def isConstantExprFuel : Nat → Env.t → exp → Bool
    | 0, _, _ => false
    | fuel + 1, env, e =>
        match e.edesc with
        | .EConst _ | .ESizeof _ | .EAlignof _ => true
        | .EVar id =>
            match Env.find_ident env id with
            | .ok (.II_ident _ _) => isConstantRvalFuel fuel env e
            | .ok (.II_enum _) => true
            | .error _ => false
        | .EUnop op e1 =>
            match op with
            | .Ominus | .Oplus | .Olognot | .Onot => isConstantExprFuel fuel env e1
            | .Oderef | .Odot _ | .Oarrow _ => isConstantRvalFuel fuel env e
            | .Oaddrof => isConstantLvalFuel fuel env e1
            | .Opreincr | .Opredecr | .Opostincr | .Opostdecr => false
        | .EBinop op e1 e2 _ =>
            match op with
            | .Oadd | .Osub | .Omul | .Odiv | .Omod
            | .Oand | .Oor | .Oxor | .Oshl | .Oshr
            | .Oeq | .One | .Olt | .Ogt | .Ole | .Oge
            | .Ologand | .Ologor =>
                isConstantExprFuel fuel env e1 && isConstantExprFuel fuel env e2
            | .Oindex => isConstantRvalFuel fuel env e
            | .Oassign | .Oadd_assign | .Osub_assign | .Omul_assign
            | .Odiv_assign | .Omod_assign | .Oand_assign | .Oor_assign
            | .Oxor_assign | .Oshl_assign | .Oshr_assign | .Ocomma => false
        | .EConditional e1 e2 e3 =>
            isConstantExprFuel fuel env e1 &&
              isConstantExprFuel fuel env e2 && isConstantExprFuel fuel env e3
        | .ECast _ e1 => isConstantExprFuel fuel env e1
        | .ECompound _ i => isConstantInitFuel fuel env i
        | .ECall _ _ => false

  private def isConstantRvalFuel : Nat → Env.t → exp → Bool
    | 0, _, _ => false
    | fuel + 1, env, e =>
        match Cutil.unroll env e.etyp with
        | .TArray _ _ _ | .TFun _ _ _ _ => isConstantLvalFuel fuel env e
        | _ => false

  private def isConstantLvalFuel : Nat → Env.t → exp → Bool
    | 0, _, _ => false
    | fuel + 1, env, e =>
        match e.edesc with
        | .EConst (.CStr _) | .EConst (.CWStr _ _) => true
        | .EVar id =>
            match Env.find_ident env id with
            | .ok (.II_ident sto _) =>
                match sto with
                | .Storage_default | .Storage_extern | .Storage_static => true
                | .Storage_auto | .Storage_register => false
            | .ok (.II_enum _) | .error _ => false
        | .EUnop .Oderef e1 => isConstantExprFuel fuel env e1
        | .EUnop (.Odot _) e1 => isConstantLvalFuel fuel env e1
        | .EUnop (.Oarrow _) e1 => isConstantExprFuel fuel env e1
        | .EBinop .Oindex e1 e2 _ =>
            isConstantExprFuel fuel env e1 && isConstantExprFuel fuel env e2
        | .ECompound _ i => isConstantInitFuel fuel env i
        | _ => false

end

def is_constant_init (env : Env.t) (i : init) : Bool := isConstantInitFuel 256 env i

def is_constant_expr (env : Env.t) (e : exp) : Bool := isConstantExprFuel 256 env e
