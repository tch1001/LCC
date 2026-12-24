/-
  LCC — Lean C Compiler
  Port of CompCert `cparser/PackedStructs.ml`.

  This pass emulates the experimental `#pragma pack`/packed-attribute
  handling.  CompCert keeps the byte-swapped-field table and the reversed
  builtin mode in mutable globals.  They are explicit arguments/state here,
  which makes repeated program transformations deterministic.

  Diagnostics in the OCaml pass abort for malformed input.  The elaborated C
  pipeline has already rejected those cases; this total port preserves the
  input expression/field when a hand-built malformed AST reaches one of them.
-/
import LCC.Cparser.Ceval
import LCC.Cparser.Transform
import LCC.Cfrontend.C2C

namespace LCC.Cparser.PackedStructs

open LCC.C
open LCC.Cparser
open LCC.Cparser.Cutil
open LCC.Cparser.Ceval
open LCC.Cparser.Transform

/-! ## Explicit configuration and byte-swapped-field set -/

/-- The immutable counterpart of the `Env.initial()` that the OCaml pass
    reads from global front-end state.  In Lean the builtin table is explicit,
    so the source-compatible `program` entry point reconstructs the same
    target environment instead of silently starting from `Env.empty`. -/
private def defaultInitial : Env.Initial × Env.Gensym :=
  Id.run (StateT.run
    (Env.set_builtins (m := StateT Env.Gensym Id) LCC.Cfrontend.C2C.builtins) {})

private def defaultEnv : Env.t :=
  Env.initial defaultInitial.1

structure Config : Type where
  /-- Environment containing the builtins and composite definitions already
      installed by the front end. -/
  initial : Env.t := defaultEnv
  /-- CompCert uses the reversed read/write builtins on PowerPC. -/
  useReversed : Bool := false
deriving Inhabited

abbrev SwapSet := List (ident × String)

def isSwapped (set : SwapSet) (id : ident) (fieldName : String) : Bool :=
  set.any (fun (sid, sname) => sid == id && sname == fieldName)

private def addSwapped (set : SwapSet) (id : ident) (fieldName : String) : SwapSet :=
  if isSwapped set id fieldName then set else (id, fieldName) :: set

private def canByteSwapFuel : Nat → Env.t → typ → Bool × Bool
  | 0, _, _ => (false, false)
  | fuel + 1, env, ty =>
      match unroll env ty with
      | .TInt ik _ => (sizeof_ikind ik ≤ Machine.config.sizeof_intreg, sizeof_ikind ik > 1)
      | .TEnum _ _ => (true, sizeof_ikind enum_ikind > 1)
      | .TPtr _ _ => (true, true)
      | .TArray elt _ _ => canByteSwapFuel fuel env elt
      | _ => (false, false)

private def canByteSwap (env : Env.t) (ty : typ) : Bool × Bool :=
  canByteSwapFuel 256 env ty

private def safeAlignof (env : Env.t) (ty : typ) : Nat :=
  (alignof env ty).getD 1

private def removeAlignasAttr (attrs : attributes) : attributes :=
  attrs.filter fun a => match a with | .AAlignas _ => false | _ => true

private def setAlignasAttr (al : Nat) (attrs : attributes) : attributes :=
  add_attributes [.AAlignas (Int.ofNat al)] (removeAlignasAttr attrs)

private def transfFieldDecl (mfa : Int) (swapped : Bool) (env : Env.t)
    (structId : ident) (set : SwapSet) (f : field) : field × SwapSet :=
  let set :=
    if swapped && f.fld_bitfield.isNone then
      let (canSwap, mustSwap) := canByteSwap env f.fld_typ
      if canSwap && mustSwap then addSwapped set structId f.fld_name else set
    else set
  if mfa ≤ 0 || f.fld_bitfield.isSome then
    (f, set)
  else
    let al := min mfa.toNat (safeAlignof env f.fld_typ)
    ({ f with fld_typ := change_attributes_type env (setAlignasAttr al) f.fld_typ }, set)

private def transfFields (mfa : Int) (swapped : Bool) (env : Env.t)
    (structId : ident) : List field → SwapSet → List field × SwapSet
  | [], set => ([], set)
  | f :: rest, set =>
      let (f', set') := transfFieldDecl mfa swapped env structId set f
      let (rest', set'') := transfFields mfa swapped env structId rest set'
      (f' :: rest', set'')

private def transfStructDecl (mfa msa : Int) (swapped : Bool) (env : Env.t)
    (structId : ident) (attrs : attributes) (fields : List field)
    (set : SwapSet) : attributes × List field × SwapSet :=
  let attrs' := remove_custom_attributes ["packed", "__packed__"] attrs
  let (fields', set') := transfFields mfa swapped env structId fields set
  if msa ≤ 0 then (attrs', fields', set')
  else
    let ci := composite_info_def env .Struct attrs fields
    match ci.ci_alignof with
    | none => (attrs', fields', set')
    | some al => (setAlignasAttr al attrs', fields', set')

private def transfComposite (env : Env.t) (su : struct_or_union) (id : ident)
    (attrs : attributes) (fields : List field) (set : SwapSet) :
    attributes × List field × SwapSet :=
  match su with
  | .Union => (attrs, fields, set)
  | .Struct =>
      let (mfa, msa, swapped) :=
        match find_custom_attributes ["packed", "__packed__"] attrs with
        | [] => (0, 0, false)
        | [_] => packing_parameters attrs
        | _ => (0, 0, false)
      transfStructDecl mfa msa swapped env id attrs fields set

/-! ## Builtin access expressions -/

private def lookupFunction (env : Env.t) (name : String) : Option (ident × typ) :=
  match Env.lookup_ident env name with
  | .ok (id, .II_ident _ ty) => some (id, ty)
  | _ => none

private def accessorType (env : Env.t) (ty : typ) : Nat × typ :=
  match unroll env ty with
  | .TInt ik _ => (8 * sizeof_ikind ik, .TInt (unsigned_ikind_of ik) [])
  | .TEnum _ _ => (8 * sizeof_ikind enum_ikind, .TInt (unsigned_ikind_of enum_ikind) [])
  | .TPtr _ _ => (8 * Machine.config.sizeof_ptr, .TInt (ptr_t_ikind ()) [])
  | _ => (32, .TVoid [])

private def ecastOpt (env : Env.t) (ty : typ) (e : exp) : exp :=
  if compatible_types .AttrCompat env ty e.etyp then e else ecast ty e

private def validByteSwapSize (bsize : Nat) : Bool :=
  bsize == 16 || bsize == 32 || (bsize == 64 && Machine.config.sizeof_intreg == 8)

private def bswapRead (cfg : Config) (env : Env.t) (lval : exp) : exp :=
  let ty := lval.etyp
  let (bsize, aty) := accessorType env ty
  if !validByteSwapSize bsize then lval
  else
    let builtinName :=
      if cfg.useReversed then s!"__builtin_read{bsize}_reversed"
      else s!"__builtin_bswap{bsize}"
    match lookupFunction env builtinName with
    | none => lval
    | some (id, fty) =>
        let fn : exp := ⟨.EVar id, fty⟩
        let args :=
          if cfg.useReversed then
            [ecastOpt env (.TPtr aty []) (eaddrof lval)]
          else [ecastOpt env aty lval]
        ecastOpt env ty ⟨.ECall fn args, aty⟩

private def bswapWrite (cfg : Config) (env : Env.t) (lhs rhs : exp) : exp :=
  let ty := lhs.etyp
  let (bsize, aty) := accessorType env ty
  if !validByteSwapSize bsize then eassign lhs rhs
  else
    let builtinName :=
      if cfg.useReversed then s!"__builtin_write{bsize}_reversed"
      else s!"__builtin_bswap{bsize}"
    match lookupFunction env builtinName with
    | none => eassign lhs rhs
    | some (id, fty) =>
        let fn : exp := ⟨.EVar id, fty⟩
        if cfg.useReversed then
          ⟨.ECall fn [ecastOpt env (.TPtr aty []) (eaddrof lhs), ecastOpt env aty rhs], .TVoid []⟩
        else
          let call : exp := ⟨.ECall fn [ecastOpt env aty rhs], aty⟩
          eassign lhs (ecastOpt env ty call)

/-! ## Expression transformation -/

mutual

  private def lvalueFuel : Nat → SwapSet → Config → location → Env.t →
      context → exp → TempM (exp × Bool)
    | 0, _, _, _, _, _, e => pure (e, false)
    | fuel + 1, set, cfg, loc, env, _, e =>
        match e.edesc with
        | .EUnop (.Odot fieldName) base => do
            let base' ← texpFuel fuel set cfg loc env .Val base
            pure (⟨.EUnop (.Odot fieldName) base', e.etyp⟩,
              match unroll env base.etyp with
              | .TStruct id _ => isSwapped set id fieldName
              | _ => false)
        | .EUnop (.Oarrow fieldName) base => do
            let base' ← texpFuel fuel set cfg loc env .Val base
            pure (⟨.EUnop (.Oarrow fieldName) base', e.etyp⟩,
              match unroll env base.etyp with
              | .TPtr target _ =>
                  match unroll env target with
                  | .TStruct id _ => isSwapped set id fieldName
                  | _ => false
              | _ => false)
        | .EBinop .Oindex base index opTy => do
            let (base', swapped) ← lvalueFuel fuel set cfg loc env .Val base
            pure (⟨.EBinop .Oindex base' index opTy, e.etyp⟩, swapped)
        | _ => do
            let e' ← texpFuel fuel set cfg loc env .Val e
            pure (e', false)
  termination_by fuel => fuel

  private def texpFuel : Nat → SwapSet → Config → location → Env.t →
      context → exp → TempM exp
    | 0, _, _, _, _, _, e => pure e
    | fuel + 1, set, cfg, loc, env, ctx, e =>
        match e.edesc with
        | .EConst _ | .ESizeof _ | .EAlignof _ | .EVar _ => pure e
        | .EUnop (.Odot _) _ | .EUnop (.Oarrow _) _ | .EBinop .Oindex _ _ _ => do
            let (e', swapped) ← lvalueFuel fuel set cfg loc env ctx e
            pure (if swapped then bswapRead cfg env e' else e')
        | .EUnop .Oaddrof e1 => do
            let (e1', _) ← lvalueFuel fuel set cfg loc env ctx e1
            pure ⟨.EUnop .Oaddrof e1', e.etyp⟩
        | .EUnop op e1 =>
            if op == .Opreincr || op == .Opredecr then do
              let (e1', swapped) ← lvalueFuel fuel set cfg loc env ctx e1
              if swapped then
                let result ← expand_preincrdecr (bswapRead cfg env)
                  (bswapWrite cfg env) env ctx op e1'
                pure (result.getD ⟨.EUnop op e1', e.etyp⟩)
              else pure ⟨.EUnop op e1', e.etyp⟩
            else if op == .Opostincr || op == .Opostdecr then do
              let (e1', swapped) ← lvalueFuel fuel set cfg loc env ctx e1
              if swapped then
                let result ← expand_postincrdecr (bswapRead cfg env)
                  (bswapWrite cfg env) env ctx op e1'
                pure (result.getD ⟨.EUnop op e1', e.etyp⟩)
              else pure ⟨.EUnop op e1', e.etyp⟩
            else do
              let e1' ← texpFuel fuel set cfg loc env .Val e1
              pure ⟨.EUnop op e1', e.etyp⟩
        | .EBinop .Oassign e1 e2 opTy => do
            let (e1', swapped) ← lvalueFuel fuel set cfg loc env ctx e1
            let e2' ← texpFuel fuel set cfg loc env .Val e2
            if swapped then pure (← expand_assign (bswapWrite cfg env) env ctx e1' e2')
            else pure ⟨.EBinop .Oassign e1' e2' opTy, e.etyp⟩
        | .EBinop op e1 e2 opTy =>
            if op == .Oadd_assign || op == .Osub_assign || op == .Omul_assign ||
                op == .Odiv_assign || op == .Omod_assign || op == .Oand_assign ||
                op == .Oor_assign || op == .Oxor_assign || op == .Oshl_assign ||
                op == .Oshr_assign then do
              let (e1', swapped) ← lvalueFuel fuel set cfg loc env ctx e1
              let e2' ← texpFuel fuel set cfg loc env .Val e2
              if swapped then
                let result ← expand_assignop (bswapRead cfg env) (bswapWrite cfg env)
                  env ctx op e1' e2' opTy
                pure (result.getD ⟨.EBinop op e1' e2' opTy, e.etyp⟩)
              else pure ⟨.EBinop op e1' e2' opTy, e.etyp⟩
            -- From here on the subexpressions are arguments of one
            -- constructor in OCaml, which evaluates them from right to
            -- left. The order decides the numbers of the temporaries.
            else if op == .Ocomma then do
              let e2' ← texpFuel fuel set cfg loc env .Val e2
              let e1' ← texpFuel fuel set cfg loc env .Effects e1
              pure ⟨.EBinop .Ocomma e1' e2' opTy, e.etyp⟩
            else do
              let e2' ← texpFuel fuel set cfg loc env .Val e2
              let e1' ← texpFuel fuel set cfg loc env .Val e1
              pure ⟨.EBinop op e1' e2' opTy, e.etyp⟩
        | .EConditional c e1 e2 => do
            let e2' ← texpFuel fuel set cfg loc env ctx e2
            let e1' ← texpFuel fuel set cfg loc env ctx e1
            let c' ← texpFuel fuel set cfg loc env .Val c
            pure ⟨.EConditional c' e1' e2', e.etyp⟩
        | .ECast ty e1 => do
            let e1' ← texpFuel fuel set cfg loc env .Val e1
            pure ⟨.ECast ty e1', e.etyp⟩
        | .ECompound _ _ => pure e
        | .ECall fn args => do
            let args' ← args.mapM (texpFuel fuel set cfg loc env .Val)
            let fn' ← texpFuel fuel set cfg loc env .Val fn
            pure ⟨.ECall fn' args', e.etyp⟩
  termination_by fuel => fuel

end

private def transfExpr (set : SwapSet) (cfg : Config) (loc : location)
    (env : Env.t) (ctx : context) (e : exp) : TempM exp :=
  texpFuel (exp_budget e) set cfg loc env ctx e

private def transfStmt (set : SwapSet) (cfg : Config) (env : Env.t) (s : stmt) : TempM stmt :=
  Transform.stmt (fun loc env ctx e => transfExpr set cfg loc env ctx e)
    (fun _ d => pure d) env s

/-- The counter of fresh identifiers goes through all functions, as OCaml's
    global one does (`Transform.new_temp` calls `Env.fresh_ident`). -/
private def transfFundef (set : SwapSet) (cfg : Config) (env : Env.t)
    (f : fundef) (gensym : Env.Gensym) : fundef × Env.Gensym :=
  let (f', st) := (Transform.fundef (fun env s => transfStmt set cfg env s) env f)
    { gensym := gensym }
  (f', st.gensym)

/-! ## Constant initializer byte swapping -/

def signed64 (n : Int) : Int :=
  let modulus : Int := 18446744073709551616
  let half : Int := 9223372036854775808
  let r := n % modulus
  if r >= half then r - modulus else r

def unsigned64 (n : Int) : Int :=
  let r := signed64 n
  if r < 0 then r + 18446744073709551616 else r

def extractByte (n : Int) (i : Nat) : Int :=
  (unsigned64 n / (256 ^ i)) % 256

def byteswapInt (nbytes : Nat) (n : Int) : Int :=
  signed64 ((List.range nbytes).foldl
    (fun acc i => acc * 256 + extractByte n i) 0)

def transfInitFuel : Nat → SwapSet → location → Env.t → Option typ → init → init
  | 0, _, _, _, _, i => i
  | _fuel + 1, _set, _loc, env, swap, .Init_single e =>
      match swap with
      | some ty =>
          match constant_expr env ty e with
          | some (.CInt n ik _) =>
              .Init_single ⟨.EConst (.CInt (byteswapInt (sizeof_ikind ik) n) ik ""), e.etyp⟩
          | _ => .Init_single e
      | none => .Init_single e
  | fuel + 1, set, loc, env, swap, .Init_array il =>
      let swapElt := match swap with
        | some ty => match unroll env ty with | .TArray elt _ _ => some elt | _ => none
        | none => none
      .Init_array (il.map (transfInitFuel fuel set loc env swapElt))
  | fuel + 1, set, loc, env, _, .Init_struct id fields =>
      .Init_struct id (fields.map fun (f, i) =>
        let swapField := if isSwapped set id f.fld_name then some f.fld_typ else none
        (f, transfInitFuel fuel set loc env swapField i))
  | fuel + 1, set, loc, env, _, .Init_union id f i =>
      .Init_union id f (transfInitFuel fuel set loc env none i)
  termination_by fuel => fuel

def transfInit (set : SwapSet) (loc : location) (env : Env.t)
    (swap : Option typ) (i : init) : init :=
  transfInitFuel (init_budget i) set loc env swap i

def transfDecl (set : SwapSet) (loc : location) (env : Env.t) (d : decl) : decl :=
  match d.init with
  | none => d
  | some i => .mk d.sto d.id d.ty (some (transfInit set loc env none i))

/-! ## Program traversal -/

private def transfGlobFuel : Nat → Config → Env.t → SwapSet → Env.Gensym → List globdecl →
    List globdecl → List globdecl × SwapSet × Env.Gensym
  | 0, _, _, set, gensym, _, acc => (acc.reverse, set, gensym)
  | _fuel + 1, _, _, set, gensym, [], acc => (acc.reverse, set, gensym)
  | fuel + 1, cfg, env, set, gensym, g :: rest, acc =>
      match g.gdesc with
      | .Gdecl d =>
          let d' := transfDecl set g.gloc env d
          transfGlobFuel fuel cfg (Env.add_ident env d.id d.sto d.ty) set gensym rest
            ({ g with gdesc := .Gdecl d' } :: acc)
      | .Gfundef f =>
          let (f', gensym) := transfFundef set cfg env f gensym
          transfGlobFuel fuel cfg
            (Env.add_ident env f.fd_name f.fd_storage (fundef_typ f)) set gensym rest
            ({ g with gdesc := .Gfundef f' } :: acc)
      | .Gcompositedecl su id attrs =>
          let attrs' := match su with
            | .Union => attrs
            | .Struct => remove_custom_attributes ["packed", "__packed__"] attrs
          transfGlobFuel fuel cfg
            (Env.add_composite env id (composite_info_decl su attrs')) set gensym rest
            ({ g with gdesc := .Gcompositedecl su id attrs' } :: acc)
      | .Gcompositedef su id attrs fields =>
          let (attrs', fields', set') := transfComposite env su id attrs fields set
          transfGlobFuel fuel cfg
            (Env.add_composite env id (composite_info_def env su attrs' fields')) set' gensym rest
            ({ g with gdesc := .Gcompositedef su id attrs' fields' } :: acc)
      | .Gtypedef id ty =>
          transfGlobFuel fuel cfg (Env.add_typedef env id ty) set gensym rest (g :: acc)
      | .Genumdef id attrs items =>
          transfGlobFuel fuel cfg
            (Env.add_enum env id { ei_members := items, ei_attr := attrs }) set gensym rest (g :: acc)
      | .Gpragma _ => transfGlobFuel fuel cfg env set gensym rest (g :: acc)

/-- The pass, from a given counter of fresh identifiers, with the counter
    after it. -/
def programWithGensym (cfg : Config) (gensym : Env.Gensym) (p : program) :
    program × Env.Gensym :=
  let (p', _, gensym') := transfGlobFuel (p.length + 1) cfg cfg.initial [] gensym p []
  (p', gensym')

def programWithConfig (cfg : Config) (p : program) : program :=
  (programWithGensym cfg {} p).1

def program (p : program) : program :=
  programWithConfig {} p

/-! ## Focused executable parity check -/

private def testStructId : ident := { name := "packed_words", stamp := 1000 }
private def testParamId : ident := { name := "p", stamp := 1001 }
private def testFunctionId : ident := { name := "read_word", stamp := 1002 }
private def testUInt : typ := .TInt .IUInt []
private def testField : field :=
  { fld_name := "word", fld_typ := testUInt, fld_bitfield := none, fld_anonymous := false }

private def byteSwappedReadProgram : LCC.C.program :=
  let structTy : typ := .TStruct testStructId []
  let base : exp := ⟨.EVar testParamId, structTy⟩
  let read : exp := ⟨.EUnop (.Odot testField.fld_name) base, testUInt⟩
  [ { gdesc := .Gcompositedef .Struct testStructId
        [.Attr "packed" [.AInt 1, .AInt 0, .AInt 1]] [testField]
      gloc := ("packed.c", 1) }
  , { gdesc := .Gfundef
        { fd_storage := .Storage_default
          fd_inline := false
          fd_name := testFunctionId
          fd_attrib := []
          fd_ret := testUInt
          fd_params := [(testParamId, structTy)]
          fd_vararg := false
          fd_locals := []
          fd_body := ⟨.Sreturn (some read), ("packed.c", 2)⟩ }
      gloc := ("packed.c", 2) } ]

private def returnedCallName : LCC.C.program → Option String
  | _ :: g :: [] =>
      match g.gdesc with
      | .Gfundef f =>
          match f.fd_body.sdesc with
          | .Sreturn (some e) =>
              match e.edesc with
              | .ECall fn [_] =>
                  match fn.edesc with
                  | .EVar id => some id.name
                  | _ => none
              | _ => none
          | _ => none
      | _ => none
  | _ => none

-- `PackedStructs.ml` starts from `Env.initial()`, so the ordinary entry point
-- must find the builtin and turn a swapped 32-bit load into this call.
#guard returnedCallName (program byteSwappedReadProgram) = some "__builtin_bswap32"

end LCC.Cparser.PackedStructs
