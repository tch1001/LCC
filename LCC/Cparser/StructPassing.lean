/-
  LCC — Lean C Compiler
  Port of CompCert `cparser/StructPassing.ml`.

  This pass lowers composite values returned from functions and passed as
  parameters according to the target ABI.  CompCert stores the ABI mode,
  fresh-name generator, and temporary declarations in mutable global state;
  this port threads them through an explicit `StateM`.

  The default configuration is the existing x86-64 ABI.  Callers can supply
  the interpreter-compatible reference mode and an initial environment for
  builtin declarations through `Config`.
-/
import LCC.Cparser.PackedStructs

namespace LCC.Cparser.StructPassing

open LCC.C
open LCC.Cparser
open LCC.Cparser.Cutil
open LCC.Cparser.Transform

/-! ## Explicit configuration and temporary state -/

structure Config : Type where
  initial : Env.t := Env.empty
  initialGensym : Env.Gensym := {}
  optionInterp : Bool := false
  structReturnStyle : Machine.struct_return_style := Machine.config.struct_return_style
  structPassingStyle : Machine.struct_passing_style := Machine.config.struct_passing_style
deriving Inhabited

structure PassState : Type where
  config : Config
  gensym : Env.Gensym := {}
  temporaries : List decl := []
deriving Inhabited

abbrev M (α : Type) := StateM PassState α

private def effectiveReturnStyle (cfg : Config) : Machine.struct_return_style :=
  if cfg.optionInterp then .SR_ref else cfg.structReturnStyle

private def effectivePassingStyle (cfg : Config) : Machine.struct_passing_style :=
  if cfg.optionInterp then .SP_ref_callee else cfg.structPassingStyle

private def freshIdent (name : String) : M ident := do
  let st ← get
  let (id, gensym) := st.gensym.fresh name
  set { st with gensym := gensym }
  pure id

private def newTemp (ty : typ) (name : String) : M exp := do
  let id ← freshIdent name
  modify fun st => { st with temporaries := .mk .Storage_default id ty none :: st.temporaries }
  pure ⟨.EVar id, ty⟩

private def resetTemps : M Unit :=
  modify fun st => { st with temporaries := [] }

private def getTemps : M (List decl) := do
  let st ← get
  set { st with temporaries := [] }
  pure st.temporaries.reverse

private def listMapN (f : Nat → α) : Nat → Nat → List α
  | _, 0 => []
  | i, n + 1 => f i :: listMapN f (i + 1) n

private def listMapNM (f : Nat → M α) : Nat → Nat → M (List α)
  | _, 0 => pure []
  | i, n + 1 => do
      let xs ← listMapNM f (i + 1) n
      -- OCaml evaluates the tail of `f i :: map (i + 1)` first.
      let x ← f i
      pure (x :: xs)

/-! ## ABI classification -/

inductive return_kind : Type where
  | scalar
  | ref
  | value (ty : typ) (size alignment : Nat)
deriving Repr, Inhabited

inductive param_kind : Type where
  | unchanged
  | refCaller
  | flattened (count size alignment : Nat)
deriving Repr, DecidableEq, Inhabited

private def classifyReturn (cfg : Config) (env : Env.t) (ty : typ) : return_kind :=
  if is_composite_type env ty then
    match sizeof env ty, alignof env ty with
    | some sz, some al =>
        match effectiveReturnStyle cfg with
        | .SR_int1248 =>
            if sz == 1 || sz == 2 || sz == 4 then .value (.TInt .IUInt []) sz al
            else if sz == 8 then .value (.TInt .IULongLong []) sz al
            else .ref
        | .SR_int1to4 =>
            if sz ≤ 4 then .value (.TInt .IUInt []) sz al else .ref
        | .SR_int1to8 =>
            if sz ≤ 4 then .value (.TInt .IUInt []) sz al
            else if sz ≤ 8 then .value (.TInt .IULongLong []) sz al
            else .ref
        | .SR_ref => .ref
    | _, _ => .ref
  else .scalar

def classifyParam (cfg : Config) (env : Env.t) (ty : typ) : param_kind :=
  if is_composite_type env ty then
    match effectivePassingStyle cfg with
    | .SP_ref_callee => .unchanged
    | .SP_ref_caller => .refCaller
    | .SP_split_args =>
        match sizeof env ty, alignof env ty with
        | some sz, some al => .flattened ((sz + 3) / 4) sz al
        | _, _ => .unchanged
  else .unchanged

/-! ## Composite-value expression constructors -/

private def uchar : typ := .TInt .IUChar []
private def ushort : typ := .TInt .IUShort []
private def uint : typ := .TInt .IUInt []
private def ulonglong : typ := .TInt .IULongLong []
def ucharptr : typ := .TPtr uchar []
private def ushortptr : typ := .TPtr ushort []
private def uintptr : typ := .TPtr uint []
private def ulonglongptr : typ := .TPtr ulonglong []

private def tyBuffer (n : Nat) : typ :=
  .TArray uint (some (Int.ofNat n)) []

private def ebufferIndex (base : exp) (idx : Nat) : exp :=
  ⟨.EBinop .Oindex base (intconst (Int.ofNat idx) .IInt) uintptr, uint⟩

private def attrStructret : attributes := [.Attr "__structreturn" []]

private def ereinterpret (ty : typ) (e : exp) : exp :=
  ⟨.EUnop .Oderef (ecast (.TPtr ty []) (eaddrof e)), ty⟩

def or2 (a b : exp) : exp := ⟨.EBinop .Oor a b uint, uint⟩
def or3 (a b c : exp) : exp := or2 (or2 a b) c
def or4 (a b c d : exp) : exp := or2 (or2 (or2 a b) c) d

def lshift (a : exp) (nbytes : Nat) : exp :=
  if nbytes == 0 then a
  else ⟨.EBinop .Oshl a (intconst (Int.ofNat (nbytes * 8)) .IInt) uint, uint⟩

def offsetptr (base : exp) (ofs : Nat) : exp :=
  if ofs == 0 then base
  else ⟨.EBinop .Oadd base (intconst (Int.ofNat ofs) .IInt) ucharptr, ucharptr⟩

def load1 (base : exp) (ofs shiftLE shiftBE : Nat) : exp :=
  let shift := if Machine.config.bigendian then shiftBE else shiftLE
  lshift ⟨.EUnop .Oderef (offsetptr base ofs), uchar⟩ shift

def load2 (base : exp) (ofs shiftLE shiftBE : Nat) : exp :=
  let shift := if Machine.config.bigendian then shiftBE else shiftLE
  lshift ⟨.EUnop .Oderef (ecast ushortptr (offsetptr base ofs)), ushort⟩ shift

def load4 (base : exp) (ofs : Nat) : exp :=
  ⟨.EUnop .Oderef (ecast uintptr (offsetptr base ofs)), uint⟩

private def load8 (base : exp) (ofs : Nat) : exp :=
  ⟨.EUnop .Oderef (ecast ulonglongptr (offsetptr base ofs)), ulonglong⟩

private def lshiftLL (a : exp) (nbytes : Nat) : exp :=
  let a := ecast ulonglong a
  if nbytes == 0 then a
  else ⟨.EBinop .Oshl a (intconst (Int.ofNat (nbytes * 8)) .IInt) ulonglong, ulonglong⟩

private def or2LL (a b : exp) : exp :=
  ⟨.EBinop .Oor a b uint, ulonglong⟩

def loadWord (base : exp) (ofs size alignment : Nat) : exp :=
  match size with
  | 0 => intconst 0 .IInt
  | 1 => load1 base ofs 0 3
  | 2 =>
      if alignment ≥ 2 || Machine.config.supports_unaligned_accesses then load2 base ofs 0 2
      else or2 (load1 base ofs 0 3) (load1 base (ofs + 1) 1 2)
  | 3 =>
      if alignment ≥ 2 || Machine.config.supports_unaligned_accesses then
        or2 (load2 base ofs 0 2) (load1 base (ofs + 2) 2 1)
      else
        or3 (load1 base ofs 0 3) (load1 base (ofs + 1) 1 2)
          (load1 base (ofs + 2) 2 1)
  | 4 =>
      if alignment ≥ 4 || Machine.config.supports_unaligned_accesses then load4 base ofs
      else if alignment ≥ 2 then or2 (load2 base ofs 0 2) (load2 base (ofs + 2) 2 0)
      else
        or4 (load1 base ofs 0 3) (load1 base (ofs + 1) 1 2)
          (load1 base (ofs + 2) 2 1) (load1 base (ofs + 3) 3 0)
  | _ => intconst 0 .IInt

def loadWordsFuel : Nat → exp → Nat → Nat → Nat → List exp
  | 0, _, _, _, _ => []
  | fuel + 1, base, ofs, size, alignment =>
      if ofs ≥ size then []
      else if ofs + 4 ≥ size then [loadWord base ofs (size - ofs) alignment]
      else loadWord base ofs 4 alignment :: loadWordsFuel fuel base (ofs + 4) size alignment

def loadWords (base : exp) (ofs size alignment : Nat) : List exp :=
  -- One load per group of up to four bytes, matching classifyParam.
  -- A fixed 256-word budget truncated split arguments larger than 1024 bytes.
  loadWordsFuel ((size - ofs + 3) / 4) base ofs size alignment

private def loadResult (base : exp) (size alignment : Nat) : exp :=
  if size ≤ 4 then loadWord base 0 size alignment
  else if size == 8 && (alignment ≥ 8 || Machine.config.supports_unaligned_accesses) then load8 base 0
  else
    let (shift1, shift2) := if Machine.config.bigendian then (4, 0) else (0, 4)
    or2LL (lshiftLL (loadWord base 0 4 alignment) shift1)
      (lshiftLL (loadWord base 4 (size - 4) alignment) shift2)

/-! ## Type rewriting -/

mutual

  private def transfTypeFuel : Nat → Config → Env.t → typ → M typ
    | 0, _, _, ty => pure ty
    | fuel + 1, cfg, env, ty =>
        match unroll env ty with
        | .TFun ret none vararg attrs => do
            let ret' ← transfTypeFuel fuel cfg env ret
            pure (match classifyReturn cfg env ret with
              | .scalar => .TFun ret' none vararg attrs
              | .ref => .TFun (.TVoid []) none vararg (add_attributes attrs attrStructret)
              | .value result _ _ => .TFun result none vararg attrs)
        | .TFun ret (some args) vararg attrs => do
            let args' ← transfFunArgsFuel fuel cfg env args
            let ret' ← transfTypeFuel fuel cfg env ret
            match classifyReturn cfg env ret with
            | .scalar => pure (.TFun ret' (some args') vararg attrs)
            | .ref => do
                -- Keep both consecutive `Env.fresh_ident "_res"` calls from
                -- the OCaml source.  The first result is discarded there,
                -- but the allocation remains observable in later stamps.
                let _ ← freshIdent "_res"
                let res ← freshIdent "_res"
                pure (.TFun (.TVoid []) (some ((res, .TPtr ret' [] ) :: args')) vararg
                  (add_attributes attrs attrStructret))
            | .value result _ _ => pure (.TFun result (some args') vararg attrs)
        | .TPtr inner attrs => do
            let inner' ← transfTypeFuel fuel cfg env inner
            if inner' == inner then pure ty
            else
              -- Preserve the second `transf_type env t1` performed by the
              -- OCaml source after its change test.  It is observable because
              -- transforming a function type can allocate a hidden result ID.
              pure (.TPtr (← transfTypeFuel fuel cfg env inner) attrs)
        | .TArray inner size attrs => do
            let inner' ← transfTypeFuel fuel cfg env inner
            if inner' == inner then pure ty
            else
              pure (.TArray (← transfTypeFuel fuel cfg env inner) size attrs)
        | _ => pure ty
  termination_by fuel => fuel

  private def transfFunArgsFuel : Nat → Config → Env.t → List (ident × typ) → M (List (ident × typ))
    | 0, _, _, args => pure args
    | fuel + 1, cfg, env, args =>
        match args with
        | [] => pure []
        | (id, ty) :: rest => do
            let ty' ← transfTypeFuel fuel cfg env ty
            let rest' ← transfFunArgsFuel fuel cfg env rest
            match classifyParam cfg env ty with
            | .unchanged => pure ((id, ty') :: rest')
            | .refCaller => pure ((id, .TPtr ty' []) :: rest')
            | .flattened count _ _ => do
                let ids ← listMapNM (fun _ => freshIdent id.name) 0 count
                pure (ids.map (fun x => (x, uint)) ++ rest')
  termination_by fuel => fuel

end

private def transfType (cfg : Config) (env : Env.t) (ty : typ) : M typ :=
  transfTypeFuel 256 cfg env ty

/-! ## Expression, initializer, and statement rewriting -/

private def translatesToExtendedLvalueFuel : Nat → exp → Bool
  | 0, _ => false
  | fuel + 1, e =>
      is_lvalue e || match e.edesc with
      | .ECall _ _ => true
      | .EBinop .Ocomma _ b _ => translatesToExtendedLvalueFuel fuel b
      | _ => false

private def translatesToExtendedLvalue (e : exp) : Bool :=
  translatesToExtendedLvalueFuel (exp_budget e) e

mutual

  private def transfExprFuel : Nat → Config → Env.t → context → exp → M exp
    | 0, _, _, _, e => pure e
    | fuel + 1, cfg, env, ctx, e => do
        let newTy ← transfTypeFuel fuel cfg env e.etyp
        match e.edesc with
        | .EConst c => pure ⟨.EConst c, newTy⟩
        | .ESizeof ty => pure ⟨.ESizeof (← transfTypeFuel fuel cfg env ty), newTy⟩
        | .EAlignof ty => pure ⟨.EAlignof (← transfTypeFuel fuel cfg env ty), newTy⟩
        | .EVar id => pure ⟨.EVar id, newTy⟩
        | .EUnop op e1 => pure ⟨.EUnop op (← transfExprFuel fuel cfg env .Val e1), newTy⟩
        | .EBinop .Oassign lhs ⟨.ECall fn args, callTy⟩ _ =>
            transfCallFuel fuel cfg env ctx (some (← transfExprFuel fuel cfg env .Val lhs)) fn args callTy
        | .EBinop .Ocomma e1 e2 _ =>
            -- Constructor/function arguments in the OCaml pass are evaluated
            -- right-to-left.  The order matters here because recursive calls
            -- allocate fresh identifiers and temporaries.
            let e2' ← transfExprFuel fuel cfg env ctx e2
            let e1' ← transfExprFuel fuel cfg env .Effects e1
            pure (ecomma e1' e2')
        | .EBinop op e1 e2 opTy => do
            let opTy' ← transfTypeFuel fuel cfg env opTy
            let e2' ← transfExprFuel fuel cfg env .Val e2
            let e1' ← transfExprFuel fuel cfg env .Val e1
            pure ⟨.EBinop op e1' e2' opTy', newTy⟩
        | .EConditional c e1 e2 => do
            let e2' ← transfExprFuel fuel cfg env ctx e2
            let e1' ← transfExprFuel fuel cfg env ctx e1
            let c' ← transfExprFuel fuel cfg env .Val c
            pure ⟨.EConditional c' e1' e2', newTy⟩
        | .ECast ty e1 => do
            let e1' ← transfExprFuel fuel cfg env .Val e1
            let ty' ← transfTypeFuel fuel cfg env ty
            pure ⟨.ECast ty' e1', newTy⟩
        | .ECompound ty init => do
            let init' ← transfInitFuel fuel cfg env init
            let ty' ← transfTypeFuel fuel cfg env ty
            pure ⟨.ECompound ty' init', newTy⟩
        | .ECall fn args => transfCallFuel fuel cfg env ctx none fn args e.etyp
  termination_by fuel => fuel

  private def transfCallFuel : Nat → Config → Env.t → context → Option exp → exp →
      List exp → typ → M exp
    | 0, _, _, _, _, _, _, ty => pure ⟨.EConst (.CInt 0 .IInt ""), ty⟩
    | fuel + 1, cfg, env, ctx, optLhs, fn, args, ty => do
        let ty' ← transfTypeFuel fuel cfg env ty
        let fn' ← transfExprFuel fuel cfg env .Val fn
        let optAssign (e : exp) := match optLhs with | none => e | some lhs => eassign lhs e
        let special := match fn.edesc with
          | .EVar id => id.name == "__builtin_va_arg" || id.name == "__builtin_annot" ||
              id.name == "__builtin_annot_intval" || id.name == "__builtin_ais_annot"
          | _ => false
        if special then
          let args' ← args.mapM (transfExprFuel fuel cfg env .Val)
          pure (optAssign ⟨.ECall fn args', ty⟩)
        else
          let (assignments, args') ← transfArgumentsFuel fuel cfg env args
          let call ← match classifyReturn cfg env ty with
            | .scalar => pure (optAssign ⟨.ECall fn' args', ty'⟩)
            | .ref =>
                match ctx, optLhs with
                | .Effects, none => do
                    let tmp ← newTemp ty "_res"
                    pure ⟨.ECall fn' (eaddrof tmp :: args'), .TVoid []⟩
                | .Val, none => do
                    let tmp ← newTemp ty "_res"
                    pure (ecomma ⟨.ECall fn' (eaddrof tmp :: args'), .TVoid []⟩ tmp)
                | _, some lhs => do
                    let tmp ← newTemp ty "_res"
                    pure (ecomma ⟨.ECall fn' (eaddrof tmp :: args'), .TVoid []⟩
                      (eassign lhs tmp))
            | .value result _ _ =>
                let ecall : exp := ⟨.ECall fn' args', result⟩
                match ctx, optLhs with
                | .Effects, none => pure ecall
                | _, _ => do
                    let tmp ← newTemp result "_res"
                    pure (optAssign (ecomma (eassign tmp ecall) (ereinterpret ty' tmp)))
          pure (ecommalist assignments call)
  termination_by fuel => fuel

  private def transfArgumentsFuel : Nat → Config → Env.t → List exp → M (List exp × List exp)
    | 0, _, _, args => pure ([], args)
    | fuel + 1, cfg, env, args =>
        match args with
        | [] => pure ([], [])
        | arg :: rest => do
            let (assignments, args') ← transfArgumentsFuel fuel cfg env rest
            match classifyParam cfg env arg.etyp with
            | .unchanged => do
                let arg' ← transfExprFuel fuel cfg env .Val arg
                pure (assignments, arg' :: args')
            | .refCaller => do
                let ty' ← transfTypeFuel fuel cfg env arg.etyp
                let tmp ← newTemp ty' "_arg"
                let assignment ← transfAssignFuel fuel cfg env tmp arg
                pure (assignment :: assignments, eaddrof tmp :: args')
            | .flattened count size alignment => do
                let ty' ← transfTypeFuel fuel cfg env arg.etyp
                if translatesToExtendedLvalue arg then do
                  let tmp ← newTemp ucharptr "_arg"
                  let arg' ← transfExprFuel fuel cfg env .Val arg
                  let first := eassign tmp (ecast ucharptr (eaddrof arg'))
                  pure (first :: assignments, loadWords tmp 0 size alignment ++ args')
                else do
                  let tmp ← newTemp (tyBuffer count) "_arg"
                  let assignment ← transfAssignFuel fuel cfg env (ereinterpret ty' tmp) arg
                  pure (assignment :: assignments,
                    listMapN (ebufferIndex tmp) 0 count ++ args')
  termination_by fuel => fuel

  private def transfAssignFuel : Nat → Config → Env.t → exp → exp → M exp
    | 0, _, _, lhs, _ => pure lhs
    | fuel + 1, cfg, env, lhs, e =>
        match e.edesc with
        | .ECall fn args => transfCallFuel fuel cfg env .Effects (some lhs) fn args e.etyp
        | _ => do
            let e' ← transfExprFuel fuel cfg env .Val e
            pure (eassign lhs e')
  termination_by fuel => fuel

  private def transfDeclFuel : Nat → Config → Env.t → location → decl → M decl
    | 0, _, _, _, d => pure d
    | fuel + 1, cfg, env, _, d => do
        let init' ← match d.init with
          | none => pure none
          | some i => some <$> transfInitFuel fuel cfg env i
        -- The initializer is the rightmost effectful component of the OCaml
        -- declaration tuple, so it is transformed before the declared type.
        let ty' ← transfTypeFuel fuel cfg env d.ty
        pure (.mk d.sto d.id ty' init')
  private def transfInitFuel : Nat → Config → Env.t → init → M init
    | 0, _, _, i => pure i
    | fuel + 1, cfg, env, i => do
        match i with
        | .Init_single e =>
            let e' ← transfExprFuel fuel cfg env .Val e
            pure (.Init_single e')
        | .Init_array il =>
            let il' ← il.mapM (transfInitFuel fuel cfg env)
            pure (.Init_array il')
        | .Init_struct id fields =>
            let fields' ← fields.mapM fun (f, i) => do
              let i' ← transfInitFuel fuel cfg env i
              pure (f, i')
            pure (.Init_struct id fields')
        | .Init_union id f i =>
            let i' ← transfInitFuel fuel cfg env i
            pure (.Init_union id f i')
  termination_by fuel => fuel

  private def transfStmtFuel : Nat → Config → Env.t → Option exp → stmt → M stmt
    | 0, _, _, _, s => pure s
    | fuel + 1, cfg, env, optRes, s => do
        match s.sdesc with
        | .Sskip | .Sbreak | .Scontinue | .Sgoto _ => pure s
        | .Sdo e =>
            let e' ← transfExprFuel fuel cfg env .Effects e
            pure ⟨.Sdo e', s.sloc⟩
        | .Sseq a b =>
            let b' ← transfStmtFuel fuel cfg env optRes b
            let a' ← transfStmtFuel fuel cfg env optRes a
            pure ⟨.Sseq a' b', s.sloc⟩
        | .Sif e a b =>
            let b' ← transfStmtFuel fuel cfg env optRes b
            let a' ← transfStmtFuel fuel cfg env optRes a
            let e' ← transfExprFuel fuel cfg env .Val e
            pure ⟨.Sif e' a' b', s.sloc⟩
        | .Swhile e body =>
            let body' ← transfStmtFuel fuel cfg env optRes body
            let e' ← transfExprFuel fuel cfg env .Val e
            pure ⟨.Swhile e' body', s.sloc⟩
        | .Sdowhile body e =>
            let e' ← transfExprFuel fuel cfg env .Val e
            let body' ← transfStmtFuel fuel cfg env optRes body
            pure ⟨.Sdowhile body' e', s.sloc⟩
        | .Sfor init e next body =>
            let body' ← transfStmtFuel fuel cfg env optRes body
            let next' ← transfStmtFuel fuel cfg env optRes next
            let e' ← transfExprFuel fuel cfg env .Val e
            let init' ← transfStmtFuel fuel cfg env optRes init
            pure ⟨.Sfor init' e' next' body', s.sloc⟩
        | .Sswitch e body =>
            let body' ← transfStmtFuel fuel cfg env optRes body
            let e' ← transfExprFuel fuel cfg env .Val e
            pure ⟨.Sswitch e' body', s.sloc⟩
        | .Slabeled label body =>
            let body' ← transfStmtFuel fuel cfg env optRes body
            pure ⟨.Slabeled label body', s.sloc⟩
        | .Sreturn none => pure s
        | .Sreturn (some e) => do
            let e' ← transfExprFuel fuel cfg env .Val e
            match classifyReturn cfg env e'.etyp, optRes with
            | .scalar, none => pure ⟨.Sreturn (some e'), s.sloc⟩
            | .ref, some dst =>
                pure (sseq s.sloc (sassign s.sloc dst e') ⟨.Sreturn none, s.sloc⟩)
            | .value ty size alignment, none =>
                if translatesToExtendedLvalue e then do
                  let tmp ← newTemp ucharptr "_res"
                  pure (sseq s.sloc
                    (sassign s.sloc tmp (ecast ucharptr (eaddrof e')))
                    ⟨.Sreturn (some (loadResult tmp size alignment)), s.sloc⟩)
                else do
                  let dst ← newTemp ty "_res"
                  pure (sseq s.sloc
                    (sassign s.sloc (ereinterpret e'.etyp dst) e')
                    ⟨.Sreturn (some dst), s.sloc⟩)
            | _, _ => pure s
        | .Sblock statements =>
            let statements' ← statements.mapM (transfStmtFuel fuel cfg env optRes)
            pure ⟨.Sblock statements', s.sloc⟩
        | .Sdecl d =>
            let d' ← transfDeclFuel fuel cfg env s.sloc d
            pure ⟨.Sdecl d', s.sloc⟩
        | .Sasm attrs template outputs inputs clobbers =>
            let transformOperand (op : asm_operand) : M asm_operand := do
              let e' ← transfExprFuel fuel cfg env .Val op.2.2
              pure (op.1, op.2.1, e')
            let inputs' ← inputs.mapM transformOperand
            let outputs' ← outputs.mapM transformOperand
            pure ⟨.Sasm attrs template outputs' inputs' clobbers, s.sloc⟩
  termination_by fuel => fuel

end

private def transfExpr (cfg : Config) (env : Env.t) (ctx : context) (e : exp) : M exp :=
  transfExprFuel (exp_budget e) cfg env ctx e

private def transfInit (cfg : Config) (env : Env.t) (i : init) : M init :=
  transfInitFuel (init_budget i) cfg env i

private def transfDecl (cfg : Config) (env : Env.t) (loc : location) (d : decl) : M decl :=
  transfDeclFuel (decl_budget d) cfg env loc d

private def transfFunBody (cfg : Config) (env : Env.t) (body : stmt)
    (optRes : Option exp) : M stmt :=
  transfStmtFuel (stmt_budget body) cfg env optRes body

/-! ## Parameters and functions -/

private def transfFunParamsFuel : Nat → Config → Env.t → location →
    List (ident × typ) → M (List (ident × typ) × stmt × Cutil.IdentMap exp)
  | 0, _, _, _, params => pure (params, sskip, IdentMap.empty)
  | fuel + 1, cfg, env, loc, params =>
      match params with
      | [] => pure ([], sskip, IdentMap.empty)
      | (id, ty) :: rest => do
          let ty' ← transfTypeFuel fuel cfg env ty
          let (rest', actions, subst) ← transfFunParamsFuel fuel cfg env loc rest
          match classifyParam cfg env ty with
          | .unchanged => pure ((id, ty') :: rest', actions, subst)
          | .refCaller =>
              let px : exp := ⟨.EVar id, .TPtr ty' []⟩
              let deref : exp := ⟨.EUnop .Oderef px, ty'⟩
              pure ((id, .TPtr ty' []) :: rest', actions, IdentMap.add id deref subst)
          | .flattened count _ _ => do
              let buffer ← newTemp (tyBuffer count) id.name
              let ids ← listMapNM (fun _ => freshIdent id.name) 0 count
              let expressions := listMapN (ebufferIndex buffer) 0 count
              let assignments := List.zipWith
                (fun e part => sassign loc e ⟨.EVar part, uint⟩) expressions ids
              let actions' := assignments.foldr (fun a k => sseq loc a k) actions
              pure (ids.map (fun x => (x, uint)) ++ rest', actions',
                IdentMap.add id (ereinterpret ty' buffer) subst)
  termination_by fuel => fuel

private def transfFundef (cfg : Config) (env : Env.t) (loc : location) (f : fundef) : M fundef := do
  resetTemps
  let ret ← transfType cfg env f.fd_ret
  let (params, actions, subst) ← transfFunParamsFuel (budget_of_nodes f.fd_params.length) cfg env f.fd_body.sloc f.fd_params
  let locals ← f.fd_locals.mapM (fun d => transfDecl cfg env loc (subst_decl subst d))
  let (attr1, ret1, params1, body1) ← match classifyReturn cfg env f.fd_ret with
    | .scalar => pure (f.fd_attrib, ret, params,
        ← transfFunBody cfg env (subst_stmt subst f.fd_body) none)
    | .ref => do
        let vres ← freshIdent "_res"
        let tres := .TPtr ret []
        let eres : exp := ⟨.EVar vres, tres⟩
        let dst : exp := ⟨.EUnop .Oderef eres, ret⟩
        let body ← transfFunBody cfg env (subst_stmt subst f.fd_body) (some dst)
        pure (add_attributes f.fd_attrib attrStructret, .TVoid [], (vres, tres) :: params, body)
    | .value result _ _ =>
        pure (f.fd_attrib, result, params,
          ← transfFunBody cfg env (subst_stmt subst f.fd_body) none)
  let temps ← getTemps
  pure { f with fd_attrib := attr1, fd_ret := ret1, fd_params := params1, fd_locals := locals ++ temps, fd_body := sseq f.fd_body.sloc actions body1 }

/-! ## Program traversal -/

private def transfComposite (cfg : Config) (env : Env.t) (fields : List field) : M (List field) :=
  fields.mapM fun f => do
    pure { f with fld_typ := ← transfType cfg env f.fld_typ }

private def transfGlobFuel : Nat → Config → Env.t → List globdecl → List globdecl → M program
  | 0, _, _, _, acc => pure acc.reverse
  | _fuel + 1, _, _, [], acc => pure acc.reverse
  | fuel + 1, cfg, env, g :: rest, acc => match g.gdesc with
      | .Gdecl d => do
          let d' ← transfDecl cfg env g.gloc d
          transfGlobFuel fuel cfg (Env.add_ident env d.id d.sto d.ty) rest
            ({ g with gdesc := .Gdecl d' } :: acc)
      | .Gfundef f => do
          let f' ← transfFundef cfg env g.gloc f
          transfGlobFuel fuel cfg
            (Env.add_ident env f.fd_name f.fd_storage (fundef_typ f)) rest
            ({ g with gdesc := .Gfundef f' } :: acc)
      | .Gcompositedecl su id attrs =>
          transfGlobFuel fuel cfg
            (Env.add_composite env id (composite_info_decl su attrs)) rest (g :: acc)
      | .Gcompositedef su id attrs fields => do
          let fields' ← transfComposite cfg env fields
          transfGlobFuel fuel cfg
            (Env.add_composite env id (composite_info_def env su attrs fields)) rest
            ({ g with gdesc := .Gcompositedef su id attrs fields' } :: acc)
      | .Gtypedef id ty => do
          let ty' ← transfType cfg env ty
          transfGlobFuel fuel cfg (Env.add_typedef env id ty) rest
            ({ g with gdesc := .Gtypedef id ty' } :: acc)
      | .Genumdef _ _ _ | .Gpragma _ => transfGlobFuel fuel cfg env rest (g :: acc)
  termination_by fuel => fuel

private def initialState (cfg : Config) : PassState :=
  { config := cfg, gensym := cfg.initialGensym }

def programWithConfig (cfg : Config) (p : program) : program :=
  let (out, _) := (transfGlobFuel (p.length + 1) cfg cfg.initial p []) (initialState cfg)
  out

def program (p : program) : program :=
  programWithConfig {} p

/-! ## Focused state-order parity checks -/

private def testIdent (name : String) (stamp : Nat) : ident :=
  { name := name, stamp := stamp }

private def testField : field :=
  { fld_name := "word", fld_typ := uint, fld_bitfield := none, fld_anonymous := false }

private def testComposite (id : ident) : globdecl :=
  { gdesc := .Gcompositedef .Struct id [] [testField], gloc := ("order.c", 1) }

private def testStructCall (structId functionId : ident) : exp :=
  let structTy : typ := .TStruct structId []
  let functionTy : typ := .TFun structTy (some []) false []
  ⟨.ECall ⟨.EVar functionId, functionTy⟩ [], structTy⟩

private def stateOrderProgram : LCC.C.program :=
  let structA := testIdent "A" 100
  let structB := testIdent "B" 101
  let structC := testIdent "C" 102
  let callA := testStructCall structA (testIdent "makeA" 110)
  let callB := testStructCall structB (testIdent "makeB" 111)
  let callC := testStructCall structC (testIdent "makeC" 112)
  let comma := ecomma callA callB
  let loc : location := ("order.c", 2)
  let body : stmt := ⟨.Sseq ⟨.Sdo comma, loc⟩ ⟨.Sdo callC, loc⟩, loc⟩
  [ testComposite structA
  , testComposite structB
  , testComposite structC
  , { gdesc := .Gfundef
        { fd_storage := .Storage_default
          fd_inline := false
          fd_name := testIdent "order" 120
          fd_attrib := []
          fd_ret := .TVoid []
          fd_params := []
          fd_vararg := false
          fd_locals := []
          fd_body := body }
      gloc := loc } ]

private def generatedTempStructs : List ident :=
  let cfg : Config := { initialGensym := { next := 1000 } }
  match (programWithConfig cfg stateOrderProgram).getLast? with
  | some { gdesc := .Gfundef f, .. } =>
      f.fd_locals.filterMap fun d => match d.ty with
        | .TStruct id _ => some id
        | _ => none
  | _ => []

-- `transf_stmt` visits the right statement first, and `ecomma` transforms its
-- right operand first.  `get_temps` therefore exposes C, B, A in that order.
#guard generatedTempStructs =
  [testIdent "C" 102, testIdent "B" 101, testIdent "A" 100]

private def flattenedParamStamps : List Nat :=
  let structId := testIdent "Pair" 200
  let paramId := testIdent "pair" 201
  let functionId := testIdent "takePair" 202
  let pairTy : typ := .TStruct structId []
  let functionTy : typ := .TFun (.TVoid []) (some [(paramId, pairTy)]) false []
  let p : LCC.C.program :=
    [ { gdesc := .Gcompositedef .Struct structId []
          [{ testField with fld_name := "first" }, { testField with fld_name := "second" }]
        gloc := ("order.c", 3) }
    , { gdesc := .Gdecl (.mk .Storage_extern functionId functionTy none)
        gloc := ("order.c", 4) } ]
  let cfg : Config :=
    { initialGensym := { next := 2000 }, structPassingStyle := .SP_split_args }
  match (programWithConfig cfg p).getLast? with
  | some { gdesc := .Gdecl d, .. } =>
      match d.ty with
      | .TFun _ (some params) _ _ => params.map (fun (id, _) => id.stamp)
      | _ => []
  | _ => []

-- `list_map_n` builds its tail before invoking `fresh_ident` for its head.
#guard flattenedParamStamps = [2002, 2001]

private def pointerResultStamp : Option Nat :=
  let structId := testIdent "Result" 300
  let env := Env.add_composite Env.empty structId
    (composite_info_def Env.empty .Struct [] [testField])
  let functionTy : typ := .TFun (.TStruct structId []) (some []) false []
  let cfg : Config := {}
  let (ty, _) := (transfType cfg env (.TPtr functionTy [])) (initialState cfg)
  match ty with
  | .TPtr (.TFun _ (some ((id, _) :: _)) _ _) _ => some id.stamp
  | _ => none

-- Each function-type rewrite performs the source's two `_res` allocations,
-- and the pointer branch rewrites its changed inner type a second time.
#guard pointerResultStamp = some 4

end LCC.Cparser.StructPassing
