/- 
  LCC — Lean C Compiler
  Pure/state-threaded port of cparser/Transform.ml.

  CompCert's OCaml module records fresh temporaries in mutable refs and uses
  exceptions for impossible operator cases.  Lean makes the temporary store
  an explicit StateM and returns Option for operator mappings.  The generic
  statement/program walkers preserve source order and source locations.
-/
import LCC.Cparser.C
import LCC.Cparser.Env
import LCC.Cparser.Cutil

namespace LCC.Cparser.Transform

open LCC.C
open LCC.Cparser
open LCC.Cparser.Cutil

/-! ## Fresh temporary state -/

structure TempState where
  gensym : Env.Gensym := {}
  temporaries : List decl := []
deriving Repr, Inhabited

abbrev TempM (α : Type) := StateM TempState α

def initialState : TempState := {}

def runTempM (action : TempM α) (state : TempState := initialState) : α × TempState :=
  action state

def reset_temps : TempM Unit :=
  modify fun state => { state with temporaries := [] }

def get_temps : TempM (List decl) :=
  modifyGet fun state =>
    (state.temporaries.reverse, { state with temporaries := [] })

private def freshIdent (name : String) : TempM ident :=
  modifyGet fun state =>
    let (id, gensym) := state.gensym.fresh name
    (id, { state with gensym := gensym })

def new_temp_var (ty : typ) (name : String := "t") : TempM ident := do
  let id ← freshIdent name
  modify fun state =>
    { state with temporaries := .mk .Storage_default id ty none :: state.temporaries }
  return id

def new_temp (ty : typ) (name : String := "t") : TempM exp := do
  let id ← new_temp_var ty name
  return ⟨.EVar id, ty⟩

private def attributesToRemoveFromTemp : attributes :=
  add_attributes [.AConst] [.AVolatile]

def mk_temp (env : Env.t) (ty : typ) : TempM exp :=
  new_temp (remove_attributes_type env attributesToRemoveFromTemp ty)

/-! ## L-value binding and operator tables -/

private def invariantLvalueFuel : Nat → exp → Bool
  | 0, _ => false
  | fuel + 1, ⟨.EVar _, _⟩ => true
  | fuel + 1, ⟨.EUnop (.Odot _) base, _⟩ => invariantLvalueFuel fuel base
  | _, _ => false

def invariant_lvalue (env : Env.t) (e : exp) : Bool :=
  invariantLvalueFuel (exp_budget e) e

def bind_lvalue (env : Env.t) (e : exp) (fn : exp → TempM exp) : TempM exp := do
  if invariant_lvalue env e then
    fn e
  else
    let tmp ← new_temp (.TPtr e.etyp [])
    let bound := ⟨.EUnop .Oderef tmp, e.etyp⟩
    let body ← fn bound
    return ecomma (eassign tmp (eaddrof e)) body

inductive context : Type where
  | Val
  | Effects
deriving Repr, DecidableEq, Inhabited

def op_for_assignop : binary_operator → Option binary_operator
  | .Oadd_assign => some .Oadd
  | .Osub_assign => some .Osub
  | .Omul_assign => some .Omul
  | .Odiv_assign => some .Odiv
  | .Omod_assign => some .Omod
  | .Oand_assign => some .Oand
  | .Oor_assign => some .Oor
  | .Oxor_assign => some .Oxor
  | .Oshl_assign => some .Oshl
  | .Oshr_assign => some .Oshr
  | _ => none

def op_for_incr_decr : unary_operator → Option binary_operator
  | .Opreincr | .Opostincr => some .Oadd
  | .Opredecr | .Opostdecr => some .Osub
  | _ => none

def assignop_for_incr_decr : unary_operator → Option binary_operator
  | .Opreincr => some .Oadd_assign
  | .Opredecr => some .Osub_assign
  | _ => none

def expand_assign (write : exp → exp → exp) (env : Env.t) (ctx : context)
    (l r : exp) : TempM exp := do
  match ctx with
  | .Effects => return write l r
  | .Val =>
      let tmp ← mk_temp env l.etyp
      return ecomma (eassign tmp r) (ecomma (write l tmp) tmp)

def expand_assignop (read : exp → exp) (write : exp → exp → exp)
    (env : Env.t) (ctx : context) (op : binary_operator)
    (l r : exp) (ty : typ) : TempM (Option exp) := do
  let some arithmeticOp := op_for_assignop op
    | return none
  let result ← bind_lvalue env l fun bound => do
    let result : exp := ⟨.EBinop arithmeticOp (read bound) r ty, ty⟩
    match ctx with
    | .Effects => return write bound result
    | .Val =>
        let tmp ← mk_temp env bound.etyp
        return ecomma (eassign tmp result) (ecomma (write bound tmp) tmp)
  return some result

def expand_preincrdecr (read : exp → exp) (write : exp → exp → exp)
    (env : Env.t) (ctx : context) (op : unary_operator) (l : exp) : TempM (Option exp) := do
  let some assignOp := assignop_for_incr_decr op
    | return none
  return ← expand_assignop read write env ctx assignOp l (intconst 1 .IInt)
    (unary_conversion env l.etyp)

def expand_postincrdecr (read : exp → exp) (write : exp → exp → exp)
    (env : Env.t) (ctx : context) (op : unary_operator) (l : exp) : TempM (Option exp) := do
  let some arithmeticOp := op_for_incr_decr op
    | return none
  let result ← bind_lvalue env l fun bound => do
    let ty := unary_conversion env bound.etyp
    match ctx with
    | .Effects =>
        let newValue : exp := ⟨.EBinop arithmeticOp (read bound) (intconst 1 .IInt) ty, ty⟩
        return write bound newValue
    | .Val =>
        let tmp ← mk_temp env bound.etyp
        let newValue : exp := ⟨.EBinop arithmeticOp tmp (intconst 1 .IInt) ty, ty⟩
        return ecomma (eassign tmp (read bound)) (ecomma (write bound newValue) tmp)
  return some result

/-! ## Generic statement traversal -/

private def stmtFuel : Nat → (location → Env.t → context → exp → TempM exp) →
    (Env.t → decl → TempM decl) → Env.t → stmt → TempM stmt
  | 0, _, _, _, s => return s
  | fuel + 1, expr, declTransform, env, s =>
      match s with
      | ⟨.Sskip, loc⟩ => return ⟨.Sskip, loc⟩
      | ⟨.Sdo e, loc⟩ => return ⟨.Sdo (← expr loc env .Effects e), loc⟩
      -- OCaml evaluates the arguments of a constructor from right to left,
      -- so the last part of a statement is transformed first. The order
      -- decides the numbers of the temporaries (`List.map`, for blocks and
      -- the operands of `asm`, goes from left to right).
      | ⟨.Sseq a b, loc⟩ => do
          let b ← stmtFuel fuel expr declTransform env b
          let a ← stmtFuel fuel expr declTransform env a
          return ⟨.Sseq a b, loc⟩
      | ⟨.Sif e a b, loc⟩ => do
          let b ← stmtFuel fuel expr declTransform env b
          let a ← stmtFuel fuel expr declTransform env a
          let e ← expr loc env .Val e
          return ⟨.Sif e a b, loc⟩
      | ⟨.Swhile e body, loc⟩ => do
          let body ← stmtFuel fuel expr declTransform env body
          let e ← expr loc env .Val e
          return ⟨.Swhile e body, loc⟩
      | ⟨.Sdowhile body e, loc⟩ => do
          let e ← expr loc env .Val e
          let body ← stmtFuel fuel expr declTransform env body
          return ⟨.Sdowhile body e, loc⟩
      | ⟨.Sfor init e next body, loc⟩ => do
          let body ← stmtFuel fuel expr declTransform env body
          let next ← stmtFuel fuel expr declTransform env next
          let e ← expr loc env .Val e
          let init ← stmtFuel fuel expr declTransform env init
          return ⟨.Sfor init e next body, loc⟩
      | ⟨.Sbreak, loc⟩ => return ⟨.Sbreak, loc⟩
      | ⟨.Scontinue, loc⟩ => return ⟨.Scontinue, loc⟩
      | ⟨.Sswitch e body, loc⟩ => do
          let body ← stmtFuel fuel expr declTransform env body
          let e ← expr loc env .Val e
          return ⟨.Sswitch e body, loc⟩
      | ⟨.Slabeled label body, loc⟩ =>
          return ⟨.Slabeled label (← stmtFuel fuel expr declTransform env body), loc⟩
      | ⟨.Sgoto label, loc⟩ => return ⟨.Sgoto label, loc⟩
      | ⟨.Sreturn none, loc⟩ => return ⟨.Sreturn none, loc⟩
      | ⟨.Sreturn (some e), loc⟩ =>
          return ⟨.Sreturn (some (← expr loc env .Val e)), loc⟩
      | ⟨.Sblock statements, loc⟩ =>
          return ⟨.Sblock (← statements.mapM (stmtFuel fuel expr declTransform env)), loc⟩
      | ⟨.Sdecl d, loc⟩ =>
          return ⟨.Sdecl (← declTransform env d), loc⟩
      | ⟨.Sasm attrs template outputs inputs clobbers, loc⟩ => do
          let transformOperand (operand : asm_operand) : TempM asm_operand := do
            return (operand.1, operand.2.1, ← expr loc env .Val operand.2.2)
          let inputs ← inputs.mapM transformOperand
          let outputs ← outputs.mapM transformOperand
          return ⟨.Sasm attrs template outputs inputs clobbers, loc⟩

def stmt (expr : location → Env.t → context → exp → TempM exp)
    (declTransform : Env.t → decl → TempM decl)
    (env : Env.t) (s : LCC.C.stmt) : TempM LCC.C.stmt :=
  stmtFuel (stmt_budget s) expr declTransform env s

def stmt_identity (expr : location → Env.t → context → exp → TempM exp)
    (env : Env.t) (s : LCC.C.stmt) : TempM LCC.C.stmt :=
  stmt expr (fun _ d => return d) env s

/-! ## Function/program traversal -/

def fundef (transformStmt : Env.t → LCC.C.stmt → TempM LCC.C.stmt)
    (env : Env.t) (f : LCC.C.fundef) : TempM LCC.C.fundef := do
  reset_temps
  let body ← transformStmt env f.fd_body
  let temps ← get_temps
  return { f with fd_locals := f.fd_locals ++ temps, fd_body := body }

structure ProgramConfig where
  decl : Env.t → location → decl → decl
  fundef : Env.t → location → LCC.C.fundef → LCC.C.fundef
  composite : Env.t → location → struct_or_union → ident → attributes → List field →
    attributes × List field
  typedef : Env.t → location → ident → typ → typ
  enum : Env.t → location → ident → attributes → List enumerator →
    attributes × List enumerator
  pragma : Env.t → location → String → String

def defaultProgramConfig : ProgramConfig :=
  { decl := fun _ _ d => d
    fundef := fun _ _ f => f
    composite := fun _ _ _ _ attrs fields => (attrs, fields)
    typedef := fun _ _ _ t => t
    enum := fun _ _ _ attrs items => (attrs, items)
    pragma := fun _ _ s => s }

private def programFuel : ProgramConfig → Nat → Env.t → List globdecl →
    List globdecl → List globdecl
  | _, 0, _, _, acc => acc.reverse
  | config, fuel + 1, env, [], acc => acc.reverse
  | config, fuel + 1, env, g :: rest, acc =>
      let (desc, nextEnv) :=
        match g.gdesc with
        | .Gdecl d =>
            let d' := config.decl env g.gloc d
            (.Gdecl d', Env.add_ident env d.id d.sto d.ty)
        | .Gfundef f =>
            let f' := config.fundef env g.gloc f
            (.Gfundef f', Env.add_ident env f.fd_name f.fd_storage (fundef_typ f))
        | .Gcompositedecl su id attrs =>
            (.Gcompositedecl su id attrs,
              Env.add_composite env id (composite_info_decl su attrs))
        | .Gcompositedef su id attrs fields =>
            let (attrs', fields') := config.composite env g.gloc su id attrs fields
            (.Gcompositedef su id attrs' fields',
              Env.add_composite env id (composite_info_def env su attrs fields))
        | .Gtypedef id t =>
            let t' := config.typedef env g.gloc id t
            (.Gtypedef id t', Env.add_typedef env id t)
        | .Genumdef id attrs items =>
            let (attrs', items') := config.enum env g.gloc id attrs items
            (.Genumdef id attrs' items',
              Env.add_enum env id { ei_members := items, ei_attr := attrs })
        | .Gpragma text => (.Gpragma (config.pragma env g.gloc text), env)
      programFuel config fuel nextEnv rest ({ g with gdesc := desc } :: acc)

def program (config : ProgramConfig) (p : program) : program :=
  programFuel config (p.length + 1) Env.empty p []

end LCC.Cparser.Transform
