/-
  LCC — Lean C Compiler
  Pure/state-threaded port of cparser/Checks.ml.

  The OCaml implementation reports diagnostics through global state and uses
  the initial typing environment held by Env.Init.  This port makes both
  inputs explicit: warnings run in Diagnostics.Diag, and CheckConfig carries
  the initial Env.t, immutable custom-attribute registry, and branchless-
  codegen flag.  The checks themselves remain structural and preserve the
  source traversal order.
-/
import LCC.Cparser.C
import LCC.Cparser.Env
import LCC.Cparser.Cutil
import LCC.Cparser.Diagnostics

namespace LCC.Cparser.Checks

open LCC.C
open LCC.Cparser
open LCC.Cparser.Cutil
open LCC.Cparser.Diagnostics

/-! ## Shared sets and structural folds -/

abbrev IdentSet := List ident

private def idMem (id : ident) (s : IdentSet) : Bool :=
  s.any (fun x => x == id)

private def idAdd (id : ident) (s : IdentSet) : IdentSet :=
  if idMem id s then s else id :: s

private def idRemove (id : ident) (s : IdentSet) : IdentSet :=
  s.filter (fun x => x != id)

private def foldOverStmtLocFuel : Nat →
    (α → location → exp → α) →
    (α → location → decl → α) → α → stmt → α
  | 0, _, _, a, _ => a
  | fuel + 1, expr, decl, a, s =>
      match s.sdesc with
      | .Sskip | .Sbreak | .Scontinue | .Sgoto _ => a
      | .Slabeled _ s1 => foldOverStmtLocFuel fuel expr decl a s1
      | .Sreturn none => a
      | .Sreturn (some e) => expr a s.sloc e
      | .Sasm _ _ outputs inputs _ =>
          let a := outputs.foldl (fun a op => expr a s.sloc op.2.2) a
          inputs.foldl (fun a op => expr a s.sloc op.2.2) a
      | .Sdo e => expr a s.sloc e
      | .Sif e s1 s2 =>
          let a := expr a s.sloc e
          let a := foldOverStmtLocFuel fuel expr decl a s1
          foldOverStmtLocFuel fuel expr decl a s2
      | .Sseq s1 s2 =>
          let a := foldOverStmtLocFuel fuel expr decl a s1
          foldOverStmtLocFuel fuel expr decl a s2
      | .Sfor s1 e s2 s3 =>
          let a := foldOverStmtLocFuel fuel expr decl a s1
          let a := expr a s.sloc e
          let a := foldOverStmtLocFuel fuel expr decl a s2
          foldOverStmtLocFuel fuel expr decl a s3
      | .Swhile e s1 =>
          let a := expr a s.sloc e
          foldOverStmtLocFuel fuel expr decl a s1
      | .Sdowhile s1 e =>
          let a := foldOverStmtLocFuel fuel expr decl a s1
          expr a s.sloc e
      | .Sswitch e s1 =>
          let a := expr a s.sloc e
          foldOverStmtLocFuel fuel expr decl a s1
      | .Sblock sl =>
          sl.foldl (fun a s => foldOverStmtLocFuel fuel expr decl a s) a
      | .Sdecl d => decl a s.sloc d

def fold_over_stmt_loc (expr : α → location → exp → α)
    (decl : α → location → decl → α) (a : α) (s : stmt) : α :=
  foldOverStmtLocFuel (stmt_budget s) expr decl a s

def fold_over_stmt (expr : α → exp → α)
    (decl : α → location → decl → α) (a : α) (s : stmt) : α :=
  fold_over_stmt_loc (fun a _ e => expr a e) decl a s

private def foldOverInitFuel : Nat → (α → exp → α) → α → init → α
  | 0, _, a, _ => a
  | fuel + 1, expr, a, i =>
      match i with
      | .Init_single e => expr a e
      | .Init_array il => il.foldl (fun a i => foldOverInitFuel fuel expr a i) a
      | .Init_struct _ fields =>
          fields.foldl (fun a (_, i) => foldOverInitFuel fuel expr a i) a
      | .Init_union _ _ i => foldOverInitFuel fuel expr a i

def fold_over_init (expr : α → exp → α) (a : α) (i : init) : α :=
  foldOverInitFuel (init_budget i) expr a i

def fold_over_decl (expr : α → exp → α) (a : α) (_loc : location) (d : decl) : α :=
  match d.init with
  | some i => fold_over_init expr a i
  | none => a

def iter_over_stmt_loc (expr : location → exp → Unit)
    (decl : location → decl → Unit) (s : stmt) : Unit :=
  fold_over_stmt_loc (fun _ loc e => expr loc e)
    (fun _ loc d => decl loc d) () s

def iter_over_stmt (expr : exp → Unit)
    (decl : location → decl → Unit) (s : stmt) : Unit :=
  fold_over_stmt_loc (fun _ _ e => expr e)
    (fun _ loc d => decl loc d) () s

def iter_over_init (expr : exp → Unit) (i : init) : Unit :=
  fold_over_init (fun _ e => expr e) () i

private def iterStmtM : Nat →
    (location → exp → Diagnostics.Diag Unit) →
    (location → decl → Diagnostics.Diag Unit) →
    stmt → Diagnostics.Diag Unit
  | 0, _, _, _ => pure ()
  | fuel + 1, expr, decl, s =>
      match s.sdesc with
      | .Sskip | .Sbreak | .Scontinue | .Sgoto _ | .Sreturn none => pure ()
      | .Slabeled _ s1 => iterStmtM fuel expr decl s1
      | .Sreturn (some e) => expr s.sloc e
      | .Sdo e => expr s.sloc e
      | .Sif e s1 s2 => do
          expr s.sloc e
          iterStmtM fuel expr decl s1
          iterStmtM fuel expr decl s2
      | .Sseq s1 s2 => do
          iterStmtM fuel expr decl s1
          iterStmtM fuel expr decl s2
      | .Sfor s1 e s2 s3 => do
          iterStmtM fuel expr decl s1
          expr s.sloc e
          iterStmtM fuel expr decl s2
          iterStmtM fuel expr decl s3
      | .Swhile e s1 => do
          expr s.sloc e
          iterStmtM fuel expr decl s1
      | .Sdowhile s1 e => do
          iterStmtM fuel expr decl s1
          expr s.sloc e
      | .Sswitch e s1 => do
          expr s.sloc e
          iterStmtM fuel expr decl s1
      | .Sblock sl => do
          for s1 in sl do
            iterStmtM fuel expr decl s1
      | .Sdecl d => decl s.sloc d
      | .Sasm _ _ outputs inputs _ => do
          for op in outputs do
            expr s.sloc op.2.2
          for op in inputs do
            expr s.sloc op.2.2

private def iterInitM : Nat → (exp → Diagnostics.Diag Unit) →
    init → Diagnostics.Diag Unit
  | 0, _, _ => pure ()
  | fuel + 1, expr, i =>
      match i with
      | .Init_single e => expr e
      | .Init_array il => do
          for i in il do
            iterInitM fuel expr i
      | .Init_struct _ fields => do
          for (_, i) in fields do
            iterInitM fuel expr i
      | .Init_union _ _ i => iterInitM fuel expr i

/-! ## Program traversal -/

structure CheckConfig where
  /-- The environment corresponding to `Env.Init.initial ()` in OCaml. -/
  initialEnv : Env.t := Env.empty
  /-- Immutable counterpart of the custom attribute table initialized by
      upstream `Frontend.init`. -/
  attributeRegistry : attribute_registry := frontend_attribute_registry
  /-- OCaml `Clflags.option_Obranchless`. -/
  option_Obranchless : Bool := false
deriving Inhabited

private def traverseProgramFuel : Nat → Env.t → List globdecl →
    (Env.t → location → decl → Diagnostics.Diag Unit) →
    (Env.t → location → fundef → Diagnostics.Diag Unit) →
    (Env.t → location → struct_or_union → ident → attributes → Diagnostics.Diag Unit) →
    (Env.t → location → struct_or_union → ident → attributes → List field → Diagnostics.Diag Unit) →
    (Env.t → location → ident → typ → Diagnostics.Diag Unit) →
    (Env.t → location → ident → attributes → List enumerator → Diagnostics.Diag Unit) →
    (Env.t → location → String → Diagnostics.Diag Unit) →
    Diagnostics.Diag Unit
  | 0, _, _, _, _, _, _, _, _, _ => pure ()
  | fuel + 1, env, [], _, _, _, _, _, _, _ => pure ()
  | fuel + 1, env, g :: rest, onDecl, onFundef, onCompositeDecl,
      onCompositeDef, onTypedef, onEnum, onPragma => do
      let nextEnv ← match g.gdesc with
        | .Gdecl d => do
            onDecl env g.gloc d
            pure (Env.add_ident env d.id d.sto d.ty)
        | .Gfundef f => do
            onFundef env g.gloc f
            pure (Env.add_ident env f.fd_name f.fd_storage (fundef_typ f))
        | .Gcompositedecl su id attrs => do
            onCompositeDecl env g.gloc su id attrs
            pure (Env.add_composite env id (composite_info_decl su attrs))
        | .Gcompositedef su id attrs fields => do
            onCompositeDef env g.gloc su id attrs fields
            pure (Env.add_composite env id (composite_info_def env su attrs fields))
        | .Gtypedef id ty => do
            onTypedef env g.gloc id ty
            pure (Env.add_typedef env id ty)
        | .Genumdef id attrs members => do
            onEnum env g.gloc id attrs members
            pure (Env.add_enum env id { ei_members := members, ei_attr := attrs })
        | .Gpragma text => do
            onPragma env g.gloc text
            pure env
      traverseProgramFuel fuel nextEnv rest onDecl onFundef onCompositeDecl
        onCompositeDef onTypedef onEnum onPragma

private def traverseProgram (cfg : CheckConfig) (p : program)
    (onDecl : Env.t → location → decl → Diagnostics.Diag Unit)
    (onFundef : Env.t → location → fundef → Diagnostics.Diag Unit)
    (onCompositeDecl : Env.t → location → struct_or_union → ident → attributes → Diagnostics.Diag Unit)
    (onCompositeDef : Env.t → location → struct_or_union → ident → attributes → List field → Diagnostics.Diag Unit)
    (onTypedef : Env.t → location → ident → typ → Diagnostics.Diag Unit)
    (onEnum : Env.t → location → ident → attributes → List enumerator → Diagnostics.Diag Unit)
    (onPragma : Env.t → location → String → Diagnostics.Diag Unit) : Diagnostics.Diag Unit :=
  traverseProgramFuel (p.length + 1) cfg.initialEnv p onDecl onFundef
    onCompositeDecl onCompositeDef onTypedef onEnum onPragma

/-! ## Unknown attributes -/

private def unknownAttrs (registry : attribute_registry) (loc : location)
    (attrs : attributes) : Diagnostics.Diag Unit := do
  for attr in attrs do
    if class_of_attribute_in registry attr == .Attr_unknown then
      warning loc .Unknown_attribute
        s!"unknown attribute '{name_of_attribute attr}' ignored"

private def unknownAttrsTyp (registry : attribute_registry) (env : Env.t)
    (loc : location) (ty : typ) : Diagnostics.Diag Unit :=
  unknownAttrs registry loc (attributes_of_type env ty)

private def unknownAttrsDecl (registry : attribute_registry) (env : Env.t)
    (loc : location) (d : decl) : Diagnostics.Diag Unit :=
  unknownAttrsTyp registry env loc d.ty

private def unknownAttrsStmt (registry : attribute_registry) (env : Env.t)
    (s : stmt) : Diagnostics.Diag Unit :=
  iterStmtM (stmt_budget s)
    (fun loc e => unknownAttrsTyp registry env loc e.etyp)
    (fun loc d => unknownAttrsDecl registry env loc d) s

def unknown_attrs_program (p : program) (cfg : CheckConfig := {}) : Diagnostics.Diag Unit := do
  let registry := cfg.attributeRegistry
  let onDecl := fun (env : Env.t) (loc : location) (d : decl) =>
    unknownAttrsDecl registry env loc d
  let onFundef := fun (env : Env.t) (loc : location) (f : fundef) => do
    for (_, ty) in f.fd_params do
      unknownAttrsTyp registry env loc ty
    unknownAttrs registry loc f.fd_attrib
    unknownAttrsStmt registry env f.fd_body
    for d in f.fd_locals do
      unknownAttrsDecl registry env loc d
  let onCompositeDecl := fun (_env : Env.t) (loc : location)
      (_su : struct_or_union) (_id : ident) (attrs : attributes) =>
    unknownAttrs registry loc attrs
  let onCompositeDef := fun (env : Env.t) (loc : location)
      (_su : struct_or_union) (_id : ident) (attrs : attributes) (fields : List field) => do
    unknownAttrs registry loc attrs
    for fld in fields do
      unknownAttrsTyp registry env loc fld.fld_typ
  let onTypedef := fun (env : Env.t) (loc : location)
      (_id : ident) (ty : typ) => unknownAttrsTyp registry env loc ty
  let onEnum := fun (_env : Env.t) (loc : location)
      (_id : ident) (attrs : attributes) (_members : List enumerator) =>
    unknownAttrs registry loc attrs
  traverseProgram cfg p onDecl onFundef onCompositeDecl onCompositeDef
    onTypedef onEnum (fun _ _ _ => pure ())

private def unknownAttrsRegistryGuard : Option (Nat × List String) :=
  let registered : attribute' := .Attr "wave134_registered" []
  let unknown : attribute' := .Attr "wave134_unknown" []
  let registry :=
    declare_attribute frontend_attribute_registry "wave134_registered" .Attr_object
  let declaration : globdecl :=
    { gdesc := .Gdecl
        (.mk .Storage_default { name := "guard", stamp := 134 }
          (.TInt .IInt [registered, unknown]) none)
      gloc := ("checks-attributes.c", 7) }
  match Diagnostics.Diag.run
      (unknown_attrs_program [declaration] { attributeRegistry := registry }) with
  | .error _ => none
  | .ok (_, state) =>
      some (state.num_warnings, state.messages.toList.map (·.text))

-- A per-run declaration suppresses only its own unknown-attribute warning.
#guard unknownAttrsRegistryGuard ==
  some (1, ["unknown attribute 'wave134_unknown' ignored"])

/-! ## Unused variables and parameters -/

mutual
  private def varsUsedExprFuel : Nat → IdentSet → exp → IdentSet
    | 0, used, _ => used
    | fuel + 1, used, e =>
        match e.edesc with
        | .EConst _ | .ESizeof _ | .EAlignof _ => used
        | .EVar id => idAdd id used
        | .ECast _ e1 | .EUnop _ e1 => varsUsedExprFuel fuel used e1
        | .EBinop _ e1 e2 _ =>
            varsUsedExprFuel fuel (varsUsedExprFuel fuel used e1) e2
        | .EConditional e1 e2 e3 =>
            varsUsedExprFuel fuel
              (varsUsedExprFuel fuel (varsUsedExprFuel fuel used e1) e2) e3
        | .ECompound _ i => varsUsedInitFuel fuel used i
        | .ECall callee params =>
            params.foldl (varsUsedExprFuel fuel) (varsUsedExprFuel fuel used callee)

  private def varsUsedInitFuel : Nat → IdentSet → init → IdentSet
    | 0, used, _ => used
    | fuel + 1, used, i =>
        match i with
        | .Init_single e => varsUsedExprFuel fuel used e
        | .Init_array il => il.foldl (fun used i => varsUsedInitFuel fuel used i) used
        | .Init_struct _ fields =>
            fields.foldl (fun used (_, i) => varsUsedInitFuel fuel used i) used
        | .Init_union _ _ i => varsUsedInitFuel fuel used i
end

def vars_used_expr (used : IdentSet) (e : exp) : IdentSet :=
  varsUsedExprFuel (exp_budget e) used e

def vars_used_init (used : IdentSet) (i : init) : IdentSet :=
  varsUsedInitFuel (init_budget i) used i

def vars_used_stmt (used : IdentSet) (s : stmt) : IdentSet :=
  fold_over_stmt vars_used_expr
    (fun used _ d => fold_over_decl vars_used_expr used ("", 0) d)
    used s

private def unusedVariable (env : Env.t) (used : IdentSet) (loc : location)
    (id : ident) (ty : typ) : Diagnostics.Diag Unit := do
  let attrs := attributes_of_type env ty
  let hasUnusedAttr := !(find_custom_attributes ["unused", "__unused__"] attrs).isEmpty
  if !idMem id used && !hasUnusedAttr then
    warning loc .Unused_variable s!"unused variable '{id.name}'"

private def unusedVariablesStmt (env : Env.t) (used : IdentSet) (s : stmt) : Diagnostics.Diag Unit :=
  iterStmtM (stmt_budget s)
    (fun _ _ => pure ())
    (fun loc d => unusedVariable env used loc d.id d.ty) s

def unused_variables (p : program) (cfg : CheckConfig := {}) : Diagnostics.Diag Unit := do
  let onFundef := fun (env : Env.t) (loc : location) (f : fundef) => do
    let used := vars_used_stmt [] f.fd_body
    unusedVariablesStmt env used f.fd_body
    for (id, ty) in f.fd_params do
      unusedVariable env used loc id ty
  traverseProgram cfg p
    (fun _ _ _ => pure ()) onFundef
    (fun _ _ _ _ _ => pure ()) (fun _ _ _ _ _ _ => pure ())
    (fun _ _ _ _ => pure ()) (fun _ _ _ _ _ => pure ())
    (fun _ _ _ => pure ())

/-! ## Non-linear conditional analysis -/

mutual
  private def nonStackLocalsExprFuel : Nat → IdentSet → exp → IdentSet
    | 0, vars, _ => vars
    | fuel + 1, vars, e =>
        match e.edesc with
        | .ECast _ e1 => nonStackLocalsExprFuel fuel vars e1
        | .EUnop .Oaddrof e1 =>
            match e1.edesc with
            | .EVar id => idRemove id vars
            | _ => vars
        | .EUnop _ e1 => nonStackLocalsExprFuel fuel vars e1
        | .EBinop _ e1 e2 _ =>
            nonStackLocalsExprFuel fuel (nonStackLocalsExprFuel fuel vars e1) e2
        | .EConditional e1 e2 e3 =>
            nonStackLocalsExprFuel fuel
              (nonStackLocalsExprFuel fuel (nonStackLocalsExprFuel fuel vars e1) e2) e3
        | .ECompound _ i => nonStackLocalsInitFuel fuel vars i
        | .ECall callee params =>
            params.foldl (nonStackLocalsExprFuel fuel)
              (nonStackLocalsExprFuel fuel vars callee)
        | _ => vars

  private def nonStackLocalsInitFuel : Nat → IdentSet → init → IdentSet
    | 0, vars, _ => vars
    | fuel + 1, vars, i =>
        match i with
        | .Init_single e => nonStackLocalsExprFuel fuel vars e
        | .Init_array il =>
            il.foldl (fun vars i => nonStackLocalsInitFuel fuel vars i) vars
        | .Init_struct _ fields =>
            fields.foldl (fun vars (_, i) => nonStackLocalsInitFuel fuel vars i) vars
        | .Init_union _ _ i => nonStackLocalsInitFuel fuel vars i
end

def non_stack_locals_expr (vars : IdentSet) (e : exp) : IdentSet :=
  nonStackLocalsExprFuel (exp_budget e) vars e

def non_stack_locals_init (vars : IdentSet) (i : init) : IdentSet :=
  nonStackLocalsInitFuel (init_budget i) vars i

private def addVars (env : Env.t) (vars : IdentSet) (id : ident) (ty : typ) : IdentSet :=
  let volatile := (attributes_of_type env ty).any (fun a => a == .AVolatile)
  if volatile then vars else idAdd id vars

def non_stack_locals_stmt (env : Env.t) (vars : IdentSet) (s : stmt) : IdentSet :=
  fold_over_stmt non_stack_locals_expr
    (fun vars _ d =>
      let vars := match d.init with
        | some i => non_stack_locals_init vars i
        | none => vars
      addVars env vars d.id d.ty)
    vars s

private def safeCast (env : Env.t) (fromTy toTy : typ) : Bool :=
  let sourceOK := match unroll env fromTy with
    | .TInt _ _ => true
    | .TPtr _ _ => true
    | .TArray _ _ _ => true
    | .TFun _ _ _ _ => true
    | .TEnum _ _ => true
    | _ => false
  let targetOK := match unroll env toTy with
    | .TInt _ _ => true
    | .TPtr _ _ => true
    | .TEnum _ _ => true
    | _ => false
  if sourceOK && targetOK then true
  else
    match unroll env fromTy, unroll env toTy with
    | .TFloat _ _, .TFloat _ _ => true
    | _, _ => equal_types env fromTy toTy

private def safeExprFuel : Nat → IdentSet → Env.t → exp → Bool
  | 0, _, _, _ => false
  | fuel + 1, vars, env, e =>
      match e.edesc with
      | .EConst _ | .ESizeof _ | .EAlignof _ | .ECompound _ _ => true
      | .EVar id => idMem id vars || !is_scalar_type env e.etyp
      | .ECast ty e1 => safeCast env e1.etyp ty && safeExprFuel fuel vars env e1
      | .EUnop op e1 =>
          match op with
          | .Ominus | .Onot | .Olognot | .Oplus => safeExprFuel fuel vars env e1
          | .Oaddrof =>
              match e1.edesc with
              | .EUnop .Oderef e2 | .EUnop (.Odot _) e2 => safeExprFuel fuel vars env e2
              | _ => safeExprFuel fuel vars env e1
          | .Oderef =>
              match e1.edesc with
              | .EUnop .Oaddrof e2 => safeExprFuel fuel vars env e2
              | _ => false
          | .Odot name =>
              match field_of_dot_access env e1.etyp name with
              | some fld =>
                  (is_array_type env fld.fld_typ || is_composite_type env fld.fld_typ) &&
                    safeExprFuel fuel vars env e1
              | none => false
          | .Oarrow _ | .Opreincr | .Opredecr | .Opostincr | .Opostdecr => false
      | .EBinop op e1 e2 _ =>
          match op with
          | .Oadd | .Osub | .Omul | .Oand | .Oor | .Oxor | .Oshl | .Oshr =>
              safeExprFuel fuel vars env e1 && safeExprFuel fuel vars env e2
          | .Oeq | .One | .Olt | .Ogt | .Ole | .Oge =>
              let isLongLong (ty : typ) :=
                match unroll env ty with
                | .TInt .ILongLong _ | .TInt .IULongLong _ => true
                | _ => false
              !isLongLong e1.etyp && !isLongLong e2.etyp &&
                safeExprFuel fuel vars env e1 && safeExprFuel fuel vars env e2
          | _ => false
      | .EConditional _ _ _ => false
      | .ECall _ _ => false

private def safeExpr (vars : IdentSet) (env : Env.t) (e : exp) : Bool :=
  safeExprFuel (exp_budget e) vars env e

private def nonLinearCondExprFuel : Nat → Bool → IdentSet → Env.t → location →
    exp → Diagnostics.Diag Unit
  | 0, _, _, _, _, _ => pure ()
  | fuel + 1, innerCond, vars, env, loc, e => do
      match e.edesc with
      | .EConst _ | .ESizeof _ | .EAlignof _ | .EVar _ => pure ()
      | .ECast _ e1 | .EUnop _ e1 =>
          nonLinearCondExprFuel fuel false vars env loc e1
      | .EBinop op e1 e2 _ =>
          let innerCond' := match op with
            | .Ocomma => innerCond
            | .Ologand | .Ologor => true
            | _ => false
          nonLinearCondExprFuel fuel false vars env loc e1
          nonLinearCondExprFuel fuel innerCond' vars env loc e2
      | .EConditional _ e1 e2 =>
          let canCast := safeCast env e1.etyp e.etyp && safeCast env e2.etyp e.etyp
          if !canCast || innerCond || !safeExpr vars env e1 || !safeExpr vars env e2 then
            warning loc .Non_linear_cond_expr
              "conditional expression may not be linearized"
          nonLinearCondExprFuel fuel true vars env loc e1
          nonLinearCondExprFuel fuel true vars env loc e2
      | .ECompound _ i =>
          iterInitM fuel (fun e => nonLinearCondExprFuel fuel false vars env loc e) i
      | .ECall callee params =>
          nonLinearCondExprFuel fuel false vars env loc callee
          for param in params do
            nonLinearCondExprFuel fuel false vars env loc param

private def nonLinearCondExpr (innerCond : Bool) (vars : IdentSet) (env : Env.t)
    (loc : location) (e : exp) : Diagnostics.Diag Unit :=
  nonLinearCondExprFuel (exp_budget e) innerCond vars env loc e

private def nonLinearCondStmt (vars : IdentSet) (env : Env.t) (s : stmt) : Diagnostics.Diag Unit :=
  iterStmtM (stmt_budget s)
    (fun loc e => nonLinearCondExpr false vars env loc e)
    (fun loc d => match d.init with
      | some i => iterInitM (init_budget i) (nonLinearCondExpr false vars env loc) i
      | none => pure ()) s

def non_linear_conditional (p : program) (cfg : CheckConfig := {}) : Diagnostics.Diag Unit := do
  if !(← active_warning .Non_linear_cond_expr) || !cfg.option_Obranchless then
    pure ()
  else
    let onFundef := fun (env : Env.t) (_loc : location) (f : fundef) => do
      let vars := f.fd_params.foldl (fun vars (id, ty) => addVars env vars id ty) []
      let vars := non_stack_locals_stmt env vars f.fd_body
      nonLinearCondStmt vars env f.fd_body
    traverseProgram cfg p
      (fun _ _ _ => pure ()) onFundef
      (fun _ _ _ _ _ => pure ()) (fun _ _ _ _ _ _ => pure ())
      (fun _ _ _ _ => pure ()) (fun _ _ _ _ _ => pure ())
      (fun _ _ _ => pure ())


/-! Proof-only interface to the diagnostic traversals. A silent statement
    presents only unqualified int expressions to the callback and does
    not visit a declaration. The property is independent of the budget. -/
def Silent (s : stmt) : Prop :=
  ∀ (fuel : Nat) (expr : location → exp → Diagnostics.Diag Unit)
      (decl : location → decl → Diagnostics.Diag Unit),
    (∀ l e, e.etyp = .TInt .IInt [] → expr l e = pure ()) →
    iterStmtM fuel expr decl s = pure ()

namespace Silent
variable {l : location} {e : exp} {a b : stmt}

theorem skip : Silent ⟨.Sskip, l⟩ := by
  rintro (_ | f) expr decl run <;> rfl

theorem computation (ty : e.etyp = .TInt .IInt []) : Silent ⟨.Sdo e, l⟩ := by
  rintro (_ | f) expr decl run
  · rfl
  · exact run _ _ ty

theorem ret (ty : e.etyp = .TInt .IInt []) : Silent ⟨.Sreturn (some e), l⟩ := by
  rintro (_ | f) expr decl run
  · rfl
  · exact run _ _ ty

theorem ite (ty : e.etyp = .TInt .IInt []) (yes : Silent a) (no : Silent b) :
    Silent ⟨.Sif e a b, l⟩ := by
  rintro (_ | f) expr decl run
  · rfl
  · change (expr l e >>= fun _ => iterStmtM f expr decl a >>= fun _ =>
        iterStmtM f expr decl b) = _
    rw [run _ _ ty, yes f expr decl run, no f expr decl run, pure_bind, pure_bind]

theorem seq (first : Silent a) (second : Silent b) : Silent ⟨.Sseq a b, l⟩ := by
  rintro (_ | f) expr decl run
  · rfl
  · change (iterStmtM f expr decl a >>= fun _ => iterStmtM f expr decl b) = _
    rw [first f expr decl run, second f expr decl run, pure_bind]

theorem block {ss : List stmt} (items : ∀ s ∈ ss, Silent s) : Silent ⟨.Sblock ss, l⟩ := by
  rintro (_ | f) expr decl run
  · rfl
  · have loop (xs : List stmt) (h : ∀ s ∈ xs, Silent s) :
        (do for s in xs do iterStmtM f expr decl s) = (pure () : Diagnostics.Diag Unit) := by
      induction xs with
      | nil => rfl
      | cons s ss ih =>
          simp only [List.forIn_cons, h s (by simp) f expr decl run, pure_bind]
          exact ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    exact loop ss items

theorem singleton {s : stmt} (silent : Silent s) (cfg : CheckConfig)
    (off : cfg.option_Obranchless = false) (id : ident) (loc : location) :
    let p : program := [⟨.Gfundef ⟨.Storage_default, false, id, [], .TInt .IInt [],
      [], false, [], s⟩, loc⟩]
    unused_variables p cfg = pure () ∧ unknown_attrs_program p cfg = pure () ∧
      non_linear_conditional p cfg = pure () := by
  intro p
  have attrs (l : location) (e : exp) (ty : e.etyp = .TInt .IInt []) :
      unknownAttrsTyp cfg.attributeRegistry cfg.initialEnv l e.etyp = pure () := by
    rw [ty]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · simp only [p, unused_variables, traverseProgram, List.length_cons, List.length_nil,
      traverseProgramFuel, unusedVariablesStmt, List.forIn_nil,
      silent _ _ _ (fun _ _ _ => rfl), pure_bind]
  · simp only [p, unknown_attrs_program, traverseProgram, List.length_cons, List.length_nil,
      traverseProgramFuel, unknownAttrsStmt, List.forIn_nil, silent _ _ _ attrs, pure_bind]
    rfl
  · simp only [non_linear_conditional, off, Bool.not_false, Bool.or_true, ↓reduceIte]
    rfl

end Silent
end LCC.Cparser.Checks
