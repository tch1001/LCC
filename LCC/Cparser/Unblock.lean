/-
  LCC — Lean C Compiler
  Port of CompCert `cparser/Unblock.ml`.

  This pass removes block declarations and compound literals from the C AST.
  The OCaml implementation uses several global refs (fresh identifiers,
  accumulated declarations, debug state, and scope numbers).  They are
  threaded explicitly through `PassState` here, so the transformation is
  deterministic and can be run more than once without hidden state.

  The parser/elaborator guarantees well-typed initializers.  The few
  defensive fallbacks below are therefore unreachable for elaborated C; they
  make the total Lean function useful on malformed hand-built ASTs too.
-/
import LCC.Cparser.Cutil

namespace LCC.Cparser.Unblock

open LCC.C
open LCC.Cparser
open LCC.Cparser.Cutil

/-! ## Explicit state replacing the OCaml refs -/

structure Config : Type where
  /-- Environment containing built-in typedefs and composite definitions. -/
  initial : Env.t := Env.empty
  /-- Initial fresh-name state supplied by the front end. -/
  initialGensym : Env.Gensym := {}
  /-- CompCert's `Clflags.option_g`. -/
  option_g : Bool := false
deriving Inhabited

inductive DebugEvent : Type where
  | localDecl (funId : Nat) (id : ident) (scope : Nat)
  | enterFunctionScope (funId : Nat) (scope : Nat)
  | enterScope (funId parent scope : Nat)
deriving Repr, DecidableEq, Inhabited

structure PassState : Type where
  config : Config
  gensym : Env.Gensym := {}
  localVariables : List decl := []
  globalVariables : List decl := []
  nextScopeId : Nat := 0
  currentFunction : Nat := 0
  debugId : ident := { name := "__builtin_debug", stamp := 0 }
  debugType : typ := .TVoid []
  debugEvents : List DebugEvent := []
deriving Inhabited

abbrev M (α : Type) := StateM PassState α

private def freshIdent (name : String) : M ident := do
  let st ← get
  let (id, gensym) := st.gensym.fresh name
  set { st with gensym := gensym }
  pure id

private def freshScope : M Nat := do
  let st ← get
  let id := st.nextScopeId + 1
  set { st with nextScopeId := id }
  pure id

def recordLocalDecl (ctx : List Nat) (id : ident) : M Unit := do
  let st ← get
  let scope := ctx.headD 0
  set { st with debugEvents := (.localDecl st.currentFunction id scope) :: st.debugEvents }

private def recordFunctionScope (scope : Nat) : M Unit := do
  let st ← get
  set { st with debugEvents :=
    .enterFunctionScope st.currentFunction scope :: st.debugEvents }

private def recordScope (parent scope : Nat) : M Unit := do
  let st ← get
  set { st with debugEvents :=
    (.enterScope st.currentFunction parent scope) :: st.debugEvents }

/-! ## Initializers -/

def addInitsStmt (loc : location) (inits : List exp) (s : stmt) : stmt :=
  inits.foldr (fun e s => sseq loc ⟨.Sdo e, loc⟩ s) s

def removeConst (env : Env.t) (ty : typ) : typ :=
  remove_attributes_type env [.AConst] ty

mutual

  /-- Turn an initializer into assignments to `path`.

  The explicit fuel is only a totality guard.  Valid elaborated C trees are
  finite and use substantially less than the default fuel used by this pass.
  -/
  def localInitializerFuel : Nat → Env.t → exp → init → List exp → M (List exp)
    | 0, _, _, _, k => pure k
    | fuel + 1, env, path, i, k =>
        match i with
        | .Init_single e => pure (eassign path e :: k)
        | .Init_array il =>
            match unroll env path.etyp with
            | .TArray tyElt (some sz) _ =>
                arrayInitializerFuel fuel env path tyElt sz.toNat 0 il k
            | .TArray _ none _ =>
                if il.isEmpty then pure k
                else pure k
            | _ => pure k
        | .Init_struct _ fields =>
            fields.foldr (fun (fld, fi) acc => do
              let tail ← acc
              localInitializerFuel fuel env
                ⟨.EUnop (.Odot fld.fld_name) path, fld.fld_typ⟩ fi tail)
              (pure k)
        | .Init_union _ fld fi =>
            localInitializerFuel fuel env
              ⟨.EUnop (.Odot fld.fld_name) path, fld.fld_typ⟩ fi k
  termination_by fuel => fuel

  private def arrayInitializerFuel : Nat → Env.t → exp → typ → Nat → Nat →
      List init → List exp → M (List exp)
    | 0, _, _, _, _, _, _, k => pure k
    | fuel + 1, env, path, tyElt, size, pos, il, k =>
        if pos >= size then pure k
        else
          let (i, rest) := match il with
            | [] =>
                (default_init env tyElt |>.getD (.Init_array []), [])
            | i :: rest => (i, rest)
          let indexPath : exp :=
            ⟨.EBinop .Oindex path (intconst (Int.ofNat pos) .IInt)
              (.TPtr tyElt []), tyElt⟩
          do
            let tail ← arrayInitializerFuel fuel env path tyElt size (pos + 1) rest k
            localInitializerFuel fuel env indexPath i tail
  termination_by fuel => fuel

end

mutual

  private def expWork : exp → Nat
    | ⟨desc, _⟩ =>
        1 + match desc with
          | .EConst _ | .ESizeof _ | .EAlignof _ | .EVar _ => 0
          | .EUnop _ e => expWork e
          | .EBinop _ first second _ => expWork first + expWork second
          | .EConditional condition ifTrue ifFalse =>
              expWork condition + expWork ifTrue + expWork ifFalse
          | .ECast _ e => expWork e
          | .ECompound _ initializer => initWork initializer
          | .ECall function arguments => expWork function + expListWork arguments

  private def expListWork : List exp → Nat
    | [] => 0
    | e :: rest => expWork e + expListWork rest

  private def initWork : init → Nat
    | .Init_single e => 1 + expWork e
    | .Init_array initializers => 1 + initListWork initializers
    | .Init_struct _ fields => 1 + fieldInitListWork fields
    | .Init_union _ _ initializer => 1 + initWork initializer

  private def initListWork : List init → Nat
    | [] => 0
    | initializer :: rest => initWork initializer + initListWork rest

  private def fieldInitListWork : List (field × init) → Nat
    | [] => 0
    | (_, initializer) :: rest => initWork initializer + fieldInitListWork rest

end

private def initializerLoweringBudgetFuel : Nat → Env.t → typ → init → Nat
  | 0, _, _, i => initWork i + 1
  | fuel + 1, env, ty, i =>
      match i with
      | .Init_single _ => 1
      | .Init_array il =>
          match unroll env ty with
          | .TArray tyElt (some sz) _ =>
              let count := sz.toNat
              let explicit := il.take count
              let explicitBudget := explicit.foldl
                (fun budget item =>
                  budget + initializerLoweringBudgetFuel fuel env tyElt item)
                0
              let defaultBudget :=
                match default_init env tyElt with
                | some item => initializerLoweringBudgetFuel fuel env tyElt item
                | none => 1
              1 + count + explicitBudget +
                (count - explicit.length) * defaultBudget
          | _ => initWork i + 1
      | .Init_struct _ fields =>
          fields.foldl
            (fun budget item =>
              budget + initializerLoweringBudgetFuel fuel env item.1.fld_typ item.2)
            1
      | .Init_union _ field item =>
          1 + initializerLoweringBudgetFuel fuel env field.fld_typ item

def localInitializer (env : Env.t) (path : exp) (i : init) (k : List exp) : M (List exp) :=
  localInitializerFuel
    (initWork i + initializerLoweringBudgetFuel 256 env path.etyp i + 1)
    env path i k

private def processCompoundLiteral (isLocal : Bool) (env : Env.t) (ty : typ)
    (i : init) : M (List exp × exp) := do
  let id ← freshIdent "__compound"
  if isLocal then
    let ty' := removeConst env ty
    let e : exp := ⟨.EVar id, ty'⟩
    modify fun st => { st with
      localVariables := .mk .Storage_default id ty' none :: st.localVariables }
    let inits ← localInitializer env e i []
    pure (inits, e)
  else
    let e : exp := ⟨.EVar id, ty⟩
    modify fun st => { st with
      globalVariables := .mk .Storage_static id ty (some i) :: st.globalVariables }
    pure ([], e)

/-! ## Compound-literal expansion -/

def combinePending (first second : List exp) : List exp := second ++ first

mutual

  def expandExprFuel : Nat → Bool → Env.t → exp → M exp
    | 0, _, _, e => pure e
    | fuel + 1, isLocal, env, e => do
        let (e', inits) ← expandInnerFuel fuel isLocal env e
        pure (ecommalist inits e')
  termination_by fuel => fuel

  def expandInnerFuel : Nat → Bool → Env.t → exp → M (exp × List exp)
    | 0, _, _, e => pure (e, [])
    | fuel + 1, isLocal, env, e =>
        match e with
        | ⟨.EConst _, _⟩ | ⟨.ESizeof _, _⟩ | ⟨.EAlignof _, _⟩ | ⟨.EVar _, _⟩ =>
            pure (e, [])
        | ⟨.EUnop op e1, ty⟩ => do
            let (e1', i1) ← expandInnerFuel fuel isLocal env e1
            pure (⟨.EUnop op e1', ty⟩, i1)
        | ⟨.EBinop op e1 e2 opTy, ty⟩ => do
            let (e1', i1) ← expandInnerFuel fuel isLocal env e1
            if op == .Ocomma || op == .Ologand || op == .Ologor then
              let e2' ← expandExprFuel fuel isLocal env e2
              pure (⟨.EBinop op e1' e2' opTy, ty⟩, i1)
            else
              let (e2', i2) ← expandInnerFuel fuel isLocal env e2
              pure (⟨.EBinop op e1' e2' opTy, ty⟩, combinePending i1 i2)
        | ⟨.EConditional c e1 e2, ty⟩ => do
            -- `cparser/Unblock.ml` builds `EConditional(expand e1, expand_expr e2,
            -- expand_expr e3)`; OCaml evaluates constructor arguments **right to
            -- left**, so the else-branch is expanded first and the condition last.
            -- Only the fresh-identifier order for `__compound` observes this.
            let e2' ← expandExprFuel fuel isLocal env e2
            let e1' ← expandExprFuel fuel isLocal env e1
            let (c', ic) ← expandInnerFuel fuel isLocal env c
            pure (⟨.EConditional c' e1' e2', ty⟩, ic)
        | ⟨.ECast ty e1, resultTy⟩ => do
            let (e1', i1) ← expandInnerFuel fuel isLocal env e1
            pure (⟨.ECast ty e1', resultTy⟩, i1)
        | ⟨.ECompound ty i, _⟩ => do
            let i' ← expandInitFuel fuel isLocal env i
            let (inits, e') ← processCompoundLiteral isLocal env ty i'
            pure (e', inits)
        | ⟨.ECall fn args, ty⟩ => do
            -- `ECall(expand e1, List.map expand el)`: OCaml evaluates the argument
            -- list first (left to right within it) and the callee expression last.
            let (args', iargs) ← args.foldlM
              (fun (acc : List exp × List exp) arg => do
                let (arg', ia) ← expandInnerFuel fuel isLocal env arg
                pure (acc.1 ++ [arg'], combinePending acc.2 ia))
              ([], [])
            let (fn', ifn) ← expandInnerFuel fuel isLocal env fn
            pure (⟨.ECall fn' args', ty⟩, combinePending iargs ifn)
  termination_by fuel => fuel

  def expandInitFuel : Nat → Bool → Env.t → init → M init
    | 0, _, _, i => pure i
    | fuel + 1, isLocal, env, i =>
        match i with
        | .Init_single e =>
            match e.edesc with
            | .ECompound _ (.Init_struct _ _)
            | .ECompound _ (.Init_union _ _ _) =>
                expandInitFuel fuel isLocal env (match e.edesc with
                  | .ECompound _ i => i
                  | _ => i)
            | _ => do return .Init_single (← expandExprFuel fuel isLocal env e)
        | .Init_array il =>
            return .Init_array (← il.mapM (expandInitFuel fuel isLocal env))
        | .Init_struct id fields =>
            return .Init_struct id (← fields.mapM fun (fld, fi) => do
              return (fld, ← expandInitFuel fuel isLocal env fi))
        | .Init_union id fld fi =>
            return .Init_union id fld (← expandInitFuel fuel isLocal env fi)
  termination_by fuel => fuel

end

private def expandExpr (isLocal : Bool) (env : Env.t) (e : exp) : M exp :=
  expandExprFuel (expWork e + 1) isLocal env e

def expandInit (isLocal : Bool) (env : Env.t) (i : init) : M init :=
  expandInitFuel (initWork i + 1) isLocal env i

/-! ## Debug annotations -/

private def integerConst (n : Int) : exp := intconst n .IInt

private def stringConst (s : String) : exp :=
  ⟨.EConst (.CStr s), type_of_constant (.CStr s)⟩

private def debugAnnot (kind : Int) (args : List exp) (st : PassState) : stmt :=
  let fn : exp := ⟨.EVar st.debugId, st.debugType⟩
  ⟨.Sdo ⟨.ECall fn (integerConst kind :: args), .TVoid []⟩, no_loc⟩

private def debugScope (ctx : List Nat) : M stmt := do
  let st ← get
  let args := stringConst "" ::
    (ctx.reverse.map (fun n => integerConst (Int.ofNat n)))
  pure (debugAnnot 6 args st)

private def debugLine (loc : location) : M stmt := do
  let st ← get
  pure (debugAnnot 1 [stringConst s!"#line:{loc.1}:{loc.2}"] st)

private def addLineno (ctx : List Nat) (previous current : location) (s : stmt) : M stmt := do
  let st ← get
  if !st.config.option_g then pure s
  else
    let scope ← debugScope ctx
    let body ←
      if current != previous && current != no_loc then
        let line ← debugLine current
        pure (sseq no_loc line s)
      else pure s
    pure (sseq no_loc scope body)

/-! ## Statements and functions -/

def processDecl (loc : location) (env : Env.t) (ctx : List Nat)
    (d : decl) (k : stmt) : M stmt := do
  let ty' := removeConst env d.ty
  modify fun st => { st with
    localVariables := .mk d.sto d.id ty' none :: st.localVariables }
  recordLocalDecl ctx d.id
  match d.init with
  | none => pure k
  | some i => do
      let i' ← expandInit true env i
      let l ← localInitializer env ⟨.EVar d.id, ty'⟩ i' []
      pure (addInitsStmt loc l k)

private def blockContainsDecl (sl : List stmt) : Bool :=
  sl.any (fun s => match s.sdesc with | .Sdecl _ => true | _ => false)

mutual

  private def unblockStmtFuel : Nat → Env.t → List Nat → location → stmt → M stmt
    | 0, _, _, _, s => pure s
    | fuel + 1, env, ctx, previous, s =>
        match s.sdesc with
        | .Sskip | .Sbreak | .Scontinue | .Sgoto _ =>
            if s.sdesc == .Sskip || s.sdesc == .Sbreak || s.sdesc == .Scontinue then
              pure s
            else addLineno ctx previous s.sloc s
        | .Sdo e => do
            let e' ← expandExpr true env e
            addLineno ctx previous s.sloc ⟨.Sdo e', s.sloc⟩
        | .Sseq s1 s2 => do
            let s2' ← unblockStmtFuel fuel env ctx s1.sloc s2
            let s1' ← unblockStmtFuel fuel env ctx previous s1
            pure ⟨.Sseq s1' s2', s.sloc⟩
        | .Sif c s1 s2 => do
            let s2' ← unblockStmtFuel fuel env ctx s.sloc s2
            let s1' ← unblockStmtFuel fuel env ctx s.sloc s1
            let c' ← expandExpr true env c
            addLineno ctx previous s.sloc ⟨.Sif c' s1' s2', s.sloc⟩
        | .Swhile c body => do
            let body' ← unblockStmtFuel fuel env ctx s.sloc body
            let c' ← expandExpr true env c
            addLineno ctx previous s.sloc ⟨.Swhile c' body', s.sloc⟩
        | .Sdowhile body c => do
            let c' ← expandExpr true env c
            let body' ← unblockStmtFuel fuel env ctx s.sloc body
            addLineno ctx previous s.sloc ⟨.Sdowhile body' c', s.sloc⟩
        | .Sfor init c next body => do
            let body' ← unblockStmtFuel fuel env ctx s.sloc body
            let next' ← unblockStmtFuel fuel env ctx s.sloc next
            let c' ← expandExpr true env c
            let init' ← unblockStmtFuel fuel env ctx s.sloc init
            addLineno ctx previous s.sloc ⟨.Sfor init' c' next' body', s.sloc⟩
        | .Sswitch e body => do
            let body' ← unblockStmtFuel fuel env ctx s.sloc body
            let e' ← expandExpr true env e
            addLineno ctx previous s.sloc ⟨.Sswitch e' body', s.sloc⟩
        | .Slabeled label body => do
            let body' ←
              if s.sloc != body.sloc then
                unblockStmtFuel fuel env ctx s.sloc body >>= addLineno ctx previous s.sloc
              else unblockStmtFuel fuel env ctx previous body
            pure ⟨.Slabeled label body', s.sloc⟩
        | .Sreturn none => addLineno ctx previous s.sloc s
        | .Sreturn (some e) => do
            let e' ← expandExpr true env e
            addLineno ctx previous s.sloc ⟨.Sreturn (some e'), s.sloc⟩
        | .Sblock sl => do
            let ctx' ←
              if blockContainsDecl sl then do
                let id ← freshScope
                match ctx with
                | [] => recordFunctionScope id
                | parent :: _ => recordScope parent id
                pure (id :: ctx)
              else pure ctx
            unblockBlockFuel fuel env ctx' previous sl
        | .Sdecl _ => pure sskip
        | .Sasm attrs template outputs inputs clobbers => do
            let expandOperand (op : asm_operand) : M asm_operand := do
              let e' ← expandExpr true env op.2.2
              pure (op.1, op.2.1, e')
            let inputs' ← inputs.mapM expandOperand
            let outputs' ← outputs.mapM expandOperand
            addLineno ctx previous s.sloc
              ⟨.Sasm attrs template outputs' inputs' clobbers, s.sloc⟩
  termination_by fuel => fuel

  private def unblockBlockFuel : Nat → Env.t → List Nat → location → List stmt → M stmt
    | 0, _, _, _, _ => pure sskip
    | fuel + 1, env, ctx, previous, sl =>
        match sl with
        | [] => pure sskip
        | s :: rest =>
            match s.sdesc with
            | .Sdecl d => do
                let tail ← unblockBlockFuel fuel env ctx s.sloc rest
                let processed ← processDecl s.sloc env ctx d tail
                addLineno ctx previous s.sloc processed
            | _ => do
                -- `sseq s.sloc (unblock_stmt … s) (unblock_block … sl)`: OCaml
                -- evaluates the *tail* of the block before the head, so the
                -- declarations hoisted out of later statements are pushed onto
                -- `local_variables` first and the list comes out in source order.
                let tail ← unblockBlockFuel fuel env ctx s.sloc rest
                let head ← unblockStmtFuel fuel env ctx previous s
                pure (sseq s.sloc head tail)
  termination_by fuel => fuel

end

mutual

  private def stmtWork : stmt → Nat
    | ⟨desc, _⟩ =>
        1 + match desc with
          | .Sskip | .Sbreak | .Scontinue | .Sgoto _ | .Sreturn none => 0
          | .Sdo e | .Sreturn (some e) => expWork e
          | .Sseq first second => stmtWork first + stmtWork second
          | .Sif condition ifTrue ifFalse =>
              expWork condition + stmtWork ifTrue + stmtWork ifFalse
          | .Swhile condition body => expWork condition + stmtWork body
          | .Sdowhile body condition => stmtWork body + expWork condition
          | .Sfor initializer condition step body =>
              stmtWork initializer + expWork condition + stmtWork step + stmtWork body
          | .Sswitch e body => expWork e + stmtWork body
          | .Slabeled _ body => stmtWork body
          | .Sblock statements => stmtListWork statements
          | .Sdecl declaration =>
              match declaration.init with
              | none => 0
              | some initializer => initWork initializer
          | .Sasm _ _ outputs inputs _ =>
              asmOperandListWork outputs + asmOperandListWork inputs

  private def stmtListWork : List stmt → Nat
    | [] => 0
    | statement :: rest => stmtWork statement + stmtListWork rest

  private def asmOperandListWork : List asm_operand → Nat
    | [] => 0
    | operand :: rest => expWork operand.2.2 + asmOperandListWork rest

end

private def unblockFundef (env : Env.t) (f : fundef) : M fundef := do
  modify fun st => { st with
    localVariables := [], currentFunction := f.fd_name.stamp }
  let body ← unblockStmtFuel (stmtWork f.fd_body + 1) env [] no_loc f.fd_body
  let st ← get
  modify fun st => { st with localVariables := [] }
  pure { f with fd_locals := f.fd_locals ++ st.localVariables, fd_body := body }

private def unblockDecl (env : Env.t) (d : decl) : M (List decl) :=
  match d.init with
  | none => pure [d]
  | some i => do
      modify fun st => { st with globalVariables := [] }
      let i' ← expandInit false env i
      let st ← get
      let decls := st.globalVariables.reverse
      modify fun st => { st with globalVariables := [] }
      pure (decls ++ [.mk d.sto d.id d.ty (some i')])

private def unblockGlobFuel : Nat → Env.t → List globdecl → List globdecl → M (List globdecl)
  | 0, _, acc, rest => pure (acc.reverse ++ rest)
  | fuel + 1, env, acc, gl =>
      match gl with
      | [] => pure acc.reverse
      | g :: rest =>
          match g.gdesc with
          | .Gdecl d => do
              let ds ← unblockDecl env d
              let generated := (ds.map (fun d' => { g with gdesc := .Gdecl d' })).reverse
              unblockGlobFuel fuel env (generated ++ acc) rest
          | .Gfundef f => do
              let f' ← unblockFundef env f
              unblockGlobFuel fuel env ({ g with gdesc := .Gfundef f' } :: acc) rest
          | .Gcompositedecl su id attrs =>
              unblockGlobFuel fuel (Env.add_composite env id (composite_info_decl su attrs))
                (g :: acc) rest
          | .Gcompositedef su id attrs fields =>
              unblockGlobFuel fuel (Env.add_composite env id
                (composite_info_def env su attrs fields)) (g :: acc) rest
          | .Gtypedef id ty =>
              unblockGlobFuel fuel (Env.add_typedef env id ty) (g :: acc) rest
          | .Genumdef id attrs members =>
              unblockGlobFuel fuel (Env.add_enum env id
                { ei_members := members, ei_attr := attrs }) (g :: acc) rest
          | .Gpragma _ => unblockGlobFuel fuel env (g :: acc) rest

private def initialState (cfg : Config) : PassState :=
  let (debugId, g1) := cfg.initialGensym.fresh "__builtin_debug"
  let (kindId, g2) := g1.fresh "kind"
  { config := cfg, gensym := g2, debugId := debugId,
    debugType := .TFun (.TVoid []) (some [(kindId, .TInt .IInt [])]) true [] }

/-! ## Public entry points -/

/-- Run the pass. The last component is the counter of fresh identifiers
    after it. OCaml has one counter for all passes (`Env.fresh_ident`), so
    the passes which follow in `Parse.transform_program` have to go on from
    this one: otherwise a new temporary can get the identifier of a variable
    of the program. -/
def programWithGensym (cfg : Config) (p : program) :
    (program × List DebugEvent) × Env.Gensym :=
  let st0 := initialState cfg
  let (rest, st) := (unblockGlobFuel (p.length + 1) cfg.initial [] p) st0
  let debugDecl : globdecl :=
    { gloc := no_loc,
      gdesc := .Gdecl (.mk .Storage_extern st.debugId st.debugType none) }
  ((debugDecl :: rest, st.debugEvents.reverse), st.gensym)

/-- Run the pass and expose the debug bookkeeping for clients that need it. -/
def programWithDebug (cfg : Config) (p : program) : program × List DebugEvent :=
  (programWithGensym cfg p).1

/-- CompCert's `Unblock.program`, with explicit configuration. -/
def programWithConfig (cfg : Config) (p : program) : program :=
  (programWithDebug cfg p).1

/-- Default x86-64 C-front-end configuration. -/
def program (p : program) : program :=
  programWithConfig {} p

/-! ## Regression guards -/

private def guardIdent (name : String) (stamp : Nat) : ident := { name, stamp }

private def guardIntType : typ := .TInt .IInt []

private def guardDecl (name : String) (stamp : Nat) (ty : typ)
    (initializer : Option init := none) : stmt :=
  ⟨.Sdecl (.mk .Storage_default (guardIdent name stamp) ty initializer), no_loc⟩

private def guardFunction (body : stmt) : globdecl :=
  { gloc := no_loc
    gdesc := .Gfundef
      { fd_storage := .Storage_default
        fd_inline := false
        fd_name := guardIdent "guard" 9000
        fd_attrib := []
        fd_ret := .TVoid []
        fd_params := []
        fd_vararg := false
        fd_locals := []
        fd_body := body } }

private def guardFunctionResult (body : stmt) : Option fundef :=
  match program [guardFunction body] with
  | _ :: ⟨.Gfundef function, _⟩ :: _ => some function
  | _ => none

private def guardLocalNames (body : stmt) : List String :=
  match guardFunctionResult body with
  | some function => function.fd_locals.map (fun declaration => declaration.id.name)
  | none => []

private def countAssignments : stmt → Nat
  | ⟨.Sdo ⟨.EBinop .Oassign _ _ _, _⟩, _⟩ => 1
  | ⟨.Sseq first second, _⟩ => countAssignments first + countAssignments second
  | _ => 0

private def guardAssignmentCount (body : stmt) : Nat :=
  match guardFunctionResult body with
  | some function => countAssignments function.fd_body
  | none => 0

private def guardScopeBody : stmt :=
  ⟨.Sblock
    [guardDecl "outer_a" 9001 guardIntType,
      ⟨.Sblock [guardDecl "inner" 9002 guardIntType], no_loc⟩,
      guardDecl "outer_b" 9003 guardIntType],
    no_loc⟩

#guard guardLocalNames guardScopeBody == ["outer_a", "inner", "outer_b"]

#guard (programWithDebug {} [guardFunction guardScopeBody]).2 ==
  [.enterFunctionScope 9000 1,
    .localDecl 9000 (guardIdent "outer_b" 9003) 1,
    .enterScope 9000 1 2,
    .localDecl 9000 (guardIdent "inner" 9002) 2,
    .localDecl 9000 (guardIdent "outer_a" 9001) 1]

private def guardLongBlock : stmt :=
  ⟨.Sblock (List.replicate 300 sskip ++ [guardDecl "after_300" 9004 guardIntType]),
    no_loc⟩

#guard guardLocalNames guardLongBlock == ["after_300"]

private def guardLargeArrayBody : stmt :=
  let arrayType : typ := .TArray guardIntType (some 300) []
  let initializer : init := .Init_array [.Init_single (intconst 7 .IInt)]
  ⟨.Sblock [guardDecl "large_array" 9005 arrayType (some initializer)], no_loc⟩

#guard guardAssignmentCount guardLargeArrayBody == 300

end LCC.Cparser.Unblock
