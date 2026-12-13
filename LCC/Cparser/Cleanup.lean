/-
  LCC — Lean C Compiler
  Port of `cparser/Cleanup.ml` (CompCert's unverified unused-declaration
  elimination pass).

  The OCaml implementation uses mutable `IdentSet` and debug tables.  This
  port threads a duplicate-free identifier list explicitly and reports debug
  removals as typed events, while retaining the source pass's reachability,
  saturation, and traversal behavior.
-/
import LCC.Cparser.C
import LCC.Cparser.Cutil
import LCC.Debug.DebugInformation

namespace LCC.Cparser.Cleanup

open LCC.C

abbrev IdSet := List ident

def idMem (id : ident) (s : IdSet) : Bool :=
  s.any (fun x => x == id)

def addId (id : ident) (s : IdSet) : IdSet :=
  if idMem id s then s else id :: s

/-! ## Traversing C syntax and collecting references

Each mutual group descends structurally through the syntax tree. In particular,
a declaration may contain a function pointer with arbitrarily many argument
types. The size of its initializer is insufficient to bound that traversal.
-/

mutual

def addTyp : typ → IdSet → IdSet
  | .TPtr t _, refs => addTyp t refs
  | .TArray t _ _, refs => addTyp t refs
  | .TFun result none _ _, refs => addTyp result refs
  | .TFun result (some params) _ _, refs =>
      addVars params (addTyp result refs)
  | .TNamed id _, refs => addId id refs
  | .TStruct id _, refs => addId id refs
  | .TUnion id _, refs => addId id refs
  | .TEnum id _, refs => addId id refs
  | _, refs => refs

def addVars : List (ident × typ) → IdSet → IdSet
  | [], refs => refs
  | (_, t) :: rest, refs =>
      addVars rest (addTyp t refs)

end

mutual

def addInit : init → IdSet → IdSet
  | .Init_single e, refs => addExp e refs
  | .Init_array il, refs => addInits il refs
  | .Init_struct id il, refs =>
      addInitsWithFields id il refs
  | .Init_union id _ i, refs =>
      addInit i (addId id refs)

def addInits : List init → IdSet → IdSet
  | [], refs => refs
  | i :: rest, refs =>
      addInits rest (addInit i refs)

def addInitsWithFields : ident → List (field × init) → IdSet → IdSet
  | id, [], refs => addId id refs
  | id, (_, i) :: rest, refs =>
      addInitsWithFields id rest (addInit i refs)

def addExp : exp → IdSet → IdSet
  | ⟨d, t⟩, refs =>
      let refs := addTyp t refs
      match d with
      | .EConst (.CEnum id _) => addId id refs
      | .EConst _ => refs
      | .ESizeof t | .EAlignof t => addTyp t refs
      | .EVar id => addId id refs
      | .EUnop _ e1 => addExp e1 refs
      | .EBinop _ e1 e2 _ =>
          addExp e2 (addExp e1 refs)
      | .EConditional e1 e2 e3 =>
          addExp e3 (addExp e2 (addExp e1 refs))
      | .ECast t e1 => addExp e1 (addTyp t refs)
      | .ECompound t i => addInit i (addTyp t refs)
      | .ECall fn args =>
          addExps args (addExp fn refs)

def addExps : List exp → IdSet → IdSet
  | [], refs => refs
  | e :: rest, refs =>
      addExps rest (addExp e refs)

end

def addDecl (d : decl) (refs : IdSet) : IdSet :=
  let refs := addTyp d.ty refs
  match d.init with
  | none => refs
  | some i => addInit i refs

def addAsmOperands : List asm_operand → IdSet → IdSet
  | [], refs => refs
  | op :: rest, refs =>
      addAsmOperands rest (addExp op.2.2 refs)

mutual

def addStmt : stmt → IdSet → IdSet
  | ⟨d, _⟩, refs => match d with
      | .Sskip | .Sbreak | .Scontinue | .Sgoto _ => refs
      | .Sdo e => addExp e refs
      | .Sseq s1 s2 => addStmt s2 (addStmt s1 refs)
      | .Sif e s1 s2 =>
          addStmt s2 (addStmt s1 (addExp e refs))
      | .Swhile e body | .Sdowhile body e =>
          addStmt body (addExp e refs)
      | .Sfor init e next body =>
          addStmt body
            (addStmt next
              (addExp e (addStmt init refs)))
      | .Sswitch e body => addStmt body (addExp e refs)
      | .Slabeled label body =>
          let refs := match label with
            | .Scase e _ => addExp e refs
            | _ => refs
          addStmt body refs
      | .Sreturn none => refs
      | .Sreturn (some e) => addExp e refs
      | .Sblock sl => addStmts sl refs
      | .Sdecl d => addDecl d refs
      | .Sasm _ _ outputs inputs _ =>
          addAsmOperands inputs (addAsmOperands outputs refs)

def addStmts : List stmt → IdSet → IdSet
  | [], refs => refs
  | s :: rest, refs =>
      addStmts rest (addStmt s refs)

end

def addFundef (f : fundef) (refs : IdSet) : IdSet :=
  let refs := addTyp f.fd_ret refs
  let refs := addVars f.fd_params refs
  let refs := f.fd_locals.foldl (fun acc d => addDecl d acc) refs
  addStmt f.fd_body refs

def addField (f : field) (refs : IdSet) : IdSet :=
  addTyp f.fld_typ refs

def addFields : List field → IdSet → IdSet
  | [], refs => refs
  | f :: rest, refs =>
      addFields rest (addField f refs)

def addEnum : List enumerator → IdSet → IdSet
  | [], refs => refs
  | item :: rest, refs =>
      let refs := match item.2.2 with
        | none => refs
        | some e => addExp e refs
      addEnum rest refs

/-! ## Visibility and reachability saturation -/

def visibleDecl (d : decl) : Bool :=
  match d.sto, d.ty with
  | .Storage_default, .TFun .. => false
  | .Storage_default, _ => true
  | _, _ => false

def visibleFundef (f : fundef) : Bool :=
  match f.fd_storage with
  | .Storage_default => !f.fd_inline
  | .Storage_extern => true
  | .Storage_static => false
  | .Storage_auto | .Storage_register => false

def addInitial (p : program) (refs : IdSet) : IdSet :=
  match p with
  | [] => refs
  | g :: rest =>
      let refs := match g.gdesc with
        | .Gdecl d => if visibleDecl d then addDecl d refs else refs
        | .Gfundef f => if visibleFundef f then addFundef f refs else refs
        | _ => refs
      addInitial rest refs

def addNeededOne (p : program) (refs : IdSet) : IdSet :=
  match p with
  | [] => refs
  | g :: rest =>
      let refs := match g.gdesc with
        | .Gdecl d => if idMem d.id refs then addDecl d refs else refs
        | .Gfundef f => if idMem f.fd_name refs then addFundef f refs else refs
        | .Gcompositedef _ id _ fields =>
            if idMem id refs then addFields fields refs else refs
        | .Gtypedef id t => if idMem id refs then addTyp t refs else refs
        | .Genumdef id _ items =>
            if idMem id refs || items.any (fun x => idMem x.1 refs) then
              addEnum items refs
            else refs
        | .Gcompositedecl _ _ _ | .Gpragma _ => refs
      addNeededOne rest refs

def saturate : Nat → program → IdSet → IdSet
  | 0, _, refs => refs
  | fuel + 1, p, refs =>
      let refs' := addNeededOne p refs
      if refs'.length == refs.length then refs'
      else saturate fuel p refs'

def keepGlobdecl (refs : IdSet) (g : globdecl) : Bool :=
  match g.gdesc with
  | .Gdecl d => visibleDecl d || idMem d.id refs
  | .Gfundef f => visibleFundef f || idMem f.fd_name refs
  | .Gcompositedecl _ id _ => idMem id refs
  | .Gcompositedef _ id _ _ => idMem id refs
  | .Gtypedef id _ => idMem id refs
  | .Genumdef id _ items =>
      idMem id refs || items.any (fun x => idMem x.1 refs)
  | .Gpragma _ => true

/-! ## Pure debug-removal boundary -/

/-- The two debug-table effects performed by OCaml's `remove_unused_debug`.
    No event is produced for removed composites, typedefs, or enums. -/
inductive RemovalEvent : Type where
  /-- A removed `Gdecl`, corresponding to `Debug.remove_unused`. -/
  | globalDeclaration (id : ident)
  /-- A removed `Gfundef`, corresponding to `Debug.remove_unused_function`. -/
  | functionDefinition (id : ident)
deriving Repr, DecidableEq, Inhabited

/-- Pure result of cleanup, including the ordered debug-removal boundary. -/
structure Result : Type where
  cleanedProgram : program
  /-- Events are in the order in which OCaml's `simpl_globdecls` performs
      the corresponding debug calls. -/
  removalEvents : List RemovalEvent
deriving Repr, BEq, Inhabited

def simplifyGlobdecls (p : program) (refs : IdSet)
    (accu : program) (eventsRev : List RemovalEvent) : Result :=
  match p with
  | [] =>
      { cleanedProgram := accu
        removalEvents := eventsRev.reverse }
  | g :: rest =>
      if keepGlobdecl refs g then
        simplifyGlobdecls rest refs (g :: accu) eventsRev
      else
        let eventsRev := match g.gdesc with
          | .Gdecl d => .globalDeclaration d.id :: eventsRev
          | .Gfundef f => .functionDefinition f.fd_name :: eventsRev
          | _ => eventsRev
        simplifyGlobdecls rest refs accu eventsRev

/-- Reference set used by the final filter. The proof module proves the
    sweep bound computes exactly the dependencies reachable from exports. -/
def references (p : C.program) : IdSet :=
  saturate (p.length + 1) p (addInitial p [])

/-- Remove declarations unreachable from externally visible globals and
    expose the debug-removal calls as ordered, typed events.  The cleaned AST
    retains CompCert's accumulator order; events retain effect order. -/
def programWithEvents (p : program) : Result :=
  let fuel := p.length + 1
  let refs := addInitial p []
  let refs := saturate fuel p refs
  simplifyGlobdecls p refs [] []

/-- Replay debug-removal events from left to right against an explicit debug
    collector state. -/
def replayRemovalEvents (events : List RemovalEvent)
    (state : LCC.Debug.DebugInformation.State) :
    LCC.Debug.DebugInformation.State :=
  events.foldl (fun state event =>
    match event with
    | .globalDeclaration id =>
        LCC.Debug.DebugInformation.remove_unused id state
    | .functionDefinition id =>
        LCC.Debug.DebugInformation.remove_unused_function id state) state

/-- Remove unreachable declarations and replay the corresponding debug-table
    removals in traversal order. -/
def programWithDebug (p : program) (state : LCC.Debug.DebugInformation.State) :
    program × LCC.Debug.DebugInformation.State :=
  let result := programWithEvents p
  (result.cleanedProgram, replayRemovalEvents result.removalEvents state)

/-- Remove declarations that cannot be reached from externally visible
    globals.  The result follows CompCert's source accumulator order. -/
def program (p : program) : program :=
  (programWithEvents p).cleanedProgram

/-! ## Executable regression guards -/

private def guardIdent (name : String) (stamp : Nat) : ident :=
  { name, stamp }

private def guardGlobalDecl (sto : storage) (id : ident) (line : Int) : globdecl :=
  { gdesc := .Gdecl (.mk sto id (.TInt .IInt []) none)
    gloc := ("cleanup-guard.c", line) }

private def guardGlobalFundef (sto : storage) (id : ident) (line : Int) : globdecl :=
  { gdesc := .Gfundef
      { fd_storage := sto
        fd_inline := false
        fd_name := id
        fd_attrib := []
        fd_ret := .TInt .IInt []
        fd_params := []
        fd_vararg := false
        fd_locals := []
        fd_body := .mk .Sskip ("cleanup-guard.c", line) }
    gloc := ("cleanup-guard.c", line) }

private def guardRemovedDeclAId := guardIdent "removed_a" 7001
private def guardKeptFunctionId := guardIdent "kept_function" 7002
private def guardRemovedFunctionId := guardIdent "removed_function" 7003
private def guardKeptDeclId := guardIdent "kept_decl" 7004
private def guardRemovedDeclBId := guardIdent "removed_b" 7005
private def guardUnrelatedDeclId := guardIdent "unrelated" 7006

private def guardRemovedDeclA :=
  guardGlobalDecl .Storage_static guardRemovedDeclAId 1

private def guardKeptFunction :=
  guardGlobalFundef .Storage_default guardKeptFunctionId 2

private def guardRemovedFunction :=
  guardGlobalFundef .Storage_static guardRemovedFunctionId 3

private def guardKeptDecl :=
  guardGlobalDecl .Storage_default guardKeptDeclId 4

private def guardRemovedDeclB :=
  guardGlobalDecl .Storage_static guardRemovedDeclBId 5

private def guardUnrelatedDecl :=
  guardGlobalDecl .Storage_static guardUnrelatedDeclId 6

private def guardMixedProgram : C.program :=
  [guardRemovedDeclA, guardKeptFunction, guardRemovedFunction,
    guardKeptDecl, guardRemovedDeclB]

#guard (programWithEvents guardMixedProgram).cleanedProgram ==
  [guardKeptDecl, guardKeptFunction]

#guard (programWithEvents guardMixedProgram).removalEvents ==
  [.globalDeclaration guardRemovedDeclAId,
    .functionDefinition guardRemovedFunctionId,
    .globalDeclaration guardRemovedDeclBId]

#guard program guardMixedProgram ==
  (programWithEvents guardMixedProgram).cleanedProgram

private def guardDebugState : LCC.Debug.DebugInformation.State :=
  (guardMixedProgram ++ [guardUnrelatedDecl]).foldl
    (fun state declaration =>
      LCC.Debug.DebugInformation.insert_global_declaration
        LCC.Cparser.Env.empty declaration state)
    LCC.Debug.DebugInformation.initial_state

private def guardDefinitionNames
    (state : LCC.Debug.DebugInformation.State) : List String :=
  state.definitions.map fun entry =>
    match entry.2 with
    | .GlobalVariable information => information.gvar_name
    | .Function information => information.fun_name

private def guardDefinitionStamps
    (state : LCC.Debug.DebugInformation.State) : List Int :=
  state.stamp_to_definition.map Prod.fst

private def guardDebugResult :=
  programWithDebug guardMixedProgram guardDebugState

#guard guardDebugResult.1 == [guardKeptDecl, guardKeptFunction]

#guard guardDefinitionNames guardDebugResult.2 ==
  [guardUnrelatedDeclId.name, guardKeptDeclId.name, guardKeptFunctionId.name]

#guard guardDefinitionStamps guardDebugResult.2 ==
  [Int.ofNat guardUnrelatedDeclId.stamp,
    Int.ofNat guardKeptDeclId.stamp,
    Int.ofNat guardKeptFunctionId.stamp]

end LCC.Cparser.Cleanup
