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

private def addId (id : ident) (s : IdSet) : IdSet :=
  if idMem id s then s else id :: s

private def addAll (ids : List ident) (s : IdSet) : IdSet :=
  ids.foldl (fun acc id => addId id acc) s

/-! ## Traversing C syntax and collecting references -/

mutual

private def addTypFuel : Nat → typ → IdSet → IdSet
  | 0, _, refs => refs
  | fuel + 1, .TPtr t _, refs => addTypFuel fuel t refs
  | fuel + 1, .TArray t _ _, refs => addTypFuel fuel t refs
  | fuel + 1, .TFun result none _ _, refs => addTypFuel fuel result refs
  | fuel + 1, .TFun result (some params) _ _, refs =>
      addVarsFuel fuel params (addTypFuel fuel result refs)
  | _ + 1, .TNamed id _, refs => addId id refs
  | _ + 1, .TStruct id _, refs => addId id refs
  | _ + 1, .TUnion id _, refs => addId id refs
  | _ + 1, .TEnum id _, refs => addId id refs
  | _ + 1, _, refs => refs

private def addVarsFuel : Nat → List (ident × typ) → IdSet → IdSet
  | 0, _, refs => refs
  | _ + 1, [], refs => refs
  | fuel + 1, (_, t) :: rest, refs =>
      addVarsFuel fuel rest (addTypFuel fuel t refs)

end

mutual

private def addInitFuel : Nat → init → IdSet → IdSet
  | 0, _, refs => refs
  | fuel + 1, .Init_single e, refs => addExpFuel fuel e refs
  | fuel + 1, .Init_array il, refs => addInitsFuel fuel il refs
  | fuel + 1, .Init_struct id il, refs =>
      addInitsWithFieldsFuel fuel id il refs
  | fuel + 1, .Init_union id _ i, refs =>
      addInitFuel fuel i (addId id refs)

private def addInitsFuel : Nat → List init → IdSet → IdSet
  | 0, _, refs => refs
  | _ + 1, [], refs => refs
  | fuel + 1, i :: rest, refs =>
      addInitsFuel fuel rest (addInitFuel fuel i refs)

private def addInitsWithFieldsFuel : Nat → ident → List (field × init) → IdSet → IdSet
  | 0, _, _, refs => refs
  | _ + 1, id, [], refs => addId id refs
  | fuel + 1, id, (_, i) :: rest, refs =>
      addInitsWithFieldsFuel fuel id rest (addInitFuel fuel i refs)

private def addExpFuel : Nat → exp → IdSet → IdSet
  | 0, _, refs => refs
  | fuel + 1, e, refs =>
      let refs := addTypFuel fuel e.etyp refs
      match e.edesc with
      | .EConst (.CEnum id _) => addId id refs
      | .EConst _ => refs
      | .ESizeof t | .EAlignof t => addTypFuel fuel t refs
      | .EVar id => addId id refs
      | .EUnop _ e1 => addExpFuel fuel e1 refs
      | .EBinop _ e1 e2 _ =>
          addExpFuel fuel e2 (addExpFuel fuel e1 refs)
      | .EConditional e1 e2 e3 =>
          addExpFuel fuel e3 (addExpFuel fuel e2 (addExpFuel fuel e1 refs))
      | .ECast t e1 => addExpFuel fuel e1 (addTypFuel fuel t refs)
      | .ECompound t i => addInitFuel fuel i (addTypFuel fuel t refs)
      | .ECall fn args =>
          addExpsFuel fuel args (addExpFuel fuel fn refs)

private def addExpsFuel : Nat → List exp → IdSet → IdSet
  | 0, _, refs => refs
  | _ + 1, [], refs => refs
  | fuel + 1, e :: rest, refs =>
      addExpsFuel fuel rest (addExpFuel fuel e refs)

end

private def addDeclFuel (fuel : Nat) (d : decl) (refs : IdSet) : IdSet :=
  let refs := addTypFuel fuel d.ty refs
  match d.init with
  | none => refs
  | some i => addInitFuel fuel i refs

private def addAsmOperandsFuel : Nat → List asm_operand → IdSet → IdSet
  | 0, _, refs => refs
  | _ + 1, [], refs => refs
  | fuel + 1, op :: rest, refs =>
      addAsmOperandsFuel fuel rest (addExpFuel fuel op.2.2 refs)

mutual

private def addStmtFuel : Nat → stmt → IdSet → IdSet
  | 0, _, refs => refs
  | fuel + 1, s, refs => match s.sdesc with
      | .Sskip | .Sbreak | .Scontinue | .Sgoto _ => refs
      | .Sdo e => addExpFuel fuel e refs
      | .Sseq s1 s2 => addStmtFuel fuel s2 (addStmtFuel fuel s1 refs)
      | .Sif e s1 s2 =>
          addStmtFuel fuel s2 (addStmtFuel fuel s1 (addExpFuel fuel e refs))
      | .Swhile e body | .Sdowhile body e =>
          addStmtFuel fuel body (addExpFuel fuel e refs)
      | .Sfor init e next body =>
          addStmtFuel fuel body
            (addStmtFuel fuel next
              (addExpFuel fuel e (addStmtFuel fuel init refs)))
      | .Sswitch e body => addStmtFuel fuel body (addExpFuel fuel e refs)
      | .Slabeled label body =>
          let refs := match label with
            | .Scase e _ => addExpFuel fuel e refs
            | _ => refs
          addStmtFuel fuel body refs
      | .Sreturn none => refs
      | .Sreturn (some e) => addExpFuel fuel e refs
      | .Sblock sl => addStmtsFuel fuel sl refs
      | .Sdecl d => addDeclFuel fuel d refs
      | .Sasm _ _ outputs inputs _ =>
          addAsmOperandsFuel fuel inputs (addAsmOperandsFuel fuel outputs refs)

private def addStmtsFuel : Nat → List stmt → IdSet → IdSet
  | 0, _, refs => refs
  | _ + 1, [], refs => refs
  | fuel + 1, s :: rest, refs =>
      addStmtsFuel fuel rest (addStmtFuel fuel s refs)

end

private def addFundefFuel (fuel : Nat) (f : fundef) (refs : IdSet) : IdSet :=
  let refs := addTypFuel fuel f.fd_ret refs
  let refs := addVarsFuel fuel f.fd_params refs
  let refs := f.fd_locals.foldl (fun acc d => addDeclFuel fuel d acc) refs
  addStmtFuel fuel f.fd_body refs

private def addFieldFuel (fuel : Nat) (f : field) (refs : IdSet) : IdSet :=
  addTypFuel fuel f.fld_typ refs

private def addFieldsFuel : Nat → List field → IdSet → IdSet
  | 0, _, refs => refs
  | _ + 1, [], refs => refs
  | fuel + 1, f :: rest, refs =>
      addFieldsFuel fuel rest (addFieldFuel fuel f refs)

private def addEnumFuel : Nat → List enumerator → IdSet → IdSet
  | 0, _, refs => refs
  | _ + 1, [], refs => refs
  | fuel + 1, item :: rest, refs =>
      let refs := match item.2.2 with
        | none => refs
        | some e => addExpFuel fuel e refs
      addEnumFuel fuel rest refs

private def addDeclAt (d : decl) (refs : IdSet) : IdSet :=
  addDeclFuel (Cutil.decl_budget d) d refs

private def addFundefAt (f : fundef) (refs : IdSet) : IdSet :=
  addFundefFuel (Cutil.fundef_budget f) f refs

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

private def addInitial (p : program) (refs : IdSet) : IdSet :=
  match p with
  | [] => refs
  | g :: rest =>
      let refs := match g.gdesc with
        | .Gdecl d => if visibleDecl d then addDeclAt d refs else refs
        | .Gfundef f => if visibleFundef f then addFundefAt f refs else refs
        | _ => refs
      addInitial rest refs

private def addNeededOne (p : program) (refs : IdSet) : IdSet :=
  match p with
  | [] => refs
  | g :: rest =>
      let refs := match g.gdesc with
        | .Gdecl d => if idMem d.id refs then addDeclAt d refs else refs
        | .Gfundef f => if idMem f.fd_name refs then addFundefAt f refs else refs
        | .Gcompositedef _ id _ fields =>
            if idMem id refs then addFieldsFuel (Cutil.budget_of_nodes fields.length) fields refs else refs
        | .Gtypedef id t => if idMem id refs then addTypFuel 10000 t refs else refs
        | .Genumdef id _ items =>
            if idMem id refs || items.any (fun x => idMem x.1 refs) then
              addEnumFuel (Cutil.budget_of_nodes (Cutil.enumerators_nodes items)) items refs
            else refs
        | .Gcompositedecl _ _ _ | .Gpragma _ => refs
      addNeededOne rest refs

private def saturate : Nat → program → IdSet → IdSet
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

/-- Reference set used by the final filter. The proof module reasons separately
    about filtering and about the coverage of this bounded traversal. -/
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
