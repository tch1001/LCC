/-
  LCC — Lean C Compiler
  Port of the executable, source-level parts of `driver/Interp.ml`.

  CompCert's OCaml interpreter keeps its configuration, formatter state, and
  external world in process-global references.  This port makes those pieces
  explicit.  The semantic transition relation and its verified executable
  animation remain in `Csem`/`Cexec`; this module supplies the interpreter's
  event/world adapter, main-function fixup, and non-exiting step result.
-/
import LCC.Cfrontend.Cexec
import LCC.Cfrontend.PrintCsyntax
import LCC.Backend.PrintAST
import LCC.Backend.PrintAsmaux

namespace LCC
namespace Interp

open Ctypes Csyntax Csem

/-! ## Interpreter configuration and event rendering -/

inductive Mode : Type where
  | First
  | Random
  | All
  deriving DecidableEq, Repr, Inhabited

structure Config : Type where
  trace : Nat := 1
  mode : Mode := .First
  deriving Repr, Inhabited

private def signedWithPlus (n : Int) : String :=
  if n < 0 then toString n else "+" ++ toString n

/-- Render an identifier and pointer offset as used by `print_id_ofs`. -/
def print_id_ofs (atom : Ident → String) (id : Ident) (ofs : Ptrofs) : String :=
  let n := I64.signed ofs
  " " ++ atom id ++ if n = 0 then "" else signedWithPlus n

/-- Render an observable event value without exposing raw memory blocks. -/
def print_eventval (atom : Ident → String) : Eventval → String
  | .EVint n => PrintAsmaux.coqint n
  | .EVfloat f => PrintAsmaux.float_F15 f
  | .EVsingle f => PrintAsmaux.single_F15 f
  | .EVlong n => PrintAsmaux.coqint64 n ++ "LL"
  | .EVptr_global id ofs => "&" ++ print_id_ofs atom id ofs

private def joinEventvals (atom : Ident → String) : List Eventval → String
  | [] => ""
  | v :: vs =>
      print_eventval atom v ++
        (if vs.isEmpty then "" else ", " ++ joinEventvals atom vs)

/-- Render an observable event in the format used by the CompCert interpreter. -/
def print_event (atom : Ident → String) : Event → String
  | .Event_syscall id args res =>
      "extcall " ++ id ++ "(" ++ joinEventvals atom args ++ ") -> " ++
        print_eventval atom res
  | .Event_vload chunk id ofs res =>
      "volatile load " ++ PrintAST.name_of_chunk chunk ++ "[&" ++ atom id ++
        signedWithPlus (I64.signed ofs) ++ "] -> " ++ print_eventval atom res
  | .Event_vstore chunk id ofs arg =>
      "volatile store " ++ PrintAST.name_of_chunk chunk ++ "[&" ++ atom id ++
        signedWithPlus (I64.signed ofs) ++ "] <- " ++ print_eventval atom arg
  | .Event_annot text args =>
      "annotation \"" ++ text ++ "\" " ++ joinEventvals atom args

def print_event_list (atom : Ident → String) (events : Trace) : String :=
  String.intercalate ", " (events.map (print_event atom))

/-! ## Event/world replay -/

/-- Apply the memory effect of one recorded world action. -/
private def applyWorldAction (ge : Csem.genv) : WorldAction → Mem → Option Mem
  | .vstore chunk id ofs ev, m => do
      let b ← Genv.find_symbol ge.genv_genv id
      let v ← Cexec.val_of_eventval ge ev (type_of_chunk chunk)
      Mem.store chunk m b (POfs.unsigned ofs) v
  | _, m => some m

/- World histories are newest-first (`Determinism.World.after` prepends), so
  the recursive order below replays the oldest action before the newest. -/
private def memoryAfter (ge : Csem.genv) (base : Mem) : List WorldAction → Option Mem
  | [] => some base
  | action :: history => do
      let m ← memoryAfter ge base history
      applyWorldAction ge action m

/-- Build the deterministic world used by the interpreter.

    The Lean `World` interface records completed stores in its history rather
    than closing over a mutable memory.  `memoryAfter` reconstructs the source
    interpreter's current world memory from that history, preserving the
    volatile-load/store behavior while keeping the definition pure. -/
def world (ge : Csem.genv) (base : Mem) : World where
  io := fun _ _ _ => none
  vload := fun history chunk id ofs => do
    let m ← memoryAfter ge base history
    let b ← Genv.find_symbol ge.genv_genv id
    let v ← Mem.load chunk m b (POfs.unsigned ofs)
    Cexec.eventval_of_val ge v (type_of_chunk chunk)
  vstore := fun history chunk id ofs ev => do
    let m ← memoryAfter ge base history
    let b ← Genv.find_symbol ge.genv_genv id
    let v ← Cexec.val_of_eventval ge ev (type_of_chunk chunk)
    let _ ← Mem.store chunk m b (POfs.unsigned ofs) v
    some ()
  history := []

/-- Replay a finite event trace, returning `none` when the world rejects it. -/
def do_event (w : World) : Event → Option World
  | .Event_vstore chunk id ofs value =>
      nextworld_vstore w chunk id ofs value
  | _ => some w

def do_events (w : World) : Trace → Option World
  | [] => some w
  | event :: events => do
      let w' ← do_event w event
      do_events w' events

/-! ## External-argument conversion -/

/-- Convert a C value to an observable external-call argument. -/
def convert_external_arg (ge : Csem.genv) (v : Val) (_ty : Ctypes.type) :
    Option Eventval :=
  match v with
  | .Vint i => some (.EVint i)
  | .Vfloat f => some (.EVfloat f)
  | .Vsingle f => some (.EVsingle f)
  | .Vlong n => some (.EVlong n)
  | .Vptr b ofs =>
      (Genv.invert_symbol ge.genv_genv b).map (fun id => .EVptr_global id ofs)
  | .Vundef => none

def convert_external_args (ge : Csem.genv) :
    List Val → List Ctypes.type → Option (List Eventval)
  | [], [] => some []
  | v :: vs, ty :: tys => do
      let ev ← convert_external_arg ge v ty
      let evs ← convert_external_args ge vs tys
      some (ev :: evs)
  | _, _ => none

/-! ## Program/world preparation -/

/-- The interpreter world program preserves functions, makes volatile globals
    writable, and clears initialization of all other globals. -/
def world_program (prog : Csyntax.program) : Csyntax.program :=
  let changeDef : Ident × Globdef (Csyntax.fundef) Ctypes.type →
      Ident × Globdef (Csyntax.fundef) Ctypes.type
    | (id, .Gvar gv) =>
        let gv' :=
          if gv.gvar_volatile then
            { gv with gvar_readonly := false, gvar_volatile := false }
          else
            { gv with gvar_init := [] }
        (id, .Gvar gv')
    | (id, .Gfun fd) => (id, .Gfun fd)
  { prog with prog_defs := prog.prog_defs.map changeDef }

/-- Add a generated internal `%main%` function under an explicitly supplied
    atom.  Atom allocation is kept outside this pure transformation. -/
def change_main_function (prog : Csyntax.program) (newMainId : Ident)
    (newMainFn : Csyntax.function) : Csyntax.program :=
  { prog with
    prog_main := newMainId
    prog_defs := (newMainId, .Gfun (.Internal newMainFn)) :: prog.prog_defs }

def call_main3_function (mainId : Ident) (mainTy : Ctypes.type) : Csyntax.function :=
  let mainVar := .Evalof (.Evar mainId mainTy) mainTy
  let arg := .Eval (.Vint (I32.repr 0)) type_int32s
  { fn_return := type_int32s
    fn_callconv := cc_default
    fn_params := []
    fn_vars := []
    fn_body := .Sreturn (some (.Ecall mainVar
      (.Econs arg (.Econs arg .Enil)) type_int32s)) }

def call_other_main_function (mainId : Ident) (mainTy mainTyRes : Ctypes.type) :
    Csyntax.function :=
  let mainVar := .Evalof (.Evar mainId mainTy) mainTy
  { fn_return := type_int32s
    fn_callconv := cc_default
    fn_params := []
    fn_vars := []
    fn_body := .Ssequence
      (.Sdo (.Ecall mainVar .Enil mainTyRes))
      (.Sreturn (some (.Eval (.Vint (I32.repr 0)) type_int32s))) }

def find_main_function (name : Ident) :
    List (Ident × Globdef Csyntax.fundef Ctypes.type) → Option Csyntax.fundef
  | [] => none
  | (id, .Gfun fd) :: defs => if id = name then some fd else find_main_function name defs
  | (_, .Gvar _) :: defs => find_main_function name defs

/-- Adapt the source program's entry point to Csem's required `int main(void)`.
    `none` represents the source diagnostic cases (missing or wrong entry type). -/
def fixup_main (prog : Csyntax.program) (generatedMainId : Ident) :
    Option Csyntax.program :=
  match find_main_function prog.prog_main prog.prog_defs with
  | none => none
  | some mainFd =>
      let mainTy := Csyntax.type_of_fundef mainFd
      if mainTy = .Tfunction [] type_int32s cc_default then
        some prog
      else
        match mainTy with
        | .Tfunction [ .Tint _ _ _,
            .Tpointer (.Tpointer (.Tint .I8 _ _) _) _ ] (.Tint _ _ _) _ =>
            some (change_main_function prog generatedMainId
              (call_main3_function prog.prog_main mainTy))
        | .Tfunction [] tyRes _ =>
            some (change_main_function prog generatedMainId
              (call_other_main_function prog.prog_main mainTy tyRes))
        | _ => none

/-! ## Verified executable stepping, without process exits -/

structure Successor : Type where
  rule : String
  trace : Trace
  state : Csem.state
  world : World

inductive StepResult : Type where
  | terminated (code : Int32)
  | stuck
  | successors (steps : List Successor)

private def hasStuck : List Cexec.transition → Bool
  | [] => false
  | .TR _ _ .Stuckstate :: _ => true
  | _ :: rest => hasStuck rest

private def transitionSuccessor (w : World) : Cexec.transition → Option Successor
  | .TR rule trace state => do
      let w' ← do_events w trace
      some { rule := rule, trace := trace, state := state, world := w' }

/-- Execute exactly one interpreter step.  Unlike the OCaml source this never
    calls `exit`; termination, undefined behavior, and successors are data. -/
def do_step (ge : Csem.genv) (external inlineAsm : Cexec.ExternalRunner)
    (w : World) (s : Csem.state) : StepResult :=
  match Cexec.at_final_state s with
  | some code => .terminated code
  | none =>
      let transitions := Cexec.do_step ge external inlineAsm w s
      if transitions.isEmpty || hasStuck transitions then
        .stuck
      else
        match transitions.mapM (transitionSuccessor w) with
        | some steps => .successors steps
        | none => .stuck

def choose (mode : Mode) (index : Nat) (steps : List Successor) : Option Successor :=
  match mode, steps with
  | _, [] => none
  | .First, step :: _ => some step
  | .Random, _ => steps[index % steps.length]?
  | .All, _ => none

/-! ## Bounded all-successor exploration -/

structure FrontierState : Type where
  id : Nat
  state : Csem.state
  world : World

structure AllTransition : Type where
  sourceId : Nat
  rule : String
  targetId : Nat

structure ExplorationReport : Type where
  transitions : List AllTransition
  terminated : List (Nat × Int32)
  stuck : List Nat
  frontier : List FrontierState

private structure FrontierAdvance : Type where
  next : List FrontierState
  transitions : List AllTransition
  terminated : List (Nat × Int32)
  stuck : List Nat
  nextId : Nat

private def assignSuccessors (sourceId : Nat) :
    Nat → List Successor → Nat × List FrontierState × List AllTransition
  | nextId, [] => (nextId, [], [])
  | nextId, step :: rest =>
      let target : FrontierState :=
        { id := nextId, state := step.state, world := step.world }
      let (nextId', states, transitions) := assignSuccessors sourceId (nextId + 1) rest
      (nextId', target :: states,
        { sourceId := sourceId, rule := step.rule, targetId := target.id } :: transitions)

private def advanceFrontier (ge : Csem.genv) (external inlineAsm : Cexec.ExternalRunner)
    (frontier : List FrontierState) (nextId : Nat) : FrontierAdvance :=
  match frontier with
  | [] => { next := [], transitions := [], terminated := [], stuck := [], nextId := nextId }
  | entry :: rest =>
      let head : FrontierAdvance :=
        match do_step ge external inlineAsm entry.world entry.state with
        | .terminated code =>
            { next := [], transitions := [], terminated := [(entry.id, code)], stuck := [],
              nextId := nextId }
        | .stuck =>
            { next := [], transitions := [], terminated := [], stuck := [entry.id], nextId := nextId }
        | .successors steps =>
            let (nextId', states, transitions) := assignSuccessors entry.id nextId steps
            { next := states, transitions := transitions, terminated := [], stuck := [],
              nextId := nextId' }
      let tail := advanceFrontier ge external inlineAsm rest head.nextId
      { next := head.next ++ tail.next
        transitions := head.transitions ++ tail.transitions
        terminated := head.terminated ++ tail.terminated
        stuck := head.stuck ++ tail.stuck
        nextId := tail.nextId }

private def firstUnusedId : List FrontierState → Nat
  | [] => 0
  | entry :: rest => max (entry.id + 1) (firstUnusedId rest)

/-- Explore every successor for a bounded number of rounds.

    CompCert's OCaml `All` mode deduplicates states with a structural map and
    runs until the frontier is empty.  `Csem.state` intentionally has no
    executable equality (its memory contains proof-carrying fields), so this
    Lean boundary keeps all successors and makes the round bound explicit.
    It therefore never silently identifies distinct states: callers can use
    the returned IDs and transitions to perform a separately verified
    deduplication once a target-specific state comparator is supplied. -/
def explore_all_fuel (fuel : Nat) (ge : Csem.genv)
    (external inlineAsm : Cexec.ExternalRunner)
    (initial : List FrontierState) : ExplorationReport :=
  let rec loop : Nat → List FrontierState → Nat → ExplorationReport → ExplorationReport
    | 0, frontier, _, report => { report with frontier := frontier }
    | fuel + 1, frontier, nextId, report =>
        let advanced := advanceFrontier ge external inlineAsm frontier nextId
        let report' : ExplorationReport :=
          { transitions := report.transitions ++ advanced.transitions
            terminated := report.terminated ++ advanced.terminated
            stuck := report.stuck ++ advanced.stuck
            frontier := advanced.next }
        if advanced.next.isEmpty then
          { report' with frontier := [] }
        else
          loop fuel advanced.next advanced.nextId report'
  loop fuel initial (firstUnusedId initial)
    { transitions := [], terminated := [], stuck := [], frontier := initial }

structure Initial : Type where
  program : Csyntax.program
  ge : Csem.genv
  state : Csem.state
  world : World

/-- Prepare a program for execution, including the source interpreter's
    separate world memory.  The caller supplies the atom chosen for `%main%`. -/
def prepare (prog : Csyntax.program) (generatedMainId : Ident) :
    Option Initial := do
  let prog' ← fixup_main prog generatedMainId
  let worldProg := world_program prog'
  let worldGe := Csem.globalenv worldProg
  let worldMem ← Genv.init_mem (Ctypes.program_of_program worldProg)
  let (ge, state) ← Cexec.do_initial_state prog'
  some { program := prog', ge := ge, state := state, world := (world worldGe worldMem) }

/-! ## Focused contracts -/

#guard print_id_ofs (fun _ => "main") (.xH) (POfs.zero) == " main"
#guard print_id_ofs (fun _ => "main") (.xH) (POfs.repr (-1)) == " main-1"
#guard print_eventval (fun _ => "main") (.EVlong (I64.repr 7)) == "7LL"
#guard print_event (fun _ => "main")
    (.Event_annot "hello" [.EVint (I32.repr 1)]) == "annotation \"hello\" 1"
#guard print_event (fun _ => "main")
    (.Event_vload .Mint8unsigned (.xH) (POfs.repr (-1)) (.EVint (I32.repr 0))) ==
      "volatile load int8u[&main-1] -> 0"
#guard (convert_external_args
    ({ genv_genv := Genv.empty_genv [],
       genv_cenv := PTree.empty Ctypes.composite } : Csem.genv)
    [] []) == some []
end Interp
end LCC
