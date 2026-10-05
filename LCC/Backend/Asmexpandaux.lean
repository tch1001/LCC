/-
  LCC — Lean C Compiler
  Port of backend/Asmexpandaux.ml (OCaml, unverified in CompCert too) —
  utility functions used for the expansion of built-ins and some
  pseudo-instructions, shared by the per-target `Asmexpand` modules.
  Source of truth: /home/degen2/lcc/backend/Asmexpandaux.ml (249 lines),
  /home/degen2/lcc/backend/Asmexpandaux.mli (59 lines).

  UNVERIFIED GLUE: applied after the verified pipeline (`Asmgen`) and
  before printing.  No proofs live here.  Progress notes:
  docs/progress/Asmexpand.md.

  The OCaml module keeps its state in global `ref`s (`current_code`,
  `current_function`, `next_label`).  Here that state is an `Emitter`
  record threaded through the `EmitM` monad (`StateT Emitter (Except
  String)`); the `Except String` layer plays the role of the OCaml
  exceptions (`Asmexpand.Error`, `invalid_arg`, `assert false`).
-/
import LCC.Cfrontend.Atoms
import LCC.Debug.DebugInformation
import LCC.X86.Asm
import LCC.Driver.Compopts
import LCC.Lib.Iteration

namespace LCC
namespace Asmexpandaux

open Asm

/-! ## Symbol interning

  `Asmexpand` emits calls to run-time helpers by name
  (`intern_string "__compcert_va_saveregs"` in OCaml, via `Camlcoq`).
  `Ident` is `Pos` in LCC and there is no global atom table, so the
  string → ident mapping is an oracle supplied by the executable driver,
  in the style of `SelectOp.SymbolRelocationOracle`. -/

/-- Constructive interface for `Camlcoq.intern_string`. -/
class InternStringOracle : Type where
  intern_string : String → Ident

/-- `Camlcoq.intern_string`. -/
def intern_string [o : InternStringOracle] (s : String) : Ident :=
  o.intern_string s

/-! ## Emitter state -/

/-- `Asmexpandaux.dummy_function`:
    `{ fn_code = []; fn_sig = signature_main }`. -/
def dummy_function : Function := { fn_sig := signature_main, fn_code := [] }

/-- The mutable state of `Asmexpandaux.ml` (and the two stack-size refs
    of `Asmexpand.ml` / `PrintAsmaux.ml`), as a record. -/
structure Emitter : Type where
  /-- `current_code`: the expanded code, **in reverse order**
      (OCaml conses on emit and reverses in `get_current_function`). -/
  current_code : List Instruction := []
  /-- `current_function`. -/
  current_function : Function := dummy_function
  /-- `next_label`: cached next fresh label, computed on demand. -/
  next_label : Option label := none
  /-- `Asmexpand.current_function_stacksize` (an `int64 ref` in OCaml;
      `PrintAsmaux.current_function_stacksize` is its `int32` twin used by
      the 32-bit code paths).  Set by `Pallocframe`, read by `va_start`. -/
  current_function_stacksize : Int := 0
  /-- Pure state of the debug-information collector.  Legacy expansion uses
      no-op hooks and ignores this field; debug-aware entry points seed and
      return it explicitly. -/
  debug_state : Debug.DebugInformation.State :=
    Debug.DebugInformation.initial_state

instance : Inhabited Emitter := ⟨{}⟩

/-- The expansion monad: emitter state plus failure. -/
abbrev EmitM := StateT Emitter (Except String)

/-- Run an `EmitM` computation from the pristine emitter state
    (`current_function = dummy_function`, empty buffer). -/
def EmitM.run' (m : EmitM α) : Except String α :=
  (m.run {}).map Prod.fst

/-- Run an emitter computation with an explicit debug collector state and
    return the state produced by its hooks. -/
def EmitM.runWithDebug (m : EmitM α) (debugState : Debug.DebugInformation.State) :
    Except String (α × Debug.DebugInformation.State) :=
  (m.run { debug_state := debugState }).map fun (value, emitter) =>
    (value, emitter.debug_state)

/-! ## Buffering the expanded code -/

/-- `Asmexpandaux.emit`: append an instruction to the buffer. -/
def emit (i : Instruction) : EmitM Unit :=
  modify fun s => { s with current_code := i :: s.current_code }

/-! ## Generation of fresh labels -/

/-- `Asmexpandaux.new_label`: on first use, scan the current function for
    the largest label and start after it (`P.lt l next`, `P.succ l`);
    afterwards, count up. -/
def new_label : EmitM label := do
  let s ← get
  let lbl :=
    match s.next_label with
    | some l => l
    | none =>
      s.current_function.fn_code.foldl
        (fun next instr =>
          match instr with
          | .Plabel l => if l.toNat < next.toNat then next else l.succ
          | _ => next)
        Pos.xH
  set { s with next_label := some lbl.succ }
  return lbl

/-! ## Current function -/

/-- `Asmexpandaux.set_current_function`: install `f`, reset the label
    cache and the code buffer. -/
def set_current_function (f : Function) : EmitM Unit :=
  modify fun s =>
    { s with current_function := f, next_label := none, current_code := [] }

/-- `Asmexpandaux.get_current_function_args`. -/
def get_current_function_args : EmitM (List Typ) := do
  return proj_sig_args (← get).current_function.fn_sig

/-- `Asmexpandaux.is_current_function_variadic`. -/
def is_current_function_variadic : EmitM Bool := do
  return (← get).current_function.fn_sig.sig_cc.cc_vararg.isSome

/-- `Asmexpandaux.get_current_function_sig`. -/
def get_current_function_sig : EmitM Signature := do
  return (← get).current_function.fn_sig

/-- `Asmexpandaux.get_current_function`: the current function with its
    code replaced by the (reversed) buffer; resets to `dummy_function`. -/
def get_current_function : EmitM Function := do
  let s ← get
  let c := s.current_code.reverse
  let fn := s.current_function
  set_current_function dummy_function
  return { fn with fn_code := c }

/-! ## Expand function for debug information

  The OCaml `expand_debug` drives the `Debug` module (DWARF scope/live-range
  bookkeeping), which is not ported.  The code-shaping part of
  `expand_debug` (dropping kind-2 debug builtins, materialising labels for
  live ranges and scopes, moving trailing debug annotations) is ported
  verbatim; the `Debug.*` side effects are routed through `DebugHooks`,
  whose default is "do nothing". -/

/-- The `Debug.*` entry points used by `expand_debug`/`expand_scope`.
    Arguments follow the OCaml call sites. -/
structure DebugHooks : Type where
  /-- `Debug.open_scope id scope lbl`. -/
  open_scope : Ident → Int → label → EmitM Unit := fun _ _ _ => pure ()
  /-- `Debug.close_scope id scope lbl`. -/
  close_scope : Ident → Int → label → EmitM Unit := fun _ _ _ => pure ()
  /-- `Debug.start_live_range (id, txt) lbl (sp, arg)`. -/
  start_live_range : Ident → Ident → label → Int × BuiltinArg Int → EmitM Unit :=
    fun _ _ _ _ => pure ()
  /-- `Debug.end_live_range (id, txt) lbl`. -/
  end_live_range : Ident → Ident → label → EmitM Unit := fun _ _ _ => pure ()
  /-- `Debug.stack_variable (id, txt) (sp, arg)`. -/
  stack_variable : Ident → Ident → Int × BuiltinArg Int → EmitM Unit :=
    fun _ _ _ => pure ()

/-- Lift one pure `DebugInformation` collector action into the emitter. -/
private def runDebugInformation (action : Debug.DebugInformation.M Unit) : EmitM Unit :=
  modify fun emitter =>
    let (_, debugState) := action emitter.debug_state
    { emitter with debug_state := debugState }

/-- Adapt the five source `Debug.*` callbacks used by `Asmexpandaux.ml` to
    the explicit-state `DebugInformation.Implem` interface. -/
def DebugHooks.ofDebugInformation
    (debug : Debug.DebugInformation.Implem := Debug.DebugInformation.default_debug) :
    DebugHooks where
  open_scope := fun id scope lbl =>
    runDebugInformation (debug.open_scope id scope lbl)
  close_scope := fun id scope lbl =>
    runDebugInformation (debug.close_scope id scope lbl)
  start_live_range := fun id var lbl location =>
    runDebugInformation (debug.start_live_range (id, var) lbl location)
  end_live_range := fun id var lbl =>
    runDebugInformation (debug.end_live_range (id, var) lbl)
  stack_variable := fun id var location =>
    runDebugInformation (debug.stack_variable (id, var) location)

/-- `Asmexpandaux.expand_scope id lbl oldscopes newscopes`: open the scopes
    of `newscopes` not in `oldscopes`, close those of `oldscopes` not in
    `newscopes`. -/
def expand_scope (hooks : DebugHooks) (id : Ident) (lbl : label)
    (oldscopes newscopes : List Int) : EmitM Unit := do
  let opening := newscopes.filter (fun a => !oldscopes.contains a)
  let closing := oldscopes.filter (fun a => !newscopes.contains a)
  for i in opening do hooks.open_scope id i lbl
  for i in closing do hooks.close_scope id i lbl

/-- `Asmexpandaux.translate_annot sp preg_to_dwarf annot`: translate the
    first argument of a debug annotation into a DWARF location, if it
    denotes a register or a stack slot. -/
def translate_annot (sp : Int) (preg_to_dwarf : preg → Int)
    (annot : List (BuiltinArg preg)) : Option (Int × BuiltinArg Int) :=
  let rec aux : BuiltinArg preg → Option (Int × BuiltinArg Int)
    | .BA x => some (sp, .BA (preg_to_dwarf x))
    | .BA_int _ | .BA_long _ | .BA_float _ | .BA_single _
    | .BA_loadglobal _ _ _ | .BA_addrglobal _ _ | .BA_loadstack _ _
    | .BA_addptr _ _ => none
    | .BA_addrstack ofs => some (sp, .BA_addrstack ofs)
    | .BA_splitlong hi lo =>
      match aux hi, aux lo with
      | some (_, hi), some (_, lo) => some (sp, .BA_splitlong hi lo)
      | _, _ => none
  match annot with
  | [] => none
  | a :: _ => aux a

/-- `Asmexpandaux.builtin_nop`: `Pbuiltin(EF_builtin("__builtin_nop", …))`. -/
def builtin_nop : Instruction :=
  let signature : Signature := { sig_args := [], sig_res := .Xvoid, sig_cc := cc_default }
  .Pbuiltin (.EF_builtin "__builtin_nop" signature) [] .BR_none

/-- `Asmexpandaux.lbl_follows`: does a label follow (skipping debug
    builtins)? -/
def lbl_follows : List Instruction → Bool
  | .Pbuiltin (.EF_debug _ _ _) _ _ :: rest => lbl_follows rest
  | .Plabel _ :: _ => true
  | _ => false

/-- Fuelled implementation of `expand_debug`.  The source routine consumes
    one instruction from its input on every recursive call; explicit list
    fuel makes that fact visible to the kernel while preserving its stateful
    label/debug-hook behaviour. -/
private def expand_debug_fuel (fuel : Nat) (hooks : DebugHooks) (id : Ident)
    (sp : Int) (preg : preg → Int) (simple : Instruction → EmitM Unit)
    (l : List Instruction) : EmitM Unit := do
  let get_lbl : Option label → EmitM label
    | none => do
      let lbl ← new_label
      emit (.Plabel lbl)
      return lbl
    | some lbl => pure lbl
  let rec aux (fuel : Nat) (lbl : Option label) (scopes : List Int)
      (l : List Instruction) : EmitM Unit :=
    match fuel with
    | 0 => pure ()
    | fuel + 1 =>
      match l with
      | [] => pure ()
      | i :: rest => do
        match i with
        | .Pbuiltin (.EF_debug kind txt _x) args _ =>
          match kind.toNat with
          | 1 =>
            emit i; aux fuel lbl scopes rest
          | 2 =>
            aux fuel lbl scopes rest
          | 3 =>
            match translate_annot sp preg args with
            | some a =>
              let lbl ← get_lbl lbl
              hooks.start_live_range id txt lbl a
              aux fuel (some lbl) scopes rest
            | none => aux fuel lbl scopes rest
          | 4 =>
            let lbl ← get_lbl lbl
            hooks.end_live_range id txt lbl
            aux fuel (some lbl) scopes rest
          | 5 =>
            match translate_annot sp preg args with
            | some a =>
              hooks.stack_variable id txt a
              aux fuel lbl scopes rest
            | _ => aux fuel lbl scopes rest
          | 6 =>
            let lbl ← get_lbl lbl
            let scopes' ← args.mapM fun
              | .BA_int x => pure (I32.signed x)
              | _ => throw "Asmexpandaux.expand_debug: ill-formed scope annotation"
            expand_scope hooks id lbl scopes scopes'
            aux fuel (some lbl) scopes' rest
          | _ =>
            aux fuel none scopes rest
        | .Pbuiltin (.EF_annot kind _ _) _ _ =>
          simple i
          if kind.toNat = 2 && lbl_follows rest then simple builtin_nop
          aux fuel none scopes rest
        | .Plabel lbl =>
          simple (.Plabel lbl); aux fuel (some lbl) scopes rest
        | _ =>
          simple i; aux fuel none scopes rest
  -- We need to move all closing debug annotations before the last real
  -- statement.
  let rec move_debug (acc bcc : List Instruction) :
      List Instruction → List Instruction
    | (i@(.Pbuiltin (.EF_debug kind _ _) _ _)) :: rest =>
      if kind.toNat = 1 then
        move_debug acc (i :: bcc) rest  -- Do not move debug line
      else
        move_debug (i :: acc) bcc rest  -- Move the debug annotations forward
    | b :: rest =>
      -- We found the first non debug location
      (((b :: bcc).reverse ++ acc.reverse) ++ rest).reverse
    | [] => acc.reverse  -- This actually can never happen
  let moved := move_debug [] [] l.reverse
  aux fuel none [] moved

/-- `Asmexpandaux.expand_debug id sp preg simple l` (with `-g`). -/
def expand_debug (hooks : DebugHooks) (id : Ident) (sp : Int)
    (preg : preg → Int) (simple : Instruction → EmitM Unit)
    (l : List Instruction) : EmitM Unit :=
  expand_debug_fuel (l.length + 1) hooks id sp preg simple l

/-- `Asmexpandaux.expand_simple simple l` (without `-g`). -/
def expand_simple (simple : Instruction → EmitM Unit) :
    List Instruction → EmitM Unit
  | (annot@(.Pbuiltin (.EF_annot kind _ _) _ _)) :: rest => do
    simple annot
    if kind.toNat = 2 && lbl_follows rest then simple builtin_nop
    expand_simple simple rest
  | i :: rest => do
    simple i; expand_simple simple rest
  | [] => pure ()

/-- `Asmexpandaux.expand id sp preg simple l`: expand the instruction
    sequence of a function.  Takes the function id, the register number of
    the stack pointer, a function giving the DWARF register mapping, and
    the expansion of simple instructions.  Dispatches on `Clflags.option_g`
    (`Compopts.debug` here). -/
def expand [CompilerOptions] (hooks : DebugHooks := {}) (id : Ident)
    (sp : Int) (preg : preg → Int) (simple : Instruction → EmitM Unit)
    (l : List Instruction) : EmitM Unit :=
  if debug () then expand_debug hooks id sp preg simple l
  else expand_simple simple l

/-! ## Branch relaxation

  `module type BRANCH_INFORMATION` / `module Branch_relaxation (B)`:
  rewrite the Asm code after builtin expansion to avoid overflows in
  displacements of branching instructions.  Not instantiated by the x86
  back end; ported for completeness. -/

/-- `Asmexpandaux.BRANCH_INFORMATION`. -/
structure BranchInformation : Type where
  /-- `instr_size`: the size in bytes of the given instruction.
      Can over-approximate. -/
  instr_size : Instruction → Int
  /-- `need_relaxation ~map pc instr`: `true` if the instruction is a
      branch that can overflow and needs to be rewritten. `pc` is the
      position of the instruction in the code (in bytes); `map` maps
      labels to code positions (also in bytes). -/
  need_relaxation : (label → Int) → Int → Instruction → Bool
  /-- `relax_instruction instr`: instructions performing the same branch
      as `instr` but avoiding overflow.  May call `new_label`. -/
  relax_instruction : Instruction → EmitM (List Instruction)

namespace Branch_relaxation

variable (B : BranchInformation)

/-- `Branch_relaxation.set_label_positions`: fill the table
    label → position in code. -/
def set_label_positions (tbl : PTree.t Int) (pc : Int) :
    List Instruction → PTree.t Int
  | [] => tbl
  | .Plabel lbl :: code => set_label_positions (PTree.set lbl pc tbl) pc code
  | instr :: code => set_label_positions tbl (pc + B.instr_size instr) code

/-- `Branch_relaxation.get_label_position`.  OCaml raises
    `invalid_arg "Fatal error: unknown label"`; the pure `label → Int`
    interface of `need_relaxation` cannot fail, so an unknown label maps
    to position `0` here (cannot happen on well-formed code). -/
def get_label_position (tbl : PTree.t Int) (lbl : label) : Int :=
  match PTree.get lbl tbl with
  | some pc => pc
  | none => 0

/-- `Branch_relaxation.need_relaxation`. -/
def need_relaxation (tbl : PTree.t Int) (pc : Int) :
    List Instruction → Bool
  | [] => false
  | instr :: code =>
    B.need_relaxation (get_label_position tbl) pc instr
    || need_relaxation tbl (pc + B.instr_size instr) code

/-- `Branch_relaxation.do_relaxation`. -/
def do_relaxation (tbl : PTree.t Int) (accu : List Instruction) (pc : Int) :
    List Instruction → EmitM (List Instruction)
  | [] => pure accu.reverse
  | instr :: code => do
    let accu ←
      if B.need_relaxation (get_label_position tbl) pc instr then
        pure ((← B.relax_instruction instr).reverse ++ accu)
      else
        pure (instr :: accu)
    do_relaxation tbl accu (pc + B.instr_size instr) code

/-! Fuelled branch-relaxation worker.  CompCert's corresponding Coq functor
    uses `PrimIter`; the OCaml wrapper assumes the bound is sufficient and
    asserts on failure.  Returning the current function at exhaustion keeps
    this diagnostic glue total while preserving every successful iteration. -/
private def relaxation_fuel (fuel : Nat) (fn : Function) : EmitM Function := do
  match fuel with
  | 0 => return fn
  | fuel + 1 =>
      let tbl := set_label_positions B (PTree.empty Int) 0 fn.fn_code
      if !need_relaxation B tbl 0 fn.fn_code then
        let code' ← do_relaxation B tbl [] 0 fn.fn_code
        relaxation_fuel fuel { fn with fn_code := code' }
      else
        return fn

/-! `Branch_relaxation.relaxation fn`: iterate relaxation to a fixpoint. -/
def relaxation (fn : Function) : EmitM Function := do
  set_current_function fn
  let res ← relaxation_fuel (B := B) PrimIter.num_iterations fn
  set_current_function dummy_function
  return res

end Branch_relaxation

end Asmexpandaux

/-! ## `InternStringOracle` from the front end's atom table -/

namespace Atoms

/-- A finished atom table as the interning oracle the assembly expander
    needs, i.e. `Camlcoq.intern_string` restricted to reading.

    Deviation from OCaml: `Camlcoq.intern_string` *allocates* a new atom for
    a name it has never seen; a pure function cannot update the table, so a
    name that the front end never interned is mapped to
    `Camlcoq.first_unused_ident`, the atom the OCaml table would hand out
    next.  Every helper name `Asmexpand` interns
    (`__compcert_va_saveregs`, the `__compcert_i64_*` helpers, ...) is
    declared by `C2C` in the program being compiled, so the fallback is not
    reached on a well-formed unit; several unknown names would collapse onto
    one atom. -/
@[reducible] def Table.toOracle (t : Table) :
    Asmexpandaux.InternStringOracle where
  intern_string s :=
    match Atoms.lookup t s with
    | some a => a
    | none => Atoms.first_unused_ident t

end Atoms

end LCC
