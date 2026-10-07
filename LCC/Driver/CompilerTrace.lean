/-
  LCC — Lean C Compiler
  Pure, typed counterpart of the extraction printer hooks in
  `driver/Compiler.v`.

  CompCert's extracted compiler observes selected intermediate programs by
  calling OCaml printers in the middle of the verified pass composition.  A
  `Unit`-valued Lean printer cannot return those observations.  This module
  therefore runs the same composition in a writer-like pure monad, recording
  the actual typed value at every extraction hook.  Rendering and filesystem
  output remain separate; this file performs no IO.
-/

import LCC.Driver.Compiler
import LCC.Driver.Clflags
import LCC.Driver.Driveraux
import LCC.Cfrontend.PrintClight
import LCC.Backend.PrintCminor
import LCC.Backend.PrintRTL
import LCC.Backend.PrintLTL
import LCC.Backend.PrintMach

namespace LCC
namespace CompilerTrace

/-! ## Typed trace events -/

/-- A diagnostic hook in the order used by `Compiler.v`.

    RTL hook numbers are CompCert's numbers `0` through `8`, not indexes
    invented by this module. -/
inductive Stage : Type where
  | clight
  | cminor
  | rtl (pass : Int)
  | ltl
  | mach
  deriving Repr, DecidableEq

/-- The actual typed program observed at one extraction printer hook. -/
inductive Event : Type where
  | clight (program : Clight.program)
  | cminor (program : Cminor.program)
  | rtl (pass : Int) (program : RTL.program)
  | ltl (program : LTL.program)
  | mach (program : Mach.program)

/-- Forget the program payload while retaining the diagnostic stage. -/
def Event.stage : Event → Stage
  | .clight _ => .clight
  | .cminor _ => .cminor
  | .rtl pass _ => .rtl pass
  | .ltl _ => .ltl
  | .mach _ => .mach

/-- Hook order on every successful whole-program compilation.  It is the
    order of the printer calls at `Compiler.v:158`, `:151`, `:122`–`:146`. -/
def successfulHookOrder : List Stage :=
  [.clight, .cminor,
   .rtl 0, .rtl 1, .rtl 2, .rtl 3, .rtl 4, .rtl 5, .rtl 6, .rtl 7, .rtl 8,
   .ltl, .mach]

/-! ## A pure writer that preserves pre-error dumps

`StateT (List Event) Res` would discard its state on an error.  The extracted
OCaml compiler does not erase files already written by earlier hooks when a
later pass fails, so `Run` keeps events beside (rather than inside) `Res`.
-/

/-- A pass result together with every printer event reached before it. -/
structure Run (A : Type u) : Type u where
  events : List Event
  outcome : Res A

namespace Run

private def pureRun (value : A) : Run A :=
  { events := [], outcome := .ok value }

private def bindRun (run : Run A) (next : A → Run B) : Run B :=
  match run.outcome with
  | .error message => { events := run.events, outcome := .error message }
  | .ok value =>
      let following := next value
      { events := run.events ++ following.events
        outcome := following.outcome }

instance : Monad Run where
  pure := pureRun
  bind := bindRun

/-- Lift one verified pass without changing its `Res` result. -/
def ofRes (result : Res A) : Run A :=
  { events := [], outcome := result }

/-- Record one extraction printer hook. -/
def emit (event : Event) : Run Unit :=
  { events := [event], outcome := .ok () }

@[simp] theorem outcome_ofRes (result : Res A) :
    (ofRes result).outcome = result := rfl

@[simp] theorem outcome_emit (event : Event) :
    (emit event).outcome = .ok () := rfl

@[simp] theorem outcome_pure (value : A) :
    (pure value : Run A).outcome = .ok value := rfl

/-- Forgetting trace events is a monad morphism to CompCert's `Res`. -/
@[simp] theorem outcome_bind (run : Run A) (next : A → Run B) :
    (run >>= next).outcome =
      run.outcome >>= fun value => (next value).outcome := by
  cases run with
  | mk events outcome =>
      cases outcome <;> rfl

end Run

/-! ## Source-faithful compiler composition

Each pass expression below occurs exactly once.  The only additions to
`Compiler.transf_*_program` are `Run.ofRes` at partial-pass boundaries and
`Run.emit` where `Compiler.v` calls an extraction printer.
-/

/-- Traced counterpart of `Compiler.transf_rtl_program`. -/
def transf_rtl_program [CompilerOptions]
    [SelectOp.SymbolRelocationOracle] [Inlining.InliningOracle]
    [Linearize.EnumerationOracle] [Allocation.RegallocOracle]
    (prog : RTL.program) : Run Asm.program := do
  Run.emit (.rtl 0 prog)
  let p₁ := Compiler.total_if optim_tailcalls
    (Compiler.time "Tail calls" Tailcall.transf_program) prog
  Run.emit (.rtl 1 p₁)
  let p₂ ← Run.ofRes (Compiler.time "Inlining" Inlining.transf_program p₁)
  Run.emit (.rtl 2 p₂)
  let p₃ := Compiler.time "Renumbering" Renumber.transf_program p₂
  Run.emit (.rtl 3 p₃)
  let p₄ := Compiler.total_if optim_constprop
    (Compiler.time "Constant propagation" Constprop.transf_program) p₃
  Run.emit (.rtl 4 p₄)
  let p₅ := Compiler.total_if optim_constprop
    (Compiler.time "Renumbering" Renumber.transf_program) p₄
  Run.emit (.rtl 5 p₅)
  let p₆ ← Run.ofRes (Compiler.partial_if optim_CSE
    (Compiler.time "CSE" CSE.transf_program) p₅)
  Run.emit (.rtl 6 p₆)
  let p₇ ← Run.ofRes (Compiler.partial_if optim_redundancy
    (Compiler.time "Redundancy elimination" Deadcode.transf_program) p₆)
  Run.emit (.rtl 7 p₇)
  let p₈ ← Run.ofRes
    (Compiler.time "Unused globals" Unusedglob.transform_program p₇)
  Run.emit (.rtl 8 p₈)
  let p₉ ← Run.ofRes
    (Compiler.time "Register allocation" Allocation.transf_program p₈)
  Run.emit (.ltl p₉)
  let p₁₀ := Compiler.time "Branch tunneling" Tunneling.tunnel_program p₉
  let p₁₁ ← Run.ofRes
    (Compiler.time "CFG linearization" Linearize.transf_program p₁₀)
  let p₁₂ := Compiler.time "Label cleanup" CleanupLabels.transf_program p₁₁
  let p₁₃ ← Run.ofRes (Compiler.partial_if debug
    (Compiler.time "Debugging info for local variables" Debugvar.transf_program) p₁₂)
  let p₁₄ ← Run.ofRes
    (Compiler.time "Mach generation" Stacking.transf_program p₁₃)
  Run.emit (.mach p₁₄)
  Run.ofRes (Compiler.time "Asm generation" Asmgen.transf_program p₁₄)

/-- Traced counterpart of `Compiler.transf_cminor_program`. -/
def transf_cminor_program [CompilerOptions]
    [SelectOp.SymbolRelocationOracle] [Selection.IfConversionHeuristic]
    [RTLgen.BranchPredictionOracle] [Inlining.InliningOracle]
    [Linearize.EnumerationOracle] [Allocation.RegallocOracle]
    (prog : Cminor.program) : Run Asm.program := do
  Run.emit (.cminor prog)
  let p₁ ← Run.ofRes
    (Compiler.time "Instruction selection" Selection.sel_program prog)
  let p₂ ← Run.ofRes
    (Compiler.time "RTL generation" RTLgen.transl_program p₁)
  transf_rtl_program p₂

/-- Traced counterpart of `Compiler.transf_clight_program`. -/
def transf_clight_program [CompilerOptions]
    [SelectOp.SymbolRelocationOracle] [Selection.IfConversionHeuristic]
    [RTLgen.BranchPredictionOracle] [Inlining.InliningOracle]
    [Linearize.EnumerationOracle] [Allocation.RegallocOracle]
    (prog : Clight.program) : Run Asm.program := do
  Run.emit (.clight prog)
  let p₁ ← Run.ofRes
    (Compiler.time "Simplification of locals" SimplLocals.transf_program prog)
  let p₂ ← Run.ofRes
    (Compiler.time "C#minor generation" Cshmgen.transl_program p₁)
  let p₃ ← Run.ofRes
    (Compiler.time "Cminor generation" Cminorgen.transl_program p₂)
  transf_cminor_program p₃

/-- Run the verified C-to-Asm passes once and retain every extraction-printer
    input.  `Run.outcome` is definitionally independent of rendering flags. -/
def transf_c_program [CompilerOptions]
    [SimplExpr.FreshIdentOracle] [SelectOp.SymbolRelocationOracle]
    [Selection.IfConversionHeuristic] [RTLgen.BranchPredictionOracle]
    [Inlining.InliningOracle] [Linearize.EnumerationOracle]
    [Allocation.RegallocOracle] (prog : Csyntax.program) : Run Asm.program := do
  let p₀ ← Run.ofRes
    (Compiler.time "Clight generation" SimplExpr.transl_program prog)
  transf_clight_program p₀

/-! ## Projection equivalence

The trace composition does not need a second semantic-preservation proof:
after erasing events it is the existing verified compiler composition.
-/

theorem transf_rtl_program_outcome [Compiler.CompilerPrinters] [CompilerOptions]
    [SelectOp.SymbolRelocationOracle] [Inlining.InliningOracle]
    [Linearize.EnumerationOracle] [Allocation.RegallocOracle]
    (prog : RTL.program) :
    (transf_rtl_program prog).outcome = Compiler.transf_rtl_program prog := by
  simp [transf_rtl_program, Compiler.transf_rtl_program, Compiler.print]

theorem transf_cminor_program_outcome [Compiler.CompilerPrinters] [CompilerOptions]
    [SelectOp.SymbolRelocationOracle] [Selection.IfConversionHeuristic]
    [RTLgen.BranchPredictionOracle] [Inlining.InliningOracle]
    [Linearize.EnumerationOracle] [Allocation.RegallocOracle]
    (prog : Cminor.program) :
    (transf_cminor_program prog).outcome =
      Compiler.transf_cminor_program prog := by
  simp [transf_cminor_program, Compiler.transf_cminor_program,
    transf_rtl_program_outcome, Compiler.print]

theorem transf_clight_program_outcome [Compiler.CompilerPrinters] [CompilerOptions]
    [SelectOp.SymbolRelocationOracle] [Selection.IfConversionHeuristic]
    [RTLgen.BranchPredictionOracle] [Inlining.InliningOracle]
    [Linearize.EnumerationOracle] [Allocation.RegallocOracle]
    (prog : Clight.program) :
    (transf_clight_program prog).outcome =
      Compiler.transf_clight_program prog := by
  simp [transf_clight_program, Compiler.transf_clight_program,
    transf_cminor_program_outcome, Compiler.print]

/-- Main equivalence boundary: clients can rewrite this equality and reuse
    `Compiler.transf_c_program_correct` unchanged. -/
theorem transf_c_program_outcome [Compiler.CompilerPrinters] [CompilerOptions]
    [SimplExpr.FreshIdentOracle] [SelectOp.SymbolRelocationOracle]
    [Selection.IfConversionHeuristic] [RTLgen.BranchPredictionOracle]
    [Inlining.InliningOracle] [Linearize.EnumerationOracle]
    [Allocation.RegallocOracle] (prog : Csyntax.program) :
    (transf_c_program prog).outcome = Compiler.transf_c_program prog := by
  simp [transf_c_program, Compiler.transf_c_program,
    transf_clight_program_outcome]

/-! ## Pure dump rendering -/

/-- Destination globals initialized by `Driver.ml` before compiling one C
    file.  The RTL value is the base name; pass numbers are appended later. -/
structure Destinations : Type where
  clight : Option String
  cminor : Option String
  rtl : Option String
  ltl : Option String
  mach : Option String
  deriving Repr, DecidableEq

private def requestedDestination (flags : Clflags) (sourceName suffix : String)
    (enabled : Bool) : Option String :=
  if enabled then
    some (Driveraux.output_filename flags false sourceName suffix)
  else
    none

/-- Pure counterpart of the five relevant `set_dest` calls in
    `Driver.compile_c_file`. -/
def Destinations.forSource (flags : Clflags) (sourceName : String) : Destinations :=
  { clight := requestedDestination flags sourceName ".light.c" flags.option_dclight
    cminor := requestedDestination flags sourceName ".cm" flags.option_dcminor
    rtl := requestedDestination flags sourceName ".rtl" flags.option_drtl
    ltl := requestedDestination flags sourceName ".ltl" flags.option_dltl
    mach := requestedDestination flags sourceName ".mach" flags.option_dmach }

/-- Every naming input read by the five pure printers.  A driver normally
    obtains these functions from its per-compilation-unit atom tables. -/
structure RenderConfig : Type where
  atom : Ident → String
  temp : Ident → String
  atomIsStatic : Ident → Bool
  clightLiteral : Ident → PrintCsyntax.LiteralKind := fun _ => .No_literal
  clightVersion : PrintClight.ClightVersion
  destinations : Destinations

/-- The default symbol spelling used by the standalone `print_if` helpers.
    It is explicit so a real driver can instead pass `Atoms.extern_atom`. -/
def numericAtom (id : Ident) : String := "$" ++ toString id.toNat

/-- An in-memory file requested by one diagnostic flag. -/
structure Artifact : Type where
  stage : Stage
  filename : String
  contents : String
  deriving Repr, DecidableEq

private def artifact (stage : Stage) (destination : Option String)
    (render : Unit → String) : Option Artifact :=
  match destination with
  | none => none
  | some filename => some { stage, filename, contents := render () }

private def rtlDestination (base : Option String) (pass : Int) : Option String :=
  base.map (fun filename => filename ++ "." ++ toString pass)

/-- Render one typed hook with the corresponding ported CompCert printer. -/
def renderEvent (config : RenderConfig) : Event → Option Artifact
  | .clight program =>
      artifact .clight config.destinations.clight (fun _ =>
        PrintClight.print_program_with
          { atom := config.atom
            temp := config.temp
            atom_is_static := config.atomIsStatic
            atom_literal := config.clightLiteral }
          config.clightVersion program)
  | .cminor program =>
      artifact .cminor config.destinations.cminor (fun _ =>
        PrintCminor.print_program config.atom program)
  | .rtl pass program =>
      artifact (.rtl pass) (rtlDestination config.destinations.rtl pass) (fun _ =>
        PrintRTL.print_program config.atom program)
  | .ltl program =>
      artifact .ltl config.destinations.ltl (fun _ =>
        PrintLTL.print_program config.atom program)
  | .mach program =>
      artifact .mach config.destinations.mach (fun _ =>
        PrintMach.print_program config.atom program)

/-- Render enabled events in their original pass order. -/
def renderEvents (config : RenderConfig) (events : List Event) : List Artifact :=
  events.filterMap (renderEvent config)

/-- Render all dump artifacts reached by a traced run, including hooks reached
    before a later compiler error. -/
def Run.artifacts (config : RenderConfig) (run : Run A) : List Artifact :=
  renderEvents config run.events

/-! ## Focused executable guards for destination parity -/

private def allDumpFlags : Clflags :=
  { option_dclight := true
    option_dcminor := true
    option_drtl := true
    option_dltl := true
    option_dmach := true }

#guard Destinations.forSource allDumpFlags "/tmp/demo.c" =
  { clight := some "demo.light.c"
    cminor := some "demo.cm"
    rtl := some "demo.rtl"
    ltl := some "demo.ltl"
    mach := some "demo.mach" }

#guard rtlDestination (some "demo.rtl") 8 = some "demo.rtl.8"
#guard successfulHookOrder.length = 13

private def ordinaryLiteralGuardId : Ident := Pos.ofNat 1
private def stringLiteralGuardId : Ident := Pos.ofNat 2

private def literalGuardVar : Globvar Ctypes.type :=
  { gvar_info := .Tarray (.Tint .I8 .Unsigned Ctypes.noattr) 2 Ctypes.noattr
    gvar_init := [.Init_int8 (I32.repr 65), .Init_int8 I32.zero]
    gvar_readonly := true
    gvar_volatile := false }

private def mixedLiteralGuardProgram : Res Clight.program :=
  Ctypes.make_program (F := Clight.function) []
    [ (ordinaryLiteralGuardId, .Gvar literalGuardVar)
    , (stringLiteralGuardId, .Gvar literalGuardVar) ]
    [] ordinaryLiteralGuardId

private def mixedLiteralGuardConfig : RenderConfig :=
  { atom := fun id =>
      if id == ordinaryLiteralGuardId then "ordinary" else "stringlit"
    temp := numericAtom
    atomIsStatic := fun _ => false
    clightLiteral := fun id =>
      if id == stringLiteralGuardId then .String_literal else .No_literal
    clightVersion := .Clight1
    destinations :=
      { clight := some "mixed.light.c"
        cminor := none
        rtl := none
        ltl := none
        mach := none } }

#guard match mixedLiteralGuardProgram with
  | .error _ => false
  | .ok program =>
      match renderEvent mixedLiteralGuardConfig (.clight program) with
      | none => false
      | some result =>
          result.filename == "mixed.light.c" &&
          result.contents ==
            "unsigned char const ordinary[2] = {65, 0};\n" ++
            "unsigned char const stringlit[2] = \"A\\000\";\n"

end CompilerTrace
end LCC
