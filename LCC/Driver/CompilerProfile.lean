/-
  LCC — Lean C Compiler
  Effectful per-pass profiling for the verified compiler composition.

  This module mirrors `CompilerTrace` exactly once: it retains the same typed
  dump events and `Res` outcome while placing an explicit IO timing boundary
  around every enabled compiler pass.  Diagnostics are callbacks so the
  executable driver can choose their presentation without changing pass or
  oracle interfaces.
-/

import LCC.Driver.CompilerTrace

namespace LCC
namespace CompilerProfile

open CompilerTrace

/-- One observable profiler boundary around an enabled compiler pass. -/
inductive PassEvent : Type where
  /-- Emitted and completed before the pass clock starts. -/
  | started (stage : String)
  /-- Emitted after forcing the pass result and stopping its clock. -/
  | finished (stage : String) (elapsedMs : Nat)
  deriving Repr, DecidableEq

/-- Effectful observer for pass boundaries.  Finished events carry monotonic
    milliseconds from `clockMs`, matching `Timing.TimingState`.  Drivers can
    replace the default monotonic clock with the process CPU clock used by
    source-compatible `-timings`. -/
structure Config : Type where
  emit : PassEvent → IO Unit
  clockMs : IO Nat := IO.monoMsNow
  allocationOracle : Option (Ident → RTL.Function → IO (Res LTL.Function)) := none

/-- Print profiler progress to standard error and flush each line immediately.
    A timeout therefore leaves the name of the pass that was in progress. -/
def Config.stderr : Config where
  emit event := do
    let stderr ← IO.getStderr
    match event with
    | .started stage =>
        stderr.putStrLn s!"[profile] start {stage}"
    | .finished stage elapsedMs =>
        stderr.putStrLn s!"[profile] end {stage}: {elapsedMs} ms"
    stderr.flush

/-- Disable profiler diagnostics while retaining the same timing boundaries. -/
def Config.silent : Config where
  emit _ := pure ()

private abbrev ProfileM := ExceptT Errmsg (StateT (List CompilerTrace.Event) IO)

private def emit (event : CompilerTrace.Event) : ProfileM Unit :=
  modify (event :: ·)

private def finish (action : ProfileM A) : IO (CompilerTrace.Run A) := do
  let (result, eventsRev) ← action.run |>.run []
  let outcome :=
    match result with
    | .ok value => Res.ok value
    | .error message => Res.error message
  pure { events := eventsRev.reverse, outcome }

private def complete (config : Config) (name : String) (start : Nat) : IO Unit := do
  let stop ← config.clockMs
  config.emit (.finished name (stop - start))

private class ForceOuter (A : Type) where
  force : A → A

private instance : ForceOuter (Program F V) where
  force program :=
    match program with
    | .mkprogram definitions publicIds main =>
        .mkprogram definitions publicIds main

private instance : ForceOuter (Ctypes.program F) where
  force program :=
    match program with
    | ⟨definitions, publicIds, main, types, compositeEnv, compositeEnvEq⟩ =>
        ⟨definitions, publicIds, main, types, compositeEnv, compositeEnvEq⟩

/-- Time a total pass and force its returned program before stopping the clock. -/
private def timeTotal [ForceOuter B] (config : Config) (name : String)
    (pass : A → B) (input : A) : ProfileM B := do
  config.emit (.started name)
  let start ← config.clockMs
  let output ← IO.lazyPure fun _ => ForceOuter.force (pass input)
  complete config name start
  pure output

/-- Time a partial pass, retaining its exact `Errmsg` on failure, and force a
    successful returned program before stopping the clock. -/
private def timePartial [ForceOuter B] (config : Config) (name : String)
    (pass : A → Res B) (input : A) : ProfileM B := do
  config.emit (.started name)
  let start ← config.clockMs
  let result ← IO.lazyPure fun _ =>
    match pass input with
    | .error message => Res.error message
    | .ok output => Res.ok (ForceOuter.force output)
  match result with
  | .error message =>
      complete config name start
      throw message
  | .ok output =>
      complete config name start
      pure output

private def totalIf (config : Config) (flag : Unit → Bool) (name : String)
    (pass : Program F V → Program F V) (program : Program F V) :
    ProfileM (Program F V) :=
  if flag () then timeTotal config name pass program else pure program

private def partialIf (config : Config) (flag : Unit → Bool) (name : String)
    (pass : Program F V → Res (Program F V)) (program : Program F V) :
    ProfileM (Program F V) :=
  if flag () then timePartial config name pass program else pure program

/-- Time one allocation subphase without replaying its computation. -/
private def allocationPhase (config : Config) (name : String)
    (action : Unit → Res A) : ProfileM A := do
  config.emit (.started name)
  let start ← config.clockMs
  let result ← IO.lazyPure action
  complete config name start
  match result with
  | .ok value => pure value
  | .error message => throw message

/-- `Allocation.transf_function` with separate oracle and validator clocks. -/
private def allocationFunction (config : Config) [Allocation.RegallocOracle]
    (name : Ident) (function : RTL.Function) : ProfileM LTL.Function := do
  let suffix := s!" (${name.toNat})"
  let environment ← allocationPhase config ("Allocation typing" ++ suffix)
    (fun _ => RTLtyping.type_function function)
  let allocated ← match config.allocationOracle with
    | none =>
        allocationPhase config ("Allocation oracle" ++ suffix)
          (fun _ => Allocation.regalloc function)
    | some oracle => do
        config.emit (.started ("Allocation oracle" ++ suffix))
        let start ← config.clockMs
        let result ← oracle name function
        complete config ("Allocation oracle" ++ suffix) start
        match result with
        | .ok allocated => pure allocated
        | .error message => throw message
  let _ ← allocationPhase config ("Allocation validation" ++ suffix)
    (fun _ => Allocation.check_function function allocated environment)
  pure allocated

/-- Source-order global traversal retaining `AST.transf_globdefs` errors. -/
private def allocationGlobals (config : Config) [Allocation.RegallocOracle] :
    List (Ident × Globdef RTL.fundef Unit) →
      ProfileM (List (Ident × Globdef LTL.fundef Unit))
  | [] => pure []
  | (name, .Gvar global) :: rest => do
      let remaining ← allocationGlobals config rest
      pure ((name, .Gvar global) :: remaining)
  | (name, .Gfun function) :: rest => do
      let translated ← try
          match function with
          | .External external => pure (.External external)
          | .Internal function =>
              pure (.Internal (← allocationFunction config name function))
        catch message =>
          throw (.MSG "In function " :: .CTX name :: .MSG ": " :: message)
      let remaining ← allocationGlobals config rest
      pure ((name, .Gfun translated) :: remaining)

/-- Profile the exact allocation stages, including the verified checker. -/
private def allocationProgram (config : Config) [Allocation.RegallocOracle]
    (program : RTL.program) : ProfileM LTL.program := do
  config.emit (.started "Register allocation")
  let start ← config.clockMs
  try
    let definitions ← allocationGlobals config program.prog_defs
    complete config "Register allocation" start
    pure ⟨definitions, program.prog_public, program.prog_main⟩
  catch message =>
    complete config "Register allocation" start
    throw message

private def transf_rtl_programM (config : Config) [CompilerOptions]
    [SelectOp.SymbolRelocationOracle] [Inlining.InliningOracle]
    [Linearize.EnumerationOracle] [Allocation.RegallocOracle]
    (program : RTL.program) : ProfileM Asm.program := do
  emit (.rtl 0 program)
  let p₁ ← totalIf config optim_tailcalls "Tail calls" Tailcall.transf_program program
  emit (.rtl 1 p₁)
  let p₂ ← timePartial config "Inlining" Inlining.transf_program p₁
  emit (.rtl 2 p₂)
  let p₃ ← timeTotal config "Renumbering" Renumber.transf_program p₂
  emit (.rtl 3 p₃)
  let p₄ ← totalIf config optim_constprop "Constant propagation"
    Constprop.transf_program p₃
  emit (.rtl 4 p₄)
  let p₅ ← totalIf config optim_constprop "Renumbering" Renumber.transf_program p₄
  emit (.rtl 5 p₅)
  let p₆ ← partialIf config optim_CSE "CSE" CSE.transf_program p₅
  emit (.rtl 6 p₆)
  let p₇ ← partialIf config optim_redundancy "Redundancy elimination"
    Deadcode.transf_program p₆
  emit (.rtl 7 p₇)
  let p₈ ← timePartial config "Unused globals" Unusedglob.transform_program p₇
  emit (.rtl 8 p₈)
  let p₉ ← allocationProgram config p₈
  emit (.ltl p₉)
  let p₁₀ ← timeTotal config "Branch tunneling" Tunneling.tunnel_program p₉
  let p₁₁ ← timePartial config "CFG linearization" Linearize.transf_program p₁₀
  let p₁₂ ← timeTotal config "Label cleanup" CleanupLabels.transf_program p₁₁
  let p₁₃ ← partialIf config debug "Debugging info for local variables"
    Debugvar.transf_program p₁₂
  let p₁₄ ← timePartial config "Mach generation" Stacking.transf_program p₁₃
  emit (.mach p₁₄)
  timePartial config "Asm generation" Asmgen.transf_program p₁₄

private def transf_cminor_programM (config : Config) [CompilerOptions]
    [SelectOp.SymbolRelocationOracle] [Selection.IfConversionHeuristic]
    [RTLgen.BranchPredictionOracle] [Inlining.InliningOracle]
    [Linearize.EnumerationOracle] [Allocation.RegallocOracle]
    (program : Cminor.program) : ProfileM Asm.program := do
  emit (.cminor program)
  let p₁ ← timePartial config "Instruction selection" Selection.sel_program program
  let p₂ ← timePartial config "RTL generation" RTLgen.transl_program p₁
  transf_rtl_programM config p₂

private def transf_clight_programM (config : Config) [CompilerOptions]
    [SelectOp.SymbolRelocationOracle] [Selection.IfConversionHeuristic]
    [RTLgen.BranchPredictionOracle] [Inlining.InliningOracle]
    [Linearize.EnumerationOracle] [Allocation.RegallocOracle]
    (program : Clight.program) : ProfileM Asm.program := do
  emit (.clight program)
  let p₁ ← timePartial config "Simplification of locals"
    SimplLocals.transf_program program
  let p₂ ← timePartial config "C#minor generation" Cshmgen.transl_program p₁
  let p₃ ← timePartial config "Cminor generation" Cminorgen.transl_program p₂
  transf_cminor_programM config p₃

/-- Profile one C-to-Asm compilation while retaining exactly the typed trace
    events and compiler result that `CompilerTrace.transf_c_program` exposes.

    Every enabled pass executes once.  The typeclass parameters intentionally
    match the verified compiler and traced compiler entry points. -/
def transf_c_program (config : Config) [CompilerOptions]
    [SimplExpr.FreshIdentOracle] [SelectOp.SymbolRelocationOracle]
    [Selection.IfConversionHeuristic] [RTLgen.BranchPredictionOracle]
    [Inlining.InliningOracle] [Linearize.EnumerationOracle]
    [Allocation.RegallocOracle] (program : Csyntax.program) :
    IO (CompilerTrace.Run Asm.program) :=
  finish do
    let p₀ ← timePartial config "Clight generation" SimplExpr.transl_program program
    transf_clight_programM config p₀

end CompilerProfile
end LCC
