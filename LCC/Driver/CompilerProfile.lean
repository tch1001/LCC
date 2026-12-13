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
import LCC.Driver.IOProof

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

/-! ## Erasing profiling

We establish equality of the *whole* typed run, including the prefix
retained on failure. No property of the clocks or their event sinks is
needed. An independently supplied effectful allocation oracle must match
the pure oracle. The driver discharges this for both of its overrides. -/

open Driver (Yields Returns)

/-- Compatibility of a user-supplied allocation callback with the pure
    compiler's candidate. Defaults use the pure oracle directly. -/
def OracleAgrees [Allocation.RegallocOracle] (config : Config) : Prop :=
  ∀ oracle, config.allocationOracle = some oracle →
    ∀ id f, Yields (oracle id f) (Allocation.regalloc f)

private def asExcept : Res α → Except Errmsg α
  | .ok a => .ok a
  | .error e => .error e

private def Erases (m : ProfileM α) (r : Run α) : Prop :=
  ∀ s, Yields (m.run.run s) (asExcept r.outcome, r.events.reverse ++ s)

private theorem run_bind (m : ProfileM α) (f : α → ProfileM β) (s : List CompilerTrace.Event) :
    ((m >>= f).run.run s) = (m.run.run s >>= fun
      | (.ok a, t) => (f a).run.run t
      | (.error e, t) => pure (.error e, t)) := by
  change (m.run.run s >>= fun (a, t) => (ExceptT.bindCont f a).run t) = _
  congr 1
  funext x
  rcases x with ⟨_ | _, t⟩ <;> rfl

private theorem Erases.bind {m : ProfileM α} {r : Run α}
    {f : α → ProfileM β} {g : α → Run β}
    (h : Erases m r) (k : ∀ a, Erases (f a) (g a)) :
    Erases (m >>= f) (r >>= g) := by
  intro s
  rw [run_bind]
  refine Yields.bind (h s) ?_
  rcases r with ⟨es, a | e⟩
  · change Yields ((f a).run.run (es.reverse ++ s))
      (asExcept (g a).outcome, (es ++ (g a).events).reverse ++ s)
    rw [List.reverse_append, List.append_assoc]
    exact k a _
  · exact Yields.pure _

private theorem Erases.bindRes {m : ProfileM α} {r : Res α}
    {f : α → ProfileM β} {g : α → Res β}
    (h : Erases m (Run.ofRes r)) (k : ∀ a, Erases (f a) (Run.ofRes (g a))) :
    Erases (m >>= f) (Run.ofRes (r >>= g)) := by
  rw [show Run.ofRes (r >>= g) = (Run.ofRes r >>= fun a => Run.ofRes (g a)) by
    cases r <;> rfl]
  exact h.bind k

private theorem Erases.known {m : ProfileM α} {x : α} {f : α → ProfileM β}
    {r : Run β} (h : Erases m (pure x)) (k : Erases (f x) r) :
    Erases (m >>= f) r := by
  intro s
  rw [run_bind]
  exact Yields.bind (h s) (k s)

private theorem run_lift (io : IO α) (s : List CompilerTrace.Event) :
    (monadLift io : ProfileM α).run.run s =
      ((io >>= fun a => pure (a, s)) >>= fun (a, t) => pure (.ok a, t)) := rfl

private theorem Erases.after {io : IO α} {f : α → ProfileM β} {r : Run β}
    (k : ∀ a, Erases (f a) r) :
    Erases (monadLift io >>= f) r := by
  intro s
  rw [run_bind, run_lift]
  refine Returns.bind (p := fun v : Except Errmsg α × List CompilerTrace.Event =>
    ∃ a, v = (.ok a, s)) ?_ ?_
  · refine Returns.bind (p := fun v : α × List CompilerTrace.Event => v.2 = s) ?_ ?_
    · refine Returns.after ?_
      intro a
      exact Returns.pure rfl
    · rintro ⟨a, t⟩ h
      exact Returns.pure (show ∃ a', (Except.ok a, t) = (Except.ok a', s) from
        ⟨a, congrArg (fun z => (Except.ok a, z)) h⟩)
  · rintro _ ⟨a, rfl⟩
    exact k a s

private theorem Erases.lift {io : IO α} {x : α} (h : Yields io x) :
    Erases (monadLift io) (pure x) := by
  intro s
  rw [run_lift]
  exact Yields.bind (Yields.bind h (Yields.pure (x, s))) (Yields.pure _)

private def handleRes (r : Res α) (g : Errmsg → Res α) : Res α :=
  match r with
  | .ok a => .ok a
  | .error e => g e

/-- Here only allocation uses handlers and it emits no typed events. -/
private theorem Erases.handle {m : ProfileM α} {r : Res α}
    {f : Errmsg → ProfileM α} {g : Errmsg → Res α}
    (h : Erases m (Run.ofRes r)) (k : ∀ e, Erases (f e) (Run.ofRes (g e))) :
    Erases (tryCatch m f) (Run.ofRes (handleRes r g)) := by
  intro s
  change Yields (m.run.run s >>= _) _
  refine Yields.bind (h s) ?_
  cases r with
  | ok a => exact Yields.pure _
  | error e => exact k e s

private theorem emit_erases (e : CompilerTrace.Event) : Erases (emit e) (Run.emit e) :=
  fun _ => Yields.pure _

private theorem pure_erases (x : α) : Erases (pure x) (pure x) :=
  fun _ => Yields.pure _

private theorem fail_erases (e : Errmsg) :
    Erases (throw e : ProfileM α) (Run.ofRes (.error e)) :=
  fun _ => Yields.pure _

private theorem finish_erases {m : ProfileM α} {r : Run α} (h : Erases m r) :
    Yields (finish m) r := by
  unfold finish
  refine Yields.bind (h []) ?_
  rcases r with ⟨es, a | e⟩ <;>
    simp only [List.append_nil, List.reverse_reverse] <;> exact Yields.pure _

private class ForceId (α : Type) [ForceOuter α] : Prop where
  eq (x : α) : ForceOuter.force x = x

private instance : ForceId (Program F V) := ⟨by intro x; cases x; rfl⟩
private instance : ForceId (Ctypes.program F) := ⟨by intro x; cases x; rfl⟩

private theorem timeTotal_erases [ForceOuter β] [ForceId β]
    (c : Config) (name : String) (pass : α → β) (x : α) :
    Erases (timeTotal c name pass x) (pure (pass x)) := by
  unfold timeTotal
  apply Erases.after
  intro _
  apply Erases.after
  intro start
  apply Erases.known (Erases.lift (Yields.pure _))
  apply Erases.after
  intro _
  rw [ForceId.eq]
  exact pure_erases _

private theorem timePartial_erases [ForceOuter β] [ForceId β]
    (c : Config) (name : String) (pass : α → Res β) (x : α) :
    Erases (timePartial c name pass x) (Run.ofRes (pass x)) := by
  unfold timePartial
  apply Erases.after
  intro _
  apply Erases.after
  intro start
  apply Erases.known (Erases.lift (Yields.pure _))
  cases pass x with
  | error e => exact Erases.after fun _ => fail_erases e
  | ok b =>
    simp only [ForceId.eq]
    exact Erases.after fun _ => pure_erases b

private theorem totalIf_erases (c : Config) (flag : Unit → Bool) (name : String)
    (pass : Program F V → Program F V) (x : Program F V) :
    Erases (totalIf c flag name pass x) (pure (Compiler.total_if flag pass x)) := by
  unfold totalIf Compiler.total_if
  split
  · exact timeTotal_erases _ _ _ _
  · exact pure_erases _

private theorem partialIf_erases (c : Config) (flag : Unit → Bool) (name : String)
    (pass : Program F V → Res (Program F V)) (x : Program F V) :
    Erases (partialIf c flag name pass x) (Run.ofRes (Compiler.partial_if flag pass x)) := by
  unfold partialIf Compiler.partial_if
  split
  · exact timePartial_erases _ _ _ _
  · exact pure_erases _

private theorem allocationPhase_erases (c : Config) (name : String)
    (action : Unit → Res α) :
    Erases (allocationPhase c name action) (Run.ofRes (action ())) := by
  unfold allocationPhase
  apply Erases.after
  intro _
  apply Erases.after
  intro start
  apply Erases.known (Erases.lift (Yields.pure _))
  apply Erases.after
  intro _
  cases action () <;> exact fun _ => Yields.pure _

/-- The profiled function goes through all three checks in the same order
    as `Allocation.transf_function`. -/
private theorem allocationFunction_erases [Allocation.RegallocOracle] (c : Config)
    (hc : OracleAgrees c) (id : Ident) (f : RTL.Function) :
    Erases (allocationFunction c id f) (Run.ofRes (Allocation.transf_function f)) := by
  have eq : Allocation.transf_function f = (do
      let env ← RTLtyping.type_function f
      let a ← Allocation.regalloc f
      let _ ← Allocation.check_function f a env
      pure a) := by
    unfold Allocation.transf_function
    cases RTLtyping.type_function f <;> cases Allocation.regalloc f <;> rfl
  rw [eq]
  unfold allocationFunction
  apply Erases.bindRes (allocationPhase_erases _ _ _)
  intro env
  cases ho : c.allocationOracle with
  | none =>
    apply Erases.bindRes (allocationPhase_erases _ _ _)
    intro a
    apply Erases.bindRes (allocationPhase_erases _ _ _)
    exact fun _ => pure_erases _
  | some oracle =>
    apply Erases.after
    intro _
    apply Erases.after
    intro start
    apply Erases.known (Erases.lift (hc oracle ho id f))
    apply Erases.after
    intro _
    cases Allocation.regalloc f with
    | error e => exact fail_erases e
    | ok a =>
      dsimp only [Res.bind_def, Res.bind]
      apply Erases.bindRes (allocationPhase_erases _ _ _)
      exact fun _ => pure_erases _

private def translateGlobals [Allocation.RegallocOracle] :=
  transf_globdefs (fun _ f => Allocation.transf_fundef f) (fun _ (v : Unit) => .ok v)

private theorem allocationGlobals_erases [Allocation.RegallocOracle] (c : Config)
    (hc : OracleAgrees c) (defs : List (Ident × Globdef RTL.fundef Unit)) :
    Erases (allocationGlobals c defs) (Run.ofRes (translateGlobals defs)) := by
  induction defs with
  | nil => exact pure_erases _
  | cons head tail ih =>
    rcases head with ⟨id, fd | v⟩
    · let translate (fd : RTL.fundef) : ProfileM LTL.fundef := do
        match fd with
        | .External e => pure (.External e)
        | .Internal f => pure (.Internal (← allocationFunction c id f))
      have hfun : Erases (translate fd) (Run.ofRes (Allocation.transf_fundef fd)) := by
        cases fd with
        | External e => exact pure_erases _
        | Internal f =>
          apply Erases.bindRes (allocationFunction_erases c hc id f)
          exact fun _ => pure_erases _
      let fail (e : Errmsg) := .MSG "In function " :: .CTX id :: .MSG ": " :: e
      have hhandler := Erases.handle (f := fun e => throw (fail e))
        (g := fun e => .error (fail e)) hfun (fun e => fail_erases _)
      have eq : translateGlobals ((id, .Gfun fd) :: tail) = (do
          let tf ← handleRes (Allocation.transf_fundef fd) (fun e => .error (fail e))
          let rest ← translateGlobals tail
          pure ((id, .Gfun tf) :: rest)) := by
        unfold translateGlobals
        rw [transf_globdefs]
        cases Allocation.transf_fundef fd <;> rfl
      rw [eq, allocationGlobals.eq_def]
      dsimp only
      apply Erases.bindRes hhandler
      intro tf
      apply Erases.bindRes ih
      exact fun _ => pure_erases _
    · rw [allocationGlobals]
      apply Erases.bindRes ih
      exact fun _ => pure_erases _

private theorem allocationProgram_erases [Allocation.RegallocOracle] (c : Config)
    (hc : OracleAgrees c) (program : RTL.program) :
    Erases (allocationProgram c program) (Run.ofRes (Allocation.transf_program program)) := by
  unfold allocationProgram
  apply Erases.after
  intro _
  apply Erases.after
  intro start
  have eq : Allocation.transf_program program =
      handleRes (Allocation.transf_program program) Res.error := by
    cases Allocation.transf_program program <;> rfl
  rw [eq]
  refine Erases.handle (g := Res.error) ?_ ?_
  · apply Erases.bindRes (allocationGlobals_erases c hc _)
    intro defs
    exact Erases.after fun _ => pure_erases _
  · intro e
    exact Erases.after fun _ => fail_erases _

private theorem rtl_erases [CompilerOptions]
    [SelectOp.SymbolRelocationOracle] [Inlining.InliningOracle]
    [Linearize.EnumerationOracle] [Allocation.RegallocOracle]
    (c : Config) (hc : OracleAgrees c) (p : RTL.program) :
    Erases (transf_rtl_programM c p) (CompilerTrace.transf_rtl_program p) := by
  unfold transf_rtl_programM CompilerTrace.transf_rtl_program Compiler.time
  apply Erases.bind (emit_erases _)
  intro _
  apply Erases.known (totalIf_erases _ _ _ _ _)
  apply Erases.bind (emit_erases _)
  intro _
  apply Erases.bind (timePartial_erases _ _ _ _)
  intro p₂
  apply Erases.bind (emit_erases _)
  intro _
  apply Erases.known (timeTotal_erases _ _ _ _)
  apply Erases.bind (emit_erases _)
  intro _
  apply Erases.known (totalIf_erases _ _ _ _ _)
  apply Erases.bind (emit_erases _)
  intro _
  apply Erases.known (totalIf_erases _ _ _ _ _)
  apply Erases.bind (emit_erases _)
  intro _
  apply Erases.bind (partialIf_erases _ _ _ _ _)
  intro p₆
  apply Erases.bind (emit_erases _)
  intro _
  apply Erases.bind (partialIf_erases _ _ _ _ _)
  intro p₇
  apply Erases.bind (emit_erases _)
  intro _
  apply Erases.bind (timePartial_erases _ _ _ _)
  intro p₈
  apply Erases.bind (emit_erases _)
  intro _
  apply Erases.bind (allocationProgram_erases _ hc _)
  intro p₉
  apply Erases.bind (emit_erases _)
  intro _
  apply Erases.known (timeTotal_erases _ _ _ _)
  apply Erases.bind (timePartial_erases _ _ _ _)
  intro p₁₁
  apply Erases.known (timeTotal_erases _ _ _ _)
  apply Erases.bind (partialIf_erases _ _ _ _ _)
  intro p₁₃
  apply Erases.bind (timePartial_erases _ _ _ _)
  intro p₁₄
  apply Erases.bind (emit_erases _)
  intro _
  exact timePartial_erases _ _ _ _

/-- Any normal return of the IO profiler has exactly the traced compiler's
    outcome and ordered typed program payloads. This also covers disabled
    options, typed dump prefixes on compiler errors and allocation rejection. -/
theorem transf_c_program_result [CompilerOptions]
    [SimplExpr.FreshIdentOracle] [SelectOp.SymbolRelocationOracle]
    [Selection.IfConversionHeuristic] [RTLgen.BranchPredictionOracle]
    [Inlining.InliningOracle] [Linearize.EnumerationOracle]
    [Allocation.RegallocOracle] (c : Config) (hc : OracleAgrees c)
    (p : Csyntax.program) :
    Yields (transf_c_program c p) (CompilerTrace.transf_c_program p) := by
  unfold transf_c_program CompilerTrace.transf_c_program
  apply finish_erases
  apply Erases.bind (timePartial_erases _ _ _ _)
  intro p₀
  unfold transf_clight_programM CompilerTrace.transf_clight_program
  apply Erases.bind (emit_erases _)
  intro _
  apply Erases.bind (timePartial_erases _ _ _ _)
  intro p₁
  apply Erases.bind (timePartial_erases _ _ _ _)
  intro p₂
  apply Erases.bind (timePartial_erases _ _ _ _)
  intro p₃
  unfold transf_cminor_programM CompilerTrace.transf_cminor_program
  apply Erases.bind (emit_erases _)
  intro _
  apply Erases.bind (timePartial_erases _ _ _ _)
  intro p₄
  apply Erases.bind (timePartial_erases _ _ _ _)
  exact rtl_erases c hc

end CompilerProfile
end LCC
