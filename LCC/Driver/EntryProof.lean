/-
  Proof over the actual executable module. This is a separate target because
  importing LCCMain into the general library would export the executable's
  root-level main definition to every library client.
-/
import LCCMain
import LCC.Driver.ToolProof

namespace LCC.Pipeline

open Driver (io_bind_ok)

private theorem catch_ok {m : IO α} {k : IO.Error → IO α}
    {w t : Void IO.RealWorld} {a : α} (h : tryCatch m k w = .ok a t) :
    m w = .ok a t ∨ ∃ e u, m w = .error e u ∧ k e u = .ok a t := by
  change EST.tryCatch m k w = _ at h
  unfold EST.tryCatch at h
  cases hr : m w with
  | ok v u =>
    rw [hr] at h
    exact .inl h
  | error e u =>
    rw [hr] at h
    exact .inr ⟨e, u, rfl, h⟩

/-- The messages have already been printed on the command-line diagnostics
    path. This is the state sent to the planner and the session. -/
def reported (state : Driver.State) : Driver.State :=
  { state with common := { state.common with diagnostics :=
    { state.common.diagnostics with messages := #[] } } }

/-- Successful command-line calls must have passed validation. Help and
    version requests may end after parsing. The compilation case retains
    the exact checked configuration, plan, and input to the plan executor. -/
def DriverSuccess (argv : List String) (w t : Void IO.RealWorld) : Prop :=
  ∃ arguments config initial parsed u v z,
    Responsefile.expandArgs argv w = .ok (.ok arguments) u ∧
    loadConfiguration arguments u = .ok config v ∧
    Configuration.validateRequest config
      (Configuration.search_argv "-target" (commandLine arguments).toArray) = .ok () ∧
    initializeDiagnosticsColor (initialDriverState config) v = .ok initial z ∧
    Driver.parse (commandLine arguments) config initial = .ok parsed ∧
    (parsed.helpRequested = true ∨ parsed.common.versionRequest.isSome = true ∨
      (parsed.helpRequested = false ∧ parsed.common.versionRequest = none ∧
       parsed.common.diagnostics.num_errors = 0 ∧
       ∃ plan start, Driver.compilation_plan (reported parsed) = .ok plan ∧
         runPlan (reported parsed) plan config defaultFrontEnd arguments start = .ok 0 t))

private theorem reportError_status {msg : String} {w t r}
    (h : reportError msg w = .ok r t) : r = 2 := by
  unfold reportError at h
  obtain ⟨_, _, _, hr⟩ := io_bind_ok h
  cases hr
  rfl

private theorem reported_error_ne_zero {msg : String} {w t result}
    (h : (do
      let r ← reportError msg
      (pure r : ExceptT UInt32 IO UInt32).run) w = .ok result t)
    (hz : result = .ok 0 ∨ result = .error 0) : False := by
  obtain ⟨r, _, hr, hret⟩ := io_bind_ok h
  have htwo := reportError_status hr
  subst r
  cases hret
  simp at hz

/-- The executable's error reports and exception handlers cannot yield
    status zero. In the compilation branch the plan necessarily ran. -/
theorem runDriver_success (argv : List String) {w t}
    (h : runDriver argv w = .ok 0 t) : DriverSuccess argv w t := by
  unfold runDriver at h
  obtain ⟨result, u, hcatch, hfinal⟩ := io_bind_ok h
  have hu : u = t ∧ (result = .ok 0 ∨ result = .error 0) := by
    cases result <;> cases hfinal <;> simp
  obtain ⟨rfl, hz⟩ := hu
  rcases catch_ok hcatch with hbody | ⟨err, _, _, herr⟩
  · obtain ⟨expanded, u₁, hexpand, h₁⟩ := io_bind_ok hbody
    cases expanded with
    | error e =>
      obtain ⟨_, _, hthrow, _⟩ := io_bind_ok h₁
      contradiction
    | ok args =>
      obtain ⟨args', u₂, heq, h₂⟩ := io_bind_ok h₁
      cases heq
      obtain ⟨config, u₃, hconfig, h₃⟩ := io_bind_ok h₂
      cases hc : Configuration.validateRequest config
          (Configuration.search_argv "-target" (commandLine args).toArray) with
      | error e =>
        simp only [hc] at h₃
        obtain ⟨_, _, hthrow, _⟩ := io_bind_ok h₃
        contradiction
      | ok valid =>
        cases valid
        simp only [hc] at h₃
        obtain ⟨initial, u₄, hinit, h₄⟩ := io_bind_ok h₃
        cases hp : Driver.parse (commandLine args) config initial with
        | error e =>
          simp only [hp] at h₄
          exact False.elim (reported_error_ne_zero h₄ hz)
        | ok parsed =>
          refine ⟨args, config, initial, parsed, _, _, _, hexpand,
            hconfig, hc, hinit, hp, ?_⟩
          cases hh : parsed.helpRequested with
          | true => exact .inl rfl
          | false =>
            cases hv : parsed.common.versionRequest with
            | some _ => exact .inr (.inl rfl)
            | none =>
              simp only [hp, hh, Bool.false_eq_true, if_false, hv] at h₄
              obtain ⟨_, start, _, h₅⟩ := io_bind_ok h₄
              by_cases he : parsed.common.diagnostics.num_errors > 0
              · rw [if_pos he] at h₅
                cases h₅
                simp at hz
              · rw [if_neg he] at h₅
                refine .inr (.inr ⟨rfl, rfl, Nat.eq_zero_of_not_pos he, ?_⟩)
                cases hplan : Driver.compilation_plan (reported parsed) with
                | error err =>
                  simp only [reported, hh, hv] at hplan
                  simp only [hplan] at h₅
                  exact False.elim (reported_error_ne_zero h₅ hz)
                | ok plan =>
                  refine ⟨plan, start, rfl, ?_⟩
                  simp only [reported, hh, hv] at hplan
                  simp only [hplan] at h₅
                  obtain ⟨code, _, hr, h₆⟩ := io_bind_ok h₅
                  cases h₆
                  simp at hz
                  subst code
                  simpa only [reported, hh, hv] using hr
  · split at herr
    · cases herr
      simp at hz
    · exact False.elim (reported_error_ne_zero herr hz)

/-- The standalone commands bypass configuration validation. A successful
    target lookup prints the description of a recognized target. -/
def AuxiliarySuccess (argv : List String) (w t : Void IO.RealWorld) : Prop :=
  (argv = ["--list-targets"] ∧ IO.println Target.listing w = .ok () t) ∨
  (∃ name target, argv = ["--target-info", name] ∧ Target.parse? name = some target ∧
    IO.println target.describe w = .ok () t) ∨
  (∃ dir, (argv = ["--backend-selftest"] ∧ dir = "." ∨
            argv = ["--backend-selftest", dir]) ∧ backendSelftest dir w = .ok 0 t)

/-- Every normal zero exit either ran a known auxiliary command or
    satisfies the compiler driver contract. -/
theorem main_success (argv : List String) {w t}
    (h : main argv w = .ok 0 t) :
    AuxiliarySuccess argv w t ∨
    DriverSuccess argv w t := by
  unfold main at h
  split at h
  · obtain ⟨_, _, out, done⟩ := io_bind_ok h
    cases done
    exact .inl (.inl ⟨rfl, out⟩)
  · rename_i name
    cases parsed : Target.parse? name with
    | some target =>
      simp only [parsed] at h
      obtain ⟨_, _, out, done⟩ := io_bind_ok h
      cases done
      exact .inl (.inr (.inl ⟨_, _, rfl, parsed, out⟩))
    | none =>
      simp only [parsed] at h
      have := reportError_status h
      contradiction
  · exact .inl (.inr (.inr ⟨".", .inl ⟨rfl, rfl⟩, h⟩))
  · exact .inl (.inr (.inr ⟨_, .inr rfl, h⟩))
  · exact .inr (runDriver_success _ h)

/-- Every successful compilation has one session in which each requested
    unit was read, translated, compiled and emitted. The semantics applies
    to the pre-expansion program passed to the real renderer. -/
def CompiledCommand [ExternalCalls] (arguments : List String)
    (config : Configuration.Config) (parsed : Driver.State) (plan : Driver.CompilationPlan) : Prop :=
  ∃ s : Session,
    s.state = reported parsed ∧ s.config = config ∧ s.frontEnd = defaultFrontEnd ∧
    s.argv = arguments ∧
    (∃ a b, PlanReceipt s plan.actions a b) ∧
    ∀ name ∈ Driver.requestedUnits s.state,
      ∃ input output a b text u tr ds asm cwd sources assembly v,
        compileCFile s name input output a = .ok () b ∧
        readPreprocessed input a = .ok text u ∧
        Driver.FrontendHook.run
          { flags := s.options.flags, diagnostics := s.options.diagnostics }
          name text = .ok (tr, ds) ∧
        (translationTrace s tr).outcome = .ok asm ∧
        Smallstep.BackwardSimulation (Csem.semantics tr.csyntax) (Asm.semantics asm) ∧
        Rendered tr.c2cState s.options cwd sources asm assembly ∧
        emitAssembly output assembly v = .ok () b

/-- Top-level statement over the `lcc` executable, for arbitrary arguments
    and IO worlds. Queries, self-test and the interpreter are
    separate exits. A preprocessor-only or link-only command can request no
    C translations. Tool success does not grant executable semantics. -/
theorem main_correct [ExternalCalls] (argv : List String) {w t}
    (h : main argv w = .ok 0 t) :
    AuxiliarySuccess argv w t ∨
    ∃ arguments config initial parsed u v z,
      Responsefile.expandArgs argv w = .ok (.ok arguments) u ∧
      loadConfiguration arguments u = .ok config v ∧
      Configuration.validateRequest config
      (Configuration.search_argv "-target" (commandLine arguments).toArray) = .ok () ∧
      initializeDiagnosticsColor (initialDriverState config) v = .ok initial z ∧
      Driver.parse (commandLine arguments) config initial = .ok parsed ∧
      (parsed.helpRequested = true ∨ parsed.common.versionRequest.isSome = true ∨
        (parsed.helpRequested = false ∧ parsed.common.versionRequest = none ∧
         parsed.common.diagnostics.num_errors = 0 ∧
         ∃ plan start, Driver.compilation_plan (reported parsed) = .ok plan ∧
           runPlan (reported parsed) plan config defaultFrontEnd arguments start = .ok 0 t ∧
           (parsed.common.flags.option_interp = true ∨ CompiledCommand arguments config parsed plan))) := by
  rcases main_success argv h with test | ⟨args, cfg, initial, parsed, u, v, z,
      hargs, hcfg, valid, hinit, hp, result⟩
  · exact .inl test
  refine .inr ⟨args, cfg, initial, parsed, u, v, z, hargs, hcfg, valid, hinit, hp, ?_⟩
  rcases result with help | version | ⟨hh, hv, he, plan, start, planned, run⟩
  · exact .inl help
  · exact .inr (.inl version)
  refine .inr (.inr ⟨hh, hv, he, plan, start, planned, run, ?_⟩)
  cases hi : parsed.common.flags.option_interp with
  | true => exact .inl rfl
  | false =>
    obtain ⟨_, s, hs, hc, hf, ha, ⟨_, _, history⟩, hall⟩ :=
      planned_compilation_correct (reported parsed) plan cfg args hi planned run
    have hno := (Driver.compilation_plan_sources (s := reported parsed) hi planned).1
    refine .inr ⟨s, hs, hc, hf, ha, ⟨_, _, history.receipt hf hno⟩, ?_⟩
    intro name hname
    rw [hs] at hname
    obtain ⟨_, _, path, dest, _, _, a, b, text, u', tr, ds, asm, cwd, sources,
      assembly, v', _, _, _, hfile, hread, hrun, hok, hsim, hrender, hemit⟩ := hall name hname
    refine ⟨path, dest, a, b, text, u', tr, ds, asm, cwd, sources, assembly, v',
      hfile, hread, ?_, hok, hsim, hrender, hemit⟩
    unfold Session.options Session.flags
    rw [hs]
    exact hrun

end LCC.Pipeline
