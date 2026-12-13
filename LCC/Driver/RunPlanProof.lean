/-
  From the executable's plan loop to the IO transitions for each unit.
  A normal interpreter return may end the loop early and is recorded as
  such. A normal non-interpreting plan runs every action in sequence.
-/
import LCC.Driver.CompileFileProof

namespace LCC.Pipeline

open Driver (Returns io_bind_ok PlanAction CompilationPlan)

/-- A successful plan body visits each action in order until it finishes
    or a specific action returns an early exit status. -/
inductive ActionsRun (s : Session) :
    List PlanAction → Void IO.RealWorld → UInt32 → Void IO.RealWorld → Prop
  | done (w) : ActionsRun s [] w 0 w
  | next {action rest w u status t}
      (run : runAction s action w = .ok none u)
      (tail : ActionsRun s rest u status t) :
      ActionsRun s (action :: rest) w status t
  | early {action rest w status t} (run : runAction s action w = .ok (some status) t) :
      ActionsRun s (action :: rest) w status t

private def step (s : Session) (action : PlanAction) (_ : Option UInt32 × Unit) :
    IO (ForInStep (Option UInt32 × Unit)) := do
  match ← runAction s action with
  | some status => pure (.done (some status, ()))
  | none => pure (.yield (none, ()))

private def loop (s : Session) (actions : List PlanAction) : IO UInt32 := do
  let out ← forIn actions (none, ()) (step s)
  match out.1 with
  | some status => pure status
  | none => pure 0

private def planBody (s : Session) (actions : List PlanAction) : IO UInt32 := do
  for action in actions do
    match ← runAction s action with
    | some status => return status
    | none => pure ()
  pure 0

private theorem planBody_loop (s : Session) (actions : List PlanAction) :
    planBody s actions = loop s actions := by
  unfold planBody loop
  congr 1
  · funext x
    rcases x with ⟨_ | _, _⟩ <;> rfl

private theorem loop_ok (s : Session) (actions : List PlanAction)
    {w status t} (h : loop s actions w = .ok status t) :
    ActionsRun s actions w status t := by
  induction actions generalizing w with
  | nil =>
    cases h
    exact .done _
  | cons action rest ih =>
    unfold loop at h
    rw [List.forIn_cons] at h
    obtain ⟨out, u, hfor, hend⟩ := io_bind_ok h
    obtain ⟨tag, v, hstep, htail⟩ := io_bind_ok hfor
    unfold step at hstep
    obtain ⟨result, z, hrun, htag⟩ := io_bind_ok hstep
    cases result with
    | some code =>
      cases htag
      cases htail
      cases hend
      exact .early hrun
    | none =>
      cases htag
      refine .next hrun (ih ?_)
      unfold loop
      change EST.bind _ _ v = _
      unfold EST.bind
      change forIn rest (none, ()) (step s) v = .ok out u at htail
      rw [htail]
      exact hend

private theorem finally_returns (body : IO α) (cleanup : IO β) {p : α → Prop}
    (h : Returns body p) : Returns (tryFinally body cleanup) p := by
  intro w a t hr
  change (tryFinally' body (fun _ => cleanup) >>= fun x => pure x.1) w = _ at hr
  obtain ⟨⟨x, y⟩, u, hbody, hpure⟩ := io_bind_ok hr
  cases hpure
  change @tryFinally' (EST IO.Error IO.RealWorld) _ _ _ body (fun _ => cleanup) w = _ at hbody
  dsimp only [tryFinally'] at hbody
  cases hx : body w with
  | ok value v =>
    simp only [hx] at hbody
    cases hc : cleanup v <;> rw [hc] at hbody
    · cases hbody
      exact h _ _ _ hx
    · contradiction
  | error e v =>
    simp only [hx] at hbody
    cases hc : cleanup v <;> rw [hc] at hbody <;> contradiction

/-- Inverting the real driver recovers its single session, and an ordered
    execution of the plan body. Timer collection and both finalizers can
    introduce exceptions, but cannot manufacture a returned status. -/
theorem runPlan_actions (state : Driver.State) (plan : CompilationPlan)
    (config : Configuration.Config) (frontEnd : FrontEnd) (argv : List String) :
    Returns (runPlan state plan config frontEnd argv) (fun status =>
      ∃ s w t, s.state = state ∧ s.config = config ∧ s.frontEnd = frontEnd ∧
        s.argv = argv ∧ ActionsRun s plan.actions w status t) := by
  unfold runPlan
  refine Returns.after ?_
  intro temporaries
  refine Returns.after ?_
  intro timers
  refine Returns.after ?_
  intro env
  let s : Session :=
    { temporaries, timers, profilePasses := env == some "1", frontEnd, state, config, argv }
  refine finally_returns _ _ ?_
  refine timeIO_returns _ _ _ _ _ ?_
  intro w status t h
  change planBody s plan.actions w = .ok status t at h
  rw [planBody_loop] at h
  exact ⟨s, w, t, rfl, rfl, rfl, rfl, loop_ok s plan.actions h⟩

theorem early_interpret (s : Session) (a : PlanAction) {w status t}
    (h : runAction s a w = .ok (some status) t) :
    ∃ name input, a = .interpret name input := by
  cases a with
  | interpret name input => exact ⟨name, input, rfl⟩
  | _ =>
    simp only [runAction] at h
    obtain ⟨_, _, _, h₁⟩ := io_bind_ok h
    obtain ⟨_, _, _, h₂⟩ := io_bind_ok h₁
    obtain ⟨_, _, _, h₃⟩ := io_bind_ok h₂
    cases h₃

/-- A schedule with no interpreter must finish every action and return
    zero. In particular no assembly or linker failure can be hidden by a
    later action that happens to succeed. -/
theorem ActionsRun.complete {s : Session} {actions : List PlanAction} {w status t}
    (run : ActionsRun s actions w status t)
    (normal : ∀ name input, PlanAction.interpret name input ∉ actions) :
    status = 0 ∧ ∀ a ∈ actions, ∃ u v, runAction s a u = .ok none v := by
  induction run with
  | done => exact ⟨rfl, by simp⟩
  | next first tail ih =>
    obtain ⟨hstatus, hall⟩ := ih (fun n i h => normal n i (List.mem_cons_of_mem _ h))
    refine ⟨hstatus, ?_⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl | h
    · exact ⟨_, _, first⟩
    · exact hall a h
  | early first =>
    obtain ⟨name, input, rfl⟩ := early_interpret s _ first
    exact False.elim (normal name input List.mem_cons_self)

/-- For a scheduled C unit, both artifact resolutions and the complete
    file compiler really returned, with the same session and IO state. -/
theorem runAction_compileC (s : Session) (name : String) (input output : Driver.Artifact)
    {w t} (h : runAction s (.compileC name input output) w = .ok none t) :
    ∃ path dest u v, s.artifactPath input w = .ok path u ∧
      s.artifactPath output u = .ok dest v ∧ compileCFile s name path dest v = .ok () t := by
  rw [runAction] at h
  obtain ⟨path, u, hinput, h₁⟩ := io_bind_ok h
  obtain ⟨dest, v, houtput, h₂⟩ := io_bind_ok h₁
  obtain ⟨⟨⟩, _, hcompile, h₃⟩ := io_bind_ok h₂
  cases h₃
  exact ⟨path, dest, u, v, hinput, houtput, hcompile⟩

/-- All compilation units in a non-interpreter plan have the same command
    line, configuration and options. This gives `compileCFile_correct` its
    actual normal-return hypothesis for every scheduled C source. -/
theorem runPlan_compiles (state : Driver.State) (plan : CompilationPlan)
    (config : Configuration.Config) (argv : List String)
    (normal : ∀ n i, PlanAction.interpret n i ∉ plan.actions)
    {w t status} (h : runPlan state plan config defaultFrontEnd argv w = .ok status t) :
    status = 0 ∧ ∃ s : Session,
      s.state = state ∧ s.config = config ∧ s.frontEnd = defaultFrontEnd ∧ s.argv = argv ∧
      (∃ a b, ActionsRun s plan.actions a status b) ∧
      ∀ name input output, PlanAction.compileC name input output ∈ plan.actions →
        ∃ path dest a b c d, s.artifactPath input a = .ok path b ∧
          s.artifactPath output b = .ok dest c ∧
          compileCFile s name path dest c = .ok () d := by
  obtain ⟨s, _, _, hs, hc, hf, ha, hrun⟩ :=
    runPlan_actions state plan config defaultFrontEnd argv _ _ _ h
  obtain ⟨hexit, hall⟩ := hrun.complete normal
  refine ⟨hexit, s, hs, hc, hf, ha, ⟨_, _, hrun⟩, ?_⟩
  intro name input output hmem
  obtain ⟨a, d, hr⟩ := hall _ hmem
  obtain ⟨path, dest, b, c, hi, ho, hfile⟩ := runAction_compileC s name input output hr
  exact ⟨path, dest, a, b, c, d, hi, ho, hfile⟩

/-- Successful execution of a real non-interpreter plan. Each C request
    in the driver's ordered input list has an actual translation, successful
    checked compiler outcome, simulation, expansion and emission. The input
    here is the preprocessed text actually read, which can differ from the
    original file. This result does not equate the semantics of independently
    compiled units with those of a host-linked binary. -/
theorem planned_compilation_correct [ExternalCalls] (state : Driver.State)
    (plan : CompilationPlan) (config : Configuration.Config) (argv : List String)
    (normal : state.common.flags.option_interp = false)
    (planned : Driver.compilation_plan state = .ok plan)
    {w t status} (h : runPlan state plan config defaultFrontEnd argv w = .ok status t) :
    status = 0 ∧ ∃ s : Session,
      s.state = state ∧ s.config = config ∧ s.frontEnd = defaultFrontEnd ∧ s.argv = argv ∧
      (∃ a b, ActionsRun s plan.actions a status b) ∧
      ∀ name ∈ Driver.requestedUnits state,
        ∃ input output path dest a b c d text u tr ds asm cwd sources assembly v,
          PlanAction.compileC name input output ∈ plan.actions ∧
          s.artifactPath input a = .ok path b ∧ s.artifactPath output b = .ok dest c ∧
          compileCFile s name path dest c = .ok () d ∧
          readPreprocessed path c = .ok text u ∧
          Driver.FrontendHook.run
            { flags := state.common.flags, diagnostics := state.common.diagnostics }
            name text = .ok (tr, ds) ∧
          (translationTrace s tr).outcome = .ok asm ∧
          Smallstep.BackwardSimulation (Csem.semantics tr.csyntax) (Asm.semantics asm) ∧
          Rendered tr.c2cState s.options cwd sources asm assembly ∧
          emitAssembly dest assembly v = .ok () d := by
  obtain ⟨hno, hnames⟩ := Driver.compilation_plan_sources normal planned
  obtain ⟨hexit, s, hs, hc, hf, ha, history, hall⟩ := runPlan_compiles state plan config argv hno h
  refine ⟨hexit, s, hs, hc, hf, ha, history, ?_⟩
  intro name hmem
  rw [← hnames, List.mem_filterMap] at hmem
  obtain ⟨action, haction, hname⟩ := hmem
  cases action with
  | compileC src input output =>
    cases hname
    obtain ⟨path, dest, a, b, c, d, hi, ho, hfile⟩ := hall _ input output haction
    obtain ⟨text, u, tr, ds, asm, cwd, sources, assembly, v, hread, hrun, _, hok, hsim,
      hrender, hemit⟩ := compileCFile_correct s hf name path dest hfile
    subst state
    exact ⟨input, output, path, dest, a, b, c, d, text, u, tr, ds, asm, cwd, sources,
      assembly, v, haction, hi, ho, hfile, hread, hrun, hok, hsim, hrender, hemit⟩
  | _ => cases hname

end LCC.Pipeline
