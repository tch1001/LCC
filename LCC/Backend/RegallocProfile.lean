import LCC.Backend.Regalloc
import LCC.Driver.CompilerProfile
import LCC.Driver.IOProof

namespace LCC.RegallocProfile

open Regalloc XTL

private abbrev ProfileM := StateT TempState (ExceptT Errmsg IO)

private def phase (profile : CompilerProfile.Config) (name : String)
    (action : Unit → Res α) : ProfileM α := do
  profile.emit (.started name)
  let start ← profile.clockMs
  let result ← IO.lazyPure action
  let stop ← profile.clockMs
  profile.emit (.finished name (stop - start))
  match result with
  | .ok value => pure value
  | .error message => throw message

private def total (profile : CompilerProfile.Config) (name : String)
    (action : Unit → α) : ProfileM α :=
  phase profile name (fun _ => .ok (action ()))

private def temporary (profile : CompilerProfile.Config) (name : String)
    (action : TempM α) : ProfileM α := do
  let state ← get
  let (value, state) ← total profile name (fun _ => Id.run (action.run state))
  set state
  pure value

private def coloring (profile : CompilerProfile.Config) (config : IRC.Config)
    (stagePrefix : String) (function : xfunction) (liveness : PMap.t VSet) :
    ProfileM (var → loc) := do
  let costs ← total profile (stagePrefix ++ "costs")
    (fun _ => spill_cost_table function)
  let initial := IRC.initWithConfig config (SpillCosts.get_stats costs)
  let graph ← total profile (stagePrefix ++ "interference") fun _ =>
    Id.run ((do
      for (pc, block) in PTree.elements function.fn_code do
        let _ ← add_interfs_block block (PMap.get pc liveness)
      add_interfs_destroyed
        (transfer_live function function.fn_entrypoint
          (PMap.get function.fn_entrypoint liveness))
        destroyed_at_function_entry : IRC.IRCM Unit).run initial).2
  let colored ← total profile (stagePrefix ++ "coloring")
    (fun _ => (Id.run (IRC.coloring.run graph)).2)
  pure (IRC.location_of_var colored)

private def rounds (profile : CompilerProfile.Config) (config : IRC.Config)
    (stagePrefix : String) : Nat → xfunction → VSet → Nat → ProfileM LTL.Function
  | 0, _, _, _ => throw Regalloc.Timeout
  | fuel + 1, function, spilled, count => do
      if count ≥ 40 then throw Regalloc.Timeout
      let roundPrefix := stagePrefix ++ s!"round {count}/"
      let next ← temporary profile (roundPrefix ++ "spill")
        (spill_function function spilled count)
      let liveness ← phase profile (roundPrefix ++ "liveness")
        (fun _ => liveness_analysis next)
      let allocation ← coloring profile config roundPrefix next liveness
      let remaining ← total profile (roundPrefix ++ "tospill")
        (fun _ => tospill_function next allocation)
      if VSet.is_empty remaining then
        phase profile (roundPrefix ++ "LTL") (fun _ => success next allocation)
      else
        rounds profile config stagePrefix fuel function
          (VSet.union spilled remaining) (count + 1)

private def allocate (profile : CompilerProfile.Config) (config : IRC.Config)
    (stagePrefix : String) (function : RTL.Function) : ProfileM LTL.Function := do
  let _ ← temporary profile (stagePrefix ++ "reset") reset_temps
  let split ← temporary profile (stagePrefix ++ "splitting")
    (Splitting.rename_function function)
  let environment ← phase profile (stagePrefix ++ "typing") fun _ =>
    match RTLtyping.type_function split with
    | .ok environment => .ok environment
    | .error message => .error (.MSG "RTL code after splitting is ill-typed:" :: message)
  let converted ← temporary profile (stagePrefix ++ "XTL")
    (function_of_RTL_function split environment)
  let liveness ← phase profile (stagePrefix ++ "liveness")
    (fun _ => liveness_analysis converted)
  let reduced ← total profile (stagePrefix ++ "dead-code")
    (fun _ => dead_code_elimination converted liveness)
  let allocation ← coloring profile config stagePrefix reduced liveness
  let spilled ← total profile (stagePrefix ++ "tospill")
    (fun _ => tospill_function reduced allocation)
  if VSet.is_empty spilled then
    phase profile (stagePrefix ++ "LTL") (fun _ => success reduced allocation)
  else
    rounds profile config stagePrefix 40 reduced spilled 1

/-- Effectful timing of `backend/Regalloc.ml` stages. The caller must still
    run `Allocation.check_function` on the returned candidate. -/
def run (profile : CompilerProfile.Config) (name : Ident) (function : RTL.Function)
    (config : IRC.Config := IRC.defaultConfig) : IO (Res LTL.Function) := do
  let result ← ((allocate profile config s!"Regalloc ${name.toNat}/" function).run
    XTL.initTemps).run
  pure <| match result with
    | .ok (allocated, _) => .ok allocated
    | .error message => .error message

/-! ### Erasing allocation timings

The IO computation and the pure reference have different monad stacks.
We track both the return value and the temporary state at each boundary.
Failures preserve their precise messages and bypass the continuation. -/

open Driver (Yields Returns)

private def exceptOfRes : Res α → Except Errmsg α
  | .ok a => .ok a
  | .error e => .error e

private def Erases (m : ProfileM α) (r : RM α) : Prop :=
  ∀ s, Yields (m.run s).run (exceptOfRes (r.run s))

private theorem run_bind (m : ProfileM α) (k : α → ProfileM β) (s : TempState) :
    ((m >>= k).run s).run = ((m.run s).run >>= fun
      | .ok (a, t) => ((k a).run t).run
      | .error e => pure (.error e)) := by
  change ((m.run s).run >>= ExceptT.bindCont _) = _
  congr 1
  funext x
  cases x <;> rfl

private theorem Erases.bind {m : ProfileM α} {r : RM α} {f : α → ProfileM β}
    {g : α → RM β} (h : Erases m r) (k : ∀ a, Erases (f a) (g a)) :
    Erases (m >>= f) (r >>= g) := by
  intro s
  rw [run_bind]
  refine Yields.bind (h s) ?_
  change Yields _ (exceptOfRes ((r.run s) >>= fun (a, t) => (g a).run t))
  cases r.run s with
  | error e => exact Yields.pure _
  | ok at' => exact k at'.1 at'.2

private theorem Erases.known {m : ProfileM α} {x : α} {f : α → ProfileM β}
    {r : RM β} (h : Erases m (pure x)) (k : Erases (f x) r) :
    Erases (m >>= f) r := by
  intro s
  rw [run_bind]
  exact Yields.bind (h s) (k s)

private theorem Erases.after {io : IO α} {f : α → ProfileM β} {r : RM β}
    (k : ∀ a, Erases (f a) r) :
    Erases (monadLift io >>= f) r := by
  intro s
  rw [run_bind]
  have eq : ((monadLift io : ProfileM α).run s).run =
      ((io >>= fun a => pure (Except.ok a : Except Errmsg α)) >>= fun
        | .ok a => pure (.ok (a, s))
        | .error e => pure (.error e)) := by
    change ((io >>= fun a => pure (Except.ok a : Except Errmsg α)) >>=
        ExceptT.bindCont _) = _
    congr 1
    funext x
    cases x <;> rfl
  rw [eq]
  refine Returns.bind (p := fun v : Except Errmsg (α × TempState) => ∃ a, v = .ok (a, s)) ?_ ?_
  · refine Returns.bind (p := fun v : Except Errmsg α => ∃ a, v = .ok a) ?_ ?_
    · refine Returns.after ?_
      intro a
      refine Returns.pure ?_
      exact ⟨a, rfl⟩
    · rintro _ ⟨a, rfl⟩
      refine Returns.pure ?_
      exact ⟨a, rfl⟩
  · rintro _ ⟨a, rfl⟩
    exact k a s

private theorem phase_erases (p : CompilerProfile.Config) (name : String)
    (action : Unit → Res α) :
    Erases (phase p name action) (liftR (action ())) := by
  unfold phase
  apply Erases.after
  intro _
  apply Erases.after
  intro start
  have hlazy : Erases (monadLift (IO.lazyPure action)) (pure (action ())) :=
    fun _ => Yields.pure _
  apply Erases.known hlazy
  apply Erases.after
  intro stop
  apply Erases.after
  intro _
  cases action () <;> exact fun _ => Yields.pure _

private theorem total_erases (p : CompilerProfile.Config) (name : String)
    (action : Unit → α) : Erases (total p name action) (pure (action ())) :=
  phase_erases p name (fun _ => .ok (action ()))

private theorem temporary_erases (p : CompilerProfile.Config) (name : String)
    (action : TempM α) : Erases (temporary p name action) (liftT action) := by
  intro s
  unfold temporary
  rw [run_bind]
  refine Yields.bind (Yields.pure (Except.ok (s, s) : Except Errmsg _)) ?_
  dsimp only
  rw [run_bind]
  exact Yields.bind (total_erases p name (fun _ => Id.run (action.run s)) s)
    (Yields.pure _)

private theorem color_after {α : Type} (a : IRC.IRCM α) (b : IRC.IRCM Unit)
    (c : IRC.IRCM (var → loc)) (g : IRC.graph) :
    (Id.run (c.run
      (Id.run ((a >>= fun _ => b).run g)).2)).2 =
    (Id.run ((a >>= fun _ => b >>= fun _ => c).run g)).2 := rfl

private theorem pure_erases {x y : α} (h : x = y) : Erases (pure x) (pure y) := by
  subst y
  exact fun _ => Yields.pure _

private theorem coloring_erases (p : CompilerProfile.Config) (config : IRC.Config)
    (label : String) (f : xfunction) (liveness : PMap.t VSet) :
    Erases (coloring p config label f liveness)
      (pure (IRC.location_of_var (coloring_graph config f liveness))) := by
  unfold coloring
  apply Erases.known (total_erases _ _ _)
  apply Erases.known (total_erases _ _ _)
  apply Erases.known (total_erases _ _ _)
  apply pure_erases
  apply congrArg IRC.location_of_var
  unfold coloring_graph coloring_graph_with_costs
  exact color_after _ _ IRC.coloring _

private theorem rounds_erases (p : CompilerProfile.Config) (config : IRC.Config)
    (label : String) (fuel : Nat) (f : xfunction) (spilled : VSet) (count : Nat) :
    Erases (rounds p config label fuel f spilled count)
      (more_rounds_with_config config fuel f spilled count) := by
  induction fuel generalizing spilled count with
  | zero => exact fun _ => Yields.pure _
  | succ fuel ih =>
    rw [rounds, more_rounds_with_config]
    split
    · exact fun _ => Yields.pure _
    apply Erases.bind (temporary_erases _ _ _)
    intro next
    apply Erases.bind (phase_erases _ _ _)
    intro liveness
    apply Erases.known (coloring_erases _ _ _ _ _)
    apply Erases.known (total_erases _ _ _)
    dsimp only
    split
    · exact phase_erases _ _ _
    · exact ih _ _

private theorem allocate_erases (p : CompilerProfile.Config) (config : IRC.Config)
    (label : String) (f : RTL.Function) :
    Erases (allocate p config label f) (regalloc_aux_with_config config f) := by
  unfold allocate regalloc_aux_with_config
  apply Erases.bind (temporary_erases _ _ _)
  intro _
  apply Erases.bind (temporary_erases _ _ _)
  intro splitFn
  cases RTLtyping.type_function splitFn with
  | error e =>
    intro s
    rw [run_bind]
    exact Yields.bind (phase_erases _ _ _ s) (Yields.pure _)
  | ok env =>
    apply Erases.known (phase_erases _ _ _)
    apply Erases.bind (temporary_erases _ _ _)
    intro converted
    apply Erases.bind (phase_erases _ _ _)
    intro liveness
    apply Erases.known (total_erases _ _ _)
    apply Erases.known (coloring_erases _ _ _ _ _)
    apply Erases.known (total_erases _ _ _)
    unfold first_round_with_config
    dsimp only
    split
    · exact phase_erases _ _ _
    · exact rounds_erases _ _ _ _ _ _ _

/-- Every normal return of the detailed timing allocator is exactly the
    configured pure result, for arbitrary IO clocks and event callbacks. -/
theorem run_result (p : CompilerProfile.Config) (name : Ident) (f : RTL.Function)
    (config : IRC.Config) :
    Yields (run p name f config) (regalloc_with_config config f) := by
  rw [regalloc_with_config_eq]
  unfold run
  refine Yields.bind (allocate_erases p config _ f initTemps) ?_
  cases (regalloc_aux_with_config config f).run initTemps <;> exact Yields.pure _

end LCC.RegallocProfile
