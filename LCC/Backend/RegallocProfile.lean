import LCC.Backend.Regalloc
import LCC.Driver.CompilerProfile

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

end LCC.RegallocProfile
