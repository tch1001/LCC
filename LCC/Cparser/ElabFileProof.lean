/-
  File-level connection for a single directly elaborated C99 definition.
  The final diagnostic passes may abort. Any successful run returns
  precisely the result of cleaning the recovered raw declarations.
-/
import LCC.Cparser.ElabMainProof

namespace LCC.Cparser.ElabProof.Main
open Elab

private def resetState (st : ElabState) : ElabState :=
  { st with
    cleanupRemovalEvents := []
    top_declarations := []
    top_environment := Env.empty, global_defines := {} }

private def cleanedState (post : ElabState) : ElabState :=
  { post with
    top_declarations := []
    cleanupRemovalEvents := (Cleanup.programWithEvents post.top_declarations).removalEvents }

private def checks (p : C.program) (st : ElabState) : ElabM Unit := do
  let cfg : Checks.CheckConfig :=
    { initialEnv := Env.initial st.initial, attributeRegistry := st.attributeRegistry }
  Checks.unused_variables p cfg
  Checks.unknown_attrs_program p cfg
  Checks.non_linear_conditional p cfg

private theorem singleton {st post : ElabState} {d : definition} {e : Env.t}
    (h : StateT.run (elab_definition false false false (Env.initial st.initial) d)
      (resetState st) = pure (([], e), post)) :
    StateT.run (elab_file [d]) st =
      StateT.run (do
        let p := Cleanup.program post.top_declarations
        checks p (cleanedState post)
        return p) (cleanedState post) := by
  have resetEq : StateT.run reset st = pure ((), resetState st) := rfl
  have getEq (s : ElabState) : StateT.run (getThe ElabState : ElabM _) s = pure (s,s) := rfl
  have cleanEq : StateT.run elaborated_program post =
      pure (Cleanup.program post.top_declarations, cleanedState post) := rfl
  have initial : (resetState st).initial = st.initial := rfl
  unfold elab_file checks
  simp only [bind_assoc]
  simp only [List.forIn_cons, List.forIn_nil, StateT.run_bind, resetEq, getEq,
    initial, h, pure_bind, StateT.run_pure, cleanEq]

private theorem result_eq {x : ElabM Unit} {v p : C.program} {st final ds ds'}
    (ok : Diagnostics.Diag.run (StateT.run (x >>= fun _ => pure v) st) ds =
      .ok ((p, final), ds')) : p = v := by
  unfold Diagnostics.Diag.run at ok
  rw [StateT.run_bind, StateT.run_bind] at ok
  cases h : StateT.run (StateT.run x st) ds with
  | error _ => rw [h] at ok; contradiction
  | ok x =>
      rw [h] at ok
      change Except.ok ((v, x.1.2), x.2) = Except.ok ((p, final), ds') at ok
      exact (congrArg (fun y => y.1.1) (Except.ok.inj ok)).symm

theorem file_cleanup (nm param block l : loc) {ss n} (st : ElabState)
    (fresh : Fresh (Env.initial st.initial)) (notBuiltin : Env.is_builtin st.initial "main" = false)
    (body : DirectBody [] ss n)
    (bound : n+3 ≤ 64 * ((reprStr (source nm param block l ss)).length + 2))
    {ds ds' p final}
    (ok : Diagnostics.Diag.run
      (StateT.run (elab_file [source nm param block l ss]) st) ds = .ok ((p, final), ds')) :
    ∃ ts, p = Cleanup.program [target (st.gensym.next+1) block l ts, array (st.gensym.next+3) l] ∧
      TypedProgram [source nm param block l ss] [target (st.gensym.next+1) block l ts] := by
  obtain ⟨e, post, ts, run, emitted, _, typed, _⟩ :=
    elaborate fresh nm param block l (resetState st) rfl rfl notBuiltin body bound
  rw [singleton (st := st) run] at ok
  have eq := result_eq ok
  rw [emitted] at eq
  exact ⟨ts, eq, typed⟩

end LCC.Cparser.ElabProof.Main
