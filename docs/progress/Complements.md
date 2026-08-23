# `LCC/Driver/Complements.lean` — port of `driver/Complements.v`

Status: **complete**. `~/.elan/bin/lake build LCC.Driver.Complements` is green.
No `sorry`, no `axiom`, no `native_decide`, no `bv_decide`.
`#print axioms` on every top-level result lists only
`propext, Classical.choice, Quot.sound`.

Import line still to be added by the orchestrator (this agent did not edit
`LCC.lean`), directly after `import LCC.Driver.Compiler` (line 139):

```
import LCC.Driver.Complements
```

## All 11 CompCert results are ported and proved

Everything lives in `namespace LCC.Complements`.

| Coq (`driver/Complements.v`) | Lean | status |
|---|---|---|
| `transf_c_program_preservation` | same | proved |
| `transf_c_program_is_refinement` | same | proved |
| `transf_cstrategy_program_preservation` | same | proved |
| `bigstep_cstrategy_preservation` | same | proved |
| `transf_c_program_preserves_spec` | same | proved |
| `transf_c_program_preserves_initial_trace` | same | proved |
| `compiled_linking_succeeds` | same | proved |
| `separate_transf_c_program_preservation` | same | proved |
| `separate_transf_c_program_is_refinement` | same | proved |
| `separate_transf_c_program_preserves_spec` | same | proved |
| `separate_transf_c_program_preserves_initial_trace` | same | proved |

Supporting definitions also ported: `specification`,
`c_program_satisfies_spec`, `asm_program_satisfies_spec`,
`safety_enforcing_specification`, `c_program_has_initial_trace`,
`asm_program_has_initial_trace`.

## Important: this file also contains a large chunk of `common/Behaviors.v`

`LCC/Common/Behaviors.lean` stops after the *forward* simulation results
(`forward_simulation_behavior_improves`, `forward_simulation_same_safe_behavior`).
Everything `Complements.v` actually rests on was therefore **missing** and had
to be ported here so this module is self-contained.  It is all in
`namespace LCC.Complements` and should be **moved verbatim into
`LCC/Common/Behaviors.lean`** when that file is extended (nothing in the
proofs is Complements-specific).

Ported from `Behaviors.v`:

* section `BACKWARD_SIMULATIONS`: `safe_along_behavior`, `safe_along_safe`,
  `star_safe_along`, `not_safe_along_behavior`, `backward_simulation_star`,
  `backward_simulation_forever_silent`,
  `backward_simulation_forever_reactive`,
  `backward_simulation_state_behaves`,
  `backward_simulation_behavior_improves`,
  `backward_simulation_same_safe_behavior`.
* section `ATOMIC`: `atomic_finish`, `step_atomic_plus`, `star_atomic_star`,
  `atomic_forward_simulation`, `atomic_star_star_gen`, `atomic_star_star`,
  `atomic_forever_silent_forever_silent`, `star_atomic_output_trace`
  (+ `_gen`), `atomic_forever_reactive_forever_reactive`, `atomic_behaviors`.
* section `INF_SEQ_DECOMP`: `tstep`, `tsteps`, `tsteps_trans`, `tsteps_star`,
  `tsteps_forever`, `treactive`, `tsilent`, `treactive_or_tsilent`,
  `tsilent_forever_silent`, `treactive_forever_reactive`,
  `forever_silent_or_reactive`.
* section `BIGSTEP_BEHAVIORS`: `behavior_bigstep_terminates`,
  `behavior_bigstep_diverges`.

Extra local helpers with no Coq counterpart (Lean-specific, see gotchas):
`foreverSilent_inv`, `foreverReactive_inv`, `forever_inv`,
`atomic_step_E0_inv`, `atomic_step_from_E0_inv`, `atomic_step_cons_inv`,
`atomic_step_of_buffer`, `improves_cases`.

## Deliberate deviations from the Coq text

1. **`compiled_linking_succeeds` is `Prop`-valued.**  Coq returns
   `{ asm_program | link_list asm_units = Some asm_program }` (a `Type`), and
   then defines `asm_program := proj1_sig …` for the rest of the section.
   The Lean version states `∃ asm_program, link_list asm_units = some asm_program`.
   The four `separate_*` theorems instead take `asm_program` together with
   `hasm : link_list asm_units = some asm_program` as explicit parameters,
   which is equivalent and avoids a `Type`-valued choice.
2. **No Coq `Section` variables.**  `c_units`, `asm_units`, `c_program`,
   `asm_program` and the linking/compilation hypotheses are explicit
   arguments of each `separate_*` theorem.
3. **`backward_simulation_forever_silent` avoids `forever_silent_N`.**  Coq
   builds a `forever_silent_N` witness by `cofix`.  Lean's `coinductive`
   `ForeverSilentN` has two constructors, so its generated `coinduct` is
   awkward; instead the invariant of `ForeverSilent.coinduct` carries a
   *pending* silent `Star` towards a matching state, and the index decrease
   is handled by an inner `S.bsim_order_wf.induction`.  Same theorem, same
   strength.
4. **`INF_SEQ_DECOMP` uses `S × TraceInf` instead of the dependent `tstate`.**
   CompCert's `tstate` packages the `forever` proof term.  In Lean `Forever`
   is a `Prop`, so the proof is carried as a side condition of `tstep`
   (`tstep step ge t P Q := step ge P.1 t Q.1 ∧ P.2 = t *** Q.2 ∧
   Forever step ge Q.1 Q.2`).  `tsteps_forever` propagates it.
5. **Big-step interface.**  `LCC/Cfrontend/Cstrategy.lean` declares its *own*
   `BigstepSemantics` / `BigstepSound` (fields `terminates` / `diverges`,
   `terminates_sound` / `diverges_sound`) rather than reusing
   `Smallstep.BigstepSemantics` (fields `bigstep_terminates` /
   `bigstep_diverges`).  `behavior_bigstep_terminates` /
   `behavior_bigstep_diverges` here are stated against the **Cstrategy**
   records, because that is what `Cstrategy.bigstep_semantics_sound` produces.
   If the two copies are ever unified, restate these two lemmas.

## Gotchas for the next agent

* **`cases` does not work on the `coinductive` predicates when the `step`/`ge`
  parameters are not free variables.**  `cases h` on
  `L.ForeverSilent s` (i.e. `Smallstep.ForeverSilent L.step L.globalenv s`)
  fails with *"major premise type is not an inductive type"*, even though the
  identical `cases` succeeds inside `Smallstep.lean` where `step`/`ge` are
  section variables.  Workaround: the `foreverSilent_inv` /
  `foreverReactive_inv` / `forever_inv` lemmas at the top of this file, stated
  with `{step}` `{ge}` as implicit binders, where `cases` does work.
* **`X.coinduct` obligation shapes** (all confirmed against Lean 4.32.1):
  * `ForeverSilent.coinduct step ge pred : (∀ s, pred s → ∃ s', step ge s E0 s' ∧ pred s') → ∀ s, pred s → …`
  * `Forever.coinduct step ge pred : (∀ s T, pred s T → ∃ s' t T', step ge s t s' ∧ pred s' T' ∧ T = t *** T') → …`
  * `ForeverReactive.coinduct step ge pred : (∀ s T, pred s T → ∃ s' t T', Star step ge s t s' ∧ t ≠ E0 ∧ pred s' T' ∧ T = t *** T') → …`
  `X.casesOn` also exists; `X.dest` / `X.cases` / `X.inv` do not.
* **`AtomicStep` inversions need the trace/state generalized.**  Casing an
  `AtomicStep L ge (E0, s) E0 ts'` directly fails to discharge the `start` /
  `continue` branches because `E0` is a `def` that the index unifier does not
  reduce.  The helpers `atomic_step_E0_inv`, `atomic_step_from_E0_inv`,
  `atomic_step_cons_inv` take the trace/state as a free variable plus an
  equation, then `simp [E0]` kills the impossible branches.
* **`by_contra` and `push_neg` are Mathlib.**  This project is core-Lean only;
  use `apply Classical.byContradiction; intro h` instead.  All the classical
  reasoning in `not_safe_along_behavior` and `treactive_or_tsilent` is done
  that way.
* **`Cstrategy` shadows some `Smallstep` names.**  `Cstrategy.well_behaved_traces`
  and `Cstrategy.strongly_receptive` are separate (but definitionally equal)
  copies of the `Smallstep` ones.  `(Cstrategy.semantics_strongly_receptive p).ssr_well_behaved`
  typechecks as `Smallstep.well_behaved_traces (Cstrategy.semantics p)` by
  unfolding, which is how `transf_cstrategy_program_preservation` gets its
  `WBT` hypothesis.  (`Compiler.strategyStronglyReceptive` is `private`, so it
  cannot be reused from here.)
* **Typeclass burden.**  Every top-level result needs
  `[ExternalCalls] [Compiler.CompilerPrinters] [CompilerOptions]
  [SimplExpr.FreshIdentOracle] [SelectOp.SymbolRelocationOracle]
  [Selection.IfConversionHeuristic] [RTLgen.BranchPredictionOracle]
  [Inlining.InliningOracle] [Linearize.EnumerationOracle]
  [Allocation.RegallocOracle]` plus, per program `p`,
  `[Cstrategy.StrategyDecisions (Csem.globalenv p)]` — inherited from
  `Compiler.transf_c_program_correct`.  Note `CompilerOptions` lives at `LCC`
  top level (`Driver/Compopts.lean`) while `CompilerPrinters` is in
  `LCC.Compiler`.

## Next step

Move the `Behaviors.v` material listed above out of this file into
`LCC/Common/Behaviors.lean` (it is a pure copy-paste plus renaming the
namespace), and delete the duplicated `NOTE` header comment here.
