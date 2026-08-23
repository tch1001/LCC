# Move of the `Behaviors.v` material from `Driver/Complements.lean` into `Common/Behaviors.lean`

Status: **complete** (2026-08-23).  Both modules and the full `lake build`
are green.  No `sorry`, no `axiom`, no `native_decide`, no `bv_decide`.

`LCC/Driver/Complements.lean` used to carry four whole sections of
`common/Behaviors.v` (plus their Lean-specific helpers) because
`LCC/Common/Behaviors.lean` stopped after the forward-simulation results.
That material now lives in `LCC/Common/Behaviors.lean`, appended after
`forward_simulation_same_safe_behavior` in the same order as `Behaviors.v`:

1. The coinductive inversion helpers `foreverSilent_inv`,
   `foreverReactive_inv`, `forever_inv` (Lean-specific, no Coq counterpart;
   see the gotchas in `docs/progress/Complements.md` — `cases` on the
   `coinductive` predicates only works when `step`/`ge` are free variables).
2. Section `BACKWARD_SIMULATIONS`: `safe_along_behavior`, `safe_along_safe`,
   `star_safe_along`, `not_safe_along_behavior`, `backward_simulation_star`,
   `backward_simulation_forever_silent`,
   `backward_simulation_forever_reactive`,
   `backward_simulation_state_behaves`,
   `backward_simulation_behavior_improves`,
   `backward_simulation_same_safe_behavior`.
3. Section `ATOMIC`: `atomic_step_E0_inv`, `atomic_step_from_E0_inv`,
   `atomic_step_cons_inv`, `atomic_step_of_buffer` (helpers), then
   `atomic_finish`, `step_atomic_plus`, `star_atomic_star`,
   `atomic_forward_simulation`, `atomic_star_star_gen`, `atomic_star_star`,
   `atomic_forever_silent_forever_silent`, `star_atomic_output_trace_gen`,
   `star_atomic_output_trace`, `atomic_forever_reactive_flush` (helper),
   `atomic_forever_reactive_forever_reactive`, `atomic_behaviors`.
4. Section `INF_SEQ_DECOMP`: `tstep`, `tsteps`, `tsteps_trans`,
   `tsteps_star`, `tsteps_forever`, `treactive`, `tsilent`,
   `treactive_or_tsilent`, `tsilent_forever_silent`,
   `treactive_forever_reactive`, `forever_silent_or_reactive`.
5. Section `BIGSTEP_BEHAVIORS`: `behavior_bigstep_terminates`,
   `behavior_bigstep_diverges`.

## Namespace change

Everything moved from `namespace LCC.Complements` into the plain
`namespace LCC` used throughout `Behaviors.lean` (matching
`forward_simulation_behavior_improves` etc.), so
`LCC.Complements.atomic_behaviors` is now `LCC.atomic_behaviors`, and so on.
The remaining proofs in `Complements.lean` reference these names
unqualified from inside `namespace LCC.Complements`, so they resolve to the
`LCC`-level declarations without edits.  Nothing outside
`Driver/Complements.lean` referenced the old `LCC.Complements.*` names.

Every moved declaration is byte-identical to its previous text except for
the two big-step lemmas (next section) and the section-header doc comments.

## The one forced restatement: `BIGSTEP_BEHAVIORS`

The Complements copy of `behavior_bigstep_terminates` /
`behavior_bigstep_diverges` was stated against **`Cstrategy`'s** private
`BigstepSemantics` / `BigstepSound` records (fields `terminates` /
`diverges`), because that is what `Cstrategy.bigstep_semantics_sound`
produces.  `Behaviors.lean` imports only `LCC.Common.Smallstep` and must
not import the frontend, so the moved lemmas are stated — exactly as in
`Behaviors.v` — against the generic `Smallstep.BigstepSemantics` /
`Smallstep.BigstepSound` (fields `bigstep_terminates` / `bigstep_diverges`,
`bigstep_terminates_sound` / `bigstep_diverges_sound`).  The proof bodies
are unchanged apart from the two field names.

`Complements.lean` bridges the two record families with a two-line private
lemma (the field types are definitionally identical):

```lean
private theorem cstrategy_bigstep_sound {B : Cstrategy.BigstepSemantics}
    {L : Semantics} (sound : Cstrategy.BigstepSound B L) :
    BigstepSound ⟨B.terminates, B.diverges⟩ L :=
  ⟨sound.terminates_sound, sound.diverges_sound⟩
```

`bigstep_cstrategy_preservation` now calls
`behavior_bigstep_terminates (cstrategy_bigstep_sound
(Cstrategy.bigstep_semantics_sound p))` (likewise `_diverges`); the
`(bigstep_semantics p).terminates ≡ bigstep_program_terminates p`
unfolding is handled by definitional unification.  If the duplicated
big-step records in `Cstrategy` are ever unified with `Smallstep`'s, this
bridge can simply be deleted.

Note: the bridge lives *above* `section WholeProgram`; inside the section
it triggers the `unusedSectionVars` linter (it uses none of the section's
instance variables).

## What stayed in `Complements.lean`

Only genuine `driver/Complements.v` material: the 11 CompCert theorems,
the `specification` definitions, and the private `improves_cases` helper.
The file shrank from 1053 to 338 lines; its header NOTE about the
temporarily-inlined `Behaviors.v` material is deleted.  The stale "Next
step" section at the end of `docs/progress/Complements.md` is now done.

## Verification

* `~/.elan/bin/lake build LCC.Common.Behaviors LCC.Driver.Complements`
  and a full `~/.elan/bin/lake build` (144 jobs): green, zero warnings.
* Scratch-file axiom audit:

  ```
  'LCC.Complements.transf_c_program_preservation' depends on axioms: [propext, Classical.choice, Quot.sound]
  ```

## Gotcha encountered (environment, not code)

Parallel wave agents were rebuilding the tree at the same time; two
intermediate `lake build` runs failed with vanished `.olean` files
(`X86/ConstpropOpproof`, `Cfrontend/Ctyping`, `Common/Memory`).  Sleeping
a few seconds and re-running `lake build` resolved every instance — no
source change was involved.
