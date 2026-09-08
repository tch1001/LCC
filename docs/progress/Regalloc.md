# Register allocator (unverified oracle): XTL / Splitting / IRC / Regalloc

Port of CompCert's OCaml register allocator (`backend/XTL.ml`,
`Splitting.ml`, `IRC.ml`, `Regalloc.ml`), which is unverified glue in
CompCert too: its output is checked by the verified validator in
`LCC/Backend/Allocation.lean` (`RegallocOracle`).

Status: **complete, all four files build.**

| File | Status |
|---|---|
| `LCC/Backend/XTL.lean` | builds |
| `LCC/Backend/Splitting.lean` | builds |
| `LCC/Backend/IRC.lean` | builds |
| `LCC/Backend/Regalloc.lean` | builds (full port of `Regalloc.ml`, 1387 lines) |

`Regalloc.lean` ends with

```lean
def regalloc (f : RTL.Function) : Res LTL.Function
instance : Allocation.RegallocOracle := ⟨regalloc⟩
```

so `Allocation.transf_function` (regalloc + the verified
`Allocation.check_function`) is now runnable.

`LCC.lean` still needs, after `import LCC.Backend.Inliningaux`:

```lean
import LCC.Backend.Regalloc
```

(not added here: `LCC.lean` is edited by another session).

## Sections of `Regalloc.ml` and where they are

| OCaml | Lean |
|---|---|
| `is_two_address` … `block_of_RTL_instr`, `function_of_RTL_function` | "Initial conversion from RTL to XTL" |
| `live_before` … `liveness_analysis`, `pair_block_live` | "Liveness analysis" |
| `dce_*`, `dead_code_elimination` | "Dead code elimination" |
| `spill_costs` (`charge*`) | "Spill costs" (namespace `SpillCosts`) |
| `add_interfs_*`, `find_coloring` | "Construction and coloring of the interference graph" |
| `is_reg`, `add_tospill`, `tospill_*` | "Determination of variables that need spill code insertion" |
| `find_reg_containing`/`add`/`kill`, `reload_*`, `save_*`, `trim`, `spill_instr`, `spill_block`, `spill_function` | "Spilling" |
| `Bad_LTL`, `mreg_of`, `make_move`, `make_parmove`, `transl_*` | "Generation of LTL from XTL" |
| `Timeout`, `first_round`/`more_rounds`/`success`, `regalloc` | "All together" |
| — | "Tests" (two hand-built RTL functions, `#guard_msgs in #eval`) |

## Modelling notes / gotchas

- Effects: the driver runs in `RM := StateT XTL.TempState Res`; `liftT`
  lifts the temp-allocating `XTL.TempM`, `liftR` lifts `Res`, `rmError`
  raises.  `Bad_LTL` and `Timeout` are `Errmsg` constants, and `regalloc`
  produces exactly the `Errors.Error` messages the OCaml handlers do.
- `max_age`/`max_num_eqs` (OCaml globals) are explicit parameters of
  `trim`/`spill_instr`/`spill_block`, set by `spill_function` from `round`.
- `more_rounds` takes a `fuel` argument mirroring the OCaml `count >= 40`
  bound (count grows by one per round, so fuel never runs out first), which
  keeps the definition structurally recursive.
- `make_parmove` uses a pure record `ParmoveState` (`src`, `status`, the
  reversed `code`) instead of OCaml's mutable arrays; the mutually
  recursive `move_one`/`move_loop` are the only `partial def`s in the file.
- The `assert false` paths (`Xreload`/`Xspill` in `tospill_instr` and
  `spill_instr`, mismatched list lengths) are silent identities: a bad
  allocation surfaces as `Bad_LTL` or is rejected by the validator.
  The OCaml `Type_error_at pc` handler has no counterpart —
  `XTL.type_function` is only used by the dropped tracing code.
- Tracing (`option_dalloctrace`, `PrintXTL`/`PrintLTL` dumps) is dropped.
- IRC gotchas: inside `namespace LCC` the name `Float` is `LCC.Float`
  (Flocq binary64), so spill costs use `_root_.Float`; `Array.setD`
  does not exist (use `setIfInBounds`).
- Tests use `#guard_msgs in #eval` rather than `#guard`/`decide`: the IRC
  spill costs are `_root_.Float`, which the kernel cannot reduce.
