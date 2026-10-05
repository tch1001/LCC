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

## Fidelity: choosing the *same* registers as `ccomp`

Correctness never depended on this (`Allocation.check_function` validates
every allocation), but byte-identical assembly does.  Before this pass, 25
of the 35 programs in `tests/c` differed from `/home/degen2/lcc/ccomp`
(CompCert 3.17), **21 of them only in the registers picked**.  Four
divergences were found; with all four fixed every one of those 21 is
byte-identical, and the only assembly difference left in the whole corpus
is the order of the `__stringlit_N` globals, which comes from the front
end (§*Not fixed here*).

### Method

`ccomp` supports `-dalloctrace`, which dumps the initial XTL, the live
sets and the colouring.  A copy of the CompCert tree was built with a few
extra `eprintf`s in `backend/IRC.ml` and `backend/Splitting.ml` — one per
`nodeOfVar` that creates a node, one for `Hashtbl.iter`'s order in
`initialNodePartition`, one for the node order `nodeOrder` returns, one
per `assign_color`, and one per `Splitting.reg_for` that calls
`XTL.new_reg` — and matching `dbg_trace`s were put in `IRC.lean` and
`Splitting.lean`.  Diffing the two traces on `tests/c/21_compound_literal.c`
localised each divergence in turn.  (The instrumented tree and the traces
are scratch, not part of the repository.)

### 1. `IRC.initialNodePartition`: OCaml's `Hashtbl.iter` order

```ocaml
Hashtbl.iter (fun _ a -> part_node a) g.varTable
```

is the *only* place the interference graph is enumerated, and the order it
yields is the order in which nodes are pushed onto `simplifyWorklist` /
`freezeWorklist` / `spillWorklist` — hence the order `simplify` pops them,
hence the select stack, hence the colours.  The port iterated `varTable`
in creation order.

OCaml's order is neither creation order nor anything derivable from one:
`Hashtbl.iter` scans the bucket array from index 0 upwards and follows
each chain from the most recently added binding to the oldest, and the
bucket of a key is `Hashtbl.hash key land (Array.length data - 1)`.
`IRC.lean` now models this exactly:

* `OCamlValue` is the runtime representation of a value (unboxed
  immediates for constant constructors, `block tag fields` for the
  others), and `ovOfVar`/`ovOfPos`/`ovOfZ`/`ovOfLoc`/… map an `XTL.var`
  onto it — `xI` is tag 0 and `xO` tag 1 because `BinNums.v` declares
  `xI` first, `Z0` is the immediate 0, `R` is tag 0 and `S` tag 1, and
  `Mreg`/`Slot`/`Typ` are all constant constructors.
* `OCamlValue.camlHash` is `caml_hash` from `runtime/hash.c` with
  `Hashtbl.hash`'s parameters (`count = 10`, `limit = 100`, `seed = 0`):
  the MurmurHash3 `MIX`/`FINAL_MIX` macros over a breadth-first walk that
  mixes each immediate as its value word `2n+1` and each block as its
  header `wosize <<< 10 ||| tag`, masked to 30 bits at the end.
* `ocamlHashtblOrder` replays the table itself: 256 buckets
  (`Hashtbl.create 253` → `power_2_above 16 253`), `add` conses at the
  head of its bucket, `resize` (at `size > 2 * length data`) walks the old
  buckets in order and *appends* each binding at the tail of its new
  bucket, and `iter` reads buckets 0 upwards, head first.

`camlHash` was validated against OCaml 5.4 (the switch that builds
`ccomp`) on every `XTL.var` shape the allocator builds: all `V(r, ty)`
for `1 ≤ r ≤ 400`, all `L(R mr)`, and all `L(S(sl, ofs, ty))` for
`-40 ≤ ofs ≤ 200` — 6770 values, all equal.

The insertion sequence is read off `graph.nodes`: `nodeOfVar` pushes a
node exactly when it adds its variable to `varTable`, so the nodes from
`firstGraphNode = 5` on (indices 0…4 are the worklist sentinels) are the
table's bindings in insertion order.

### 2. `XTL.VSet`: OCaml's *polymorphic* `compare`, not the numeric one

```ocaml
module VSet = Set.Make(struct type t = var let compare = compare end)
```

`Regalloc.add_interfs_def`/`_move`/`_destroyed`/`_caller_save`/`_live`
walk live sets with `VSet.iter`, and that walk is what creates the graph
nodes — so it fixes the insertion order that §1 then hashes.

`compare` here is OCaml's *structural* comparison, not `Pos.compare`:
constant constructors sort before blocks, and two blocks compare on their
tag before their fields.  On a Coq `positive` that gives
`xH < xI _ < xO _`, i.e. a bit-reversed order; on a Coq `Z`,
`Z0 < Zpos _ < Zneg _`.  The port used the `Ord` instance derived from
Lean's declaration order (`xH < xO < xI`) and numeric `Int` order for the
`S` offset.  `XTL.lean` now defines `posCompare`, `posNatCompare`,
`zCompare`, `locCompare` and `instOrdVar` to reproduce OCaml exactly;
`Mreg`, `Slot` and `Typ` are all-constant-constructor types, so their
derived `Ord` was already right.

### 3. `PTree.map` / `PTree.map1` traversal order

`Splitting.rename_function` renames the body with `PTree.map`, and
`Regalloc.function_of_RTL_function` converts it with `PTree.map1`; both
allocate fresh XTL registers as a side effect, so the traversal order
*is* the numbering.  The extracted code is

```ocaml
| Node111 (l, x, r) ->
  Node111 ((map' f l (Coq_xO i)), (f (prev i) x), (map' f r (Coq_xI i)))
```

and **OCaml evaluates the arguments of a constructor right to left**, so
the effects run *right subtree, node, left subtree* — the exact reverse of
`PTree.elements`, which is the in-order traversal the port used.  Both
`mapCodeM`s now fold over `(PTree.elements c).reverse`.

(`PTree.fold`/`fold1` are unaffected: their accumulator threads through
`fold' f (xI i) r (f (fold' f (xO i) l v) …)`, so the data dependency
forces in-order, which `Maps.lean` already reproduces.  Same for
`XTL.transform_basic_blocks`, which is written with `PTree.fold` and
`List.fold_left`.)

### 4. Right-to-left evaluation wherever a temporary is allocated

The same rule bites inside instructions and records:

* `Splitting.ren_instr`.  `Iop(op, ren_regs before args, ren_reg after
  res, s)` renames the **result before the arguments**; likewise
  `Iload`/`Istore`/`Icall`/`Itailcall`/`Ibuiltin`.  (`ren_regs` is
  `List.map`, whose stdlib definition forces left-to-right, so argument
  lists keep their order.)  `map_builtin_arg`/`_res` on `BA_splitlong` /
  `BA_addptr` / `BR_splitlong` likewise take the second component first.
* `Splitting.rename_function`'s result record: OCaml evaluates record
  fields right to left, so `fn_code = PTree.map …` runs **before**
  `fn_params = ren_regs …`.  The parameters therefore pick up registers
  that the body already allocated.
* `Regalloc.finish_parmove`: `Xparmove(srcs', dsts', new_temp Tint,
  new_temp Tfloat)` allocates the **float** temporary first, so `ftmp`
  gets the *lower* number — visible in `ccomp`'s own trace as
  `… using x11, x10`.

Places that already matched, and why: `Regalloc.movelist` recurses into
its continuation first (`move v1 v2 (← movelist vl1 vl2 k)` desugars to
exactly OCaml's right-to-left order); `block_of_RTL_instr`'s `Icall` and
`Ibuiltin` cases already bind the continuation `k` before the outer
`parmove_regs2locs`/`movelist`; `block_of_generic_op` already runs
`move res3 res1` before `movelist args1 args3`; the whole spilling phase
(`reload_var`, `save_var`, `spill_instr`, `spill_block`) is written with
`let … in` chains threading `eqs`, so its order is forced by the data
dependency in OCaml too.

Because the XTL numbering feeds `Hashtbl.hash`, any one of these four
permutes the bucket layout of §1 and therefore the whole colouring: they
had to be fixed together before any of them showed up as an improvement.

### A diagnosis that turned out to be wrong

`docs/progress/Frontend-e2e.md` §5(b) blamed the residual difference in
`11_struct_value` and `12_struct_ptr` on `Cminorgen.build_compilenv`,
whose Coq `Mergesort.Sort` is not Lean's stable `List.mergeSort` when
keys compare equal.  That may still be a real divergence in principle,
but it is not what those two tests were showing: both became
byte-identical from the four fixes above alone, with `Cminorgen.lean`
untouched.  The offsets they disagreed on were `Local` stack slots handed
out by `IRC.find_slot`/`reuse_slot`, i.e. they were a *colouring*
difference wearing a stack-slot costume — `assign_color` reaches the slot
path in the same order it reaches the register path.

### Not fixed here

The remaining assembly difference on the corpus is the order of the
`__stringlit_N` definitions in `.rodata`, from `Cfrontend/C2C.ml`:

```ocaml
let globs2 = Hashtbl.fold (fun s id l -> global_for_string s id :: l)
                          stringTable globs1
```

This is the same `Hashtbl` phenomenon as §1 — `stringTable` is a
`(string, ident) Hashtbl.t` created with `Hashtbl.create 47` (→ 64
buckets), and `fold` conses, so the emitted list is the reverse of
`iter`'s order.  Reproducing it needs `camlHash` extended with
`caml_hash_mix_string` (`runtime/hash.c` mixes the string four bytes at a
time, little-endian, then a `len`-dependent tail) applied to the OCaml
string, plus `ocamlHashtblOrder` with 64 buckets.  Both pieces would have
to move out of `LCC/Backend/IRC.lean` into a module the front end can
import; `LCC/Cfrontend/C2C.lean` is outside this change's scope.
