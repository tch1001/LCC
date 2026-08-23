# Consolidating the one-bits decomposition lemmas into `Integers.lean`

Status: **done** — the four generic bit-decomposition lemmas that were
duplicated privately in three `X86/Select*proof` files now live once, publicly,
in `LCC/Lib/Integers.lean`, and the `-- TODO: one_bits_decomp` there is closed
with the real CompCert `Int.one_bits_decomp` / `Int64.one_bits'_decomp`.
Follow-up of `docs/progress/bv-decide-removal.md` (its "Follow-up for the
`LCC/Lib/Integers.lean` owner" section) and PROGRESS.md queue item 2.

## What landed in `LCC/Lib/Integers.lean`

New section `Bit decomposition — Integers.v Z_one_bits summation theory`,
placed at the `LCC` top level just before `namespace I32` (the lemmas are
generic over `BitVec w` and serve both `I32` and `I64`):

* `LCC.foldr_bits_init` — pulls the accumulator out of a `+`-fold;
* `LCC.one_shiftLeft_eq` — `1#w <<< k = BitVec.ofNat w (2 ^ k)`;
* `LCC.foldr_bits_gen` — induction on the prefix length `k`: folding
  `g j = 1 <<< j` over the set bits below `k` yields `x % 2^k`;
* `LCC.foldr_bits_all` — the `k = w` instance, exactly `x`.

The `g`-parameterisation (side condition `∀ j, j < w → g j = 1#w <<< j`) is
kept: it is what lets one lemma serve the 32-bit shift shape
(`I32.shl I32.one (I32.repr j)`) and the mixed-width 64-bit shape
(`I64.shl' I64.one (I32.repr j)`).

Coq-mirroring theorems (each doc-commented with its `Integers.v` counterpart):

* `I32.one_bits_decomp` — replaces the old `-- TODO: one_bits_decomp` next to
  `I32.one_bits_range`:

  ```lean
  theorem one_bits_decomp (x : Int32) :
      (one_bits x).foldr (fun i acc => add (shl one i) acc) zero = x
  ```

  Coq states `x = int_of_one_bits (one_bits x)`; the `int_of_one_bits`
  fixpoint is exactly this `foldr`.

* `I64.one_bits'`, `I64.one_bits'_range`, `I64.one_bits'_decomp` — the
  mixed-width family (`Integers.v`: `Int64.one_bits'`,
  `Int64.one_bits'_range`, `Int64.one_bits'_decomp`), inserted after
  `shrx'_zero`. `one_bits'` returns the set bit positions as *32-bit*
  integers, valid `shl'` shift amounts.

## What was deleted / thinned in the three proof files

Each of `LCC/X86/SelectOpproof.lean`, `LCC/X86/SelectLongproof.lean`,
`LCC/X86/SelectDivproof.lean` had private copies of the four generic lemmas
plus a from-scratch decomposition proof. All three blocks are gone; the
remaining private wrappers are one-line applications of the shared theorems
(kept as wrappers so no public theorem statement changed):

* `SelectOpproof.one_bits_decomp_local n := I32.one_bits_decomp n`
* `SelectLongproof.one_bits64_decomp n := I64.one_bits'_decomp n`
* `SelectDivproof.one_bits64_decomp n := I64.one_bits'_decomp n`

The latter two typecheck because the files' private `one_bits64` def is
definitionally `I64.one_bits'`.

Line deltas (`git diff --numstat`):

```
118   2   LCC/Lib/Integers.lean
  5  79   LCC/X86/SelectDivproof.lean
  5  79   LCC/X86/SelectLongproof.lean
  5  75   LCC/X86/SelectOpproof.lean
```

## Verification

No `sorry`, `axiom`, `native_decide`, or `bv_decide` anywhere in the change.
`#print axioms` (scratch file importing the three built modules; private
wrappers checked via `Lean.collectAxioms` since `#print axioms` cannot parse
the `.0.` in mangled private names):

```
'LCC.foldr_bits_init' depends on axioms: [propext]
'LCC.one_shiftLeft_eq' depends on axioms: [propext]
'LCC.foldr_bits_gen' depends on axioms: [propext, Classical.choice, Quot.sound]
'LCC.foldr_bits_all' depends on axioms: [propext, Classical.choice, Quot.sound]
'LCC.I32.one_bits_decomp' depends on axioms: [propext, Classical.choice, Quot.sound]
'LCC.I64.one_bits'_range' depends on axioms: [propext, Quot.sound]
'LCC.I64.one_bits'_decomp' depends on axioms: [propext, Classical.choice, Quot.sound]
'LCC.SelectOpproof.eval_mulimm_base' depends on axioms: [propext, Classical.choice, Quot.sound]
'LCC.SelectLongproof.eval_mullimm_base' depends on axioms: [propext, Classical.choice, Quot.sound]
'LCC.SelectDivproof.eval_modl_from_divl' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.LCC.X86.SelectOpproof.0.LCC.SelectOpproof.one_bits_decomp_local' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.LCC.X86.SelectLongproof.0.LCC.SelectLongproof.one_bits64_decomp' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.LCC.X86.SelectDivproof.0.LCC.SelectDivproof.one_bits64_decomp' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`lake build LCC.Lib.Integers`, then the three `Select*proof` modules, then a
full `lake build` all succeed (one transient "no such file" on
`SelectLong.olean` during a parallel-agent build race; a retry was clean).

## Left on the table (out of scope here)

* `LCC/X86/SelectLong.lean:283` still carries its own private `one_bits'`
  def ("local exact port of the currently missing `I64.one_bits'`") plus a
  `one_bits'_size`-style companion. That file was off-limits for this task;
  it can now be re-pointed at `I64.one_bits'`.
* The private `one_bits64` defs and `one_bits64_range` lemmas in
  `SelectLongproof.lean` / `SelectDivproof.lean` could likewise be replaced
  outright by `I64.one_bits'` / `I64.one_bits'_range` (they are definitionally
  equal); kept to keep this change minimal.
