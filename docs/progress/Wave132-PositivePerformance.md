# Wave 132 — Positive performance audit

Final parent integration: the fresh library and both executables passed the
2,119-job build. The 66-case corpus matches on 65 cases; `48_vm` still exceeds
the 180-second compile limit, so the isolated operation speedups below must not
be represented as a complete compiler performance fix.

Label: `PositivePerformance`

## Outcome

`LCC/Lib/Positive.lean` is unchanged.  The existing
`@[csimp] Pos.ofNat_eq_ofNat2` is active in generated code and removes the
unary `Pos.ofNat` implementation from compiled callers.  The other executable
operations in that module do not contain avoidable unary conversion:

* `Pos.succ` follows the binary carry spine;
* `Pos.toNat` visits the binary spine once;
* `Pos.ofNat2` divides by two at each recursive call.

The follow-up fix is instead local to `LCC/Backend/Inlining.lean`: the public,
proof-visible `posAdd` definition and all of its equations remain unchanged,
while generated code is redirected to a proved logarithmic implementation.

## Standalone `ofNat` check

The benchmark `/tmp/PositiveCsimpBench.lean` imports only
`LCC.Lib.Positive`.  Its `fastOnce` wrapper calls `Pos.ofNat`; a separate
`slowOfNat` reproduces the original unary equations without a `csimp` rule.

Compiling it with

```text
lake env lean -R /tmp -c /tmp/PositiveCsimpBench.c \
  /tmp/PositiveCsimpBench.lean
```

shows that generated `l_fastOnce` calls `lp_LCC_LCC_Pos_ofNat2`, not
`LCC.Pos.ofNat`.  The control wrapper calls `l_slowOfNat`.  This verifies the
compiler rewrite directly rather than inferring it from elapsed time.

The benchmark forces each result before taking the stop timestamp.  Repeated
conversion of all values from one through `N` gave:

| path | `N` | elapsed |
|---|---:|---:|
| compiled `Pos.ofNat` (`ofNat2`) | 100,000 | 0.531 s |
| compiled `Pos.ofNat` (`ofNat2`) | 1,000,000 | 6.269 s |
| unary control | 500 | 0.0578 s |
| unary control | 1,000 | 0.217 s |
| unary control | 2,000 | 0.882 s |

The compiled path grows by 11.8x for 10x as many increasing inputs, consistent
with the expected `N log N` aggregate work.  The control grows by 15.3x for 4x
as many inputs, matching the old quadratic aggregate behavior.

## Residual backend curve

`/tmp/PositiveBackendScale.c` recreates the benchmark from
`docs/progress/Corpus-2.md`: one function contains 10, 20, or 40 macro-expanded
copies of `s += c * (i ^ c); s ^= s >> 3;`.  Running the existing cached
`.lake/build/bin/lcc` (no Lake rebuild) gave:

| macro steps | elapsed | peak RSS |
|---:|---:|---:|
| 10 | 0.61 s | 32,512 KiB |
| 20 | 2.06 s | 32,512 KiB |
| 40 | 12.57 s | 33,024 KiB |

These absolute timings are lower than the historical measurements recorded
under heavy load (2.4 / 6.4 / 37.7 seconds), but the environments are not
controlled enough to attribute that difference to `ofNat`.  The curve is still
not flat: 4x the body costs about 20.6x.  At 40 steps, `-fno-inline` took 10.88 s,
`-fno-cse` 12.06 s, and `-fno-redundancy` 12.36 s.  No single one of those
passes accounts for the residual growth.

## Inlining fix

`LCC/Backend/Inlining.lean` defines `posAdd p amount` as
`advancePos amount.toNat p`, performing one `Pos.succ` per unit of `amount`.
CompCert's `/home/degen2/lcc/backend/Inlining.v` uses structural `Pos.add`
directly in `reserve_nodes` and `reserve_regs`, and `Pos.pred (Pos.add ...)` in
`shiftpos`.

The proof-visible definition is retained for compatibility.  The new private
`posAdd2 p amount` computes
`Pos.ofNat2 (p.toNat + amount.toNat)`, and `toNat_posAdd2` proves its natural
value.  Injectivity plus the existing `toNat_posAdd` theorem then proves

```text
@[csimp] theorem posAdd_eq_posAdd2 : @posAdd = @posAdd2
```

`#print axioms LCC.Inlining.posAdd_eq_posAdd2` reports only
`[propext, Quot.sound]`.  Generated `Inlining.c` shows `reserve_nodes`,
`reserve_regs`, and `shiftpos` calling `posAdd2`; proofs continue to unfold and
rewrite with the old `posAdd` equations.

`posPred` needs no additional rule.  It is already defined through `Pos.ofNat`,
and generated `Inlining.c` shows that the existing global `ofNat` csimp changes
that call to `Pos.ofNat2`.

The isolated `/tmp/InliningPosAddBench.lean` compares the current
`Inlining.posAdd` with source-shaped structural binary addition:

| operation | input | elapsed / result |
|---|---:|---:|
| structural binary addition | 1,000,000 + 1,000,000 | 0.101 ms, result 2,000,000 |
| old unary implementation | 10,000 + 10,000 | 11.7 ms, result 20,000 |
| old unary implementation | 20,000 + 20,000 | interpreter stack overflow |
| compiled replacement | 20,000 + 20,000 | 0.0935 ms, result 40,000 |
| compiled replacement | 1,000,000 + 1,000,000 | 0.102 ms, result 2,000,000 |
| compiled replacement | 10,000,000 + 10,000,000 | 0.110 ms, result 20,000,000 |

An aggregate operation-level check repeatedly adds each positive from one to
`N`, comparing a local copy of the old implementation with compiled `posAdd`:

| `N` | old unary aggregate | compiled replacement | speedup |
|---:|---:|---:|---:|
| 1,000 | 0.164 s | 0.00965 s | 17.0x |
| 2,000 | 0.660 s | 0.0200 s | 32.9x |

This measures the repaired operation, not total compiler time.  A fresh `lcc`
executable build was attempted under the shared lock, but an unrelated
concurrent `LCC/Cparser/Lexer.lean` syntax error at line 1066 and missing
`runDetailed` declarations prevented relinking.  Therefore the earlier cached
10/20/40 backend timings are not presented as after-fix aggregate results.  The
prior `-fno-inline` result also indicates that positive addition is only one
contributor to the broader backend curve.

No runtime use of `Coqlib.Pos.positiveRec` was found.  `PTree` operations recurse
on the key's binary constructors, and the `Pos.lt`/`Pos.le` implementation via
`toNat` is logarithmic in identifier magnitude rather than unary.

## Verification

* Lean version: 4.32.1.
* Generated-C inspection: `fastOnce` calls `Pos.ofNat2`.
* Generated-C inspection: all executable `posAdd` users call `posAdd2`, and
  `posPred` calls `Pos.ofNat2`.
* `lake build LCC.Backend.Inlining LCC.Backend.Inliningproof` under
  `/tmp/lcc-wave132-build.lock`: successful, 35 jobs.
* `#print axioms LCC.Inlining.posAdd_eq_posAdd2`:
  `[propext, Quot.sound]`.
* `/tmp/PositiveCsimpBench.lean`: output values agree on all measured inputs.
* `/tmp/InliningPosAddBench.lean`: both addition paths return the same measured
  sums; the local old path's 20,000 case reports the expected deep-recursion
  failure, while compiled `posAdd` handles 10,000,000.
* Cached `lcc` backend benchmark: all 10/20/40 compilations completed and emitted
  assembly.
* `lake build lcc` was attempted under the shared lock but failed only in the
  unrelated dirty `LCC/Cparser/Lexer.lean`; no fresh executable aggregate timing
  is claimed.
* No `sorry`, custom axiom, `native_decide`, `bv_decide`, `unsafe`, or proof
  bypass was added.
