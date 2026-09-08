# `Pos.ofNat` → `Pos.ofNat2` via `@[csimp]`

## Problem

`LCC/Lib/Positive.lean` defines the CompCert-faithful

```lean
def ofNat : Nat → Pos
  | 0 => xH
  | 1 => xH
  | n + 2 => succ (ofNat (n + 1))
```

which is **unary**: `ofNat n` builds `n` nested `succ` calls.  That is fine for
the small identifiers CompCert normally feeds it, but ~179 call sites in LCC
pass arbitrary user data — decimal float mantissas (`C2C.convertFloat`), big
integer constants, string-literal lengths, ident stamps — and `lake exe lcc`
would grow to ~1 GB / overflow the stack on a single large literal.

`LCC/Flocq/Bits.lean` already had the logarithmic

```lean
def ofNat2 (n : Nat) : Pos :=
  if h : n ≤ 1 then .xH
  else if n % 2 = 0 then .xO (ofNat2 (n / 2)) else .xI (ofNat2 (n / 2))
```

but switching call sites over one at a time is endless, and each switch is a
proof-visible change.

## Fix

`ofNat2`, `toNat_ofNat2` and `ofNat2_toNat` **moved from `LCC/Flocq/Bits.lean`
into `LCC/Lib/Positive.lean`** (same names, same statements, same proofs — only
the file changed, so nothing downstream needed editing), and `Positive.lean`
now proves and tags

```lean
@[csimp] theorem ofNat_eq_ofNat2 : @ofNat = @ofNat2
```

`@[csimp]` is exactly the mechanism for this: the **code generator** replaces
`ofNat` by `ofNat2` in compiled/interpreted code, while the kernel, `decide`,
`simp`, `unfold` and every existing proof keep seeing the unary `ofNat`
definition.  No proof, statement or axiom changed.

The move was necessary: `csimp` only fires for modules that (transitively)
import the module carrying the attribute, so it has to live at or below
`Positive.lean` in the import order — `Bits.lean` sits far above it.

## The proof (why not `decide`/`rfl`)

`ofNat2` is defined by **well-founded** recursion, so it is opaque to the
kernel (`whnf` gets stuck on `Acc.rec`) — see
`docs/progress/ConstpropOpproof-deaxiomatize.md`.  Evaluating either side on a
literal is therefore off the table.  The proof goes through `toNat` instead:

* new `toNat_ofNat (n) : (ofNat (n+1)).toNat = n + 1` — induction on `n`,
  using the existing `toNat_succ`;
* existing `toNat_ofNat2 (n) : 0 < n → (ofNat2 n).toNat = n`;
* existing `toNat_injective`.

`funext n`, then `n = 0` is `xH = xH` (`unfold ofNat2; rw [dif_pos]`) and
`n = k+1` is `toNat_injective` applied to the two lemmas above.

`#print axioms LCC.Pos.ofNat_eq_ofNat2` = `[propext, Quot.sound]`.

## Result

`#eval (Pos.ofNat 12345678901234567890 : Pos)` is instant (was: stack
overflow).  All 179 `Pos.ofNat` call sites are fixed at once, including the
ones that were still landmines.

`C2C.convertFloat` still calls `ofNat2` explicitly; that is now redundant but
harmless (and its proofs reference `ofNat2` by name).

## Gotchas for the future

* Do **not** delete `ofNat`'s unary equations or make `ofNat` itself binary —
  proofs unfold those equations, and a WF `ofNat` would break every `decide`
  / `rfl` on positives.
* `csimp` requires the equation to be a plain `@f = @g` at the top level.
* Anything that needs the kernel to *compute* a positive from a literal must
  still avoid `ofNat2` (use `Pos.shiftl_nat` / explicit constructors, as
  `ConstpropOpproof` does).

## Verification (2026-09-08)

* `lake build` — **1823/1823 jobs, `Build completed successfully`** (only the
  pre-existing linter warnings).
* `#print axioms LCC.Compiler.transf_c_program_correct` →
  `[propext, Classical.choice, Quot.sound]` (unchanged).
* `#print axioms LCC.Pos.ofNat_eq_ofNat2` → `[propext, Quot.sound]`.
* `#eval (Pos.ofNat 12345678901234567890 : Pos).toNat` → `12345678901234567890`
  in ~3 s of `lake env lean` startup, i.e. instant; `ofNat 6 = xO (xI xH)` and
  `ofNat 7 = xI (xI xH)` confirm the compiled result is the same positive.
* `lake build lcc` + `tests/run.sh` over the original 35 programs
  (`01_`…`35_`): **run matches 35, differing 0; assembly explained 35,
  unexplained 0.**  (The newer `36_`…`65_` tests are being developed in
  parallel and were not part of this check.)

## Files touched

* `LCC/Lib/Positive.lean` — `ofNat2` + `toNat_ofNat2` + `ofNat2_toNat` moved in,
  new `toNat_ofNat`, new `@[csimp] ofNat_eq_ofNat2`.
* `LCC/Flocq/Bits.lean` — those three declarations removed (pointer comment left
  in their place); nothing else changed, no call site edited.
