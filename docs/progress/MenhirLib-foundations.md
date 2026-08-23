# MenhirLib foundations (Alphabet → Validators) + Cabs

Wave: menhir2 (resumed after the first MenhirLib agent died at a usage limit).
Status: **all files below build green individually** (`lake build LCC.MenhirLib.X`);
none are imported by `LCC.lean` yet (orchestrator applies imports).

## Files and status

| Lean file | Coq source | Status |
|---|---|---|
| `LCC/MenhirLib/Alphabet.lean` | `MenhirLib/Alphabet.v` | green (previous agent; unchanged) |
| `LCC/MenhirLib/FSetAVL.lean` | Coq stdlib `FSetAVL.Make`/`FMapAVL.Make` fragments | green (fixed this wave) |
| `LCC/MenhirLib/Grammar.lean` | `MenhirLib/Grammar.v` | green, complete |
| `LCC/MenhirLib/Automaton.lean` | `MenhirLib/Automaton.v` | green, complete |
| `LCC/MenhirLib/Validator_classes.lean` | `MenhirLib/Validator_classes.v` | green (see deviation note) |
| `LCC/MenhirLib/Validator_safe.lean` | `MenhirLib/Validator_safe.v` | green, `safe_is_validator` proved |
| `LCC/MenhirLib/Validator_complete.lean` | `MenhirLib/Validator_complete.v` | green, `complete_is_validator` proved |
| `LCC/Cparser/Cabs.lean` | `cparser/Cabs.v` | green, complete |

No `sorry` / `axiom` / `native_decide` / `bv_decide` anywhere; no
`TODO(menhir)` drops were needed. Core Lean only (no Mathlib imports).

Import lines for `LCC.lean` (NOT yet applied):

    import LCC.MenhirLib.Alphabet
    import LCC.MenhirLib.FSetAVL
    import LCC.MenhirLib.Grammar
    import LCC.MenhirLib.Automaton
    import LCC.MenhirLib.Validator_classes
    import LCC.MenhirLib.Validator_safe
    import LCC.MenhirLib.Validator_complete
    import LCC.Cparser.Cabs

## FSetAVL decision

Kept (not deleted): `Validator_complete.v` genuinely instantiates
`FSetAVL.Make` (`TerminalSet`) and `FMapAVL.Make` (`StateProdPosMap`), and
`Interpreter_complete.v` will consume the same lemmas. The previous agent's
design (bare AVL `Raw` tree, balancing as pure efficiency device, only
soundness-direction lemmas, no BST invariant) is sound and kernel-fast; it
was 95% proved. Fixes applied this wave:

- `toListAux_eq` / `toList_node`: the old `simp [toList, toListAux]` looped
  (`toList.eq_1` + `toListAux_eq` rewrite cycle). Replaced by `show` with the
  iota-reduced form + `simp only [ih]` + targeted `rw`.
- `toList_bal`: the old manual `rw [if_pos …]` could not see through
  un-reduced `match`-on-constructor. Replaced by `unfold bal; repeat' split;
  all_goals simp [List.append_assoc]` (the `split` tactic handles both the
  `if`s and the nested `match`es).
- Leaf-case `simp [toList] at hy` dead ends → `exact absurd hy List.not_mem_nil`;
  two `Option.noConfusion h` universe-metavariable failures → `simp [findP] at h`
  / `simp at h`.
- Added `omit [ComparableLeibnizEq A] in` on six FSet lemmas (linter clean).
- Added a `Tests` section: `rfl`-checked `mem/subset/find/union` examples.

## Design decisions (deviations from Coq, all doc-commented in-file)

- **Module functors → bundled structures.** `Grammar.T` → `structure Grammar`;
  `Automaton.T` (+`AutInit`+`Types`) → `structure Automaton (G : Grammar)`;
  the validator functors `Make(A)` → namespaces `Validator_safe` /
  `Validator_complete` with `variable {G : Grammar} (A : Automaton G)`.
  `Symbol`/`State` are parametric inductives with `Alphabet` instances
  (terminals > nonterminals; Init < Ninit, exactly Coq's comparison order).
- **Validator synthesis is manual.** Coq derives `is_safe`/`is_complete_0` by
  typeclass search (`IsValidator` + `Hint Extern` scripts + `Derive`). Lean
  cannot replay evar-unifying `Hint Extern`s, so the boolean validators are
  written out explicitly with the same computational shape the derivation
  produces, and `safe_is_validator` / `complete_is_validator` are proved
  directly. Mapping of the Coq derivation lemmas is documented in the
  header of `Validator_complete.lean` (`is_validator_forall_items` →
  `state_has_future_elim`; `is_validator_iterate_lset` → `foldl_bool_true`;
  etc.). `Validator_classes.lean` still ports the `IsValidator` class and all
  its plain instances.
- **`attribute` → `attribute'`** in Cabs (`attribute` is a Lean keyword;
  precedent: `Float32'`).
- **Cabs parameter realizations**: `string := String`, `char_code := Nat`
  (OCaml int64 char codes; carrier only, kernel-friendly), `loc :=
  {filename : String, lineno : Nat}`. Rationale doc-commented in the file
  header.
- `StateProdPosMap` keys are `state × production × Nat` (Lean right-nested
  `×` vs Coq left-nested; same lexicographic order up to reassociation).

## Kernel-reducibility (the critical constraint)

Everything on the data path is structural recursion: AVL ops, `List.all`,
`List.foldl`, `future_of_prod`'s inner `loop` (structural on `Nat`),
`FMap.fold`. No `WellFounded.fix` anywhere (checked: no `termination_by`,
no `decreasing_by`; all definitions compile by structural/mutual structural
recursion). Comparisons bottom out in `natCompare` (`Nat.decLt`/`decEq`,
GMP-accelerated in the kernel) via `Numbered`.

Evidence (scratch `menhir2-kernel-test.lean`, run with `lake env lean`,
all green): `rfl` closes
- FSet/FMap `mem/subset/find` examples over `Nat` (now also a permanent
  `Tests` section in `FSetAVL.lean`);
- `Validator_safe.is_safe toyA () = true` and
  `Validator_complete.is_complete toyA () = true` for an empty toy automaton
  (`production := Empty`), and for **toy 2**: grammar `S → ε` with one
  initial state, one item with lookahead set, `Default_reduce_act` —
  exercising `items_map` (FMap add/find), lookahead `FSet`s,
  `forallb_items`, `singleton_state_pred`, and both validators end-to-end;
- `Validator_safe.safe toyA2` / `Validator_complete.complete toyA2` via the
  soundness theorems applied to `by rfl`.

## Gotchas for the next agent (Interpreter wave)

- `rw [h] at hP` on a hypothesis whose type is a **matcher applied to a
  constructor** does not iota-reduce it, so the next scrutinee (e.g. `awp t`)
  is hidden under binders and `rw` fails "did not find occurrence". The
  working pattern (used throughout the `*_correct` proofs): after rewriting a
  scrutinee to a constructor, run `simp only [] at hP ⊢` to iota-reduce both
  the hypothesis and the goal before the next `cases hx : scrutinee`.
- `by decide` fails with "expected type must not contain free variables" on
  goals like `¬(compareSymb (T x) (NT y) = .eq)` even though they whnf to
  closed constructor equalities; `nomatch h` / `exact nomatch h1.trans h2.symm`
  works.
- `Bool.and_eq_true` in this toolchain is usable with `rw` but has no `.mp`
  (it is not an `Iff`); pattern: `rw [Bool.and_eq_true] at h; obtain ⟨h1,h2⟩ := h`.
  To get through an `if true then … else true` wrapper first: `rw […, if_pos rfl] at h`.
- Dependent mutual recursion (`pt_sem`/`ptl_sem` over the mutual indexed
  `ParseTree`/`ParseTreeList`) elaborates fine with underscore patterns for
  the indices; `arrows_right` must stay an `abbrev` (reducible) for the
  `Nil_ptl`/`Cons_ptl` branches to typecheck.
- `Alphabet` instances for structure fields are re-registered as global
  instances (`instance (G : Grammar) : Alphabet G.terminal := G.TerminalAlph`,
  same for nonterminal/production and `Automaton`'s state types) — later
  files should rely on those rather than projecting manually.

Next steps (queue): `Interpreter.v` (463 l), `Interpreter_correct.v` (174 l),
`Interpreter_complete.v` (824 l), `Main.v` (77 l); then the generated
`cparser/Parser.v` (~40k lines) instantiating `Grammar`/`Automaton`, whose
two validator facts should be provable `by rfl` given the above.
