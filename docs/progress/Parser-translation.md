# Translating the generated C parser (`cparser/Parser.v` → `LCC/Cparser/Parser*.lean`)

CompCert's C parser is produced by `menhir --coq`: `cparser/Parser.v` is
40 866 lines of machine-generated Coq holding the token type, the grammar
tables (terminals, nonterminals, productions, semantic actions) and the
LR(1) automaton tables (action/goto tables, stack invariants, LR(1) items).
It is translated to Lean by a script — `tools/translate_parser.py` — never
by hand; the generated `LCC/Cparser/Parser*.lean` carry a "generated, do
not edit" header.

## 1. Script design

The input is machine output, so it is read line/regex-wise; no general Coq
parser is needed.  `tools/translate_parser.py`:

* splits `Parser.v` into top-level statements (a statement runs from a line
  starting with `Definition`/`Inductive`/`Global`/… to the next such line)
  and picks the ones it needs by name;
* has a small tokenizer + bracket-tree builder, used for the two places
  where real syntax appears: the *semantic types* (`Cabs.string * option
  Cabs.expression * Cabs.loc`) and the *semantic actions* (the `fun … =>`
  bodies of `prod_contents`);
* emits eight files (see §3).

### Mapping decisions

| Coq | Lean |
| --- | --- |
| `positive` / `N` index literals | `Nat` |
| `Numbered.inj` 1-based, `inj_bound` inclusive | 0-based, exclusive (this is how `LCC/MenhirLib/Alphabet.lean` ported `Numbered`) |
| `Numbered.surj` = `match` on `positive` literals | balanced `if n < k then … else …` tree (`Nat.decLt` is GMP-accelerated in the kernel; a literal `match` on `Nat` would unfold unary) |
| `A * B * C` (left-nested in Coq) | `(A × B) × C` — Lean's `×` is right-nested, so products *and* tuple expressions/patterns are re-parenthesized |
| `Cabs.BINARY` | `expression.BINARY` — Lean puts constructors in their inductive's namespace.  The constructor → inductive map is read out of `LCC/Cparser/Cabs.lean`, so its documented divergences (`attribute` → `attribute'`) are picked up automatically |
| `let 'pat := e in b`, `match e with pat => b end` | `match e with \| pat => b` |
| `rev'`, `List.rev'`, `List.app`, `fst`, `snd` | `List.reverse`, `List.append`, `Prod.fst`, `Prod.snd` |
| `{ p : A & B p }` (`existT`) | `Σ p : A, B p` (anonymous constructor) |
| module `Gram` | `def grammar : Grammar` (bundled structure) |
| module `Aut` | `def automaton : Automaton grammar` |
| `Aut.N_of_state` | dropped: it is not part of MenhirLib's `Automaton.T`, only an extraction hook for error messages |

Two classes of menhir-chosen identifiers need renaming: semantic actions
bind `name`, `loc`, `cvspec`, `storage` — which are exactly the Lean
namespaces the generated code has to reference (`name.Name`, …) — and one
action binds `def`, a Lean keyword.  The script renames every such binder
*and* its uses by appending `_`.

`grammar` is deliberately left *semireducible*.  With `@[reducible]` the
elaborator normalizes `grammar.token` to `token`, and MenhirLib's
`instance : HAppend (List G.token) (Buffer G) (Buffer G)` is then no
longer found by discrimination-tree lookup in the entry-point theorems.

### The representation that makes the validators reduce

The first version transcribed Coq literally: `noninitstate` as an
inductive with 664 constructors, every table a `match` on it, every
`state_set_i` an or-pattern `match`.  That builds, but the safety
validator is hopeless at this scale — a `match` on a 664-constructor
inductive costs the kernel/elaborator one pass over the whole
664-argument `casesOn` spine *per lookup*, and the validators do tens of
millions of them.  Measured on that version: `is_goto_past_state` had not
finished after 9 minutes and was holding 42 GB, and building the item map
alone took 216 s / 12 GB.

The emitted representation therefore differs from Coq's in one place:

* `noninitstate := Fin 664` (Coq: an inductive `Nis'1 … Nis'665`, minus
  the unreachable `Nis'410`).  `Numbered.inj` is `Fin.val` and
  `Numbered.surj` is `fun i => ⟨i % 664, _⟩`, so every state comparison is
  a machine `Nat` comparison.  Coq's `Nis'k` becomes `nis i` with `i` the
  0-based `noninitstateNum.inj` index (which is *not* `k - 1`: menhir
  numbers the constructors in reverse).
* every table keyed by a non-initial state (`last_symb_of_non_init_state`,
  `past_symb_of_non_init_state`, `past_state_of_non_init_state`,
  `action_table`, `goto_table`, `items_of_state`) is a balanced `if n < k`
  search tree on the state index — ~10 GMP-accelerated `Nat` comparisons
  per lookup instead of a 664-way spine;
* each of the 483 `state_set_i` predicates becomes a 664-bit mask tested
  with `Nat.testBit` (`Nat.shiftRight`/`Nat.land`/`Nat.beq` are all
  kernel-accelerated on literals — verified separately).

`terminal` (99), `nonterminal` (95), `production` (337) and `initstate`
(1) stay as inductives with `match`-based tables, as in Coq.

The per-state rows of `action_table`, `goto_table` and `items_of_state`
are individual top-level definitions; the search tree only selects one of
them, so no single term is large.

The two encodings are checked against the Coq source independently of the
emitter: all 483 bitmasks and the leaf order of the 664-leaf search trees
were re-derived from `Parser.v` and compared (all match).

### Fix to `LCC/Cparser/Cabs.lean`

`Cabs.v` declares
`Tenum : option string -> option (list (string * option expression * loc)) -> …`,
i.e. `((string * option expression) * loc)`, because Coq's `*` is left
associative.  `Cabs.lean` had transcribed it as the right-nested
`string × Option expression × loc`.  Corrected to
`(string × Option expression) × loc`; nothing else in the tree used
`Tenum`.  (These four type errors were the *only* ones in the whole
337-action semantic-action translation.)

## 2. Emitted files

| file | contents | lines |
| --- | --- | --- |
| `Parser_tables1.lean` | `token`, `terminal`, `nonterminal`, `production` + their `Numbered`/`Alphabet` instances, semantic types, `token_term`, `token_sem` | 1 669 |
| `Parser_tables2.lean` | `prod_contents` (337 productions with their semantic actions), `prod_lhs`/`prod_rhs_rev`/`prod_action`, `grammar` | 1 069 |
| `Parser_tables3.lean` | `nullable_nterm`, `first_nterm`, `noninitstate` (664 states), `initstate`, `last_symb_of_non_init_state`, `start_nt` | 2 267 |
| `Parser_tables4.lean` | `action_table`: 388 lookahead rows + the 665-entry dispatch | 9 881 |
| `Parser_tables5.lean` | `goto_table`: 208 non-empty rows, 3 364 entries | 6 428 |
| `Parser_tables6.lean` | `past_symb_of_non_init_state`, 483 `state_set_*` bitmasks, `past_state_of_non_init_state` | 6 428 |
| `Parser_tables7.lean` | 213 `lookahead_set_*`, 665 `items_of_state_*` (14 400 LR(1) items), `items_of_state` | 19 051 |
| `Parser.lean` | `automaton`, the validator theorems, `translation_unit_file` and its correctness/completeness theorems | 180 |

## 3. Build status of the tables

Cold `lake build`, Lean 4.32.1:

| module | time |
| --- | --- |
| `Parser_tables1` | 5.1 s |
| `Parser_tables2` | 3.1 s |
| `Parser_tables3` | 1.6 s |
| `Parser_tables4` | 20 s |
| `Parser_tables5` | 14 s |
| `Parser_tables6` | 4.2 s |
| `Parser_tables7` | 14 s |

All seven table modules compile green, with no `sorry`, no `axiom`, no
`native_decide`, no `bv_decide`.

## 4. The validator outcome

### Baseline: what Coq costs

`coqc cparser/Parser.v` — the whole file, *including* both

```coq
Theorem safe : MenhirLibParser.safe_validator tt = true.
Proof eq_refl true <: MenhirLibParser.safe_validator tt = true.
```

style kernel-reduction proofs — takes **19.2 s and 1.1 GB** on this
machine (Coq 9.x, single core).  That is the number to compare against.

### `rfl` vs `decide +kernel`

`theorem … = true := by rfl` makes the reduction happen **twice**: once
in the elaborator's `Meta.whnf` while unifying, then again in the kernel
when the resulting proof term is checked.  Measured on
`is_goto_head_symbs`: 86.1 s with `rfl`, of which 44.9 s is the
elaborator (`set_option debug.skipKernelTC true`) and ~41 s the kernel.

`by decide +kernel` hands the reduction straight to the kernel and skips
the elaborator's copy: **42.9 s** for the same conjunct, same memory.  It
is ordinary kernel reduction — `#print axioms` reports *no axioms* — so
it is not `native_decide` in disguise, and the emitted `Parser.lean` uses
it for all 13 conjuncts.

### Splitting the conjunction

Lean keeps a declaration's whole `whnf` cache alive until the declaration
is finished, so a single `rfl` for
`is_shift_head_symbs && … && is_reduce_ok` needs the *sum* of the parts'
memory; on this automaton that was tens of GB.  The generated file
therefore proves one conjunct per declaration and glues them with

```lean
theorem parser_safe : Main.safe_validator automaton () = true := by
  simp only [Main.safe_validator, Validator_safe.is_safe,
    parser_is_shift_head_symbs, …, Bool.and_self]
```

which costs nothing (`simp only` with the definitional equations, no
evaluation), and the same for the eight completeness conjuncts.

### Per-conjunct measurements (agent, `rfl`, one process per conjunct)

Measured with `rfl`, one Lean process per conjunct, two at a time on a
32-core / 62 GB machine:

| conjunct | `rfl` time | peak RSS |
| --- | --- | --- |
| `Validator_safe.is_shift_head_symbs` | 14.2 s | 1.9 GB |
| `Validator_safe.is_goto_head_symbs` | 86.1 s | 10.7 GB |
| `Validator_safe.is_reduce_ok` | 189.6 s | 15.6 GB |
| `Validator_complete.is_nullable_stable` | 1.0 s | 0.6 GB |
| `Validator_complete.is_first_stable` | 2.6 s | 0.8 GB |
| `Validator_complete.is_start_goto` | 0.2 s | 0.5 GB |
| `Validator_complete.is_start_future` | 187.4 s | 11.8 GB |
| *(`items_map ()` alone, for reference)* | 198.4 s | 11.8 GB |

### What actually happened (orchestrator, 2026-09-04/05)

**The single-module `Parser.lean` does not build.**  One `lean` process
checking all 13 conjuncts with `decide +kernel` was OOM-killed after
78 min at **58 GB** RSS: the per-declaration memory is *not* released
between declarations of one module, so the sum, not the maximum, is what
counts.  The emitter was therefore changed to put **every conjunct in
its own module** (`Parser_v_<conjunct>.lean`, all importing
`Parser_auto.lean` which holds `automaton` and `itemsMap`), with
`Parser.lean` only gluing them.  Measured with `decide +kernel`, one
`lake build` (= one `lean` process) per module, two at a time:

| module | wall | peak RSS |
| --- | --- | --- |
| `is_start_goto` | 1.0 s | 0.8 GB |
| `is_nullable_stable` | 1.2 s | 0.8 GB |
| `is_first_stable` | 1.8 s | 0.8 GB |
| `is_shift_head_symbs` | 6.2 s | 1.8 GB |
| `is_goto_head_symbs` | 38 s | 10.6 GB |
| `is_start_future` | 66 s | 11.7 GB |
| `is_end_reduce` | 71 s | 13.0 GB |
| `is_terminal_shift` | 2 min 22 s | 23.3 GB |
| `is_non_terminal_goto` | 2 min 24 s | 22.8 GB |
| `is_shift_past_state` | 6 min 26 s | 15.1 GB |
| `is_goto_past_state` | 8 min 39 s | **28.4 GB** |
| `is_reduce_ok` | 15 min 28 s | 14.9 GB |
| `is_non_terminal_closed` (one module) | **killed after 3 h 08 min** | **58 GB** |

`is_non_terminal_closed` alone exceeds the machine.  It is a
`forallb_items` fold (an `&&`-accumulation over the item map), so it
factors by state ranges: `LCC/MenhirLib/Validator_complete_split.lean`
(Lean-only, no Coq counterpart) proves `forallb_items_and`
(`forallb_items` distributes over `&&`), defines `chunkPred f P lo hi`
(`P` restricted to items whose state index is in `[lo, hi)`), and
`is_non_terminal_closed_of_chunks` glues a list of contiguous ranges back
into the original conjunct.  The emitter (`NTC_CHUNKS = 16`) produces
`Parser_v_is_non_terminal_closed_<k>.lean` (one `decide +kernel` each,
importing `Parser_ntc.lean` = `stateIdx` + its bound) and
`Parser_v_is_non_terminal_closed.lean` (the glue: `chain` by `decide`,
`chunkAll` by `simp only` with the 16 chunk theorems).  Chunk 0 (states
0–40): **1 min 31 s, 15.8 GB**; the others are in the same range (see
the wave notes in PROGRESS.md for the final table).

`Parser_ntc.lean` exists (rather than putting `stateIdx` into
`Parser_auto.lean`) so that the twelve other conjunct modules keep their
`Parser_auto` hash and are not rebuilt.

**Build discipline:** never `lake build` the whole `LCC.Cparser.Parser`
closure with default parallelism on this machine — lake would start up to
32 conjunct jobs at once.  Use `lake build -j2` (or the per-module driver
in the wave notes); two heavy modules at a time fit in 62 GB.

## 5. Wiring into `LCC.lean`

`LCC/Cparser/Parser.lean` transitively imports all seven table modules and
the 12 + 16 + 1 validator modules, so a single line after
`import LCC.Cparser.Cabs` is enough (applied 2026-09-05):

```lean
import LCC.Cparser.Parser
```

If the tables are wanted in the root module without the validator
theorems (they are by far the expensive part), import them directly
instead:

```lean
import LCC.Cparser.Parser_tables1
import LCC.Cparser.Parser_tables2
import LCC.Cparser.Parser_tables3
import LCC.Cparser.Parser_tables4
import LCC.Cparser.Parser_tables5
import LCC.Cparser.Parser_tables6
import LCC.Cparser.Parser_tables7
```



## 6. What is not done

* The parser is only reachable through `translation_unit_file`; nothing
  yet feeds it tokens.  The lexer (`cparser/Lexer.mll`) and the
  pre-parser are OCaml, outside the Coq development, so a Lean driver
  would have to be written from scratch (or the parser driven from a
  token list produced elsewhere).
* `Cabs.loc` is realized as a `filename × lineno` structure (see the
  header of `Cabs.lean`); a real front end will want whatever
  `Cabshelper.loc` carries.
* `Aut.N_of_state` is not ported (it is an extraction hook, not part of
  `Automaton.T`).
* `cparser/Elab.v` and the rest of `cparser/` (the elaboration from Cabs
  to CompCert C) are untouched by this wave.
