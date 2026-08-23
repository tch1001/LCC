# Export definition files (Ctypesdefs / Csyntaxdefs / Clightdefs)

Agent wave 2026-08-23. Ports the three `export/` definition files used by
clightgen-generated programs — the last CompCert .v files outside the parser
subsystem with no Lean counterpart.

## Status: COMPLETE — all three build green, nothing dropped

| Coq file | Lean file | Namespace |
|---|---|---|
| `export/Ctypesdefs.v` (260 ln) | `LCC/Export/Ctypesdefs.lean` | `LCC.Ctypesdefs` |
| `export/Csyntaxdefs.v` (67 ln) | `LCC/Export/Csyntaxdefs.lean` | `LCC.Csyntaxdefs` |
| `export/Clightdefs.v` (67 ln) | `LCC/Export/Clightdefs.lean` | `LCC.Clightdefs` |

Import lines for `LCC.lean` (NOT applied — orchestrator integrates):

```lean
import LCC.Export.Ctypesdefs
import LCC.Export.Csyntaxdefs
import LCC.Export.Clightdefs
```

Hygiene: no `sorry`/`axiom`/`native_decide`/`bv_decide`; round-trip theorems
depend only on `[propext, Classical.choice, Quot.sound]`.

## What is ported

### Ctypesdefs

- All short type names (`tvoid`…`tdouble`, `tptr`, `tarray`), `volatile_attr`,
  `tattr`, `tvolatile`, `talignas`, `tvolatile_alignas`. Coq `N` → `Nat`
  (the port's `attr_alignas : Option Nat`), Coq `Z` → `Int` (`tarray`).
- The string↔positive encoding: `append_bit_pos`,
  `append_char_pos_default`, `append_char_pos`, `ident_of_string`
  (+ list-level `ident_of_chars`), `string_of_ident`.
- Both lemmas: `string_of_ident_of_string` and `ident_of_string_injective`,
  fully proved (see the ascii caveat below).

### Csyntaxdefs / Clightdefs

- `wf_composites`, `build_composite_env'` (as a `Subtype`, the proof of the
  Coq `Definition`-with-proof done by dependent match on
  `build_composite_env`), `mkprogram`.
- Coq's `Require Export Ctypesdefs` mirrored by `export Ctypesdefs (...)`
  inside each namespace, so `open LCC.Clightdefs` exposes `tint` etc.
- Coq modules `CsyntaxNotations`/`ClightNotations` with scope
  `csyntax_scope`/`clight_scope`: ported as nested namespaces with a
  `scoped prefix:max "$"` notation.

## Notation and representation decisions (all doc-commented in-file)

1. **`$ "s"` notation**: Coq forces `ident_of_string "s"` to a literal via
   Ltac at parse time. Lean needs no forcing, so `scoped prefix:max "$" =>
   Ctypesdefs.ident_of_string` simply expands to the call; `scoped` mirrors
   the opt-in Coq scope. `$"main"` and `$ "main"` both parse; verified usable
   in term position and `rfl`-computable.
2. **63-arm character table compressed**: `append_char_pos`'s per-character
   match is range arithmetic via `code_of_char`/`char_of_code`
   (`'0'..'9'`→0–9, `'a'..'z'`→10–35, `'A'..'Z'`→36–61, `'_'`→62), with bit
   `i` written `n / 2^i % 2 = 1` (not `Nat.testBit`) so `omega` closes the
   round-trip. Mapping verified character-for-character against the Coq table
   and differentially (below).
3. **Decoding**: Coq's 64-arm `string_of_ident` + `DECODE_BITS` section
   (`decode_n_bits`/`decode_8_bits`) became `bits_of_pos` (positive → bit
   list, outermost first) + a mutual pair `decode_chars`/`decode_after`.
   The mutual split is essential: a single function with the nested 8-bit
   match makes Lean's equation compiler merge the matches, producing
   equations unusable in proofs (they demand 14 exposed cons cells).
4. **ascii vs Char**: Coq `ascii` is exactly 8 bits; Lean `Char` is a Unicode
   scalar. The encoding faithfully keeps the low byte, so the round-trip
   lemmas carry a `∀ c ∈ s.toList, c.toNat < 256` hypothesis (vacuous in Coq,
   and satisfied by everything clightgen emits). This is the only statement
   difference vs the .v file.
5. **`mkprogram`'s `public` argument renamed `publics`** — `public` is a Lean
   keyword (same convention as `Ctypes.make_program`).

## Verification beyond the build

- **Differential test against Coq**: compiled the encoding section of
  `Ctypesdefs.v` standalone with coqc (`~/.opam/default/bin/coqc`) and
  compared: `ident_of_string` on "main" (22880918), "x" (97), "Ab_9z"
  (1663558372), "a$b" (78794698 — exercises the default/escape path), and
  `string_of_ident` round-trips — Lean `#eval` matches Coq `Eval compute`
  on all of them.
- **Smoke test as clightgen would use it**: built a tiny `Clight.program`
  via `mkprogram [] [($"main", .Gfun (.Internal f))] [$"main"] ($"main")
  (by constructor)` — elaborates and evaluates. Note `by constructor` (i.e.
  `True.intro` after reduction) discharges `wf_composites` for concrete
  composite lists, playing the role of Coq's `WF` obligations.

## Gotchas for future agents

- Doc comments (`/-- -/`) cannot precede `mutual`, `namespace`, or `export`
  commands — use `/-! -/` section comments or attach to the inner decl.
- WF-compiled `def f ... := if c then ... else ...` gets *conditional*
  equation lemmas split on the `if`; `simp only [f]` reports "no progress"
  for a non-literal scrutinee. Use `rw [f.eq_def]` instead.
- `let n := e in`-style binders inside a def block `split at h` in proofs
  about it; inline the expression instead.
- WF-compiled functions don't reduce definitionally: `decode_chars [] = []`
  needs `rw [decode_chars.eq_def]`, not `rfl`.
