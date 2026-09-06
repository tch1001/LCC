# `LCC/Cparser/Lexer.lean` — port of `cparser/Lexer.mll`

Status: **green** (`lake build LCC.Cparser.Lexer`, Lean 4.32.1), no warnings,
no `sorry`/`axiom`/`native_decide`/`partial`.  Unverified glue (the OCaml
original is unverified in CompCert too).  Not yet imported from `LCC.lean`;
add `import LCC.Cparser.Lexer` after `import LCC.Cparser.Parser`.

## API

```lean
namespace LCC.Cparser.Lexer
def tokenize (filename text : String) : Except String (List PreToken)
def run (cfg : Config) (filename text : String) : Except LexError (List PreToken × List Warning)
def tokenizeBytes (filename : String) (bytes : ByteArray) : Except String (List PreToken)
def runBytes (cfg : Config) (filename : String) (bytes : ByteArray) :
  Except LexError (List PreToken × List Warning)
def concatStringLiterals : List Parser.token → Except LexError (List Parser.token)
```

- `tokenize` = `run {}` with the error rendered as `file:line: error: msg`.
  Identifiers come out as `PreToken.name id loc`; everything else as
  `PreToken.tok (t : Parser.token)`; the list always ends with `EOF ()`.
- `Config` holds the two machine-dependent parameters the `.mll` reads from
  `Cutil`/`Configuration`: `wcharSize` (4; 2 on Windows — decides `L"..."`
  encoding) and `ignoreExtension` (`__extension__` skipped unless `diab`).
- `runBytes`/`tokenizeBytes` accept raw UTF-8 in a `ByteArray`.  A structural,
  fuel-bounded decoder rejects malformed continuation bytes, truncated
  sequences, overlong encodings, surrogate code points, and values above
  `U+10FFFF` as `LexError`; valid input is then delegated to `run`/`tokenize`.
  The error location retains the decoded line and the message includes the
  byte offset.  The existing `String` APIs are unchanged.

## What is ported (OCaml name → Lean name)

| OCaml | Lean |
|---|---|
| `lexicon` (full table, 62 entries incl. `_Alignas`, `_Bool`, `_Generic`, `_Float16`, `_Noreturn`, `_Static_assert`, `__asm__`, `__attribute__`, `__builtin_va_arg`, `__builtin_offsetof`, `__inline`, `__restrict`, `__packed__`, `__signed`, `__volatile`, `asm`, …) | `lexicon` |
| `reserved_keyword` (`_Complex`, `_Imaginary`) | `isReservedKeyword` (inside `identOrKeyword`) |
| `ignored_keywords` | `Config.ignoreExtension` |
| `ident_or_keyword` | `identOrKeyword` (takes the `List Char`) |
| `currentLoc`, `fatal_error`, `error`, `warning` | `currentLoc`, `fatalError`, `error`, `warning` |
| `convert_escape`, `encoding_of`, `combine_encodings` | `convertEscape`, `encodingOf`, `combineEncodings` |
| `chr`, `check_utf8`, `check_universal_character` | `Chr`, `checkUtf8`, `checkUniversalCharacter` |
| `add_char_utf8`, `add_char_utf16`, `add_char` | `addCharUtf8`, `addCharUtf16`, `addChar` |
| rules `initial`, `initial_linebegin` | `initial`, `initialLinebegin` (one step each, `Step`), `nextToken` |
| rule `char` | `char` |
| rules `char_literal`, `string_literal` | `charLiteral`, `stringLiteral` |
| rule `hash` | `hash` (+ `lineMarker`, `pragmaLine`) |
| rules `multiline_comment`, `singleline_comment` | `multilineComment`, `singlelineComment` |
| the regexps `integer_constant`, `decimal_floating_constant`, `hexadecimal_floating_constant`, `preprocessing_number` | `isIntegerConstant`, `decimalFloat`, `hexFloat`, `ppNumber`, combined in `numberConstant` |
| punctuator rules | `punctuators`/`punctuator` (longest first; digraphs) |
| `lexer` (first one) + `init` | `nextToken`, `tokenizeLoop`, `run`, `tokenize` |
| `doConcat` in `tokens_stream` | `concatStringLiterals` / `mergeRun` |

ocamllex's longest-match / first-rule resolution is reproduced by the
order of the cases in `initial` and by scanning the whole
`preprocessing_number` first and classifying it afterwards (every numeric
constant is a sub-language of it; ties go to the earlier rule, so `0x1e5`
is an integer, `0e5` a float, `123abc`/`1..2`/`42lL` are errors).

## Deviations

- **`error` is fatal.**  CompCert's `Diagnostics.error` records the error
  and keeps lexing (returning a dummy token); here both `error` and
  `fatal_error` stop with `Except.error`.  Warnings are collected in
  order by `run` (dropped by `tokenize`).
- **String and byte entry points.**  The original `tokenize`/`run` APIs still
  accept a `String` of Unicode scalars, so their invalid-byte paths remain
  unreachable.  `tokenizeBytes`/`runBytes` provide the byte-oriented path and
  reject malformed, overlong, surrogate, and out-of-range UTF-8 before
  delegating to those APIs.
- `Cabs.loc` has only `filename`/`lineno` (no `byteno`/`ident`).
- `char_code = Nat`: `\x` escape values stay unsigned (OCaml `Int64`
  would wrap past 2^63); values ≥ 2^64 are the OCaml "overflow" error.
- Error messages: OCaml's `%C` (`invalid symbol 'c'`) is rendered as
  `'c'` without OCaml escaping; the `@` break hint in the pp-number
  message is a space.
- `concatStringLiterals` is **not** applied by `tokenize` (in CompCert
  the merge happens in `tokens_stream`, after the pre-parser); it is
  exposed for the pre-parser/driver stage and works on `Parser.token`s.
- Totality: fuel arguments (≥ remaining input + 1) instead of `partial`;
  exhaustion is reported as an "internal lexer error", never reachable.

## Tests

`section Tests` at the end of the file: 44 `#guard`s (compiled) and two
`example … := by decide` (kernel).  Covered: keywords/GCC keywords/
`__extension__` (both configs), all punctuators incl. digraphs and
longest match, identifiers with `$` (+ warning; lone `$` error),
integer text with suffixes, decimal/hex float `floatInfo` fields, rule
priority (`0x1e5`, `0e5`, `.5`, `1.`, `x..y`), invalid pp-numbers, char
literals (escapes `\n \x41 \101 \e \'`, `''`, `L'é'`, `u'é'`),
string literals in all five encodings incl. astral chars (UTF-8 4-byte,
UTF-16 surrogates, `wcharSize := 2`), raw `\x`/octal/`\u` escapes,
unterminated literals/comments, bad/incomplete/wrong escapes, comments
and line counting, `# n "file"` markers, `#pragma` text (leading
whitespace stripped, trailing kept — matches `ccomp`), unrecognized `#`
lines (warning), `#` outside line start, EOF inside `#` line, reserved
keywords, the rendered `tokenize` error, and `concatStringLiterals`
(encoding combination, empty-tail rule, mixed-encoding error), and strict
`ByteArray` UTF-8 decoding (valid input, malformed continuation, overlong,
surrogate, out-of-range, and truncated sequences).

## Gotchas found while finishing the port

- The `DecidableEq`/`Repr` deriving handlers refuse `Cabs.constant`
  because it sits in Cabs' big `mutual` block (they want the whole
  block); both instances are hand-written in `Lexer.lean`.  `token` and
  `PreToken` derive fine once `constant` has instances.
  `DecidableEq (Except ε α)` is derived here too (core has none).
- `String.contains`/`String.mk` do not reduce under `decide`; the
  identifier `$` test uses `List.contains` on the matched chars and all
  strings are built with `String.ofList` (kernel-reducible, and
  `String.mk` is deprecated in 4.32).
- The previous draft passed the string-literal run to `mergeRun` in
  *reverse* order (`run.reverse.reverse`), which would have concatenated
  right-to-left and mis-applied the empty-tail rule; OCaml's `doConcat`
  recurses in source order.  Fixed (`run.reverse`), covered by tests.
