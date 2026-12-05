# Wave 2026-12-05 — string-literal numbering fidelity

Owned paths: `LCC/Cfrontend/C2C.lean`, `LCC/Lib/OCamlHashtbl.lean`,
`tests/assembly-review.sh`, and this note. Shared branch: `wave-2026-12-05`.
No changes to the orchestrator's status documents or other owners' files.

## Source audit and first checkpoint

Read `docs/STATE.md`, `AGENTS.md`, the final in-flight section of
`PROGRESS.md`, and `Frontend-e2e.md` §5(c). The untracked November draft of
`OCamlHashtbl.lean` was not buildable: its byte-string fixture used unsupported
`\u{...}` syntax, two ordinary comments were declaration doc comments before
`#guard`, and a newline before `.replace` parsed as a function application.
These syntax errors and a deprecated `String.mk` call are fixed. The actual
hash/table algorithm matches the inspected source for the supported key types.

`opam var prefix --switch=default` returned `/home/degen2/.opam/default`;
`/home/degen2/.opam/default/bin/ocamlc -version` returned `5.4.0`.
Source audit used that prefix's `lib/ocaml/hashtbl.ml` and
`.opam-switch/sources/ocaml-compiler.5.4.0/runtime/{hash.c,ints.c}`, together
with `/home/degen2/lcc/cfrontend/C2C.ml` and `cparser/C.mli`:

- Narrow keys are OCaml byte strings. The Lean elaborator stores each byte
  as one character, so hashing must use those values, not the Lean string's
  UTF-8 encoding (e.g. byte 255 is one byte).
- Wide keys are `(int64 list * ikind)`, with boxed `int64` custom hashes
  `hi xor lo`, list/tuple headers, and the immediate constructor index for
  `ikind` (`IInt = 4`, `IUShort = 7`, all twelve mapped explicitly).
- Both tables are `Hashtbl.create 47`: minimum 16, rounded to a power of two,
  hence 64 buckets; nonrandomized seed zero; `hash = hash_param 10 100`.
  OCaml's hash traversal is breadth first, mixing headers without consuming
  the meaningful-value budget. Only ten meaningful values are examined.
- Add prepends; growth occurs strictly above twice the bucket count, and
  rehashing preserves chain order. Fold visits ascending buckets and then
  each chain head first. `globals_for_strings` prepends the results of the
  wide fold, then the narrow fold. Clear retains the bucket capacity.

The draft's hash and table fixtures were independently rechecked with
`/home/degen2/.opam/default/bin/ocaml /tmp/lcc-string-ocaml-reference.ml`:
`OCaml 5.4 hash and table fixtures: PASS`. That script checks all the fixed
hash constants in the Lean file, complete fold orders for 10/128/129/200/300
`kN` keys, duplicate add/replace/remove behavior, and clear/reset capacities.
The corresponding Lean `#guard`s all pass too. This is tested unverified
glue, not a new semantic theorem or a runtime-wide model of all OCaml values.
Randomized hash tables and physically impossible maximum-size arrays are
outside this emulation's scope.

C2C now reconstructs the OCaml tables at global emission, sorting the existing
lookup-cache bindings by their generated `__stringlit_N` suffix before adding
them. This is the literal creation order even if source names occupy some
suffixes or canonical export replaces numeric atom IDs. It preserves the
public cache interface used by `LCC/Export/Runtime.lean`; no out-of-ownership
change is needed there. C2C retains the resulting bucket capacities in its
state across conversions. Ordinary lookup and duplicate coalescing still use
the existing maps.

Commands/results so far:

- `flock /tmp/lcc-wave134-build.lock lake build LCC.Lib.OCamlHashtbl` initially
  failed on the draft's string escape; the subsequent focused build exposed
  the remaining draft syntax errors. All are resolved.
- `flock /tmp/lcc-wave134-build.lock lake build LCC.Lib.OCamlHashtbl LCC.Cfrontend.C2C lcc clightgen`
  passes, 685 jobs (`/tmp/lcc-string-build.log`). Both changed modules were
  built explicitly; no parser validator rebuild or Mathlib expansion occurred.
- `bash tests/run.sh > /tmp/lcc-string-corpus-hash-only.log 2>&1` is in progress.
  The first 37 cases have matching behavior; `15_printf` still has literal
  renaming, consistent with C2C's documented left-to-right argument traversal
  instead of upstream's right-to-left constructor argument evaluation.

Next: finish the corpus receipt, correct any remaining C2C literal discovery
order against OCaml source, and expand assembly review to strict raw equality
plus resize/wide/byte/collision probes. Then rebuild both executables and run
the required 84-case behavioral comparison again. No verified statements have
been changed; no proof obligations or proof shortcuts are introduced.
