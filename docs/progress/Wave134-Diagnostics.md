# Wave 134 — diagnostics parity

## Scope

This work audited `LCC/Cparser/Diagnostics.lean` against
`cparser/Diagnostics.ml` / `.mli`, focusing on counters and maximum-error
termination, textual formatting, fatal termination, buffered output, and
location paths. Driver option-table parsing is owned by another Wave 134
worker and was not edited.

## Fixes

Buffered `Message`s now distinguish already-formatted output from ordinary
location-prefixed diagnostics. This fixes three concrete mismatches:

- `fatal_error_raw` previously rendered as
  `ccomp: error: <text>Fatal error; compilation aborted.`. Upstream writes the
  supplied text verbatim and then the fatal suffix, with no location or
  severity prefix.
- `check_errors` previously rendered its summary as
  `ccomp: error: N errors detected.`. Upstream prints the bare
  `N error(s) detected.` line before resetting `num_errors` and raising
  `Abort`.
- `error_summary` returned its bare summary but did not put it in the message
  buffer, so the Lean representation of upstream's print effect was lost. It
  now buffers the raw line, resets the counter, and retains the existing
  return value.

The new `Message.raw` field defaults to `false`, so normal warnings, errors,
fatal errors, warning keys, and all three location formats are unchanged.

## Source-parity audit

- `num_errors` increments for ordinary errors, explicit fatal errors, raw
  fatal errors, and warnings promoted by `-Werror`; `num_warnings` increments
  only for emitted warnings. Suppressed warnings affect neither counter nor
  the message buffer. `reset` clears both counters but preserves policy and
  buffered output, matching the two upstream counter assignments.
- `max_error = 0` remains unlimited. For positive `N`, the `N`th ordinary
  `error` is emitted and aborts. As upstream does, warning-as-error takes the
  keyed inner error path and increments `num_errors` without consulting
  `max_error`; this surprising behavior is retained and tested.
- Every fatal path stores the diagnostic before throwing an `Abort` that
  carries the resulting state. Statements after the fatal action do not run.
  `check_errors` stores a bare summary, resets `num_errors`, then aborts;
  `raise_on_errors` aborts without resetting or adding output.
- Buffered messages retain emission order. Rendering applies the final
  diagnostics location format, as expected for the Lean buffering design.
  Raw output bypasses this rendering step.
- Default, MSVC, and vi locations match `pp_loc`. `file_loc` suppresses the
  line number, and empty / `cabs loc unknown` filenames use `ccomp:`. Filename
  text is emitted literally, including spaces, percent signs, and backslashes;
  upstream uses `%s` and performs no quoting or path escaping.

## Driver interface note

`Diagnostics.process_option` currently returns a diagnostics state plus a
`Bool`. The driver-owned interface must preserve the returned state, emit
buffered command-line diagnostics exactly once, and call `raise_on_errors`
before dispatching source, assembly, or link-only work. The Boolean is not a
complete parser result: `false` conflates an unrelated option with malformed
`-fmax-errors=` / `-fdiagnostics-format=`, while an unknown
`-Werror=<name>` currently returns `true` without the upstream unknown-warning
diagnostic. The parser owner therefore needs either a three-way result
(`unmatched` / `applied` / `invalid`) with unknown-warning emission, or exact
driver-side parsing before invoking this compatibility helper. This wave
deliberately leaves that flag-routing work to its owner.

## Validation

Passed:

```text
flock /tmp/lcc-wave134-build.lock lake env lean -DwarningAsError=true LCC/Cparser/Diagnostics.lean
tests/diagnostics-smoke.sh
```

The smoke test compiles and runs a temporary Lean program against the actual
module. It covers all location formats and literal path characters, maximum
error values 0/1/2, warning/error counters, suppression, `-Werror`, fatal
termination and retained state, bare checkpoint summaries, raw fatal output,
and `error_summary` buffering/counter reset.

No whole-tree production-readiness claim is made; concurrent Wave 134 work
changes unrelated modules and is validated by the parent in grouped
checkpoints.

## Bounded negative corpus follow-up

`tests/negative-corpus.sh` adds eight production-robustness rejection checks:
an invalid declarator, duplicate type specifiers, non-power-of-two alignment,
invalid inline-assembly output constraint, invalid assembly register clobber,
invalid scalar designated initializer, unresolved `goto`, and `break` outside
a loop or switch. Every case is first required to fail under upstream `ccomp`.
LCC must then terminate within 15 seconds with an ordinary nonzero exit status,
a broad category diagnostic, and no crash signature. Assertions intentionally
avoid complete diagnostic text.

The initial bounded run used existing binaries only; no Lake build or shared
dependency artifact was produced or replaced:

```text
lcc      9088c7238ba7cbf00e492643348aa3ff297495d6b7af20ced8f33909846972b3
ccomp    b90d29c708ef3479570abb51acbde4b63d8cd3c8fa9c2330c1a71cce72f51382
```

The parent must rerun `tests/negative-corpus.sh` against the final checkpoint
binary; the script prints both executable hashes in its receipt. Minimal
failing repros are embedded directly in the script. No lexer, parser,
elaborator, driver, or compiler source was edited in this follow-up.

Validation against the hashes above passed:

```text
bash -n tests/negative-corpus.sh
tests/negative-corpus.sh
```

All eight cases returned status 2 from upstream and LCC, with no timeout,
signal termination, or crash signature. No LCC-only failing repro was found in
this bounded corpus.
