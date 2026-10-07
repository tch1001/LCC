Integration note: the parent has since connected per-pass CPU timings, added target-configuration rejection, returned exit 2 for ordinary lcc failures, and emitted/checks command-line diagnostics before plan execution. Interpreter integration also landed. Other findings below remain explicit parity work unless the final integration receipt says otherwise.

# Wave 133 OptionAudit — `lcc` / `clightgen` CLI parity

Date: 2026-10-07 (Asia/Singapore)

Scope: static audit of the current shared Lean tree against
`/home/degen2/lcc/driver/Driver.ml`, `driver/CommonOptions.ml`,
`driver/Clflags.ml`, and `export/ExportDriver.ml`.  This audit concentrates on
accepted-but-ineffective options, unsupported modes, and error/exit behavior.
No source implementation was changed, no build or executable test was run, and
no commit was made.  Interpreter, profiling/timings, debug, and response-file
implementation are owned by other Wave 133 workers; findings in those areas are
handoff/re-audit notes only.

The shared tree changed during the audit.  Line references below identify the
observed implementation and are intended to remain grep-friendly if later
Wave 133 integration shifts them.

## Executive priority list

| Priority | Finding | Affected executable |
|---|---|---|
| P0 | Non-x86/non-64 configuration is accepted even though both the verified architecture and C machine model are fixed to x86-64 ELF; external tools can therefore be selected for one target while LCC emits another target's code. | both |
| P1 | Ordinary `lcc` failures return 1, whereas upstream exits 2 for command-line, configuration, input, compiler, assembler, and linker failures. | `lcc` |
| P1 | Malformed diagnostic long options are matched and silently accepted; unknown warning diagnostics can be buffered and then discarded. | both |
| P1 | `lcc` omits upstream's global post-parse `Diagnostics.raise_on_errors`, allowing invalid alignment options / warning-as-error state to be ignored on `.i`, `.s`, or link-only paths. | `lcc` |
| P1 | `lcc` records help/version instead of exiting during parsing, so a later bad argument defeats an earlier `-help`/`-version`. (`clightgen` has been fixed by its Wave 133 owner.) | `lcc` |
| P1, active owner | `-timings` is accepted by `lcc` but its compiler `time` is still identity and the executable does not run/print the timing layer. | `lcc` |
| P1, active owner | `-dalloctrace` is accepted and included by `-dall`, but the new pure trace API is not yet wired into the compiler oracle/output path. | `lcc` |
| P2 | The loaded configuration initializes only library/header flags; target-derived defaults and PIC support checks still use compile-time/default x86 values. | `lcc` (and target defaults in `clightgen`) |
| P2 | Missing implicit `compcert.ini` silently falls back to built-in defaults, unlike upstream's unconditional configuration error. | both |
| P2 | `lcc` help omits all optimization, code-generation, and tracing option descriptions even though the parser accepts them. | `lcc` |

## Detailed findings

### P0 — dynamic target selection is not a supported mode but is not rejected

Lean accepts configuration records for `powerpc`, `arm`, `x86`, `riscV`, and
`aarch64` (`LCC/Driver/Configuration.lean:216-249`).  `LCCMain` then passes the
loaded record into option parsing and the external preprocessing/assembly/link
pipeline (`LCCMain.lean:38-62,107-128`).  `clightgen` likewise loads an arbitrary
record (`ClightgenMain.lean:10-26,80-99`).

The actual compiler is not dynamic:

- `LCC/X86/Archi.lean:1-16,28-44,90-92` fixes x86-64, little endian, System-V.
- `LCC/Cparser/Machine.lean:7-13,319-325` explicitly fixes the front-end machine
  to `Machine.x86_64` and says it is the only supported LCC target.
- `LCC/Driver/Pipeline.lean:280` describes the output as x86-64 ELF assembly.

Upstream initializes `Machine.config` from `Configuration.arch/model/abi/system`
before parsing (`driver/Frontend.ml:107-138`), while the extracted backend is
the target selected at build time.  A matching configuration is therefore a
hard precondition upstream.  Lean currently neither implements upstream's
dynamic front-end selection nor checks that the loaded file matches its fixed
backend.

Impact: `-target arm...` / `-conf` pointing at a 32-bit, big-endian, Win64,
macOS, Diab, or non-x86 configuration can alter external commands and printer
settings while AST layout, pointer width, ABI, and generated instructions stay
x86-64 ELF.  This is a wrong-code/toolchain-mismatch risk, not merely an ignored
flag.

Recommended gate: until additional targets are genuinely compiled into LCC,
reject any loaded configuration outside the exact supported tuple (at least
`arch=x86`, `model=64`, little endian, supported System-V ABI/system), before
source processing in both executables.  Keep `-target`/`-conf` only for matching
tool paths and settings.  Add rejection tests for ARM, x86-32, big-endian, and
Win64/Diab-style records.

### P1 — almost all `lcc` failures have the wrong exit status

Lean's common error boundary prints a message and returns 1
(`LCCMain.lean:103-105`).  Parse and validation failures use that boundary
(`LCCMain.lean:114-126`), as do every caught non-front-end IO/compiler/tool
failure (`LCCMain.lean:129-131`).  Only the exact front-end sentinel returns 2.

Upstream exits 2 for `Sys_error`, `CmdError`, and diagnostic `Abort`
(`driver/Driver.ml:421-447`).  This covers:

- unknown options, missing option values, malformed integer options;
- no input, ambiguous `-o`, illegal `-main`, invalid alignment;
- missing input/configuration files;
- preprocessor, assembler, and linker failure (`driver/Driveraux.ml:84-85`);
- verified compiler / expansion errors reported through `fatal_error`.

The same mismatch applies to response-file expansion failures after they reach
`LCCMain` (upstream `lib/Commandline.ml:114-119` exits 2).  `clightgenError`
already returns 2 (`ClightgenMain.lean:28-30`) and is not affected.

Recommended fix: make the normal `lcc` user-error boundary return 2.  If exit 1
is desired for an LCC-specific category, introduce an explicit category rather
than using it for all ordinary failures.  Black-box checks should cover unknown
option, no input, missing source, bad `-std`, failed assembler/linker, and missing
explicit config.

### P1 — malformed diagnostic options are silently consumed

Both driver option tables use broad prefix patterns for
`-fmax-errors=`, `-fdiagnostics-format=`, and warning prefixes
(`LCC/Driver/Driver.lean:168-187`; `LCC/Export/ExportDriver.lean:94-120`).
`Diagnostics.process_option` returns `false` for an invalid integer or invalid
format (`LCC/Cparser/Diagnostics.lean:474-510`), but both wrappers discard that
Boolean and unconditionally return `.ok` with the state.  Consequences include:

- `-fmax-errors=abc` is accepted silently.  Upstream `longopt_int` raises
  `CmdError` (`cparser/Diagnostics.ml:395`; `lib/Commandline.ml:129-135`).
- `-fmax-errors=-1` is accepted silently by Lean (Nat parsing fails), whereas
  upstream accepts the OCaml integer and gives it its source semantics.
- `-fdiagnostics-format=bogus` is accepted silently.  Upstream's regexp only
  accepts `ccomp|msvc|vi`, so the driver's final `Prefix "-"` reports an unknown
  option (`cparser/Diagnostics.ml:398`, `driver/Driver.ml:394-397`,
  `export/ExportDriver.ml:188-190`).
- unknown `-Werror=<name>` returns `true` without producing upstream's generic
  unknown-warning diagnostic (`LCC/Cparser/Diagnostics.lean:494-501` versus
  `cparser/Diagnostics.ml:393-395`).

Recommended fix: make the wrapper honor the recognizer result.  For the two
typed long options, it is clearer to use command-line `longopt_int` / an enum
parser and return `CmdError` directly.  For warning patterns, preserve the
upstream distinction: unknown `-Wno-*` is silent, while other unknown `-W*`
forms call `unknown_warning`.

### P1 — command-line diagnostics are not checked/emitted at the correct boundary

Invalid alignments do not return a parse error.  They append a diagnostic to
state (`LCC/Driver/Driver.lean:233-255`), just as upstream calls
`Diagnostics.error` while parsing (`driver/Driver.ml:264-270,311-316`).
Upstream then performs a mandatory `Diagnostics.raise_on_errors()` before any
deferred source/link action (`driver/Driver.ml:429-438`).

Lean has no corresponding check in `Driver.validate`
(`LCC/Driver/Driver.lean:608-631`) or `LCCMain.runDriver`
(`LCCMain.lean:107-128`).  The only check is inside preprocessing
(`LCC/Driver/Frontend.lean:168-191`).  Therefore:

- a `.c` path happens to abort before invoking the preprocessor;
- an already-preprocessed `.i` path enters `FrontendHook.run`, which clears
  buffered messages and whose translation resets error counters
  (`LCC/Driver/FrontendHook.lean:115-128,142-152`);
- `.s`, and link-only paths never call the preprocessing check at all.

Thus commands such as `lcc -falign-functions 3 unit.i` or the analogous
assembly/link-only forms can ignore a command-line error and continue.  The
same boundary affects command-line warnings: upstream prints them at emission
time, while Lean buffers them; success paths then clear those messages.  A plain
unknown `-Wfoo` can consequently be totally silent, and `-Werror -Wfoo` can be
lost on non-preprocessed paths.

Recommended fix: after option parsing and before semantic validation/actions,
render all command-line diagnostic messages once and run `raise_on_errors` for
`lcc`, matching `Driver.ml`.  Do not clear those messages before emission.
`clightgen` lacks Driver.ml's explicit top-level raise, but still needs immediate
warning emission parity; ensure the message is printed exactly once before the
per-translation reset.

### P1 — `lcc` help/version are not immediate parse-time exits

Upstream help directly calls `exit 0` (`driver/Driver.ml:241-243,282-284`) and
version does the same (`driver/CommonOptions.ml:25-31`).  Hence
`ccomp -help -unknown` and `ccomp --version -unknown` succeed without observing
the later argument, while `ccomp -unknown -help` fails.

Lean records a request (`LCC/Driver/Driver.lean:345-347` and
`LCC/Driver/CommonOptions.lean:101-106`), parses the complete list
(`LCC/Driver/Driver.lean:445-447`), and only then checks the request
(`LCCMain.lean:114-123`).  A later malformed argument therefore turns an
earlier successful-exit option into an error.

The active `clightgen` worker has already added a left-to-right early-stop
parser (`ClightgenMain.lean:32-78`) with focused guards; do not duplicate that
work.  Apply the same semantic pattern to `lcc`, ideally by factoring a shared
parser-with-stop predicate rather than copying another action interpreter.

### P1 (active profiling owner) — `lcc -timings` is currently ineffective

The option only sets `Clflags.option_timings`
(`LCC/Driver/CommonOptions.lean:108-116`).  The compiler's `Compiler.time`
remains identity (`LCC/Driver/Compiler.lean:129-135`), and the executable
pipeline does not run `Timing.runAndPrint`.  Upstream extraction maps
`Compiler.time` to `Timing.time_coq` (`extraction/extraction.v:113`), wraps
deferred actions in `"Total compilation time"` (`driver/Driver.ml:438`), and
prints accumulated timers at exit (`driver/Timing.ml:17-62`).

`clightgen` is already wired through `Timing.runAndPrint`
(`LCC/Export/Runtime.lean:450-463`) and is not affected.

Wave 133 `CompilerProfiling` has added `LCC/Driver/CompilerProfile.lean` but its
receipt explicitly leaves Pipeline selection and timing accumulation to the
parent.  Re-audit after integration.  Acceptance should prove that enabling
timings executes the compiler only once, reports reached passes on failure, and
prints the source-compatible aggregate timer; disabled timings must retain the
current pure traced path.

### P1 (active RegallocTrace owner) — `-dalloctrace` is parsed but not emitted

The flag is accepted and `-dall` enables it
(`LCC/Driver/Driver.lean:376-398`).  Typed dump destinations cover Clight,
Cminor, RTL, LTL, and Mach only (`LCC/Driver/CompilerTrace.lean:253-277`), and
the current allocation oracle remains `Regalloc.regalloc`; no driver path writes
`.alloctrace`.  Upstream sets the destination per source
(`driver/Driver.ml:41-54`) and the OCaml allocator emits the trace when enabled
(`backend/Regalloc.ml`, occurrences around lines 590 and 1157-1205).

The active worker has now added `Regalloc.regalloc_with_trace` and left an
explicit integration TODO (`LCC/Backend/Regalloc.lean:1568-1586,1679-1680`).
Do not implement a competing path.  Parent integration must keep the validated
allocation result unchanged, select tracing only when requested, use the actual
per-source atom spelling, and write `<basename>.alloctrace`.  Re-audit `-dall`
after this is wired.

### P2 — loaded configuration does not seed all configuration-derived flags

`initialDriverState` copies only `stdlibPath` and `hasStandardHeaders`
(`LCCMain.lean:56-62`); `Clightgen.initialState` does the same
(`LCC/Export/Runtime.lean:26-33`).  But upstream `Clflags.ml` initializes, among
others, PIE from `Configuration.pic_supported`, Thumb from the model, DWARF
version from the system, and small-data defaults from arch/ABI/system
(`driver/Clflags.ml:24-27,34-39,54-68`).

Additionally, `setPic`/`setPie` consult
`Configuration.defaultConfig.picSupported`, not the selected record, and
silently do nothing on the false branch (`LCC/Driver/Driver.lean:217-231`).
Upstream consults the loaded `Configuration.pic_supported` and emits a warning
when unsupported (`driver/Driver.ml:271-280`).

This compounds the unsupported-target problem.  Even if a future configuration
variant is otherwise valid, its defaults are not represented faithfully.
Short-term resolution is the strict supported-config gate above.  If dynamic
variants are later supported, construct all target-derived defaults from the
loaded record, close PIC/PIE actions over that record, and preserve the warning.

### P2 — missing implicit configuration falls back silently

If no configuration candidate exists and the user did not explicitly select
one, both Lean mains use `Configuration.defaultConfig`
(`LCCMain.lean:44-54`; `ClightgenMain.lean:16-26`).  Upstream always prints
`Cannot find compcert.ini configuration file.` and exits 2
(`driver/Configuration.ml:30-57`).

This is documented in `LCCMain.lean:24-30` and appears intentional for running
from the Lake build tree, but it remains a CLI parity and deployment-safety gap:
a missing packaged configuration is invisible and hard-coded `/usr/local`
paths/tools may be used.  Prefer an explicit development fallback mode or ship
a matching build-tree config; production behavior should fail closed.

### P2 — `lcc --help` understates the accepted surface

Upstream help contains complete optimization, code-generation, and tracing
sections (`driver/Driver.ml:166-239`).  Lean's usage construction jumps from
language/debug options to target/assembler/linker/general/diagnostics and
interpreter text (`LCC/Driver/Driver.lean:670-694`).  It does not describe
accepted `-O*`, optimization `-f*`, PIC/PIE, small-data/alignment, or any dump
options.  This makes the silently ineffective options especially difficult to
discover and audit.

Recommended fix: port the omitted source help blocks and annotate any deliberate
current limitation (for example, trace integration pending) rather than listing
an option as fully supported.

## Accepted but ineffective options that are parity-neutral on the current target

These should not be mistaken for new Lean regressions:

- `-sdump`, `-sdump-suffix`, and `-sdump-folder` only update Lean state
  (`LCC/Driver/Driver.lean:399-402`) and are not executed.  However upstream
  x86 `AsmToJSON.print_if` and `pp_mnemonics` are deliberate no-ops
  (`x86/AsmToJSON.ml:13-23`), and Lean's port documents the same stub
  (`LCC/X86/AsmToJSON.lean:1-37`).  No output is source-parity for x86-64.
- `-falign-branch-targets` and `-falign-cond-branches` have observable printer
  uses only on upstream PowerPC (`powerpc/TargetPrinter.ml:427-438,807-808`).
  They are inert on the supported x86-64 target in both implementations.
- `-ffpu` / legacy `-fsse` only controls the second small-`memcpy` branch in
  upstream x86 expansion; x86-64 always takes the preceding `Archi.ptr64`
  branch (`x86/Asmexpand.ml:137-147`).  Lean currently hardcodes `ffpu := true`
  at `LCC/X86/Asmexpand.lean:212-217`, but this is not observable on its fixed
  64-bit target.  It becomes a real bug if x86-32 support is ever claimed.
- Interpreter modifiers without `-interp`, and `-normalize` while exporting
  Csyntax, are also accepted and ineffective upstream; no rejection is needed
  solely for parity.

## Lower-priority exact-source differences

- `Diagnostics.ml` specifies `-fdiagnostics-color` with the `Ignore` action
  (`cparser/Diagnostics.ml:385-390`), and upstream `Commandline.Ignore` consumes
  the following argv element (`lib/Commandline.ml:103-109`).  Lean treats the
  option as a normal one-token diagnostic option
  (`LCC/Driver/Driver.lean:173-176`; analogous export code).  The upstream help
  describes it as argument-free, so this looks like an upstream quirk.  Decide
  explicitly whether differential tests should preserve the source behavior;
  do not silently change it while fixing the diagnostic parser.
- Validation error precedence differs when a non-`-E` header is combined with
  another validation failure.  Upstream checks ambiguous `-o` and other global
  conditions before deferred `process_h_file` runs
  (`driver/Driver.ml:432-442,140-148`); Lean checks headers before ambiguous
  `-o` (`LCC/Driver/Driver.lean:608-618`).  Both reject ordinary header misuse,
  but combined-error text/order differs.
- Unexpected internal exceptions in `clightgen` and `lcc` go through the generic
  user-error formatter rather than upstream `Diagnostics.crash`, which prints a
  backtrace and exits 2 (`cparser/Diagnostics.ml:422-439`).  Ordinary user errors
  should not be routed through a crash formatter; retain a distinct internal
  exception boundary if exact crash semantics are desired.

## Suggested integration/test order

1. Add the fixed-target configuration gate to both mains; test rejected target
   records before any external command is invoked.
2. Change ordinary `lcc` error status to 2 and add exit-code assertions for
   parse, validation, filesystem, compiler, assembler, and linker failures.
3. Repair diagnostic option parsing and add a single post-parse diagnostic
   emission/check boundary.  Cover `.c`, `.i`, `.s`, and object-only inputs.
4. Port `lcc` immediate help/version parsing using the now-proven clightgen
   pattern; cover option ordering and option-argument consumption.
5. Integrate the active profiling and allocation-trace APIs, then re-audit
   `-timings`, `-dalloctrace`, and `-dall` without running either compiler path
   twice.
6. Complete help text and decide/document the missing-config fallback policy.

Static audit only; per assignment, no builds were run.

