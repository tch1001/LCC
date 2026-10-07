# Wave 134 — Linux driver capability audit

## Scope and provenance

This is a read-only audit of the executable driver surface accepted by
`LCC/Driver/Driver.lean`, `LCC/Driver/CommonOptions.lean`, and
`LCC/Driver/Clflags.lean`, including the option providers composed into
`Driver.actions`.  The production scope is the configuration admitted by
`LCC/Driver/Configuration.lean:199`: little-endian x86-64 Linux, standard ABI.
ARM, PowerPC, RISC-V, x86-32, macOS, Windows/Cygwin, Diab, and nonstandard ABIs
are explicitly outside this audit's supported-target conclusions.

No compiler source or test file was edited and no Lake build was started.  The
runtime probes below used the already-built candidate at `.lake/build/bin/lcc`:

- timestamp: `2026-10-08 03:44:48 +0800`;
- size: `21161688` bytes;
- SHA-256: `d937ff743248aaf696f78be726a0fed74ee5838b55c84415f04181a77020f7a8`.

Classification used below:

- **wired** — the parsed value reaches an executable compiler, interpreter, or
  external-tool action;
- **explicit boundary** — accepted behavior is deliberately bounded and emits
  a diagnostic when the boundary is crossed;
- **silent no-op** — accepted without a diagnostic but has no effective
  consumer in this target;
- **outside fixed target** — meaningful only for a target rejected by the
  configuration gate.

## Resolution receipt — 2026-10-08

The original audit evidence below is retained as provenance.  The assigned
findings were resolved as follows:

- **CAP-1 resolved:** `LCCMain.initialDriverState` now seeds `option_fpie` from
  the loaded `config.picSupported` at `LCCMain.lean:57`.  Positive
  `-fpic`/`-fPIC` and `-fpie`/`-fPIE` actions now consult that same active config
  and emit the upstream-compatible ignored-option warning when unsupported at
  `LCC/Driver/Driver.lean:263` and `LCC/Driver/Driver.lean:422`.
- **CAP-3 resolved:** optimization, code-generation, and tracing help sections
  are defined at `LCC/Driver/Driver.lean:762` and included by
  `usage_string` at `LCC/Driver/Driver.lean:814`.
- **CAP-4 disclosed:** the inherited x86 `-sdump*` no-op remains intentionally
  unimplemented, but help now labels it unsupported rather than implying JSON
  output (`LCC/Driver/Driver.lean:797`).
- **Inherited no-ops disclosed:** help explicitly identifies small-section,
  PowerPC branch-alignment, and `-ffpu`/`-fsse` options as ineffective on the
  fixed x86-64 target at `LCC/Driver/Driver.lean:779`.
- CLI regressions at `tests/driver-cli.sh:18` check all restored help sections;
  `tests/driver-cli.sh:84` checks config-specific help, default non-PIE output,
  one warning per unsupported positive PIC/PIE request, unchanged non-PIC code
  generation, and retained GOT output when PIC is supported.

Validation receipt:

```text
$ flock /tmp/lcc-wave134-build.lock lake build LCC.Driver.Driver lcc
Build completed successfully (562 jobs).
$ bash tests/driver-cli.sh
driver CLI checks passed
```

The build replayed pre-existing non-fatal linter warnings in `Cutil`,
`FSetAVLplus`, parser support modules, and `Rename`; the changed modules and
executable built successfully.  This focused receipt does not replace parent
aggregate validation.

## Findings

### CAP-1 — active `pic_supported` configuration was ignored (resolved)

**Original severity: high for supported custom configurations.**  At audit
time, a compatible x86-64 Linux configuration could set
`pic_supported=false`, but both the default PIE state and explicit
`-fpic`/`-fpie` still behaved as if PIC were supported.

- `Clflags.option_fpie` still has the compiled-in default at
  `LCC/Driver/Clflags.lean:74`; the resolution overrides it from the loaded
  config at `LCCMain.lean:57`.
- The audited `LCCMain.initialDriverState` copied only `stdlib_path` and
  `use_standard_headers`; it now also copies `picSupported` at
  `LCCMain.lean:60`.
- The audited setters consulted `Configuration.defaultConfig.picSupported`;
  the resolved setters use the active config at `LCC/Driver/Driver.lean:270`
  and `LCC/Driver/Driver.lean:275`, passed through `Driver.actions` at
  `LCC/Driver/Driver.lean:482`.
- The resulting flags are executable: GOT selection reads them at
  `LCC/Common/Sections.lean:394`.
- Upstream checks its active generated `Configuration.pic_supported` and warns
  that unsupported `-fpic`/`-fpie` is ignored at `../driver/Driver.ml:271`.

Candidate repro, using a copy of `../compcert.ini` with only
`pic_supported=false` and a temporary source that reads an undefined external:

```text
$ lcc -conf no-pic.ini -S external.c -o default.s
default.s:12: movq external_value@GOTPCREL(%rip), %rax
$ lcc -conf no-pic.ini -fno-pie -S external.c -o nopie.s
nopie.s:12:   movl external_value(%rip), %eax
```

There was no warning in either case.  A second probe with `-fpic` against the
same configuration emitted a `GOTPCREL` access and no warning.  This is not an
outside-target issue: the custom configuration still passes the x86-64 Linux
validation gate.

### CAP-2 — diagnostic color switches have no implementation

**Severity: medium.**  `-fdiagnostics-color` and
`-fno-diagnostics-color` are advertised and accepted but both return success
without mutating diagnostics state at `LCC/Cparser/Diagnostics.lean:484`.
`Message.render` explicitly emits no color at
`LCC/Cparser/Diagnostics.lean:203`, and `DiagState` has no color field at
`LCC/Cparser/Diagnostics.lean:218`.

Upstream automatically enables color when stderr is a suitable TTY and makes
`-fno-diagnostics-color` clear that state (`../cparser/Diagnostics.ml:35` and
`../cparser/Diagnostics.ml:388`).  Its positive option is itself an `Ignore`
action because it cannot force color on an incapable output, but the negative
option has real behavior on a TTY.  LCC has neither behavior.

Pseudo-TTY candidate repro:

```text
$ script -qefc 'lcc -fdiagnostics-color -Wwave134-tty -S tests/c/01_return42.c -o /tmp/tty.s' tty.typescript
$ LC_ALL=C tr -cd '\033' < tty.typescript | wc -c
0
```

The diagnostic was otherwise emitted normally.  This is a presentation gap,
not a generated-code defect, but the advertised positive/negative capability
is silently ineffective.

### CAP-3 — help omitted optimization, code-generation, and tracing options (resolved)

**Original severity: medium discoverability/parity gap.**  The audited
`Driver.usage_string` had no equivalent of upstream's optimization,
code-generation, and tracing blocks at `../driver/Driver.ml:185` and
`../driver/Driver.ml:217`.  The resolution adds those sections at
`LCC/Driver/Driver.lean:762` and composes them at
`LCC/Driver/Driver.lean:814`.

Candidate repro:

```text
$ lcc -help | grep -F 'Optimization options'
# no match
$ lcc -help | grep -E -- '-O0|-dparse|-sdump|-falign-functions'
# no match
```

`Interpreter mode` and `-timings` were present in the same output.  Thus the
switches remain accepted and mostly functional, but `lcc -help` does not tell
users they exist.

### CAP-4 — `-sdump*` is a silent x86 stub, not a JSON dump capability

**Severity: medium capability-claim gap; inherited from upstream x86.**
`-sdump`, `-sdump-suffix`, and `-sdump-folder` only update fields at
`LCC/Driver/Driver.lean:453`.  `option_sdump`, `sdumpSuffix`, and `sdumpFolder`
have no executable pipeline consumer.  The ported x86 implementation documents
that `print_if` emits nothing and `pp_mnemonics` is empty at
`LCC/X86/AsmToJSON.lean:32`.

Candidate repro from a temporary directory:

```text
$ lcc -sdump -sdump-suffix .wave134.json -sdump-folder "$PWD" -S unit.c -o unit.s
$ find . -maxdepth 1 -name '*.json' -type f | wc -l
0
```

The command exited 0 with no diagnostic.  This matches the upstream x86 dummy
implementation at `../x86/AsmToJSON.ml:15`; it does not establish post-linking
validation output as a supported production capability.

### CAP-5 — several accepted code-generation flags are x86-64 compatibility no-ops

These are silent, but their meaningful implementations are outside the fixed
target rather than missing x86-64 code generation:

- `-falign-branch-targets` and `-falign-cond-branches` only write fields at
  `LCC/Driver/Driver.lean:300`; no Lean consumer exists.  Upstream reads them
  only in the PowerPC printer at `../powerpc/TargetPrinter.ml:427` and
  `../powerpc/TargetPrinter.ml:807`.
- `-fsmall-data` and `-fsmall-const` reach section selection at
  `LCC/Common/Sections.lean:258`, but the x86 ELF printer maps small data and
  small constants to the ordinary `.data`/`.rodata` paths at
  `LCC/X86/TargetPrinter.lean:150`.  Small-section addressing is a non-x86
  target feature.
- `-ffpu`/`-fno-fpu` and the `-fsse` aliases only update `option_ffpu`; the
  field has no executable reader in Lean.  Upstream x86 reads it only after the
  x86-64 eight-byte integer-copy branch (`../x86/Asmexpand.ml:137`), so it can
  affect x86-32 memcpy expansion but not this build.  Lean hard-codes `true` at
  `LCC/X86/Asmexpand.lean:212`, which would be wrong for a future x86-32 build,
  but x86-32 configs are currently rejected.
- `-fbitfields` is an intentional, documented identity action at
  `LCC/Driver/CommonOptions.lean:83`; help explicitly says bitfields are native
  at `LCC/Driver/CommonOptions.lean:132`.

After removing the generated command-line comment, candidate assembly for
`tests/c/01_return42.c` was identical between the default and each of
`-fno-fpu`, `-fno-sse`, `-falign-branch-targets 16`,
`-falign-cond-branches 16`, `-fsmall-data 64`, and `-fsmall-const 64`.

### CAP-6 — interpreter limits are explicit LCC requirements

This is not silent.  Unlike upstream's CLI, LCC requires both positive
`-interp-fuel N` and `-interp-string-limit N` with `-interp`; validation is at
`LCC/Driver/Driver.lean:710`.  The help describes both requirements at
`LCC/Driver/Driver.lean:833`.  First, random, and all-order modes, trace levels
0/1/2, and the selected main symbol all reach executable consumers at
`LCC/Driver/Pipeline.lean:605` and `LCC/Driver/InterpRuntime.lean:279`.

Candidate receipt on `01_return42.c` with fuel 1000 and string limit 1024:

```text
first:  exit 42, one presentation line
quiet:  exit 42, no presentation lines
trace:  exit 42, ten detailed trace lines
random: exit 42, one presentation line
all:    exit 0, one all-completed presentation line
```

`lcc -interp unit.c` exited 2 with
`option '-interp' requires a positive '-interp-fuel N' limit`.  This boundary
must remain visible in compatibility claims, but it is not an ignored option.

### CAP-7 — dormant `-dump-mnemonics` would not execute

This is not an accepted switch in the current candidate because
`Version.buildnr` is empty at `LCC/Driver/Version.lean:9`, and registration is
conditional at `LCC/Driver/Driver.lean:491`.  If a future release supplies a
build number, parsing only stores `State.dumpMnemonics`; `LCCMain.runDriver`
does not inspect that field (`LCCMain.lean:118`).  Upstream performs an
immediate file write and exit at `../driver/Driver.ml:244`.  Therefore enabling
the conditional without additional Main wiring would expose a newly accepted
but ineffective switch.

## Accepted-switch trace ledger

The following enumerates every switch family accepted for the fixed GNU/Linux
configuration.  Equivalent spelling variants are grouped, but every accepted
spelling is listed.

### Immediate, configuration, and phase control

| Accepted switches | Status | Executable destination |
|---|---|---|
| `-help`, `--help` | wired | Immediate parse action at `LCC/Driver/Driver.lean:400`; Main prints usage at `LCCMain.lean:121`. Parsing stops in command-line order at `LCC/Driver/Driver.lean:532`, so `-version -help` prints version while `-help -version` prints help. Regression cases are `tests/driver-cli.sh:16`. |
| `-version`, `--version` | wired | Recorded at `LCC/Driver/CommonOptions.lean:103`; Main prints and exits at `LCCMain.lean:124`. |
| `-conf FILE`, `-target NAME` | wired before Driver | Config location consumes them at `LCC/Driver/Configuration.lean:147`; Driver then consumes the already-used argument via `.Ignore` at `LCC/Driver/CommonOptions.lean:109`. The loaded target is rejected unless fixed x86-64 Linux at `LCC/Driver/Configuration.lean:199`. |
| `@FILE` | wired | Recursively expanded, order-preserving, with cycle/error reporting at `LCC/Lib/Responsefile.lean:130`; Main invokes it at `LCCMain.lean:110`. |
| `-c`, `-E`, `-S`, `-o FILE`, `-oFILE` | wired | Parsed at `LCC/Driver/Driver.lean:402`; phase and artifact selection is at `LCC/Driver/Driver.lean:616`, linking suppression at `LCC/Driver/Driver.lean:544`, and execution at `LCC/Driver/Pipeline.lean:596`. |
| `.c`, `.i`, `.p`, `.s`, `.S`, `.sx`, `.h`, `.o`, `.a`, names matching `.*\.o\..*`, `.so` | wired inputs | Classified at `LCC/Driver/Driver.lean:383`; source phases and linker-input order are planned at `LCC/Driver/Driver.lean:638` and `LCC/Driver/Driver.lean:727`. Headers are explicitly rejected outside `-E` at `LCC/Driver/Driver.lean:702`. |

No `-mthumb`, `-marm`, or `-t` action is installed for the admitted GNU x86
configuration (`LCC/Driver/Driver.lean:366`).  Those switches are therefore
rejected, not silently accepted outside their target.

### Preprocessor and general options

| Accepted switches | Status | Executable destination |
|---|---|---|
| `-std=c99`, `-std=c11`, `-std=c18` (ASCII case-insensitive values) | wired | Validated at `LCC/Driver/CommonOptions.lean:37`, controls the C11 warning state, and is passed to GNU cpp at `LCC/Driver/Frontend.lean:145`. Unknown standards fail parsing. |
| `-I DIR`, `-IDIR`, `-D X`, `-DX`, `-U X`, `-UX`, `-Wp,...`, `-Xpreprocessor ARG`, `-include FILE` | wired pass-through | Recorded at `LCC/Driver/Frontend.lean:125`, ordered into the external preprocess command at `LCC/Driver/Frontend.lean:145`, and executed at `LCC/Driver/Frontend.lean:183`. `-I` is also forwarded to assembly. |
| `-M`, `-MM` | wired | Forwarded to cpp and also select preprocess-only mode at `LCC/Driver/Frontend.lean:102`. |
| `-MF FILE`, `-MG`, `-MP`, `-MT TARGET`, `-MQ TARGET`, `-MD`, `-MMD`, `-imacros FILE`, `-idirafter DIR`, `-isystem DIR`, `-iquote DIR`, `-P`, `-C`, `-CC`, `-finput-charset=CHARSET` | wired pass-through | GNU-only actions at `LCC/Driver/Frontend.lean:102`; all reach the cpp command through `prepro_options`. |
| `-nostdinc` | wired | Forwarded to cpp and disables the CompCert runtime include injection at `LCC/Driver/Frontend.lean:114`; include-path construction is at `LCC/Driver/Frontend.lean:151`. |
| `-stdlib DIR` | wired | Sets `stdlib_path` at `LCC/Driver/CommonOptions.lean:113`; affects both runtime includes (`LCC/Driver/Frontend.lean:151`) and `-L... -lcompcert` (`LCC/Driver/Linker.lean:62`). |
| `-v` | wired | External preprocessor, assembler, and linker command drivers read `option_v` at `LCC/Driver/Frontend.lean:155`, `LCC/Driver/Assembler.lean:57`, and `LCC/Driver/Linker.lean:67`. |
| `-timings` | wired | Selects CPU timing and accumulates pass timers at `LCC/Driver/Pipeline.lean:468`; prints them at `LCC/Driver/Pipeline.lean:647`. Candidate probe printed 36 timing lines ending with `Total compilation time`. |

### Language-support `-f` options

| Accepted switches | Status | Executable destination |
|---|---|---|
| `-fall`, `-fnone` | wired | Toggle all seven language-support fields at `LCC/Driver/CommonOptions.lean:51`; the same fields are read by the consumers below. |
| `-flongdouble`, `-fno-longdouble` | wired | Gates long-double type and constant conversion at `LCC/Cfrontend/C2C.lean:710` and `LCC/Cfrontend/C2C.lean:1242`. Enabled behavior intentionally treats it as `double`, as help states. |
| `-fstruct-passing`, `-fno-struct-passing` | wired | Enables the structure-passing transform at `LCC/Driver/FrontendHook.lean:92` and gates residual composite signatures at `LCC/Cfrontend/C2C.lean:715`. |
| `-fvararg-calls`, `-fno-vararg-calls` | wired | Gates variadic calls and definitions at `LCC/Cfrontend/C2C.lean:1337` and `LCC/Cfrontend/C2C.lean:1717`. |
| `-funprototyped`, `-fno-unprototyped` | wired | Gates old-style calls at `LCC/Cfrontend/C2C.lean:1335`. |
| `-funstructured-switch`, `-fno-unstructured-switch` | wired | Selects full versus partial switch normalization at `LCC/Driver/FrontendHook.lean:69`. |
| `-fpacked-structs`, `-fno-packed-structs` | wired | Selects packed-structure emulation at `LCC/Driver/FrontendHook.lean:89`. |
| `-finline-asm`, `-fno-inline-asm` | wired with explicit subset | Gates inline assembly at `LCC/Cfrontend/C2C.lean:1654`; unsupported constraints and two-or-more outputs produce explicit diagnostics at `LCC/Cparser/ExtendedAsm.lean:158` and `LCC/Cparser/ExtendedAsm.lean:196`. |
| `-fbitfields` | intentional no-op | Explicit identity action; native bitfield implementation is documented in help. |

### Optimization and code generation

| Accepted switches | Status | Executable destination |
|---|---|---|
| `-O0`, `-O`, `-O1`, `-O2`, `-O3` | wired | Toggle tail calls, if-conversion, const-prop, CSE, redundancy, inline, and called-once inline at `LCC/Driver/Driver.lean:310`. Backend option projection is at `LCC/Driver/Clflags.lean:178`; inlining reads both fields at `LCC/Backend/Inliningaux.lean:126`; if-conversion config is installed at `LCC/Driver/Pipeline.lean:212`. |
| `-Os` | wired | `option_Osize` becomes `CompilerOptions.optimForSize` at `LCC/Driver/Clflags.lean:179`. |
| `-Obranchless` | wired | Reaches the selection heuristic at `LCC/Driver/Pipeline.lean:212`, whose decision is at `LCC/Backend/Selectionaux.lean:110`. |
| `-ffloat-const-prop N` | wired | Levels map to the two verified-compiler booleans at `LCC/Driver/Clflags.lean:180`. Values below 1 disable both; 1 propagates but does not generate; 2 or more enables both. |
| `-ftailcalls`, `-fno-tailcalls`; `-fconst-prop`, `-fno-const-prop`; `-fcse`, `-fno-cse`; `-fredundancy`, `-fno-redundancy` | wired | Each maps through `Clflags.compilerOptions` at `LCC/Driver/Clflags.lean:183`. |
| `-fif-conversion`, `-fno-if-conversion` | wired | Installed as the executable selection heuristic at `LCC/Driver/Pipeline.lean:212`. |
| `-finline`, `-fno-inline`; `-finline-functions-called-once`, `-fno-inline-functions-called-once` | wired | Read by inlining analysis and `should_inline` at `LCC/Backend/Inliningaux.lean:126` and `LCC/Backend/Inliningaux.lean:154`. |
| `-fcommon`, `-fno-common` | wired | Affects symbol externality at `LCC/Common/Sections.lean:383` and emitted common sections through `LCC/Driver/Pipeline.lean:148`. `tests/driver-cli.sh:119` checks emitted assembly. |
| `-falign-functions N` | wired | Power-of-two validated at `LCC/Driver/Driver.lean:295` and consumed by assembly printing at `LCC/Backend/PrintAsm.lean:65`. |
| `-fpic`, `-fPIC`, `-fno-pic`, `-fno-PIC`; `-fpie`, `-fPIE`, `-fno-pie`, `-fno-PIE` | wired and config-aware | Relocation decisions read the flags at `LCC/Common/Sections.lean:399`; loaded-config defaults and unsupported positive requests are covered by `tests/driver-cli.sh:84`. |
| `-fsmall-data N`, `-fsmall-const N` | outside fixed-target effect | Reach section selection, but x86 emits ordinary sections; see CAP-5. |
| `-falign-branch-targets N`, `-falign-cond-branches N` | outside fixed target | Values are validated but only PowerPC upstream has printer consumers; see CAP-5. |
| `-ffpu`, `-fno-fpu`, `-fsse`, `-fno-sse` | x86-64 silent no-op | Meaningful only in non-64-bit/other-target memcpy expansion; see CAP-5. |

### Debug and dump options

| Accepted switches | Status | Executable destination |
|---|---|---|
| `-g`, `-g0`, `-g1`, `-g2`, `-g3` | wired | Parsed at `LCC/Driver/DebugInit.lean:62`; depth reaches DWARF generation through `LCC/Debug/Runtime.lean:153` and is checked at `LCC/Debug/Dwarfgen.lean:497`. `-g0` disables debug generation. |
| `-gdwarf-2`, `-gdwarf-3` | wired | GNU-only actions at `LCC/Driver/DebugInit.lean:58`; the version reaches Dwarf generation at `LCC/Debug/Runtime.lean:173`. Candidate assembly encoded `.2byte 0x2` and `.2byte 0x3`, respectively. |
| `-dprepro` | wired | Retains the preprocessed `.i` artifact at `LCC/Driver/Driver.lean:621`. |
| `-dparse`, `-dc` | wired | Emit `.parsed.c` and `.compcert.c` at `LCC/Driver/Pipeline.lean:397`. |
| `-dclight`, `-dcminor`, `-drtl`, `-dltl`, `-dmach` | wired | Destinations are selected at `LCC/Driver/CompilerTrace.lean:270`, rendered at `LCC/Driver/CompilerTrace.lean:309`, and written at `LCC/Driver/Pipeline.lean:573`. |
| `-dalloctrace` | wired | Runs traced allocation and writes `.alloctrace` at `LCC/Driver/Pipeline.lean:559`. |
| `-dasm` | wired | Retains generated assembly in non-`-S` plans at `LCC/Driver/Driver.lean:627` and enables assembly comments through `LCC/Driver/Pipeline.lean:147`. |
| `-dall` | wired except `-sdump` | Sets every `-d...` flag above at `LCC/Driver/Driver.lean:440`; it intentionally does not set `-sdump`, matching upstream. |
| `-sdump`, `-sdump-suffix ARG`, `-sdump-folder DIR` | silent no-op on x86 | See CAP-4. |

Candidate `-dall -S unit.c -o final.s` produced nonempty `unit.i`,
`unit.parsed.c`, `unit.compcert.c`, `unit.light.c`, `unit.cm`, RTL dumps 0
through 8, `unit.alloctrace`, `unit.ltl`, `unit.mach`, and `final.s`, with no
stderr output.  This directly exercises every non-JSON dump family.

### Interpreter

| Accepted switches | Status | Executable destination |
|---|---|---|
| `-interp` | wired with explicit required bounds | Selects the interpret plan at `LCC/Driver/Driver.lean:646`; executes at `LCC/Driver/Pipeline.lean:605`. |
| `-interp-fuel N`, `-interp-string-limit N` | wired | Positive-value validation is at `LCC/Driver/Driver.lean:710`; values become runtime limits at `LCC/Driver/Pipeline.lean:606`. |
| `-quiet`, `-trace` | wired | Select trace 0 or 2 at `LCC/Driver/Driver.lean:462`; runtime presentation levels are implemented at `LCC/Driver/InterpRuntime.lean:279`. |
| `-random`, `-all` | wired | Map to executable exploration modes at `LCC/Driver/Pipeline.lean:616`. |
| `-main NAME` | wired | Sets the Csyntax program's main atom at `LCC/Cfrontend/C2C.lean:2175`; rejected without `-interp` at `LCC/Driver/Driver.lean:708`. |

### Diagnostics

| Accepted switches | Status | Executable destination |
|---|---|---|
| `-Wall`, `-w`, `-Werror`, `-Wfatal-errors` | wired | Mutate warning/error classification at `LCC/Cparser/Diagnostics.lean:296` and `LCC/Cparser/Diagnostics.lean:304`; fatal/max-error behavior is enforced at `LCC/Cparser/Diagnostics.lean:358`. |
| `-WNAME`, `-Wno-NAME`, `-Werror=NAME`, `-Wno-error=NAME` | wired | Warning lookup and state changes are at `LCC/Cparser/Diagnostics.lean:504`. Unknown positive warnings report `Unknown warning option`; unknown `-Wno-*` is intentionally silent for upstream parity. |
| `-fdiagnostics-show-option`, `-fno-diagnostics-show-option` | wired | Controls rendered warning keys at `LCC/Cparser/Diagnostics.lean:308`. |
| `-fmax-errors=N` | wired and validated | Driver validates the entire numeric suffix at `LCC/Driver/Driver.lean:190`; malformed values fail. Negative/zero means unlimited, matching the current contract. Regression cases are `tests/driver-cli.sh:66`. |
| `-fdiagnostics-format=ccomp`, `-fdiagnostics-format=msvc`, `-fdiagnostics-format=vi` | wired and exact | Exact accepted values are parsed at `LCC/Driver/Driver.lean:199`; location rendering is at `LCC/Cparser/Diagnostics.lean:187`. Trailing junk and unknown values fail (`tests/driver-cli.sh:67`). |
| `-fdiagnostics-color`, `-fno-diagnostics-color` | silent no-op | See CAP-2. |

The malformed diagnostic-value cases that motivated the DriverOptions work are
not silently accepted in this candidate: `-fmax-errors=not-a-number`,
`-fdiagnostics-format=bogus`, and `-fdiagnostics-format=ccompjunk` all have
explicit regression expectations in `tests/driver-cli.sh:66`.

### Assembler and linker forwarding

| Accepted switches | Status | Executable destination |
|---|---|---|
| `-Wa,OPT`, `-Xassembler OPT` | wired pass-through | Recorded at `LCC/Driver/Assembler.lean:42`, ordered into the configured assembler command at `LCC/Driver/Assembler.lean:52`, and executed at `LCC/Driver/Assembler.lean:65`. |
| `-lLIB`, `-LDIR`, `-nostartfiles`, `-nodefaultlibs`, `-nostdlib`, `-pie`, `-no-pie`, `-shared`, `-s`, `-static`, `-T FILE`, `-Xlinker OPT`, `-Wl,OPT`, `-WUl,OPT,...`, `-u SYMBOL` | wired pass-through | Deferred in command-line order at `LCC/Driver/Linker.lean:26`, merged with generated object artifacts at `LCC/Driver/Driver.lean:727`, and executed at `LCC/Driver/Linker.lean:75`. |

`tests/driver-cli.sh:141` uses wrapper tools to assert cpp/assembler forwarding
and exact mixed source/object/linker argument order.  No silently dropped GNU
preprocessor, assembler, or linker option was found in this trace.

## Runtime stub and TODO review

No TODO/stub was found that silently changes ordinary ISO C execution on the
fixed x86-64 Linux path.  The relevant markers are:

- `LCC/X86/AsmToJSON.lean:32` is the real user-visible stub; it affects only
  `-sdump*`, documented in CAP-4.
- `LCC/X86/Asmexpand.lean:224` says `TODO: movsq?`, but the implementation emits
  `movsl` plus `movsw`/`movsb` remainder copies.  This is a performance choice,
  not a missing memcpy semantic case.
- `LCC/X86/Asmexpand.lean:160` rejects malformed/unexpected backend builtin
  argument shapes.  The corresponding upstream code asserts false at
  `../x86/Asmexpand.ml:125`; it is an internal verified-pipeline invariant, not
  an accepted normal-C feature stub.
- `LCC/Debug/Dwarfgen.lean:486` explicitly fails on an unexpected variable
  location expression.  Upstream also asserts false for that shape at
  `../debug/Dwarfgen.ml:380`.  Supported optimized x86 locations are covered by
  `tests/debug-info-smoke.sh:89`; Wave 134's candidate2 receipt additionally
  exercised nested scopes and GDB-visible locals.  This audit found no normal-C
  repro reaching the failure.
- `LCC/X86/TargetPrinter.lean:327` has unsupported Win64 debug/AIS section
  renderings.  Win64 is rejected by the target gate and GNU x86 uses inline
  DWARF strings through `LCC/Debug/Runtime.lean:180`, so these are outside the
  fixed target.
- C2C's explicit rejections for long double, structure passing, packed
  structures, variadics, old-style calls, unstructured switches, and inline asm
  are option-controlled CompCert language boundaries, not silent stubs.  The
  initializer “unsupported reinitialization” errors in
  `LCC/Cparser/Elab.lean:2043` also match upstream's explicit limitation at
  `../cparser/Elab.ml:1587`.

## Validation performed

- Read-only whole-tree consumer search for every `Clflags` field set by accepted
  Linux actions.
- Source comparison against upstream `driver/Driver.ml`, `driver/Clflags.ml`,
  `cparser/Diagnostics.ml`, `x86/Asmexpand.ml`, `x86/AsmToJSON.ml`,
  `powerpc/TargetPrinter.ml`, and `debug/Dwarfgen.ml`.
- Candidate CLI probes for help coverage, pseudo-TTY diagnostics, custom
  `pic_supported=false`, normalized x86 no-op assembly, `-timings`, all dump
  families, all interpreter modes, missing interpreter bounds, and every GNU
  debug-level/version spelling.
- The original audit ran no Lake command, in accordance with the then-frozen
  candidate.  The later resolution build and CLI test are recorded in the
  resolution receipt above.

## Remaining capability gaps

1. Implement diagnostics color state/rendering or reject/document the switches
   as unavailable instead of advertising an effective toggle.
2. The inherited x86 `-sdump*` serializer remains unavailable.  Help now marks
   this explicitly; implementing a serializer remains outside this task.
3. If release builds enable `Version.buildnr`, wire `dumpMnemonics` as an
   immediate action before exposing `-dump-mnemonics`.

These are engineering capability findings only.  The successful focused probes
do not establish production readiness, whole-corpus correctness, performance,
installation integrity, or semantic guarantees for unverified driver/frontend/
printer glue.
