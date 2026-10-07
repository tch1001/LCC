# Wave 133 — Integration receipt

Date: 2026-10-07 (Asia/Singapore)

## Workers and checkpoints

The requested 25 GPT-5.6 Sol workers were used: 20 managed workers with the
explicit `gpt-5.6-sol` override, plus five concurrent standalone
`codex exec --model gpt-5.6-sol` audit/validation workers. The managed cap was
20. All workers finished and are closed; none was launched as Astra.

Starting checkpoint: `8f4e0b3`. Focused APIs were saved in `c1d0bdc`;
the first complete integration was saved in `f402dcc`. A final recovery
checkpoint adds the stronger debug/interpreter tests and corrections below.

## Integrated changes

- Executable interpreter: explicitly bounded First/Random/All modes, ordered
  output and early-stop undefined-state handling, real `printf` capture for
  C2C's builtin-expression form, generated-main handling, and typed exit codes.
  First/Random termination exits the plan; successful All exploration continues
  to later input files. Both cases have CLI regressions.
- Backend timing: single-run IO pass composition, CPU-time summaries with
  `-timings`, and flushed diagnostics with `LCC_PROFILE_PASSES=1`. Allocation
  typing, oracle and verified checker are timed separately, without replay.
- GNU debug runtime: Cleanup removal replay, builtin typedef dependencies,
  retained collector through debug-aware expansion, concrete generator config,
  actual first-use file numbers, shared collector/generator IDs and shared
  assembly/DWARF fresh labels. Stronger tests require function, parameter and
  local-variable DIEs and assembly acceptance.
- Diagnostics/printers/export: failure-only exact parser spans, per-global
  Clight string literals, escaped C attributes, corrected Coq integers/pointer
  offsets/symbolic initializers, response/config edge cases, and immediate
  clightgen help/version exits.
- Driver safety: incompatible target configurations are rejected, ordinary lcc
  errors return 2, and command-line diagnostics are emitted/checked before
  deferred actions. This build is x86-64 little-endian Linux, standard ABI.
- Explicit library APIs now expose immutable attribute registration, reserved
  register filtering, and optional allocation trace/configuration. Their
  remaining parser/driver wiring is not claimed complete.
- Six C regressions extend the corpus from 66 to 72 cases.

## Final validation

`lake build LCC lcc clightgen` and explicit changed-module builds pass:
**2,133 jobs**. The root imports all three new modules. Final strict checks
pass for the changed integration, debug-counter and printer adapters.
Existing unrelated linter warnings still appear during aggregate builds.

The final executable passes all seven shell suites:

```text
bash tests/interpreter-cli.sh
bash tests/debug-info-smoke.sh
bash tests/export-smoke.sh
bash tests/driver-cli.sh
bash tests/pipeline-smoke.sh
bash tests/harness-selftest.sh
bash tests/timings-smoke.sh
```

Export smoke performs actual Rocq/Coq 9.1.1 typechecking, not only textual
inspection. Timing smoke checks that normal/timed/profiled assembly agrees
after removing only the command-line banner. The backend self-test compiles,
links, and runs its result with exit status 42.

Fresh axiom checks report exactly `[propext, Classical.choice, Quot.sound]`
for the three principal preservation theorems,
`CompilerTrace.transf_c_program_outcome`, and the default allocator-trace
result theorem. No custom proof assumptions were added.

Final binaries:

```text
lcc        9088c7238ba7cbf00e492643348aa3ff297495d6b7af20ced8f33909846972b3
clightgen  d85681d851fb60079d00ed6b4928c269ea0544c491d1b749e0ca763df50bd476
```

Logs and supplementary probes are under `/tmp/lcc-wave133/`, including
`receipt-build.log`, `final-axioms.log`, `strict-integration.log`,
`*-final.log`, and the profiling logs.

## Differential corpus and artifact boundary

The complete 72-case matrix below used the first integrated executable:

```text
lcc 727f20dc13c9e091b7e2465e2f89c8b8b6da57bb9bc29da39d1bcb83b433d8d5
```

It ran with `TIMEOUT=180` and the harness's default runtime limit, in
disjoint groups 01–24, 25–47, and 48–72. There are exactly 72 distinct rows.
The final changes after this matrix are the debug-counter handoffs,
successful-All multi-input continuation, stronger tests, and documentation.
Those changed behaviors were revalidated against the final binary by the
focused suites; the entire matrix was not rerun after those fixes.

**71 cases match both stdout and exit status. Case 48_vm times out in both
assembly and compile/link at 180 seconds.** The final shard exits nonzero;
the corpus is not completely green. Assembly results: 38 byte-identical,
29 further differences classified as whitespace/register/order, four
additional textual differences (49, 52, 59, 64), and one timeout. Classifiers
are diagnostic aids, not semantic proofs; all four textual-difference cases
have matching observed behavior.

```text
01_return42                identical   identical   ok exit=42             
02_arith                   identical   identical   ok exit=30             
03_if_while                identical   identical   ok exit=83             
04_for_break_continue      identical   identical   ok exit=100            
05_switch                  identical   identical   ok exit=83             
06_goto                    identical   identical   ok exit=85             
07_args                    identical   identical   ok exit=82             
08_recursion               identical   identical   ok exit=85             
09_arrays                  identical   identical   ok exit=90             
10_pointers                identical   identical   ok exit=26             
11_struct_value            identical   identical   ok exit=12             
12_struct_ptr              identical   identical   ok exit=42             
13_globals_init            identical   identical   ok exit=68             
14_strings_write           DIFF(12)    ordering    ok exit=0              
15_printf                  DIFF(32)    ordering    ok exit=0              
16_longlong                identical   identical   ok exit=34             
17_unsigned                identical   identical   ok exit=84             
18_float                   identical   identical   ok exit=99             
19_bitfields               identical   identical   ok exit=0              
20_sizeof_casts            identical   identical   ok exit=12             
21_compound_literal        identical   identical   ok exit=7              
22_varargs                 identical   identical   ok exit=63             
23_static_extern           identical   identical   ok exit=52             
24_const_typedef_enum      identical   identical   ok exit=32             
25_sieve                   identical   identical   ok exit=46             
26_bubblesort              identical   identical   ok exit=22             
27_strreverse              identical   identical   ok exit=106            
28_queens                  identical   identical   ok exit=92             
29_nested_struct_union     identical   identical   ok exit=7              
30_string_ops              identical   identical   ok exit=20             
31_func_ptr_table          identical   identical   ok exit=35             
32_shift_promote           identical   identical   ok exit=71             
33_array2d                 identical   identical   ok exit=20             
34_ternary_comma           identical   identical   ok exit=72             
35_logic_shortcircuit      identical   identical   ok exit=36             
36_aes                     DIFF(32)    ordering    ok exit=44             
37_binarytrees             DIFF(20)    ordering    ok exit=41             
38_fannkuch                DIFF(12)    ordering    ok exit=30             
39_fft                     DIFF(20)    ordering    ok exit=59             
40_mandelbrot              DIFF(24)    ordering    ok exit=64             
41_nbody                   DIFF(12)    ordering    ok exit=0              
42_nsieve                  identical   identical   ok exit=168            
43_nsievebits              DIFF(12)    ordering    ok exit=77             
44_sorts                   DIFF(28)    ordering    ok exit=16             
45_sha1                    DIFF(36)    ordering    ok exit=71             
46_sha256                  DIFF(32)    ordering    ok exit=19             
47_spectralnorm            identical   identical   ok exit=208            
48_vm                      LCC-TIMEOUT -           LCC-TIMEOUT            lcc did not finish within 180s
49_hashtable               DIFF(50)    DIFF(50)    ok exit=77             asm differs
50_qsort_callback          DIFF(220)   ordering    ok exit=102            
51_miniprintf              DIFF(104)   ordering    ok exit=71             
52_strlib                  DIFF(184)   DIFF(184)   ok exit=84             asm differs
53_matrix                  DIFF(40)    ordering    ok exit=248            
54_unions_bits             DIFF(72)    ordering    ok exit=10             
55_longlong                DIFF(44)    ordering    ok exit=86             
56_overflow                DIFF(92)    ordering    ok exit=79             
57_floatconv               DIFF(158)   ordering    ok exit=58             
58_switch                  DIFF(116)   ordering    ok exit=85             
59_statemachine            DIFF(120)   DIFF(120)   ok exit=43             asm differs
60_recursion               DIFF(80)    ordering    ok exit=13             
61_storage                 DIFF(116)   ordering    ok exit=85             
62_initializers            DIFF(116)   ordering    ok exit=39             
63_bool_inline             DIFF(112)   ordering    ok exit=43             
64_knr                     DIFF(58)    DIFF(58)    ok exit=74             asm differs
65_macros                  DIFF(166)   ordering    ok exit=111            
66_layout_bounds           identical   identical   ok exit=0              
67_builtin_ops             DIFF(12)    ordering    ok exit=0              
68_memcpy_aligned          identical   identical   ok exit=0              
69_side_effect_lvalues     DIFF(24)    ordering    ok exit=0              
70_tailcalls               DIFF(12)    ordering    ok exit=0              
71_pointer_qualifiers      DIFF(12)    ordering    ok exit=0              
72_c11_alignas             identical   identical   ok exit=0              
```

## VM diagnosis and next step

Fresh profiling reaches register allocation after the preceding optimization
passes complete quickly. For atom `$61`, allocation and validation finish.
For atom `$71`, typing finishes, but the allocation oracle never reaches its
end event before the 90-second detailed profiling limit. The earlier whole-pass
probe and full corpus independently hit 180-second limits.

A fresh frontend atom-table lookup identifies `$71` as **main**. This is the
post-inlining allocator input. Its verified allocation checker has not yet
started, so the current evidence does not identify the checker as the cause.
The static heap/interval-set audit contains useful candidates, not proof of
the measured bottleneck.

Next: profile inside this oracle's splitting, XTL conversion/liveness,
interference graph construction/coloring, and spill rounds. Keep the existing
verified checker, failure behavior and timeout harness intact.

## Remaining limits

- `-trace` level 2 is explicitly rejected; full state rendering is not ported.
  Execution fuel is explicit and exhaustion fails with status 1. Bounded
  C-string read failures currently use the existing stuck/status-126 path.
- `-dalloctrace` has a library API but no executable destination wiring;
  trace construction currently replays allocation only when requested.
  Pragma-derived reserved-register and custom-attribute state wiring remains.
- GNU debug coverage is materially stronger but not complete debugger parity.
  Source-copy comments, broader scope/location coverage and Diab epilogue
  state remain unfinished. Only the matching Linux target is enabled.
- Malformed diagnostic-option handling, lcc immediate help/version behavior,
  frontend/whole-plan timing parity and width-sensitive printer formatting
  still need work.
- Core semantic preservation ends at pre-expansion Asm, not the entire IO
  executable, lexer/elaboration, debug emitter, host assembler or linker.
  This continuation is not a claim that the whole runtime port is complete.

