# Wave 132 — integrated validation receipt

Date: 2026-10-06. Source checkpoint: `eabca7d` (subsequent edits are documentation).

## Build and trust

- `lake build LCC lcc clightgen`: passed, 2,119 jobs.
- Strict elaboration: LCCMain, FrontendHook, Pipeline, Parse, and the workers'
  individually recorded strict checks passed. Existing unrelated linter and
  deprecated-tactic warnings remain in the aggregate build.
- All three compiler preservation theorem axiom lists remain exactly
  `[propext, Classical.choice, Quot.sound]`.
- The inlining `posAdd` compiler simplification is kernel-proved and preserves
  the existing proof-visible definition.
- `git diff --check` passed; no partial/unsafe definitions or custom axioms
  were introduced.

Executable SHA-256 values used by the corpus:

```text
81a81df255ee7ee804c30127fae4094d295ccf542352e8f69b5061aa167fb889  lcc
c52bb3c39f11602e3cb6f2b63e8d54ee0859abbdb2cf52a9dfb4db1902f670a4  clightgen
```

## Runtime checks

- `bash tests/driver-cli.sh`: passed, including response files, config errors,
  configured include paths, and command-line overrides.
- `bash tests/pipeline-smoke.sh`: passed, including all typed dumps, output
  receipts after a write failure, stale assembly removal, exit 42, and debug
  assembly accepted by the host assembler.
- `bash tests/harness-selftest.sh`: passed; equal timeouts/signals cannot count
  as matching behavior, and legitimate high exit statuses remain valid.
- `lcc --backend-selftest`: passed, generated executable returned 42.
- Clightgen runtime cases passed as recorded in
  `Wave132-ClightgenRuntime.md`. Its Coq output envelope was checked; this
  receipt does not claim Rocq typechecking of all generated exports.

## Differential corpus

The current native executable and `/home/degen2/lcc/ccomp` compiled all
66 selected sources in three disjoint shards (01–22, 23–44, 45–66), using
`TIMEOUT=180`, the default 120-second runtime limit, and per-source flags.

**65 cases match both exit status and stdout. Case 48_vm times out during
both assembly and compile/link invocations at 180 seconds.** The first two
shards exit 0; the last exits 1. No wrong-output result or runtime signal was
observed in the other 65 cases. In particular, `66_layout_bounds` has
byte-identical assembly and validates CompCert packed layout, adjacent and
zero-width bitfields, flexible-array size, and a 300-element local initializer.

Assembly: 36 byte-identical, 25 further cases accepted by the harness's
whitespace/register/order classifier, four additional textual differences
(49, 52, 59, 64), and the VM timeout. Those classifiers are diagnostic aids,
not semantic proofs.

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
```

## Remaining work and exact next step

1. Isolate the expensive compiler pass for `tests/c/48_vm.c` with explicit
   per-pass timing. The proved identifier-addition optimization fixes a
   concrete stack/performance defect, but does not close this compile-time
   frontier. Host perf sampling and process attachment were unavailable
   (perf_event_paranoid=4 / ptrace denied); no host security settings changed.
2. Complete the source-shaped `-interp` executable boundary; the library
   interpreter APIs exist, but Pipeline still rejects the option.
3. Thread Cleanup removal events out of Elab and consume the retained C2C
   debug collector in the final assembly/DWARF path.
4. Adopt the opt-in located-token API in parser diagnostics, and close the
   remaining allocation-trace / printer-formatting parity boundaries.

The entire CompCert port is still in progress; this is a verified continuation
checkpoint, not a claim of complete OCaml/runtime parity.
