# Corpus 2 — larger, CompCert-`test/c`-style programs

Historical report. The fresh Wave 132 run now includes 66 programs: 65 match
CompCert behavior, while `48_vm` times out at 180 seconds for both assembly
and compile/link. Its stricter harness reports that as failure. See
`Wave132-Corpus.md`; the older status and timings below describe their original
run and do not certify the current executable.

Status: **GREEN for behaviour, RED for compile time.**  `tests/c/` grows from
35 to **65** programs; the 30 new ones (`36_aes` … `65_macros`, 32–178 lines
each, 3 650 lines in total) are written in the spirit of CompCert's own
`test/c` benchmark set — AES, binary trees with `malloc`/`free`, fannkuch,
an FFT, Mandelbrot, n-body, nsieve and nsieve-bits, quicksort/heapsort,
SHA-1 and SHA-256, spectral norm, a bytecode VM, hash tables and linked
lists over function pointers, `qsort` with callbacks, a `va_list` mini
`printf`, a hand-written string library, matrices and struct arrays, unions
and bit twiddling, 64-bit arithmetic, wrap-around, float conversions,
`switch` in every shape (including Duff's device), `goto` state machines,
Ackermann/Takeuchi/Hanoi recursion, storage classes, designated
initializers and compound literals, `_Bool`/`inline`/`volatile`/`sizeof`,
K&R declarations, and a preprocessor-heavy translation unit.

**Every one of the 30 programs produces the same exit status and the same
stdout under `lcc` as under `ccomp` (CompCert 3.17).**  No wrong code was
found.  What the larger programs *did* expose is a compile-**time** blow-up
in the Lean port (memory stays at 33–40 MB throughout): `lcc` is 8×–350×
slower than `ccomp`, and the cost is **super-quadratic in the size of a
single function body**, which makes several of the programs take tens of
seconds and made one of them exceed 900 s until it was restructured.
Section 3 localises it.  Four transcription bugs in the front-end glue,
found by comparing `-dparse`/`-dc` dumps rather than assembly, are fixed
(section 4); one of them turns out to be most of the "stack slot"
divergence `docs/progress/Frontend-e2e.md` §5(b) blamed on Coq's
`Mergesort`.

Companion to `docs/progress/Frontend-e2e.md`, which describes the 35-program
corpus and the front-end wiring this builds on.

## 1. The corpus

`tests/c/36…65`.  Each program is self-contained (no input files, no
`libm` — `ccomp` does not link `-lm`, so `39_fft` carries its own
`sin`/`cos` and `41_nbody`/`47_spectralnorm` use `__builtin_sqrt`), prints
a deterministic transcript with `printf`, and returns a value derived from
what it computed.  Every one was cross-checked against `gcc -O0` before
being added, and the cryptographic ones against published test vectors
(FIPS-197 for AES, the three standard SHA-1/SHA-256 vectors, the
benchmarksgame reference energies for `41_nbody`).

| # | program | lines | what it exercises |
|---|---|---|---|
| 36 | `36_aes.c` | 143 | AES-128 key schedule + ECB, 256-byte `const` table, `unsigned char` arithmetic |
| 37 | `37_binarytrees.c` | 98 | `malloc`/`free`, self-referential structs, 1.3 M allocations |
| 38 | `38_fannkuch.c` | 67 | permutation generation, in-place reversal, tight `int` loops |
| 39 | `39_fft.c` | 135 | radix-2 FFT on `double`, own `sin`/`cos` with range reduction |
| 40 | `40_mandelbrot.c` | 54 | `double` escape loop, bit packing, FNV hash of the bitmap |
| 41 | `41_nbody.c` | 123 | array of structs of `double`, `__builtin_sqrt`, 200 000 steps |
| 42 | `42_nsieve.c` | 32 | 80 000-byte sieve, strided inner loop |
| 43 | `43_nsievebits.c` | 41 | bit-array sieve, `unsigned long` shifts, `sizeof` in a macro |
| 44 | `44_sorts.c` | 113 | quicksort (explicit stack), heapsort, insertion sort, 4 000 ints |
| 45 | `45_sha1.c` | 127 | SHA-1, 32-bit rotates, `unsigned long long` length |
| 46 | `46_sha256.c` | 128 | SHA-256, 64-entry `const unsigned` table, 256 KB of input |
| 47 | `47_spectralnorm.c` | 59 | power iteration, `double` division, function pointer over kernels |
| 48 | `48_vm.c` | 178 | bytecode VM, 30-case dense `switch` dispatch loop, `enum` opcodes |
| 49 | `49_hashtable.c` | 159 | hash table + linked list parameterised by function pointers |
| 50 | `50_qsort_callback.c` | 87 | libc `qsort`/`bsearch` with four `void *` comparison callbacks |
| 51 | `51_miniprintf.c` | 142 | `va_list` passed to a helper, `va_copy`, a mini `printf` |
| 52 | `52_strlib.c` | 172 | `strlen`/`strcpy`/`strcmp`/`strstr`/`memmove`/… reimplemented |
| 53 | `53_matrix.c` | 110 | 2-D arrays, `int (*)[N]` row pointers, arrays of structs, struct passing |
| 54 | `54_unions_bits.c` | 103 | union type punning, bit-fields, popcount/clz/parity/bit reversal |
| 55 | `55_longlong.c` | 89 | 64-bit `/ % * << >>` and every conversion (`__compcert_i64_*`) |
| 56 | `56_overflow.c` | 63 | wrap-around at every width, integer promotion, signed/unsigned mixing |
| 57 | `57_floatconv.c` | 91 | `int`/`unsigned`/`long long` ↔ `float`/`double`, rounding, `%f %e %g` |
| 58 | `58_switch.c` | 179 | dense + sparse `switch`, fall-through, nested, on `enum`/`long long`, Duff's device |
| 59 | `59_statemachine.c` | 145 | `goto`-based tokenizer and RLE decoder, table-driven machine |
| 60 | `60_recursion.c` | 115 | Ackermann, Takeuchi, McCarthy 91, Hanoi, 8! permutations, `deep(50000)` |
| 61 | `61_storage.c` | 94 | file/block statics, tentative definitions, `const` arrays, `volatile`, `register` |
| 62 | `62_initializers.c` | 111 | designated initializers, compound literals, typedef chains, `enum` |
| 63 | `63_bool_inline.c` | 94 | `_Bool` casts, `inline` (incl. an iso inline definition), `volatile`, `sizeof`/`__alignof__` of 10 composites |
| 64 | `64_knr.c` | 91 | K&R function definitions and unprototyped calls |
| 65 | `65_macros.c` | 145 | X-macros, `#`/`##`, variadic macros, `#if`, deeply nested expansions |

Three of them need a language-support option, given on the `// FLAGS:`
first line that `tests/run.sh` already understood:
`53_matrix` and `62_initializers` need `-fstruct-passing`, `58_switch`
needs `-funstructured-switch` (Duff's device).

## 2. Results

`tests/run.sh` compiles each program with both compilers in its own
directory under the same name and the same arguments, links both against
`/home/degen2/lcc/runtime` and compares exit status and stdout.  The
timings below are wall-clock seconds for `<compiler> -S u.c -o u.s` on a
32-core machine that was under heavy load from concurrent `lake` builds
throughout; the *ratio* is stable across reruns even though the absolute
numbers are not.

| test | ccomp (s) | lcc (s) | ratio | asm class | run |
|---|---|---|---|---|---|
| 36_aes | 0.21 | 18.5 | 88× | regs + slots | ok exit=44 |
| 37_binarytrees | 0.11 | 1.9 | 17× | ordering | ok exit=41 |
| 38_fannkuch | 0.08 | 2.1 | 27× | ordering | ok exit=30 |
| 39_fft | 0.34 | 17.6 | 52× | ordering | ok exit=59 |
| 40_mandelbrot | 0.06 | 2.7 | 45× | ordering | ok exit=64 |
| 41_nbody | 0.15 | 13.0 | 86× | ordering | ok exit=0 |
| 42_nsieve | 0.11 | 0.9 | 8× | registers | ok exit=168 |
| 43_nsievebits | 0.09 | 1.0 | 11× | ordering | ok exit=77 |
| 44_sorts | 0.18 | 37.4 | **208×** | ordering | ok exit=16 |
| 45_sha1 | 0.12 | 6.5 | 54× | ordering | ok exit=71 |
| 46_sha256 | 0.16 | 15.9 | 99× | ordering | ok exit=19 |
| 47_spectralnorm | 0.10 | 1.9 | 19× | registers | ok exit=208 |
| 48_vm (original shape) | 0.29 | **>900** | **>3100×** | — | **LCC-TIMEOUT** |
| 49_hashtable | 0.13 | 12.4 | 95× | regs + slots | ok exit=77 |
| 50_qsort_callback | 0.06 | 3.1 | 51× | ordering | ok exit=102 |
| 51_miniprintf | 0.09 | 10.4 | 115× | ordering | ok exit=71 |
| 52_strlib | 0.12 | 15.8 | 131× | regs + slots | ok exit=84 |
| 53_matrix | 0.19 | 40.3 | **212×** | ordering | ok exit=248 |
| 54_unions_bits | 0.10 | 7.9 | 79× | ordering | ok exit=10 |
| 55_longlong | 0.12 | 35.5 | **296×** | ordering | ok exit=86 |
| 56_overflow | 0.12 | 6.8 | 57× | ordering | ok exit=79 |
| 57_floatconv | 0.14 | 15.7 | 112× | regs + slots | ok exit=58 |
| 58_switch | 0.19 | 31.0 | **163×** | ordering | ok exit=85 |
| 59_statemachine | 0.17 | 6.8 | 40× | regs + slots | ok exit=43 |
| 60_recursion | 0.12 | 5.4 | 45× | ordering | ok exit=13 |
| 61_storage | 0.12 | 9.5 | 79× | ordering | ok exit=85 |
| 62_initializers | 0.12 | 12.8 | 107× | regs + slots | ok exit=39 |
| 63_bool_inline | 0.06 | 21.0 | **349×** | ordering | ok exit=43 |
| 64_knr | 0.09 | 2.5 | 27× | regs + slots | ok exit=74 |
| 65_macros | 0.13 | 6.4 | 50× | ordering | ok exit=111 |

**29 of 30 compiled and behaved identically to `ccomp`; the 30th
(`48_vm`) did not compile within 900 s in its original shape** and was
restructured (section 3.3).  No program produced wrong code, a crash, a
link failure or a diagnostic that `ccomp` does not also produce.

### Assembly

No new class of code divergence appeared.  Every residual `.s` difference
falls into one of the three classes `docs/progress/Frontend-e2e.md` §5
already documents; the `asm class` column above says which:

* **ordering** — the `.s` files agree after normalising register names and
  sorting the lines: register colouring plus the OCaml-`Hashtbl`-dependent
  order of the `__stringlit_N` globals.
* **regs + slots** — additionally needs the stack displacements
  `N(%rsp)` normalised: `Cminorgen.build_compilenv` sorts the local
  variables with Coq's `Mergesort.Sort`, whose permutation on equal keys
  differs from Lean's stable `List.mergeSort`
  (`docs/progress/Frontend-e2e.md` §5(b)).  Verified explicitly for all six
  of these tests: with `%…` → `%R` and `-?[0-9]+(%R)` → `D(%R)` and the
  lines sorted, five of them are **exactly equal** and `36_aes` differs
  only in *which* values got spilled — four extra 32-bit spills on the LCC
  side against five 64-bit spills on the `ccomp` side, i.e. still register
  allocation.

## 3. The compile-time blow-up

### 3.1 The measurement

`lcc` is **8×–350× slower than `ccomp`** on this corpus and the ratio grows
with the size of the program.  The cost is **not** in the number of
functions, the number of globals or the size of arrays; it is
super-quadratic in the number of statements of a **single function body**.
Generated micro-benchmark: `static int f(int i) { int s = 0; <K copies of
"s += c*(i^c); s ^= s >> 3;"> return s; }` plus a ten-iteration `main`.

| K (statements ×2) | ccomp | lcc | ratio | lcc peak RSS |
|---|---|---|---|---|
| 10 | 0.06 s | 2.4 s | 39× | 35 MB |
| 20 | 0.09 s | 6.4 s | 72× | 38 MB |
| 40 | 0.13 s | 37.7 s | 290× | 36 MB |
| 80 | — | 316.7 s | — | 34 MB |

10 → 80 is 8× the input for **134×** the time, i.e. ≈ *n*^2.4.  `ccomp` is
linear over the same range.  Memory is flat, so this is a time blow-up, not
a space blow-up (see 3.4 for the one case that looked like a space one).

Splitting the same work across functions removes it entirely: **four**
functions of 10 statements each — the same 40 statements in total — compile
in **3.6 s**, against **37.7 s** for one function of 40.

### 3.2 Which stage

The front end is not the problem.  Running
`lcc -dparse -dc -S` on the K = 40 case and watching when each dump file
appears:

```
parsed dump (Cprint, after Elab + the emulation passes)   at  1.36 s
compcert.c dump (PrintCsyntax, after C2C)                 at  1.36 s
process exit                                              at 40.47 s
```

So **97 % of the time is after `C2C`**, i.e. in
`Compiler.transf_c_program` and the assembly printer — the *verified*
back end plus `LCC/Backend/*`, not the glue this task owns.  It is not one
pass either; turning individual optimisations off moves the K = 40 figure
only a little:

| flag | K = 40 time |
|---|---|
| (none) | 39.1 s |
| `-fno-tailcalls` | 39.1 s |
| `-fno-const-prop` | 39.3 s |
| `-fno-cse` | 31.1 s |
| `-fno-redundancy` | 27.8 s |
| `-fno-inline` | 30.8 s |

A cost spread over every pass and growing super-linearly in the number of
CFG nodes per function is the signature of a `Positive`-arithmetic
landmine, which is what the task brief predicted.  **`Pos.ofNat` in
`LCC/Lib/Positive.lean` is still the unary `ofNat (n+2) = succ (ofNat
(n+1))`** (`docs/progress/Frontend-e2e.md` §3.2 records the same finding
for `C2C.convertFloat`); it is used in ~78 places.  In the front end the
two calls that scale with the input are `LCC/Cfrontend/Atoms.lean:54,76`
(`Pos.ofNat t.next_atom` on every `intern_string`, Θ(atoms²) overall), but
with a few hundred atoms that is milliseconds — consistent with the 1.36 s
front-end figure.  The back-end callers are the ones that matter and they
live in files this task must not edit.  **Another agent owns
`LCC/Lib/Positive.lean`; this is recorded here, not fixed.**

### 3.3 `48_vm`: the one test that did not compile

`48_vm.c` is a bytecode interpreter.  Two of its functions were large:
`main`, which wrote the whole test program out inline as ~100 consecutive
`n = emit(code, n, X);` statements, and `run`, whose dispatch `switch` had
30 cases.  `ccomp -S` takes **0.29 s**.  `lcc -S` **did not finish in
900 s** (>3100×) — and it still did not finish in 900 s after `main` alone
was split into `emit_sum`/`emit_fact`/`emit_checks`, which is a useful
datum: **one 30-case `switch` in one function is on its own past the point
where this compiler stops being usable.**

The file now splits `run` as well: the sixteen arithmetic and comparison
opcodes are dispatched by a second `switch` in a `binop(op, a, b)` helper,
and `run` keeps the stack/control-flow opcodes and one grouped case label
list that calls it.  Both halves are still dense switches over consecutive
`enum` values — the test still exercises jump-table generation, `enum`
opcodes, a `const int[]` initialised from enum constants and a bytecode
interpreter loop — and the transcript is byte-identical to the original's.
Re-inlining `binop` into `run` (and the three emitters into `main`) is the
reproducer for the timeout.

`tests/run.sh` now runs every compiler invocation and every test binary
under `timeout` (`TIMEOUT`, default 600 s; `RUNTIMEOUT`, default 120 s) and
reports `LCC-TIMEOUT`, so one pathological file can no longer wedge the
whole suite.

### 3.4 A false alarm worth recording

The first run of this corpus showed `lcc` stuck at **3.18 GB RSS with both
threads in `futex_wait` and no CPU progress for minutes**, on inputs that
now compile in 2 s and 36 MB.  It reproduced on two different files and
then stopped reproducing.  The machine at that moment had 0 B free of
62 GB (a concurrent `lake` build of `LCC/Backend/ValueDomain.lean` was
holding 8.7 GB) and a load average of 61.  It is an artefact of extreme
memory pressure, not an `lcc` bug: under normal conditions peak RSS across
the whole corpus is 33–40 MB.  Recorded because the symptom (a compiler
that appears to hang rather than to be slow) is misleading.

## 4. Bugs found and fixed

Nothing in this corpus produced wrong code, so the bugs below were all
found by a second differential channel: running `lcc -dparse -dc` and
`ccomp -dparse -dc` on every program and comparing the two dumps as token
streams (whitespace collapsed, since LCC's printers put one declaration per
line where OCaml's `Format` wraps).  That comparison is worth keeping: it
sees the elaborated AST directly instead of through the register allocator.

### 4.1 `Unblock` hoisted block-local declarations in the wrong order

**Symptom.**  `45_sha1`'s `-dparse` dump declared the function's locals as
`… int i; u32 k; u32 g; u32 tmp; u32 t;` where `ccomp` produced
`… int i; u32 t; u32 k; u32 g; u32 tmp;` — source order.  `t` is declared
inside the second `for` body, `k`/`g`/`tmp` inside the third.

**Stage.**  `LCC/Cparser/Unblock.lean`, the block-flattening pass, i.e.
strictly before `C2C`.  Localised by diffing `-dparse` output; the
`-dclight`/`-dcminor` route was not needed.

**Root cause.**  `cparser/Unblock.ml` accumulates hoisted declarations by
*prepending* to a `local_variables` ref and never reverses the list:

```ocaml
let process_decl loc env ctx (sto, id, ty, optinit) k =
  local_variables := (sto, id, ty', None) :: !local_variables; …
…
  { f with fd_locals = f.fd_locals @ decls; … }      (* not List.rev decls *)
```

That only produces source order because **OCaml evaluates function and
constructor arguments right to left**, so `unblock_block` visits the *tail*
of a block before its head:

```ocaml
  | s :: sl ->
      sseq s.sloc (unblock_stmt env ctx ploc s)      (* evaluated second *)
                  (unblock_block env ctx s.sloc sl)  (* evaluated FIRST   *)
```

The Lean port bound `head` before `tail` in that case (the `Sdecl` case
already had it right), and likewise ran the sub-statements of `Sseq`,
`Sif`, `Swhile`, `Sdowhile`, `Sfor`, `Sswitch` and `Sasm` in source order
where OCaml runs them right to left.  Since the only effects of the pass
are pushing onto `local_variables`/`global_variables` and allocating
`__compound` identifiers, the *order* of those effects is the whole
observable difference.

**Fix.**  `LCC/Cparser/Unblock.lean`: reorder the monadic binds in
`unblockBlockFuel`'s non-declaration case (tail before head) and in
`Sseq` (s2, s1), `Sif` (else, then, condition), `Swhile` (body, condition),
`Sdowhile` (condition, body), `Sfor` (body, next, condition, init),
`Sswitch` (body, scrutinee) and `Sasm` (inputs, outputs); in
`expandInnerFuel`, `EConditional` becomes (else, then, condition) and
`ECall` becomes (arguments, then callee, with the pending-initializer lists
combined the other way round).  The values computed are unchanged; only the
order of the state updates moves.

**Consequence beyond the dumps.**  `Cminorgen.build_compilenv` assigns
stack slots in the order of `fn_vars`, so this ordering *is* the stack
layout.  `docs/progress/Frontend-e2e.md` §5(b) attributed the residual
difference in `11_struct_value` and `12_struct_ptr` to Coq's
`Mergesort.Sort` versus Lean's `List.mergeSort` on equal keys.  With this
fix **`12_struct_ptr` becomes byte-identical to `ccomp`** and
`11_struct_value` drops to a pure register-colouring difference, so at
least most of that divergence was this bug, not the mergesort.

### 4.2 `Cutil.argument_conversion` discarded typedefs

**Symptom.**  In `50_qsort_callback`'s `-dparse` dump, `ccomp` prints
`extern void qsort(void *__base, size_t __nmemb, size_t __size,
__compar_fn_t __compar);` and emits the two `typedef` declarations; `lcc`
printed the fully expanded `unsigned long` / `int (*)(void const *, void
const *)` and emitted no typedefs at all (they had become unused).

**Stage.**  `LCC/Cparser/Cutil.lean`, called from `Elab` when elaborating
function parameters.

**Root cause.**  `cparser/Cutil.ml:961`

```ocaml
let argument_conversion env t =
  match unroll env t with
  | TArray(ty, _, attr) -> TPtr(ty, attr)
  | TFun _ as ty -> TPtr(ty, [])
  | _ -> t (* preserve typedefs *)
```

returns the **original** `t` in the default case; the Lean port returned
the unrolled type (`| u => u`), so every parameter whose type was a
typedef name lost the name.

**Fix.**  `LCC/Cparser/Cutil.lean:605` — default case returns `t`.  Types
are structurally identical after unrolling, so no generated code changes;
diagnostics and the dumps now name the typedef as CompCert does.

### 4.3 `PrintCsyntax` emitted no forward declarations for variables

**Symptom.**  `ccomp -dc` starts a translation unit with
`static signed char const __stringlit_1[22]; static unsigned char
flags[80000]; static int nsieve(int); extern int main(void); …`; `lcc -dc`
emitted only the function declarations, and every one of them as `extern`.

**Stage.**  `LCC/Cfrontend/PrintCsyntax.lean` and its wiring in
`LCC/Driver/Pipeline.lean`.

**Root cause.**  Two things.  `printGlobdecl` matched `.Gvar _ => ""`,
where `cfrontend/PrintCsyntax.ml:521` dispatches `Gvar` to
`print_globvardecl`.  And the `-dc` writer called
`PrintCsyntax.print_program`, which fills the `PrintConfig` record with its
*defaults* — `atom_is_static := fun _ => false` and
`atom_literal := fun _ => .No_literal`.  Those are the same two `C2C`
oracles `docs/progress/Frontend-e2e.md` §2 had to wire into
`PrintAsmaux.Config`; the dump printer had been left on the defaults, so
every `static` printed as `extern` and every string literal printed as a
list of integers (`{80, 114, 105, …}`) instead of `"Primes up to %8d %8d\012"`.

**Fix.**  `PrintCsyntax.printGlobdecl` gains the `.Gvar` case
(`const`-prefixed when `gvar_readonly`, `static`/`extern` from
`atom_is_static`); `Pipeline.writeDumps` now takes the `C2C.AtomTable` and
builds a full `PrintCsyntax.PrintConfig` from
`C2C.atom_is_static` and `C2C.atom_literal` — mapping `Wide_string_literal`
to `No_literal`, because OCaml tests `= C2C.String_literal`.

### 4.4 `Cprint`: `( *`, and three missing trailing commas

Three one-token transcription differences in `LCC/Cparser/Cprint.lean`:

* `cparser/Cprint.ml:143` is `fprintf pp " (*%a%t)"`; the Lean port wrote
  `" ( *"`, so `typedef void (*kernel)(…)` came out as
  `typedef void ( * kernel)(…)`.
* `cparser/Cprint.ml:355,359` print `"%a,@ "` for **every** element of an
  array or struct initializer, including the last, so OCaml emits
  `{1, 2, 3, }`.  The Lean port intercalated with `", "` and produced
  `{1, 2, 3}`.
* `cparser/Cprint.ml:556` likewise prints `","` after every enumerator, so
  `enum color { RED, …, YELLOW = 100, };`.  The Lean port dropped the last
  comma.

All three are cosmetic (they only reach `-dparse`), all three are fixed.
Together with §4.1 and §4.2 they are what took the `-dparse` dumps from
"broadly similar" to token-identical (§4.5).

### 4.5 Result

Comparing the two compilers' dumps as token streams over the 29 new
programs that finish quickly enough to dump (all but `48_vm`):

| | before | after |
|---|---|---|
| `-dparse` token-identical to `ccomp` | 5 / 29 | **27 / 29** |
| `-dc` token-identical to `ccomp` | 0 / 29 | 2 / 29 |
| total `-dparse` token differences | 669 | **18** |
| total `-dc` token differences | 10 402 | 2 924 |

Every remaining `-dc` difference is the `__stringlit_N` ordering of
`docs/progress/Frontend-e2e.md` §5(c) (`C2C.globals_for_strings` folds a
`Std.HashMap` where OCaml folds a `Hashtbl`); `42_nsieve` and
`47_spectralnorm`, the two programs with a single string literal each, are
now token-identical.  Every remaining `-dparse` difference is one of:

* **`Format` line breaking** — LCC prints one declaration per line, OCaml
  wraps and indents (§5(f) of the earlier note); the token-stream
  comparison above is blind to it, but a byte comparison is not.
* **anonymous-composite numbering, off by exactly two** (the only thing
  left in `54_unions_bits` and `62_initializers`).
  `cparser/Unblock.ml:170,172` calls `Env.fresh_ident "__builtin_debug"`
  and `Env.fresh_ident "kind"` at **module initialisation time**, i.e.
  before `Elab` runs, so every identifier `Elab` invents is two higher in
  `ccomp` than in `lcc`, which allocates the same two at the start of the
  `Unblock` pass (`LCC/Cparser/Unblock.lean:438`).  `struct <anonymous>`
  therefore prints as `_341` under `ccomp` and `_339` under `lcc`.
  Reproducing it means allocating those two identifiers from
  `Pipeline.initialEnv`'s gensym before `Elab.ElabState.initial` consumes
  it, and threading them into `Unblock.Config`; it has no effect on the
  generated assembly (the names of anonymous composites never reach it), so
  it is recorded rather than fixed.

## 5. Files changed

| File | Change |
|---|---|
| `tests/c/36_*.c` … `tests/c/65_*.c` | the 30 new programs (new) |
| `tests/run.sh` | `timeout` on every compiler invocation and every test binary (`TIMEOUT`, `RUNTIMEOUT`), new `LCC-TIMEOUT` class |
| `LCC/Cparser/Unblock.lean` | statement and expression traversal reordered to OCaml's right-to-left argument evaluation (§4.1) |
| `LCC/Cparser/Cutil.lean` | `argument_conversion` returns the original type, preserving typedefs (§4.2) |
| `LCC/Cfrontend/PrintCsyntax.lean` | `printGlobdecl` emits forward declarations for `Gvar` (§4.3) |
| `LCC/Driver/Pipeline.lean` | `writeDumps` builds a real `PrintCsyntax.PrintConfig` from `C2C.atom_is_static` / `C2C.atom_literal` (§4.3) |
| `LCC/Cparser/Cprint.lean` | `" (*"` not `" ( *"`; trailing comma after every initializer element and every enumerator (§4.4) |
| `docs/progress/Frontend-e2e.md` | one note marking §5(b) superseded by §4.1 here |

No verified module, no proof file, no `LCC.lean`, no
`LCC/Backend/{IRC,Regalloc,XTL,Splitting,Cminorgen*}.lean` and no
`LCC/Lib/Positive.lean` was touched.  No `sorry`, `axiom`,
`native_decide` or `bv_decide` was added.

## 6. Verification

* `lake build lcc` — 498 jobs, green.
* `lake env lean -DwarningAsError=true` on all five changed Lean files —
  clean except for one **pre-existing** `unusedVariables` warning at
  `LCC/Cparser/Cutil.lean:182` (`attributesOfTypeFuel`'s `fuel` binder),
  far from anything this change touches.
* `tests/run.sh` — 65 programs, all matching `ccomp` on exit status and
  stdout; the assembly of each is either byte-identical or in one of the
  three explained classes.
* Each new program was additionally checked against `gcc -O0` and, where a
  reference exists, against published vectors.

## 7. What to do next

1. **`Pos.ofNat`** (`LCC/Lib/Positive.lean`, owned elsewhere) — the
   super-quadratic per-function compile time of §3 is the single biggest
   usability problem in the port; nothing in this corpus is unusual C, and
   a 200-line C file already costs 40 s.  Re-run §3.1's micro-benchmark
   after the binary `ofNat` lands: if the *n*^2.4 curve does not flatten,
   the cost is somewhere else and the next step is instrumenting
   `Compiler.transf_c_program` pass by pass (which needs an `IO`-carrying
   printer hook in `LCC/Driver/Compiler.lean`, the same one `-drtl`/`-dltl`
   need).
2. **`__stringlit_N` ordering** — now the *only* remaining `-dc`
   divergence and one of the two remaining `.s` ones.  It needs OCaml's
   `Hashtbl` hash reimplemented in `C2C.globals_for_strings`.
3. **`Format`-style line breaking in `Cprint`/`PrintCsyntax`** — with §4's
   fixes the dumps now differ from `ccomp`'s only in line breaks and in the
   anonymous-composite numbering of §4.5; a `Format`-box printer would make
   `-dparse`/`-dc` byte-comparable, which is a much sharper differential
   channel than comparing `.s` through a register allocator.
