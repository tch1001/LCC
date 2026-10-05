# Front end end to end — `lcc` compiles real `.c` files

Status: **GREEN**.  `lake exe lcc` now compiles C source all the way to an
executable: preprocess → lex/parse → `Elab` → C-to-C emulations → `C2C` →
the verified backend → x86-64 ELF assembly → `as`/`ld`.  Against CompCert
3.17 (`/home/degen2/lcc/ccomp`) on a 35-file corpus, **all 35 programs
produce the same exit status and the same stdout**, 10 of them from
byte-identical assembly and 24 more from assembly that differs only in
register colours, whitespace or global ordering.

UNVERIFIED GLUE (the OCaml originals — `driver/Frontend.ml`,
`cparser/Parse.ml`, `cparser/Elab.ml`, `cfrontend/C2C.ml` — are outside
CompCert's verified development too).  No `sorry`, `axiom`,
`native_decide` or `bv_decide`; `IO` stays in `LCC/Driver/Pipeline.lean`
and `LCCMain.lean`.

Companion to `docs/progress/Pipeline.md` (backend glue),
`docs/progress/Backend-oracles.md` and
`docs/progress/{Parse,Elab,C2C,Cprint}.md`.

## Files changed

| File | Change |
|---|---|
| `LCC/Cparser/Parse.lean` | `Mathlib.Data.Nat.Log` import dropped; `parser_log_fuel_mono` proved from core `Nat.le_log2` |
| `LCC/Cparser/Ceval.lean` | `Mathlib.Data.Int.Bitwise` import dropped; `bitwise64` over core `Nat.land/lor/xor`, `~~~n` → `-n - 1` |
| `LCC/Cparser/Elab.lean` | `is_power_of_two` uses `Nat.land`; the Mathlib-only `set_option linter.style.nameCheck` removed |
| `LCC/Cfrontend/C2C.lean` | `convertFloat` uses the binary `Pos.ofNat2` instead of the unary `Pos.ofNat` |
| `LCC/Cfrontend/PrintCsyntax.lean` | `string_of_init` no longer chops the trailing NUL (that is `print_globvar`'s job) |
| `LCC/Driver/Pipeline.lean` | the front end proper: `frontEnd`, `parse_c_file`, `-dparse`/`-dc`, the per-unit `PrintAsmaux.Config` and the per-unit backend oracles |
| `LCCMain.lean` | front-end abort → exit status 2, as `Driver.ml` does |
| `tests/c/*.c`, `tests/run.sh` | the differential corpus and its runner (new) |

Not changed, deliberately: `LCC.lean` (see *Import lines* below),
`LCC/Driver/PipelineTest.lean`, every verified module and every proof file.

## 1. Mathlib out of the executable closure

`docs/progress/Pipeline.md` recorded why `LCC.Cparser.Parse` could not be
imported by the executable: two Mathlib imports whose transitive closure is
1771 modules, every one of which would have to be natively compiled and
linked into `lcc`.  Both are gone.

* `parser_log_fuel_mono` keeps its statement and its home in `Parse.lean`;
  no `ParseProofs.lean` was needed.  Core (`Init.Data.Nat.Log2`) has
  `Nat.le_log2 : n ≠ 0 → (k ≤ n.log2 ↔ 2 ^ k ≤ n)` and
  `Nat.log2_self_le : n ≠ 0 → 2 ^ n.log2 ≤ n`, so monotonicity is three
  lines with no import:

  ```lean
  exact (Nat.le_log2 h₂).2 (Nat.le_trans (Nat.log2_self_le h₁) (Nat.add_le_add_right h 1))
  ```

* Lean 4.32 core has **no** `Int.land` / `Int.lor` / `Int.xor` and no
  `Complement Int` — checked with `#check` under the default `Init` prelude
  and under `import Std`; all four are unknown constants.  `Ceval`
  normalises every integer result through `signed64` anyway, so the three
  binary operators became

  ```lean
  private def bitwise64 (f : Nat → Nat → Nat) (n1 n2 : Int) : Int :=
    signed64 (Int.ofNat (f (unsigned64 n1).toNat (unsigned64 n2).toNat))
  ```

  (`unsigned64 n ∈ [0, 2^64)`, so `Int.toNat` is exact and `Nat.land` &co.
  *are* the two's-complement operations OCaml's `Int64.logand` computes),
  and the unary `~~~n` became `-n - 1`, which is `lnot` on `Int`.
  `Elab.is_power_of_two` used `Int.land` too and now uses `Nat.land` on
  `n.toNat` (it is guarded by `n > 0`).

* Removing the import also removed Mathlib's `linter.style.nameCheck`,
  which `Elab.lean` disabled around `__func__type_and_init`.  Core does not
  register that linter, so the `set_option` line had to go or the file no
  longer elaborates.

Import closure, counted over the `LCC/` sources:

| Closure | LCC modules | External roots |
|---|---|---|
| `LCC.Driver.PipelineTest` + `LCC.Driver.Pipeline`, before | 173 | `Std` |
| the same, now including `Cparser.Parse`, `Cparser.Elab`, `Cfrontend.C2C` | **246** | `Std` |

**No Mathlib.**  `lake build lcc` is 496 jobs; the `lcc` binary is 17 MB.

## 2. Wiring the front end

`LCC/Driver/Pipeline.lean` now contains `driver/Frontend.ml`'s
`parse_c_file`, in two layers.

### `frontEnd : Clflags → String → String → Diag (C.program × Csyntax.program × C2C.State)`

is `Parse.preprocessed_file` followed by `C2C.convertProgram`, in the
diagnostics monad, exactly in CompCert's order:

```
read_file  ⟶  check_preprocessed  ⟶  parse_string  ⟶  Elab.elab_file
           ⟶  check_errors        ⟶  transform_program
           ⟶  check_errors        ⟶  C2C.convertProgram
```

`Frontend.parse_c_file` fixes `~unblock:true` and
`~switch_norm:(if !option_funstructured_switch then `Full else `Partial)`,
so the Lean call is
`transform_program true (some flags.option_funstructured_switch)
flags.option_fstruct_passing flags.option_fpacked_structs`.

OCaml's global state is threaded explicitly:

* `Diagnostics`' refs are a `Cparser.Diagnostics.DiagState`, seeded from
  the driver's `CommonOptions.State.diagnostics` (so `-W…` /
  `-fdiagnostics-format=` reach the front end) and run here;
* `Env.Init` is `Pipeline.initialEnv = Env.set_builtins C2C.builtins`, run
  in `StateT Env.Gensym Id`; the same value feeds `Elab.ElabState.initial`
  and `C2C.convertProgram`'s first argument, and the identifier counter it
  consumed becomes `Elab.ElabState.gensym`;
* `Camlcoq`'s atom table is `C2C.State.atoms`; `C2C.decl_atom` is
  `C2C.State.decl_atom`.  **Both** are returned to the driver, because the
  assembly printer and five backend oracles read them (below).

### `parse_c_file : Options → String → String → IO (…)`

runs it, prints every buffered diagnostic to stderr, writes the `-dparse` /
`-dc` dumps, and on `Abort` prints `error_summary`'s `"N errors detected."`
and throws `Pipeline.frontEndErrorMessage`, which `LCCMain` turns into
**exit status 2** — `Driver.ml`'s `| Abort -> error_summary (); exit 2`.
The throw (rather than `IO.Process.exit`) is what lets `runPlan`'s
`finally` still delete the temporaries.

Diagnostics are byte-identical to `ccomp` on the cases tested:

```
$ lcc  -S bad2.c      $ ccomp -S bad2.c
bad2.c:1: error: use of undeclared identifier 'undefined_var'
1 error detected.                    (identical, both exit 2)

$ lcc  -S w2.c        $ ccomp -S w2.c
w2.c:2: warning: incompatible integer-pointer conversion: initializer has type
        'int' instead of the expected type 'char *' [-Wint-conversion]
w2.c:1: warning: 'f' is declared without a function prototype
                                     (identical, both exit 0)
```

### Dumps

`-dparse` (`Cprint.print_if` → `<file>.parsed.c`) and `-dc`
(`PrintCsyntax.print_program` → `<file>.compcert.c`) are wired; the file
names come from `Driveraux.output_filename`, as `Driver.compile_c_file`'s
`set_dest` does.  Both dumps agree with `ccomp`'s in *content*; LCC's
printers emit one declaration per line where OCaml's `Format` module wraps
and indents, so they are not textually equal (a `Cprint`/`PrintCsyntax`
pretty-printing gap, not a semantic one).

`-dclight`, `-dcminor`, `-drtl`, `-dltl`, `-dmach` and `-dalloctrace` are
**not** wired: they go through `Compiler.CompilerPrinters`, whose Lean
methods have type `program → Unit` — a pure, effect-free hook, so there is
nothing for the driver to capture.  Wiring them needs an `IO`-carrying (or
writer-monad) printer class in `LCC/Driver/Compiler.lean`, which is a
verified-side file.  Left for later.

### Per-compilation-unit oracles and printer configuration

This was the largest missing piece, and it is all in `compile_csyntax` /
`printerConfig`.  `docs/progress/Backend-oracles.md` says the default
instances stand in for OCaml's *initial* global state; once a real
compilation unit exists they must be rebuilt from `Clflags` and
`C2C.decl_atom`:

| Oracle / field | Built from | Symptom when it was the default |
|---|---|---|
| `PrintAsmaux.Config.atom_is_static` | `C2C.atom_is_static decl_atom` | `.globl` emitted for every `static` |
| `.atom_alignof` | `C2C.atom_alignof decl_atom` | every global `.align 8` |
| `.var_section` / `.fun_sections` | `C2C.atom_sections decl_atom` | every global in `.data`, never `.rodata.str1.1` |
| `.atom_literal` | `C2C.atom_literal decl_atom` | string literals as one `.byte` per character |
| `.atom_location`, `.atom_is_iso_inline_definition` | ditto | (no visible effect at `-O` defaults) |
| `.symbol_is_relocatable` and `SelectOp.SymbolRelocationOracle` | `x86/extractionMachdep.v`'s match on `Configuration.system` over `atom_is_external` / `atom_needs_GOT_access` | no `@PLT` on calls to external functions |
| `Selection.IfConversionHeuristic` | `option_fifconversion`, `option_Obranchless` | `-fno-if-conversion` ignored |
| `Inlining.InliningOracle` | `{ flags, atoms := decl_atom }` | **nothing was ever inlined** (`static_called_once` needs `atom_is_static`) |
| `SplitLong.HelperFunctions` | `mkHelperFunctions atoms` | `__compcert_i64_*` calls would use atoms 1…15 |

`Asmexpandaux.InternStringOracle` needed one more thing.  `x86/Asmexpand.ml`
calls `intern_string "__compcert_va_saveregs"`, a name `C2C` never
declares.  `Atoms.Table.toOracle` maps an unknown name to
`first_unused_ident`, which is exactly the atom OCaml's `intern_string`
allocates at that moment — but `extern_atom` did not know the name, so
every `va_start` produced `call ($66)@PLT` and the link failed with
`undefined reference to '$66'`.  `Pipeline.withExpanderAtoms` registers the
name in the table the *printer* reads (`SimplExpr.FreshIdentOracle` keeps
reading the unextended table, as in CompCert, where `next_atom` has not
moved when `SimplExpr` runs).

## 3. Bugs found and fixed

1. **String literals lost their NUL terminator.**
   `PrintCsyntax.string_of_init` applied `chop_last_nul`.  In OCaml that
   chopping belongs to `print_globvar` alone, where the `"…"` of the printed
   *C source* supplies the terminator; `PrintAsm.print_init_data`, the other
   caller, emits `.ascii "…"`, which does not.  Every string literal in the
   generated assembly was one byte short, so `strlen` ran into the next
   literal (`14_strings_write` printed garbage, `27_strreverse` returned the
   wrong byte).  Only visible once `.atom_literal` was wired, since before
   that the `.ascii` path was never taken.

2. **`Pos.ofNat` is unary, and `C2C.convertFloat` feeds it a decimal
   mantissa.**  `LCC/Lib/Positive.lean:37` defines
   `ofNat (n+2) = succ (ofNat (n+1))`, i.e. Θ(n) time *and* Θ(n) stack in
   the **value**.  `convertFloat` called `Pos.ofNat mant` where `mant` is
   the whole decimal mantissa, so `3.1415926` cost 1 GB of memory and
   `3.14159265` aborted with `Stack overflow detected` — any floating
   literal with nine or more significant digits crashed the compiler
   (including `printf("%.4f", 3.14159265358979)`).  `LCC/Flocq/Bits.lean`
   already has the binary `Pos.ofNat2` with `Pos.toNat_ofNat2` /
   `Pos.ofNat2_toNat`, so `convertFloat` now uses that: 0.5 s and 36 MB, and
   the emitted `.long 0x…` words are byte-identical to `ccomp`'s.
   **`Pos.ofNat` itself is still unary and is used in ~179 places**; a
   binary definition in `LCC/Lib/Positive.lean` would be the real fix, but
   that file is a shared, proof-carrying module owned elsewhere.

3. Assorted glue: `Diagnostics.fatal_error_raw` concatenates
   `"Fatal error; compilation aborted."` directly onto its argument
   (OCaml's format strings end in `\n`), so `Pipeline` appends the newline;
   and the driver now prints `error_summary`'s line on abort.

## 4. Differential test corpus

`tests/c/` holds 35 hand-written programs; `tests/run.sh` compiles each one
with both compilers **in its own directory under the same file name and the
same arguments**, so `PrintAsmaux`'s `# Command line:` banner is identical
on both sides and the `.s` files can be compared byte for byte.  It then
links both (`-L/home/degen2/lcc/runtime`, for `libcompcert.a`) and compares
exit status and stdout.  A test may request extra options with a first line
`// FLAGS: -fstruct-passing`.

```
$ tests/run.sh
```

| test | ASM | class | run |
|---|---|---|---|
| 01_return42 | identical | | ok exit=42 |
| 02_arith | identical | | ok exit=30 |
| 03_if_while | DIFF(16) | registers | ok exit=83 |
| 04_for_break_continue | identical | | ok exit=100 |
| 05_switch | identical | | ok exit=83 |
| 06_goto | identical | | ok exit=85 |
| 07_args | DIFF(50) | registers | ok exit=82 |
| 08_recursion | identical | | ok exit=85 |
| 09_arrays | DIFF(42) | registers | ok exit=90 |
| 10_pointers | DIFF(24) | registers | ok exit=26 |
| 11_struct_value | DIFF(30) | **stack slots** | ok exit=12 |
| 12_struct_ptr | DIFF(14) | stack slots | ok exit=42 |
| 13_globals_init | DIFF(60) | registers | ok exit=68 |
| 14_strings_write | DIFF(14) | literal order | ok exit=0 |
| 15_printf | DIFF(38) | literal order | ok exit=0 |
| 16_longlong | identical | | ok exit=34 |
| 17_unsigned | identical | | ok exit=84 |
| 18_float | DIFF(32) | registers | ok exit=99 |
| 19_bitfields | DIFF(4) | registers | ok exit=0 |
| 20_sizeof_casts | identical | | ok exit=12 |
| 21_compound_literal | DIFF(8) | registers | ok exit=7 |
| 22_varargs | DIFF(24) | registers | ok exit=63 |
| 23_static_extern | DIFF(34) | registers | ok exit=52 |
| 24_const_typedef_enum | identical | | ok exit=32 |
| 25_sieve | DIFF(48) | registers | ok exit=46 |
| 26_bubblesort | DIFF(44) | registers | ok exit=22 |
| 27_strreverse | DIFF(22) | registers | ok exit=106 |
| 28_queens | DIFF(24) | registers | ok exit=92 |
| 29_nested_struct_union | DIFF(14) | registers | ok exit=7 |
| 30_string_ops | DIFF(58) | registers | ok exit=20 |
| 31_func_ptr_table | DIFF(12) | registers | ok exit=35 |
| 32_shift_promote | DIFF(14) | registers | ok exit=71 |
| 33_array2d | DIFF(56) | registers | ok exit=20 |
| 34_ternary_comma | DIFF(10) | registers | ok exit=72 |
| 35_logic_shortcircuit | DIFF(34) | registers | ok exit=36 |

```
assembly byte-identical:              10   differing: 25
assembly explained (tabs/regs/order): 34   unexplained: 1
run matches (status + stdout):        35   differing: 0
```

The corpus covers `return 42`, integer arithmetic and all the bitwise
operators, `if`/`while`/`for`/`do`/`break`/`continue`/`switch` (including
fall-through and a sparse case)/`goto`, ten-argument calls, recursion
(fib/fact/queens), arrays, 2-D arrays, pointers and pointer arithmetic,
structs by value and by pointer, nested structs and unions, globals with
scalar/array/struct/pointer/string initializers, `write`-based output,
`printf` with `%d %x %s %c %ld %lu %f %e`, `long long` and `unsigned long
long` division and modulo, unsigned wraparound, `float`/`double`
arithmetic, bit-fields (signed and unsigned), `sizeof`, casts, compound
literals, variadic functions with `va_list`, `static`/`extern`, function-
local `static`, `const`, typedefs, enums, function-pointer tables,
short-circuit evaluation with side effects, and the sieve, bubble sort,
string reversal and eight-queens programs.

## 5. Remaining divergences from `ccomp`, by stage

None of these changes program behaviour — all 35 binaries agree on exit
status and stdout.  They are listed in decreasing order of how many tests
they touch.

### (a) Register allocation — 21 tests, `LCC/Backend/{Regalloc,IRC}.lean`

The two allocators pick different colours for the same interference graph:

```
-	movl	$1431655766, %r11d          +	movl	$1431655766, %edx
-	imull	%r11d                       +	imull	%edx
```

Normalising every `%…` to one token makes 21 of the 25 differing files
identical (the `registers` class in `tests/run.sh`).  CompCert's
`Regalloc.ml`/IRC is driven by OCaml `Hashtbl`s and mutable worklists whose
iteration order the Lean port cannot reproduce.  Backend, not front end.

### (b) Stack-slot assignment — 2 tests, `LCC/Cfrontend/Cminorgen.lean:180`

> **Superseded, 2026-09-08** — see `docs/progress/Corpus-2.md` §4.1.  Most
> of this divergence was *not* Coq's `Mergesort`: `LCC/Cparser/Unblock.lean`
> hoisted block-local declarations in the wrong order, because
> `cparser/Unblock.ml` relies on OCaml's right-to-left evaluation of
> constructor arguments to visit the tail of a block before its head.  With
> that fixed `12_struct_ptr` is byte-identical to `ccomp` and
> `11_struct_value` differs only in register colours.  The analysis below
> is kept because the `Mergesort` observation itself is correct and may
> still matter for functions whose locals really do compare equal.

`Cminorgen.build_compilenv` sorts the local variables before assigning
offsets:

```coq
Module VarSort := Mergesort.Sort(VarOrder).
Definition build_compilenv f := assign_variables (PTree.empty Z, 0)
                                  (VarSort.sort (Csharpminor.fn_vars f)).
```

The Lean port writes `variables.mergeSort VarOrder.leb`.  **Coq's
`Mergesort.Sort` is not the same permutation as Lean's stable
`List.mergeSort` when keys compare equal.**  Its `merge_stack` merges the
*newest* stack entry first:

```
sort [c;b;a]   (all sizes equal, so leb is always true)
  iter_merge:  [Some[c]] → [None; Some[c;b]] → [Some[a]; Some[c;b]]
  merge_stack: merge [a] (merge [c;b] []) = [a; c; b]
```

Coq yields `[a;c;b]`; Lean's stable sort yields `[c;b;a]`.  `ccomp` puts
`a` at `8(%rsp)`, LCC puts `c` there — the whole of the residual difference
in `11_struct_value` and `12_struct_ptr`.  `cfrontend/Cminorgen.v` is a
**verified** module and `Cminorgenproof.lean:1482,1548` uses
`List.mergeSort_perm`, so fixing it means porting Coq's `Mergesort` (or
proving the permutation lemma for the new definition) — deliberately not
attempted here.  Localise it with `ccomp -dclight`/`-dcminor`: the
`.compcert.c` dumps of the two compilers agree (`struct Node c; struct Node
b; struct Node a;` in both), so the divergence is strictly after `C2C`.

### (c) Order of `__stringlit_N` globals — 2 tests, `C2C.globals_for_strings`

```ocaml
let globs2 = Hashtbl.fold (fun s id l -> global_for_string s id :: l) stringTable globs1
```

OCaml `Hashtbl.fold` order is unspecified and hash-dependent; `ccomp`
emits `1 2 4 3` for `15_printf` where LCC emits `3 4 2 1`, and for an
eight-literal program `1 7 6 8 4 2 5 3` against `3 7 2 5 8 1 6 4`.  It is
not a reversal or any order-preserving transform of the Lean `Std.HashMap`
fold, so it cannot be matched without reimplementing OCaml's hash function.
Purely a `.rodata` layout difference.

### (d) `PrintAsm.print_var` whitespace — cosmetic, `LCC/Backend/PrintAsm.lean`

Two one-character transcription differences against `backend/PrintAsm.ml`,
**both in `print_var`** (the function case was already fixed in commit
`29b9957`).  They are absorbed by the `tabs`/`registers` classes above and
by `gcc -c` (object files are bit-identical), but they keep 21 files from
being byte-identical:

* line 154 of `PrintAsm.ml` is `fprintf oc "\t.globl\t%a\n"` — a **tab**
  after `.globl` for *variables* (line 78, for functions, uses a space).
  `LCC/Backend/PrintAsm.lean`'s `print_var` uses a space:
  `emit s!"\t.globl {← TargetPrinter.symbol name}\n"`.
* `print_var` emits the section with `emit s!"{nameSec}\n"` instead of
  `TargetPrinter.«section» sec`, which is what prints the leading tab.  So
  LCC writes `.data` / `.section .rodata.str1.1,…` at column 0 where
  `ccomp` writes `\t.data`.

`LCC/Backend/PrintAsm.lean` is backend glue owned by another port, so it
was left alone; the two edits are the whole fix.

### (e) Parse-error messages — quality, `LCC/Cparser/{Preparser,ErrorReports}.lean`

For a syntax error `ccomp` prints Menhir's explanation
(`syntax error after 'x' and before 'y'. … a semicolon ';' is expected.`)
from `ErrorReports`/`Parser.messages`; LCC prints the pre-parser's
`syntax error (pre-parser): unexpected identifier, expected SEMICOLON`.
Same location, same exit status (2), much less helpful text.

### (f) `Cprint` / `PrintCsyntax` layout — cosmetic

`-dparse` and `-dc` produce the right declarations but on one line each;
OCaml uses `Format` boxes with `\n` and two-space indentation.

## 6. Import lines for `LCC.lean` (not edited, as instructed)

`LCC.lean` already imports `LCC.Cparser.Elab` (line 243) and
`LCC.Cfrontend.C2C` (line 130).  Two modules of this change are still
missing from the library root:

```lean
import LCC.Cparser.Parse      -- next to line 251, after LCC.Cparser.Rename
import LCC.Driver.Pipeline    -- next to line 148, after LCC.Driver.Driver
```

`LCC.Driver.Pipeline` performs `IO`, so adding it puts `IO` in the library
root's closure; `LCC.Cparser.Parse` is pure and is the one that matters.
Neither is needed by the executable, which imports `LCC.Driver.Pipeline`
directly.

## 7. Verification

* `lake build lcc` — 496 jobs, green; closure 246 LCC modules, `Std` only.
* `lake build LCC.Driver.PipelineTest` — the eight kernel `#guard`s still
  run the backend at elaboration time.
* `lcc --backend-selftest .` → exit status 42.
* `lake env lean -DwarningAsError=true` on every file changed — clean.
* `tests/run.sh` — 35/35 programs behave identically to `ccomp`.
