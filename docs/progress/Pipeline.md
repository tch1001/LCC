# `lcc` executable — backend pipeline glue

Wave 132 status: `lake build LCC lcc clightgen` passes, and the executable
uses the single-pass FrontendHook plus typed compiler traces and dump-write
receipts. CLI and assembly smoke checks pass; the current differential corpus
receipt is in `Wave132-Corpus.md`. The detailed integration record is
`Wave132-Pipeline.md`. The sections below retain the original backend design
and its historical staging notes.

UNVERIFIED GLUE, in the same sense as CompCert's `driver/Driver.ml`: the
OCaml original is not part of the verified development either.  No `sorry`,
`axiom`, `native_decide` or `bv_decide`; `IO` is confined to
`LCC/Driver/Pipeline.lean`'s second half and `LCCMain.lean`.

## Files

| File | Role | CompCert original |
|---|---|---|
| `lakefile.toml` | `[[lean_exe]] name = "lcc" root = "LCCMain"` | `Makefile.extr` |
| `LCCMain.lean` | argument dispatch, configuration lookup, backend self-test | tail of `driver/Driver.ml` (`main`, `_ = ... main ()`) |
| `LCC/Driver/Pipeline.lean` | pure `compile_csyntax`; `IO` execution of a `Driver.CompilationPlan` | `Driver.compile_c_ast`, `process_c_file`, `process_*_file` |
| `LCC/Driver/PipelineTest.lean` | hand-built `int main(void){return 42;}` unit + kernel-checked guards | — |

Only these files (plus `lakefile.toml`) are new or modified; no existing
module was touched.

### `compile_csyntax`

```
compile_csyntax (p : Csyntax.program) (atoms : Atoms.Table)
    (opts : Options := {}) : Except String String
```

is `Compiler.apply_partial (Compiler.transf_c_program p) Asmexpand.expand_program`
followed by `PrintAsm.renderProgram`, with `Errors.errmsg` rendered the way
`Driveraux.print_error` does (`CTX`/`POS` resolved through the atom table).

Oracle instances (`docs/progress/Backend-oracles.md`): six come from the
global defaults, and the two per-compilation-unit ones are installed with
`letI` from the atom table the front end returns:

* `SimplExpr.FreshIdentOracle` — the gap the oracle document lists as
  *missing*.  `Pipeline.freshIdentOracle atoms` is
  `Camlcoq.first_unused_ident` over `Atoms.Table`.  It is deliberately local
  rather than a global instance, for the same reason `InternStringOracle` is:
  a global default would be wrong for every unit but the empty one.
* `Asmexpandaux.InternStringOracle` — `Atoms.Table.toOracle atoms`.

`Pipeline.lean` additionally imports `LCC.Backend.{RTLgenaux, Selectionaux,
Inliningaux, Linearizeaux, Regalloc}`, which is where the other five
instances live; `LCC/Driver/Compiler.lean` imports the *verified* passes only,
so the instances are not in its own closure.

### `IO` layer

`runPlan` executes the pure `Driver.CompilationPlan` produced by
`LCC/Driver/Driver.lean` (`docs/progress/Driver.md`).  Artifacts are resolved
to file names through a `Std.HashMap Nat System.FilePath` keyed by the plan's
stable temporary identity, so the two mentions of a unit's `.s` file (produce,
then assemble) name the same file and two source files cannot alias; `.stdout`
becomes `"-"`, the convention `Frontend.preprocess` already uses.  Temporaries
are removed in a `finally`, matching CompCert's `at_exit` handler.

| Plan phase | Implementation |
|---|---|
| `preprocess` | `Driveraux.ensure_inputfile_exists` + `Frontend.preprocess` (`gcc -m64 -U__GNUC__ -U__SIZEOF_INT128__ -E …`) |
| `compileC` | read the `.i` text → `FrontEnd.parse` (**hook**) → `compile_csyntax` → write the `.s` |
| `assemble` | `Assembler.assemble` (`gcc -m64 -c -o …`) |
| `link` | `Linker.linker` (`gcc -m64 -o … -L<stdlib> -lcompcert`) |
| `interpret` | rejected with a message — `LCC/Driver/Interp.lean` is not in the executable's closure |

## Import-closure decision and native-compilation cost

The executable imports `LCC.Driver.Pipeline` (+ `LCC.Driver.PipelineTest`) and
**never** `LCC`.  Numbers on this machine (32 cores, Lean 4.32.1):

| Closure | LCC modules | Mathlib in closure? |
|---|---|---|
| `LCC.Driver.PipelineTest` (what `lcc` links) | 173 | no |
| `LCC` (the library root) | 312 | yes (`Mathlib.Analysis.Real.Sqrt`, `Mathlib.Data.Int.Log`, …) |
| `LCC.Cparser.Parse` | 68 | yes (`Mathlib.Data.Nat.Log`, `Mathlib.Data.Int.Bitwise`) |

Cost of `lake build lcc` from a tree with `.olean`s but no `.o` (the state
this session started in):

* 350 lake jobs, of which **174 `:c.o` native compilations**;
* **≈1310 s of CPU**, **87 s wall** at `-j32`;
* 132 MB of `.lake/build/ir`, 9.9 MB `lcc` binary;
* slowest single modules: `Backend.ValueDomain` 59 s, `Backend.Cminortyping`
  51 s, `Cfrontend.Cminorgenproof` 45 s, `Cfrontend.Ctyping` 44 s,
  `Cfrontend.Cshmgenproof` 44 s.

26 of the 174 are `*proof` modules.  They are unavoidable: `Compiler.lean`
imports the per-pass correctness proofs, so they are in the closure of
`transf_c_program` itself.  They are cheap relative to the big computational
modules above.

**Why `LCC.Cparser.Parse` is not imported.**  `Parse.lean` imports
`Mathlib.Data.Nat.Log` for the `parser_log_fuel_mono` lemma (and pulls
`Mathlib.Data.Int.Bitwise` in via `Cparser.Ceval`).  The transitive closure of
those two Mathlib modules is **1771 modules**, none of which has a `.o` in
this tree — every one of them would have to be compiled by `leanc` and linked
into `lcc`.  Extrapolating from the 174 modules above, that is one to two
orders of magnitude more native-compilation work than the entire rest of the
compiler, for a lexer/parser front-end step whose *proof* is the only thing
that needs Mathlib.  The executable therefore stops at the hook.

Removing `import Mathlib.Data.Nat.Log` from `Parse.lean` (proving
`parser_log_fuel_mono` from `Nat.log2` directly instead of `Nat.log_monotone`)
and the corresponding import in `Cparser/Ceval.lean` would make the front end
essentially free to link.  Both are owned by other ports, so nothing was
changed here.

## End-to-end test (no front end)

`LCC/Driver/PipelineTest.lean` hand-builds the compilation unit that
`C2C.convertProgram` produces for `int main(void) { return 42; }`:

* the fifteen `__compcert_i64_*` runtime helpers as `EF_runtime` externals.
  This is **not** optional: `Selection.get_helpers` looks the declarations up
  in the unit's global map and `sel_program` fails with
  `__compcert_i64_dtos: missing or incorrect declaration` without them, just
  as CompCert would.  `Cshmgen.transl_fundef` also checks that
  `signature_of_type` of the C types agrees with the `EF_runtime` signature,
  so the C types (`long long`, `unsigned long long`, `double`, `float`,
  `int`) are those of `C2C.declare_helper_functions`.  `Backend.Unusedglob`
  drops them again, so they never reach the assembly;
* one internal `main` — `fn_return := int`, no params, no vars, body
  `Sreturn (some (Eval (Vint 42) int))`;
* no composites; the record is built with `Ctypes.make_program`, which
  discharges `prog_comp_env_eq`.

Eight `#guard`s run the whole verified backend in the kernel at elaboration
time (`lake build LCC.Driver.PipelineTest`, ≈2 s).

`lcc --backend-selftest <dir>` does the runtime half:

```
$ lcc --backend-selftest .
backend self-test: wrote ./lcc_selftest.s
backend self-test: ./lcc_selftest exited with status 42
backend self-test: OK
```

i.e. `compile_csyntax` → write `.s` → `gcc -o lcc_selftest lcc_selftest.s` →
run → **exit status 42**, as required.

The other driver phases were exercised on real files with the built binary:

| Command | Result |
|---|---|
| `lcc -E t.c` | preprocessed text on stdout (7 lines, `gcc -E`) |
| `lcc -c lcc_selftest.s` | `lcc_selftest.o` produced |
| `lcc lcc_selftest.o -L…/runtime -o prog` | links; `./prog` exits 42 |
| `lcc -S t.c` | `t.c: front end (Elab/C2C) not wired yet …`, exit 1 |
| `lcc -version`, `lcc -help`, `lcc -zzz t.c` | version banner / usage / `Unknown option` |

## Diff against `ccomp -S` (CompCert 3.17, built in `/home/degen2/lcc`)

For `int main(void){ return 42; }`:

```
--- t_ccomp.s
+++ lcc_selftest.s
@@ -1,8 +1,8 @@
 # File generated by CompCert 3.17
-# Command line: -S t.c -o t_ccomp.s
+# Command line:
 	.text
 	.align	16
-	.globl main
+	.globl	main
 main:
 	.cfi_startproc
 	subq	$8, %rsp
```

and nothing else — every instruction, register, the frame size, the
`leaq 16(%rsp), %rax` / `movq %rax, 0(%rsp)` back-link store from the
`Pallocframe` expansion, all CFI directives, `.type`/`.size` and the
`.note.GNU-stack` note are **byte identical**.  `gcc -c` on the two files
produces bit-identical object files (`cmp` clean).

Both differences are explained:

1. **`# Command line:`** — `PrintAsmaux.print_version_and_options` echoes
   `Commandline.argv.(1..)`.  The self-test compiles an in-memory program with
   an empty argument list; the driver path passes the real arguments
   (`Pipeline.Options.argv`, filled by `LCCMain`).  Re-running the same
   compilation with `argv := ["-S", "t.c", "-o", "t_ccomp.s"]` reproduces
   CompCert's banner **byte for byte**, leaving `.globl` as the only
   difference in the whole file.
2. **`.globl main` (space) vs `.globl\tmain` (tab)** — a genuine one-character
   deviation in the port.  CompCert's `backend/PrintAsm.ml` prints
   `"\t.globl %a\n"` for **functions** (line 78) and `"\t.globl\t%a\n"` only
   for **variables** (line 154); `LCC/Backend/PrintAsm.lean:63` uses a tab in
   the function case too (line 129, the variable case, is correct).
   Assemblers treat the two identically — the object files above are bit
   identical — so this is textual only.  `LCC/Backend/PrintAsm.lean` is not
   owned by this change, so the guard in `PipelineTest.lean` records the text
   LCC actually emits and this note is the report.

## What remains for the front-end hook

`Pipeline.FrontEnd` is one field:

```
parse : (sourcename : String) → (text : String) → IO (Csyntax.program × Atoms.Table)
```

`Pipeline.parse_c_file` is the stub that throws
`front end (Elab/C2C) not wired yet`.  Wiring it is:

1. add `import LCC.Cparser.Parse`, `import LCC.Cparser.Elab`,
   `import LCC.Cfrontend.C2C` to `Pipeline.lean`;
2. replace the stub's body with `Parse.parse_preprocessed_text` →
   `Elab.elab_file` → `C2C.convertProgram`, returning the program and the
   atom table `C2C` filled.

Nothing else changes: `compile_csyntax`, `runPlan` and `LCCMain` already take
the program and the table from that one call, and the printer/oracle
configuration is derived from the table.  Two things to decide when it lands:

* the atom table must be the one `C2C` used, otherwise `PrintAsm` prints
  `$<n>` for every symbol and `Asmexpandaux.InternStringOracle` collapses
  unknown helper names onto one atom;
* `Parse.transform_program` (unblock / switch normalization / packed structs
  / struct passing) runs in `Diagnostics.Diag`, so the hook has to surface
  diagnostics; `LCC/Cparser/Diagnostics.lean` already carries them.

Also still open, and deliberately not worked around here:

* **`-interp`** is rejected; `LCC/Driver/Interp.lean` would add the whole
  `Cexec` execution closure to the executable.
* **`compcert.ini`** — CompCert dies when it cannot find the file.  `lcc`
  falls back to `Configuration.defaultConfig`, which *is* the x86-64
  ELF/Linux target this tree is compiled for.  `defaultConfig.stdlibPath` is
  `/usr/local/lib/compcert`, so linking needs either an installed CompCert
  runtime, a `-L` pointing at `runtime/libcompcert.a`, or
  `COMPCERT_CONFIG=<path>/compcert.ini`.

## Note for the driver port (`LCC/Driver/Driver.lean`)

`Driver.parse` goes through `Commandline.parse_cmdline`, which — faithfully to
OCaml's `Sys.argv` — **skips element 0**.  Lean's `main` receives the
arguments *without* the program name, so `LCCMain.commandLine` prepends
`"lcc"` before calling `Driver.parse` and `Configuration.loadLocated`.
Forgetting this silently drops the first option (`lcc -E t.c` behaves like
`lcc t.c`), which is a sharp edge worth a `parse_args`-style entry point in
`Driver.lean` later; it is wrapped in `LCCMain` rather than fixed there,
since that file belongs to another session.

## Verification

* `lake build LCC.Driver.Pipeline`
* `lake build LCC.Driver.PipelineTest` (runs the backend in the kernel)
* `lake build lcc` → `.lake/build/bin/lcc`
* `lake env lean -DwarningAsError=true` on all three new files — clean
* `lcc --backend-selftest .` → exit status 42
