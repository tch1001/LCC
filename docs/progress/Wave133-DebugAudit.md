Integration note: the parent has since wired the runtime into Pipeline, added a concrete target factory, seeded builtin typedef dependencies, and fixed GNU file numbers by retaining the actual printer table. The fresh smoke test emits a C-level function DIE. The findings below record the worker's earlier snapshot; remaining scope/source-comment/Diab boundaries still need review.

# Wave 133 DebugAudit: assembly/DWARF pipeline completeness

## Scope and verdict

This is a source-driven audit of the live shared tree against:

- `/home/degen2/lcc/backend/Asmexpandaux.ml`
- `/home/degen2/lcc/x86/Asmexpand.ml`
- `/home/degen2/lcc/backend/PrintAsm.ml`
- `/home/degen2/lcc/x86/TargetPrinter.ml`
- `/home/degen2/lcc/backend/Fileinfo.ml`
- `/home/degen2/lcc/debug/{Debug,DebugInit,DebugInformation,Dwarfgen,DwarfPrinter}.ml`
- `/home/degen2/lcc/driver/{Driver,Frontend}.ml`

No build was run. The tree was changing concurrently during the audit; in
particular, `LCC/Debug/Runtime.lean` and the current FrontendHook cleanup/init
changes appeared during this review. Findings below describe the final snapshot
I inspected.

**Verdict:** the component ports are largely present, and the x86 expander now
has the right five collector hooks, but C-level DWARF is still not in the live
compiler path. `Pipeline.finish_csyntax` still calls the compatibility
`Asmexpand.expand_program (hooks := {})` and plain `PrintAsm.renderProgram`
(`LCC/Driver/Pipeline.lean:220-234`). The newly added
`LCC/Debug/Runtime.lean` composes the dormant pieces, but it is untracked, is not
imported by `LCC.lean`, is not called by Pipeline, lacks concrete target/config
construction, and currently computes GNU file numbers in a way that is not
source-faithful for multi-file units.

The current executable therefore emits `.file`/`.loc` directives which let GNU
`as` synthesize assembler-level line DWARF, but it does not emit the ported
CompCert C DIE tree. The new `tests/debug-info-smoke.sh` characterizes exactly
that boundary.

## What is complete enough to integrate

### x86 Asmexpand hook surface

The OCaml `Asmexpandaux.expand_debug` calls exactly five `Debug` operations:
`open_scope`, `close_scope`, `start_live_range`, `end_live_range`, and
`stack_variable` (`backend/Asmexpandaux.ml:71-75, 127-150`). Lean exposes all
five in `DebugHooks`, adapts them to the persistent collector, and invokes them
at the corresponding instruction cases (`LCC/Backend/Asmexpandaux.lean:155-189,
254-293`).

`Asmexpand.expand_programWithDebug` also preserves source definition order and
returns both the expanded program and final collector state
(`LCC/X86/Asmexpand.lean:782-848`). This is the correct state handoff needed by
the driver. The live `expand_program` remains deliberately compatible and
defaults to no-op hooks (`LCC/X86/Asmexpand.lean:753-778`).

I found no missing normal x86 debug callback in this layer. The missing item is
call-site selection: the executable chooses the compatibility entry point.

### Frontend collector handoff

The final live FrontendHook snapshot now does two source-required operations:

1. initializes the compiler-unit collector with `sourcename` under `-g`;
2. replays the exact Cleanup removal events retained by Elab before Unblock/C2C.

See `LCC/Driver/FrontendHook.lean:98-141` and
`LCC/Cparser/Elab.lean:273-283`. These close the two stale gaps recorded in the
Wave 132 pipeline note. The completed collector remains available as
`translation.c2cState.debugState`.

### Collector, generator, and printer composition

The following dormant pure chain exists:

`C2C.State.debugState`
→ `Asmexpand.expand_programWithDebug`
→ `DebugToAsm` printer metadata
→ `DebugInformationAdapter.runGnu/runDiab`
→ `DwarfPrinter`
→ `PrintAsm` debug hook.

`DebugToAsm.renderGnuProgram` applies printed-symbol, function-range, and
source-label events before generation (`LCC/Debug/DebugToAsm.lean:20-80`).
`PrintAsmAdapter` emits the generated entries at the same post-epilogue point as
OCaml. The new `Debug.Runtime.expandAndRender` connects these APIs in a useful
shape (`LCC/Debug/Runtime.lean:163-178`).

## Exact missing wiring and correctness blockers

### P0 — the executable still bypasses the debug chain

`compileCFile` retains the full `translation`, but extracts only `csyntax`,
`atoms`, and `declAtom`, then calls the legacy `finish_csyntax`
(`LCC/Driver/Pipeline.lean:473-498`). `finish_csyntax` discards all collector
effects twice:

- expansion uses `Asmexpand.expand_program (hooks := {})`;
- rendering uses `PrintAsm.renderProgram`, with no generated DWARF hook.

This is the single decisive reason C-level DIEs are absent.

`LCC/Debug/Runtime.lean` does not yet alter this: it is not imported by
`LCC.lean` (`LCC.lean:258-283` imports through `DebugToAsm`, but not
`Debug.Runtime`) and Pipeline has no import/reference to it.

### P0 — no concrete live `Dwarfgen.Configuration` / target factory

OCaml reads these values directly from `Machine`, `Cutil`, `Configuration`,
`Version`, `Sys.getcwd`, `Fileinfo`, and Camlcoq. Lean correctly makes them
explicit in `Dwarfgen.Configuration` and `Dwarfgen.Target`, but the new Runtime
still requires callers to supply both in `GenerationConfig`
(`LCC/Debug/Runtime.lean:134-140`). No production constructor exists.

The live driver must bind at least:

- `Machine.config.char_signed`, `Machine.config.sizeof_size_t`;
- `Cutil.sizeof_ikind`, `Cutil.sizeof_fkind`, `Cutil.size_t_ikind`,
  `Cutil.enum_ikind`;
- the debug type printer;
- `Configuration.system` and the current working directory;
- the exact CompCert producer string built from Version and target
  arch/system/abi/model;
- `option_gdepth`, `option_gdwarf`;
- the extracted `camlint_of_coqint` stack-offset conversion (signed low 32
  bits, naturally expressible using the existing `Ptrofs.to_int` boundary);
- GNU source-file mapping; unused Diab fields should not be filled with
  misleading guesses.

Until that factory exists, Runtime is a library adapter, not executable wiring.

### P0 — GNU file-number mapping is wrong for multi-file units

`Runtime.gnuTarget` assigns file numbers from sorted
`DebugInformation.State.all_files` (`LCC/Debug/Runtime.lean:113-132`). The
comment claims this is the exact `.file` enumeration.

That is not the OCaml order. `PrintAsm.print_program` prints functions before
the target epilogue (`backend/PrintAsm.ml:202-225`). Function locations and
kind-1 debug annotations call `Fileinfo.print_file_line`, and the first such
call allocates the next number immediately (`backend/Fileinfo.ml:34-61`). Only
later does x86 `Target.print_epilogue` iterate the sorted collector file set and
append files not previously seen (`x86/TargetPrinter.ml:929-946`). Lean's
`Fileinfo.enter_filename` follows the same first-use rule
(`LCC/Backend/Fileinfo.lean:106-170`).

Example: if the first printed function is in `z.c` and the collector also saw
`a.h`, OCaml numbers `z.c` as 1 and later `a.h` as 2. Runtime predicts `a.h` as
1 and `z.c` as 2. The generated `DW_AT_decl_file` values then refer to the
wrong `.file` entries.

`PrintAsm.DebugMetadata` currently records symbols, function address pairs,
and label translations only (`LCC/Backend/PrintAsm.lean:155-180`); it cannot
provide the exact file table. `DebugToAsm` performs a metadata render before
generation, but discards the printer file state (`LCC/Debug/DebugToAsm.lean:77-80`).
This must be fixed before wiring Runtime.

### P1 — builtin typedef dependencies are not seeded

`DebugInformation.Dependencies.builtin_typedefs` defaults to `[]`
(`LCC/Debug/DebugInformation.lean:73-111`). FrontendHook initializes from plain
`DebugInformation.initial_state` (`LCC/Driver/FrontendHook.lean:125-131`).

OCaml `DebugInformation.insert_type` resolves `TNamed` builtin types through
`CBuiltins.builtins.builtin_typedefs`
(`/home/degen2/lcc/debug/DebugInformation.ml:123-128`). Lean C2C already has
the complete table at `Cfrontend.C2C.builtins.builtin_typedefs`, but it is not
installed in the collector dependencies. Debug types involving
`__builtin_va_list` can therefore retain a typedef with no target type, and
later Dwarfgen can fail when closing needed types or emit incomplete type data.

Initialize the state with dependencies before calling
`DebugInformation.init`; `init` deliberately preserves the dependency field
(`LCC/Debug/DebugInformation.lean:820-842`).

### P1 — source-copy input is still absent from the debug adapter

Pipeline now forwards `option_S` and `option_dasm` to `PrintAsmaux.Config`
(`LCC/Driver/Pipeline.lean:130-154`), but both the legacy path and
`DebugToAsm` call renderers without `source_files`. Missing source contents are
silently tolerated by the Lean Fileinfo port, so `.file`/`.loc` survive but the
source comments that OCaml copies under `-S`/`-dasm` do not.

This does not invalidate DWARF, but it is an assembly-output parity gap. A
sources-aware `DebugToAsm`/`PrintAsmAdapter` entry point should accept the same
bindings as `PrintAsm.renderProgramWithSources`. The IO driver can attempt to
read every collector filename and omit failed reads, matching OCaml's
failed-open behavior.

### P1 — Diab is exposed but not wired

The source Diab implementation overrides `add_diab_info`, function-address
handling, file enumeration, and generation (`debug/DebugInit.ml:18-27`). Lean
`DebugToAsm.applyDiabMetadata` records only symbols, function ranges, and labels
(`LCC/Debug/DebugToAsm.lean:41-53`). It does not create
`compilation_section_start/end`, `diab_additional`, or `file_numbers`.
`DebugInformation.default_debug.add_diab_info` is a no-op
(`LCC/Debug/DebugInformation.lean:893-934`). Runtime correctly cannot recover
those target-epilogue tables after the fact.

For the live x86 GNU/Linux target, keep the first integration GNU-only and
reject a non-GNU selection explicitly. Do not advertise the current Diab branch
as complete. A real Diab target requires typed epilogue events from its target
printer before generation.

### P2 — active end-to-end validation still tests the legacy result

`tests/debug-info-smoke.sh` is useful characterization, but it currently treats
the absence of C-level `DW_TAG_subprogram`, parameter, and local-variable DIEs
as a known unsupported boundary. It does not exercise Runtime or the ported
DwarfPrinter. A successful legacy `.file`/`.loc` test must not be used as
evidence that the C DWARF chain works.

## Proof and trust boundaries

1. **The verified compiler theorem ends at pre-expansion `Asm.program`.**
   `Asmexpand`, PrintAsm serialization, DWARF generation/printing, the external
   assembler/linker, and hardware remain outside the theorem. This matches
   CompCert's own OCaml placement for Asmexpand and printers.

2. **No semantic theorem relates `expand_programWithDebug` to
   `expand_program`.** The hooks should affect collector state only, but the
   integration currently relies on inspection and guards. A focused theorem
   should state that, for the non-throwing `DebugInformation` hook adapter, the
   `ExpansionResult.program` projection equals legacy expansion for the same
   input/options/oracle.

3. **No theorem relates metadata and final render label/file assignments.**
   `DebugToAsm` uses a dry metadata pass followed by a final render. Function
   and printed-label identity relies on deterministic replay. GNU file identity
   is currently not even extensionally equal, as described above. Add explicit
   metadata/final-render agreement properties after the file-table fix.

4. **Several totalizations have unproved non-exhaustion/well-formedness
   premises.** Examples include DebugInformation's representation-size type
   fuel, Dwarfgen's scope/type closure bounds, branch-relaxation fuel, invalid
   DWARF-register cases mapped to `-1`, and malformed scope closure being
   ignored where OCaml can assert. These are executable divergence/error
   boundaries, not axioms or proof escapes, but no theorem shows that normal
   compiler output avoids every branch.

5. **DWARF structural validity is not proved.** DwarfPrinter is a pure total
   serializer, but there is no proof or independent parser round-trip showing
   that emitted sections satisfy DWARF layout constraints. Tool-based validation
   is therefore required even after integration.

The practical safety claim after integration should remain: “verified Csyntax
to pre-expansion Asm; unverified, source-audited expansion and assembly/DWARF
emission.” It should not be upgraded to end-to-end verified compilation.

## Minimal safe GNU/x86 integration plan

1. **Finish collector initialization.** Seed
   `DebugInformation.initial_state` with
   `C2C.builtins.builtin_typedefs`, then call `DebugInformation.init
   sourcename`. Preserve the now-present cleanup-removal replay and C2C state
   handoff.

2. **Make the printer trace authoritative for file numbers.** Extend the
   metadata pass (or add a dedicated debug metadata pass) to accept
   `state.all_files`, execute the same body + GNU epilogue file enumeration as
   the final renderer, and return the exact filename-to-number table before
   `close_filenames` clears it. Bind `gnu_file_loc` to that table. Remove the
   sorted-list shortcut from Runtime. Add a guard with program-order `z.c` plus
   alphabetically earlier `a.h`.

3. **Add one production GNU/x86 configuration constructor.** Derive all
   `Dwarfgen.Configuration` fields from the existing Machine/Cutil/Version and
   driver configuration, obtain `cwd` in the IO layer, use
   `Ptrofs.to_int` for stack offsets, and construct a GNU target whose file
   callback is replaced by the authoritative table from step 2. Keep Diab out
   of the live x86 branch.

4. **Add a debug-aware finishing API without breaking compatibility.** Keep
   `finish_csyntax` unchanged for existing pure callers. Add
   `finish_csyntaxWithDebug` taking the completed `C2C.State`, extended printer
   atoms, concrete generation inputs, and optional source bindings. Internally
   call `Asmexpand.expand_programWithDebug`, then the fixed GNU DebugToAsm path.
   Preserve the existing `Errmsg` rendering and distinct generation errors.

5. **Switch only the executable `compileCFile` call site.** When `option_g` is
   true, pass `translation.c2cState` to the new path; when false, retain the
   exact current legacy path. Select GNU through
   `DebugInit.init flags config.gnuToolchain`; reject unsupported Diab rather
   than falling back silently. Import the stabilized Runtime module only after
   this call site and its root import are ready.

6. **Add non-regression properties and external validation.** At minimum:

   - program projection of debug-aware expansion equals legacy expansion;
   - `-g0` output is byte-for-byte unchanged;
   - dry metadata and final render agree on function labels, source labels,
     sections, and file numbers;
   - multi-file/header source locations point at the correct `.file` number;
   - `-g1/-g2/-g3` control globals, locals, and locations as in Dwarfgen;
   - custom function sections and printed-symbol filtering survive;
   - GNU `as` accepts the output and `readelf`/`objdump` decode a CompCert
     producer compile unit containing `DW_TAG_subprogram`, formal parameter,
     and local-variable DIEs;
   - the existing assembler/run and dump-failure tests remain unchanged.

This sequence is minimal because it reuses every existing collector,
Asmexpand hook, generator, and printer module; it adds only the missing
authoritative filename receipt, concrete target configuration, and the one
driver call-site handoff.

## Bottom line

The x86 hook implementation itself is ready for integration. The unsafe step
would be to wire the new Runtime directly today: doing so would still require
invented configuration and would generate wrong GNU file references for some
multi-file programs. Fix the dependency seed and file-number receipt first,
then connect the completed C2C state at `compileCFile`. The semantic proof
boundary remains exactly where it was: before Asmexpand.

