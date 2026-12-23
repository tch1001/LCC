# AArch64 passes in front of Linear

The verified pipeline starts at the language named in the latest section and
ends at unexpanded AArch64 assembly, for the Linux (AAPCS64) and Apple ABIs.

## How the passes are specialised

CompCert has one copy of `backend/*.v` and compiles it against the `Op`,
`Machregs` and `Conventions1` of the configured architecture. LCC/Backend is
that copy, fixed to x86-64. There were two ways to get the AArch64 one.

* **Parameterise LCC/Backend** over an architecture class. This changes the
  definitions behind `LCC.Compiler.transf_c_program_correct`, 100,000 lines of
  proofs that rely on case analysis over the concrete `Operation`, `Mreg` and
  `Addressing` types, and the compiled code of the production driver. The rule
  that the production compiler and its theorem stay as they are excludes it.
* **Specialised copies**, as CompCert's configure step makes them. This is
  what is done here, by a script instead of by hand.

`tools/specialise.py aarch64` writes `LCC/AArch64/<Module>.lean` from
`LCC/Backend/<Module>.lean`: namespace, imports, the ABI argument of
`loc_arguments`, and the edits listed with their reasons in
`tools/specialise_aarch64.py`. Each edit must match an exact number of times.
`--check` fails if a committed file differs from the output, so the copies
cannot drift from the x86-64 source unnoticed. The script is not trusted: the
results are ordinary Lean files and the kernel checks every proof again.

A third target reuses this by adding `tools/specialise_<target>.py`, once it has:

* `Op`, `Machregs`, `Conventions1`, `Locations`, `Conventions`, `Linear` in its
  own namespace (the ABI instance is optional);
* `OpCompat`: the lemmas of Op.v about injection, `lessdef`, preservation of
  symbols and typing, under the names LCC/X86/Op.lean uses;
* `ExternalCalls`: generated from Common/Events for the target's builtins.

`LCC/Target/VerifiedPass.lean` is independent of the target. A `VerifiedPass`
is a relation between programs with a proof that it commutes with linking and
gives a forward simulation. Passes compose with `bind`, optional passes with
`optional`, and the backward simulation, behavior preservation and separate
compilation follow once for all compositions.

## 2026-12-24: LTL to unexpanded assembly

`LtlBackend.compile` runs Tunneling, Linearize, CleanupLabels, Debugvar (with
`-g`), Stacking and Asmgen. For every success:

* `compile_forward`, `compile_backward`: simulations between `LTL.semantics`
  and `Asm.semantics`, both ways;
* `separate_correct`: units compiled one by one link to the compilation of the
  linked source, with the same simulations.

Premises: the `ExternalCalls` interface, the symbol placement decisions and
the `Asm.Relocation` model of `LinearBackend`, and one ABI for all units. The
block numbering comes from an `EnumerationOracle`, whose answer Linearize
checks. There is no assumption on termination, safety or input.

`tests/AArch64Boundary.lean` follows every definition that the statements
depend on and fails if one belongs to the x86-64 instantiation, apart from the
data model (equal by `rfl`) and the default NaNs (proved unused). This guards
against a name that silently resolves to the x86-64 version.

`tests/AArch64Ltl.lean` compiles LTL programs with loops, branches to branches,
unreachable blocks, jump tables, calls, tail calls and two units, for both ABIs
with and without `-g`, and compares the result of the checked `Linear.run` with
an independent interpreter for the generated assembly.

## 2026-12-24: RTL to LTL

`RtlBackend.compile` puts register allocation in front of `LtlBackend`, with
the same theorems for `RTL.semantics`: `compile_forward`, `compile_backward`,
`separate_correct`. As in CompCert this is a translation validation. The
validator `Allocation.check_function` and its proof are specialised to the
target, and the simulation holds for every allocation it accepts, whatever the
`RegallocOracle` computes. The allocator itself (`Regalloc`, `IRC`,
`Splitting`, `XTL`) is not trusted; it is the shared port with the target's
registers, without the debugging trace.

`LCC/Target/Evaluator.lean` runs silent programs of any small-step semantics
for a bounded number of steps. `Evaluator.Valid.run_correct`: a result is the
only behavior of the program. RTL (`RTL.evaluator`) and assembly
(`Asm.evaluator`) have valid evaluators; external calls are outside of them.

`tests/AArch64Rtl.lean` runs RTL programs in RTL, Linear and assembly, for both
ABIs: recursion, more live integer and floating-point variables than registers,
twelve parameters in a parallel move with a cycle, 64-bit tail calls, arrays,
indirect calls, jump tables and separately compiled units. It checks that the
validator refuses changed allocations (wrong constant, operand, scratch
register, jump table order, frame size, entry point and spill slot).

## 2026-12-24: the first RTL passes

`OptBackend.compile` adds Tailcall (with `optim_tailcalls`), Inlining, Renumber
and Unusedglob in front of `RtlBackend`, in the order of
`Compiler.transf_rtl_program`. Constprop, CSE and Deadcode are left out so far.
`compile_forward` and `compile_backward` are as before, for every choice of the
`InliningOracle`. Inlining and Unusedglob depend on the whole unit, so
`separate_correct` now says that the compiled units link and that the result
simulates the linked source, not that it is the compilation of the linked
source. `LCC.Target.SoundTranslation` composes such passes.

The end of `tests/AArch64Rtl.lean` runs the programs through these passes, with
the real inlining heuristic and with one that expands every call, and checks
the numbers of remaining definitions, calls and tail calls.

Commands, all through `lean-job`:

    python3 tools/specialise.py aarch64 --check
    lake build LCC.AArch64
    lake env lean tests/AArch64Rtl.lean
    lake env lean tests/AArch64Ltl.lean
    lake env lean tests/AArch64Boundary.lean
    lake env lean tests/AArch64Stacking.lean

Next: RTLgen and Selection, then Constprop, CSE and Deadcode.
