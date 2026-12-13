# Post-parity x86-64 Asmexpand

## 2026-12-14 — Closed-program translation validation

`LCC.X86.AsmexpandProof.Machine` uses LCC's existing values, block memory,
registers, instruction indices and ordinary `Asm.exec_instr` semantics. Calls
push the next PC at RSP−8, returns load the PC at RSP and add 8, and the
model executes `Psubq_ri`, `Pcfi_adjust` and `Pnop`. The initial stack is a
fresh 8 MiB block with the outer null return address at its high end. The
final PC must be null, RAX an integer and the stack offset back at the top.
A target step uses the actual function, PC and instruction lookup. Jumps
resolve labels in the expanded code. Unexpanded frames, uninterpreted
builtins and external functions are stuck.

`LCC.X86.AsmexpandProof` establishes `expand_program_match`,
`symbols_preserved` and `init_mem_preserved` without execution assumptions for
any successful `Asmexpand.expand_program hooks`. The public
`expand_program_correct` requires `expand_program {} p = .ok tp` and
`check fuel p tp = true`. The executable validator accepts only if source
and target reach the same final int by silent internal steps. Its fuel bounds
validation only. The proof reconstructs source steps under any
`[ExternalCalls]` and uses decreasing target fuel to cover every possible
target step in `Smallstep.BackwardSimulation`. The source can take the entire
silent path at the final-state obligation. This is a closed-program result
about observable termination, with no instruction-by-instruction register
or memory correspondence implied.

The compiler CLI does not invoke this optional check. Divergence, exhausting
the bound, failure to initialize, unsupported instructions or observable
interactions yield no certificate. The target remains a CompCert-style
model with instruction PCs and abstract values, prior to assembly printing,
encoding, relocation and hardware. No claim is made for `expand_programWithDebug`
or arbitrary successful expansions. Next prove non-variadic frame effects
and label relocation without running either whole program.

Verification in the dedicated worktree via `/home/degen2/lcc-worktrees/lean-job`:

- `lake build LCC.X86.AsmexpandProof.Machine LCC.X86.AsmexpandProof` and
  `lake build LCC` passed.
- `lake env lean tests/AsmexpandProof.lean` passed the generated
  `PipelineTest.program` backend, a nested padded frame with a call and a
  conditional loop and unconditional jump, and negative cases for low fuel,
  unexpanded frames and unequal results. Guards are executable regressions.
- `#print axioms` for the three structural theorems above, `sourceRun_sound`
  and `expand_program_correct` returned exactly
  `[propext, Classical.choice, Quot.sound]`.
