# Asmexpand (x86/Asmexpand.ml, backend/Asmexpandaux.ml)

Port of CompCert's x86 pseudo-instruction / builtin expander.  This is
OCaml in CompCert (unverified there too): it runs after the verified
pipeline (`Asmgen`) and before printing.  No proofs live here.

Files:
- `LCC/Backend/Asmexpandaux.lean` — port of
  `/home/degen2/lcc/backend/Asmexpandaux.ml` (+ `.mli`): emitter state,
  fresh labels, debug-annotation expansion, branch relaxation functor.
- `LCC/X86/Asmexpand.lean` — port of `/home/degen2/lcc/x86/Asmexpand.ml`
  (704 lines): frame (de)allocation, every builtin, variadic-call fixup,
  DWARF register numbering, `expand_function` / `expand_fundef` /
  `expand_program`.

Build: `lake build LCC.Backend.Asmexpandaux` and `lake build LCC.X86.Asmexpand`
both green (Lean 4.32.1).  Zero `sorry`, zero `axiom`, no `native_decide` /
`bv_decide`.  The small-copy loop is now structurally recursive over explicit
fuel derived from the requested byte count, so this module no longer relies on
Lean's partial-definition escape for that code-generation path. The generic
branch-relaxation loop is also totalized with CompCert's `PrimIter` bound;
exhaustion returns the current function, matching the source iterator's
bounded failure boundary. `LCC.lean` not touched; the import lines to add after
`import LCC.X86.Asmgen` (Asmexpand imports Asmgen) are:

```lean
import LCC.Backend.Asmexpandaux
import LCC.X86.Asmexpand
```

Entry point: `LCC.Asmexpand.expand_program [CompilerOptions]
[InternStringOracle] (hooks : DebugHooks := {}) (p : Asm.program) :
Res Asm.program` — same shape as the OCaml
`expand_program : Asm.program -> Asm.program Errors.res`.

Debug-aware companion: `LCC.Asmexpand.expand_programWithDebug p state debug`
returns `Res ExpansionResult`, pairing the expanded program with the final
`DebugInformation.State`.  It traverses definitions in source order and uses
`DebugHooks.ofDebugInformation` to adapt the five source callbacks to the pure
`DebugInformation.Implem` state-passing API.  The existing `expand_program`
signature and its default no-op hooks remain unchanged.

Three kernel `#guard`s run a synthetic debug-enabled function through that
companion API.  They check that scope open/close yields label range 1–3, live
range start/end yields 1–2, and the later stack-variable callback installs its
function-wide location in the returned collector state.

## Design

OCaml global `ref`s → a record threaded through a state monad:

| OCaml | Lean |
|---|---|
| `current_code : instruction list ref` | `Emitter.current_code` (reversed, as in OCaml) |
| `current_function : coq_function ref` | `Emitter.current_function` |
| `next_label : label option ref` | `Emitter.next_label` |
| `Asmexpand.current_function_stacksize : int64 ref` and `PrintAsmaux.current_function_stacksize : int32 ref` | `Emitter.current_function_stacksize : Int` (one field for both) |
| `exception Error`, `invalid_arg`, `assert false` | `throw : String` in `EmitM := StateT Emitter (Except String)` |
| `Camlcoq.intern_string` | `class InternStringOracle` (`String → Ident`), supplied by the executable driver, like `SelectOp.SymbolRelocationOracle` |
| `Debug.open_scope` / `close_scope` / `start_live_range` / `end_live_range` / `stack_variable` | `DebugHooks` record of `EmitM` callbacks, default = no-op; `DebugHooks.ofDebugInformation` threads the real collector state |
| `!Clflags.option_g` | `Compopts.debug ()` via `[CompilerOptions]` |

`expand_function` wraps `EmitM.run'` and maps any `throw` to
`Errors.Error (msg s)`.

## Coverage — `Asmexpandaux.ml`

| OCaml | Lean | Status |
|---|---|---|
| `emit` | `emit` | done |
| `new_label` (on-demand scan, `P.lt`/`P.succ`) | `new_label` | done |
| `dummy_function`, `set_current_function`, `get_current_function`, `get_current_function_args`, `is_current_function_variadic`, `get_current_function_sig` | same names | done |
| `expand_scope` | `expand_scope hooks …` | done |
| `translate_annot` | `translate_annot` | done |
| `builtin_nop`, `lbl_follows` | same | done |
| `expand_debug` (kinds 1–6, `move_debug`) | `expand_debug_fuel` + `expand_debug hooks …` | done; explicit instruction fuel |
| `expand_simple` | `expand_simple` | done |
| `expand` | `expand [CompilerOptions]` | done |
| `BRANCH_INFORMATION`, `Branch_relaxation` (`set_label_positions`, `get_label_position`, `need_relaxation`, `do_relaxation`, `relaxation`) | `BranchInformation` structure + `Branch_relaxation.*` | done; fixpoint worker now follows the OCaml stop/relax condition (not instantiated by x86, as in CompCert) |

## Coverage — `Asmexpand.ml`

| OCaml | Lean | Status |
|---|---|---|
| `_0 … _8`, `_0z … _16z`, `stack_alignment` | same | done |
| `align`, `sp_adjustment_32`, `sp_adjustment_elf64`, `sp_adjustment_win64` | same | done |
| `expand_annot_val` | same | done |
| `offset_addressing`, `linear_addr`, `global_addr` | same | done |
| `emit_leaq` (via `Asmgen.normalize_addrmode_64`), `emit_lea` | same | done |
| `addressing_of_builtin_arg` | same (`assert false` → `throw`) | done |
| `expand_builtin_memcpy_small` (inner `copy`) | `memcpy_small_copy_fuel` + `memcpy_small_copy` + `expand_builtin_memcpy_small` | done; kernel-checked fuel |
| `expand_builtin_memcpy_big` | same | done; the source-level `movsq?` TODO is intentionally preserved |
| `expand_builtin_memcpy` (≤ 32 small / > 32 big) | same | done |
| `expand_builtin_vload_common`, `expand_builtin_vload` | same | done |
| `expand_builtin_vstore_common`, `expand_builtin_vstore` | same | done |
| `next_arg_locations` (SysV: 6 int regs, 8 XMM, 8-byte stack slots) | same | done |
| `current_function_stacksize` | `get_/set_current_function_stacksize` | done |
| `expand_builtin_va_start_32` / `_elf64` / `_win64` | same | done |
| `expand_fma` | same | done |
| `expand_builtin_inline` | same | done (table below) |
| `fixup_funcall_elf64`, `copy_fregs_to_iregs`, `fixup_funcall_win64`, `fixup_funcall` | same | done |
| `expand_instruction` (`Pallocframe`, `Pfreeframe`, `Pjmp_s/r`, `Pcall_s/r`, `Pbuiltin`, passthrough) | same | done |
| `int_reg_to_dwarf_32/64`, `int_reg_to_dwarf`, `float_reg_to_dwarf_32/64`, `float_reg_to_dwarf`, `preg_to_dwarf` | same | done |
| `expand_function`, `expand_fundef`, `expand_program` | same | done |

### Builtins (`expand_builtin_inline`)

Supported — exactly the OCaml case list:

- integer: `__builtin_bswap`, `__builtin_bswap32`, `__builtin_bswap64`
  (reg and splitlong forms), `__builtin_bswap16`, `__builtin_clz`,
  `__builtin_clzl`, `__builtin_clzll` (reg and splitlong forms),
  `__builtin_ctz`, `__builtin_ctzl`, `__builtin_ctzll` (reg and splitlong)
- float: `__builtin_fsqrt`, `__builtin_sqrt`, `__builtin_fmadd`,
  `__builtin_fmsub`, `__builtin_fnmadd`, `__builtin_fnmsub`
- 64-bit-on-32-bit: `__builtin_negl`, `__builtin_addl`, `__builtin_subl`,
  `__builtin_mull`
- memory: `__builtin_read16_reversed`, `__builtin_read32_reversed`,
  `__builtin_write16_reversed`, `__builtin_write32_reversed`
- varargs: `__builtin_va_start` (argument must be in RDX)
- `__builtin_membar` (no code), `__builtin_nop` (`Pnop`),
  `__builtin_unreachable` (no code)

Other `Pbuiltin` external functions: `EF_vload` / `EF_vstore` /
`EF_memcpy` / `EF_annot_val` expanded; `EF_annot`, `EF_debug`,
`EF_inline_asm` passed through unchanged; any other `EF_*` (e.g.
`EF_external`, `EF_malloc`) inside a `Pbuiltin` → error (OCaml
`assert false`).

Unsupported / not applicable:
- Any other `__builtin_*` name → `Error "unrecognized builtin <name>"`,
  as in OCaml.
- `__builtin_fmin` / `__builtin_fmax` are **not** in the x86
  `Asmexpand.ml`; on this target they are `Builtins1.v` platform builtins
  handled earlier (`LCC/X86/Builtins1.lean`), so nothing to port here.
  `Pmaxsd` / `Pminsd` exist in `Asm.lean` but are not emitted by this
  file, mirroring CompCert.
- `__builtin_annot_intval` is spelled `EF_annot_val` and is handled.

## Deviations from the OCaml

- **Errors.**  OCaml `expand_function` catches only `Asmexpand.Error`;
  `invalid_arg` (va_start in non-variadic function, ill-formed fma) and
  `assert false` (ill-formed args, unexpected registers, register
  mappings) would abort `ccomp`.  In Lean every failure is a `throw` and
  surfaces uniformly as `Errors.Error [MSG s]`.
- **`align`.**  OCaml `land (-a)` is written as `a * (n / a)` (Lean's
  `Int./` is Euclidean = floor for `a > 0`; checked `(-8)/16 = -1`).
  Only used with `a = 16`.
- **`Clflags.option_ffpu`.**  Not part of `CompilerOptions`; the
  `Pmovsq` branch of `memcpy_small` is dead on `ptr64 = true` (the
  `sz ≥ 8 && Archi.ptr64` branch always fires first), so it is compiled
  with `ffpu := true`.
- **`movsq?`.**  The x86 CompCert instruction type has no string
  `movsq` instruction (`Prep_movsl` is the only repeated string move).
  `Pmovsq_rm`/`Pmovsq_mr` are scalar XMM `movq` transfers, not string
  moves.  Therefore `expand_builtin_memcpy_big` deliberately remains
  the OCaml implementation: adding a `movsq` path here would require
  changing the instruction semantics and printer, and would not be a
  parity-preserving `Asmexpand` change.
- **`intern_string`.**  No global atom table in LCC; `InternStringOracle`
  must be supplied by the driver (the only string interned is
  `"__compcert_va_saveregs"`).  `PrintAsmaux.lean` has the reverse map
  (`Config.atomTable : Ident → String`).
- **`Branch_relaxation.get_label_position`** returns `0` for an unknown
  label instead of `invalid_arg`, because `BRANCH_INFORMATION.need_relaxation`
  takes a pure `label → int`.  Unreachable on well-formed code; the x86
  target does not instantiate the functor anyway.
- **DWARF maps** return `-1` where OCaml has `assert false`
  (`int_reg_to_dwarf_32` on R8–R15, `float_reg_to_dwarf_32` on
  XMM8–XMM15, `preg_to_dwarf` on PC/ST0/CR/RA); these are the dead 32-bit
  tables or registers that never appear in debug annotations.
- **Debug state.** `expand_debug` keeps its code-shaping behaviour (label
  materialisation, dropping kind-2, `move_debug`) and routes the five
  `Debug.*` calls through `DebugHooks`.  The compatibility path still defaults
  to no-op hooks; `expand_programWithDebug` installs the source-faithful
  `DebugInformation` hooks and returns their final explicit state.
- 32-bit and win64 code paths (`sp_adjustment_32`, `_win64`,
  `va_start_32/win64`, `fixup_funcall_win64`, the `Pleal`/`Psubl_ri`
  frame code) are ported verbatim but dead (`Archi.ptr64 = true`,
  `Archi.win64 = false` are definitions in `LCC/X86/Archi.lean`).

## Gotchas

- `Emitter.current_code` is **reversed** (OCaml conses); only
  `get_current_function` reverses it.
- `set_current_function` does not reset `current_function_stacksize`
  (nor does OCaml); `Pallocframe` always runs before `va_start` in a
  well-formed function.
- `new_label` starts at `max label in fn_code + 1` (or 1), computed
  lazily on first use per function.
- `Pcfi_adjust` takes an `Int32`, `Psubq_ri` an `Int64`; the OCaml
  passes the same `Z` to both (`I32.repr` / `I64.repr` here).
- `sp_adjustment_elf64` for variadic functions: `ofs = align (sz - 8) 16`
  can be negative for tiny `sz` (OCaml does the same).
- Structure-instance literals in Lean are column-sensitive; keep
  `{ sig_args := …, sig_res := …, sig_cc := … }` on one line or aligned.

## Sanity check (scratch, not committed)

`expand_function` on a synthetic variadic function (`Pallocframe 24`,
`va_start`, memcpy 12 and 45, `vload Mint16signed` from a global,
`vstore Mfloat64`, `clzll`, `fmadd` with a fresh result register,
`annot_val`, `EF_annot` kind 2 followed by a label, a variadic
`Pcall_s`, an `EF_inline_asm`, `Pfreeframe`) produced:
`subq $200,%rsp; .cfi_adjust 200; leaq 16(%rsp),%r10; call
__compcert_va_saveregs; leaq 208(%rsp),%rax; movq %rax,0(%rsp)`, then
`gp_offset=8, fp_offset=64, overflow=208(%rsp), reg_save=16(%rsp)`,
`movq 8(%rsp)→%rcx→0(%rdi); movl 16(%rsp)→%rcx→8(%rdi)`, `movl $11,%ecx;
rep movsl; movsb`, `movswl sym+4,%eax`, `movsd %xmm3,0(%rbx)`, `bsrq;
xorl $63`, `movsd %xmm2,%xmm4; vfmadd231sd`, `EF_annot + movl %eax,%ebx`,
`nop` before the label, `movl $1,%eax` before the call, inline asm
unchanged, `addq $200,%rsp` — all as CompCert emits.  An unknown builtin
yields `Error ["unrecognized builtin __builtin_bogus"]`.
