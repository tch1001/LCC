/-
  LCC — Lean C Compiler
  Port of x86/Asmexpand.ml (OCaml, unverified in CompCert too) — expanding
  built-ins and some pseudo-instructions by rewriting of the x86 assembly
  code.  Source of truth: /home/degen2/lcc/x86/Asmexpand.ml (704 lines).

  UNVERIFIED GLUE: applied after the verified pipeline (`Asmgen`) and
  before printing.  No proofs live here.  Progress notes:
  docs/progress/Asmexpand.md.

  Target is x86-64 ELF/SysV (`Archi.ptr64 = true`, `Archi.win64 = false`,
  `LCC/X86/Archi.lean`); the `Archi.ptr64`/`Archi.win64` branches of the
  OCaml are kept where cheap, so the dead 32-bit/win64 code paths remain
  readable next to their source.

  OCaml mutable state → `Asmexpandaux.Emitter` threaded through
  `Asmexpandaux.EmitM` (`StateT Emitter (Except String)`).  OCaml
  `raise (Error s)` / `invalid_arg` / `assert false` → `throw s`.
-/
import LCC.X86.Asmgen
import LCC.Backend.Asmexpandaux

namespace LCC
namespace Asmexpand

open Asm Asmexpandaux
open Ireg Freg

/-! ## Useful constants and helper functions -/

/-- `_0 = Integers.Int.zero`. -/
def _0 : Int32 := I32.zero
/-- `_1 = Integers.Int.one`. -/
def _1 : Int32 := I32.one
/-- `_2`. -/
def _2 : Int32 := I32.repr 2
/-- `_4`. -/
def _4 : Int32 := I32.repr 4
/-- `_8`. -/
def _8 : Int32 := I32.repr 8

/-- `_0z = Z.zero`. -/
def _0z : Int := 0
/-- `_1z`. -/
def _1z : Int := 1
/-- `_2z`. -/
def _2z : Int := 2
/-- `_4z`. -/
def _4z : Int := 4
/-- `_8z`. -/
def _8z : Int := 8
/-- `_16z`. -/
def _16z : Int := 16

/-- `stack_alignment ()`. -/
def stack_alignment (_ : Unit) : Int := 16

/-! ### SP adjustment to allocate or free a stack frame -/

/-- `align n a`: OCaml `(n + a - 1) land (-a)` for `n ≥ 0`, `n land (-a)`
    otherwise.  `a` is always a positive power of two (16), for which
    `x land (-a) = a * ⌊x / a⌋`; core Lean has no `Int.land`, so the
    floor-division form is used (`Int./` is Euclidean = floor for `a > 0`). -/
def align (n a : Int) : Int :=
  if n ≥ 0 then a * ((n + a - 1) / a) else a * (n / a)

/-- `sp_adjustment_32 sz`. -/
def sp_adjustment_32 (sz : Int) : Int :=
  -- Preserve proper alignment of the stack
  let sz := align sz (stack_alignment ())
  -- The top 4 bytes have already been allocated by the "call" instruction.
  sz - 4

/-- `sp_adjustment_elf64 sz`: returns `(sp adjustment, offset of the
    register save area or -1)`. -/
def sp_adjustment_elf64 (sz : Int) : EmitM (Int × Int) := do
  if ← is_current_function_variadic then
    -- If variadic, add room for register save area, which must be 16-aligned
    let ofs := align (sz - 8) 16
    let sz := ofs + 176 /- save area -/ + 8 /- return address -/
    -- Preserve proper alignment of the stack
    let sz := align sz 16
    -- The top 8 bytes have already been allocated by the "call" instruction.
    return (sz - 8, ofs)
  else
    -- Preserve proper alignment of the stack
    let sz := align sz 16
    -- The top 8 bytes have already been allocated by the "call" instruction.
    return (sz - 8, -1)

/-- `sp_adjustment_win64 sz`. -/
def sp_adjustment_win64 (sz : Int) : Int :=
  -- Preserve proper alignment of the stack
  let sz := align sz 16
  -- The top 8 bytes have already been allocated by the "call" instruction.
  sz - 8

/-! ## Built-ins

  They come in two flavors:
  - annotation statements: take their arguments in registers or stack
    locations; generate no code;
  - inlined by the compiler: take their arguments in arbitrary registers;
    preserve all registers except ECX, EDX, XMM6 and XMM7. -/

/-! ### Handling of annotations -/

/-- `expand_annot_val kind txt targ args res`. -/
def expand_annot_val (kind : Pos) (txt : String) (targ : Typ)
    (args : List (BuiltinArg preg)) (res : BuiltinRes preg) : EmitM Unit := do
  emit (.Pbuiltin (.EF_annot kind txt [targ]) args .BR_none)
  match args, res with
  | [.BA (.IR src)], .BR (.IR dst) =>
    if dst ≠ src then emit (.Pmov_rr dst src)
  | [.BA (.FR src)], .BR (.FR dst) =>
    if dst ≠ src then emit (.Pmovsd_ff dst src)
  | _, _ =>
    throw "ill-formed __builtin_annot_intval"

/-! ### Operations on addressing modes -/

/-- `offset_addressing (Addrmode(base, ofs, cst)) delta`. -/
def offset_addressing : addrmode → Int → addrmode
  | .Addrmode base ofs cst, delta =>
    .Addrmode base ofs
      (match cst with
       | .inl n => .inl (n + delta)
       | .inr (id, n) => .inr (id, POfs.add n (POfs.repr delta)))

/-- `linear_addr reg ofs = Addrmode(Some reg, None, Coq_inl ofs)`. -/
def linear_addr (reg : ireg) (ofs : Int) : addrmode :=
  .Addrmode (some reg) none (.inl ofs)

/-- `global_addr id ofs = Addrmode(None, None, Coq_inr(id, ofs))`. -/
def global_addr (id : Ident) (ofs : Ptrofs) : addrmode :=
  .Addrmode none none (.inr (id, ofs))

/-- `emit_leaq r addr`: a "leaq" instruction that does not overflow. -/
def emit_leaq (r : ireg) (addr : addrmode) : EmitM Unit :=
  match Asmgen.normalize_addrmode_64 addr with
  | (addr, none) =>
    emit (.Pleaq r addr)
  | (addr, some delta) => do
    emit (.Pleaq r addr)
    emit (.Paddq_ri r delta)

/-- `emit_lea r addr`: pseudo "lea" instruction for 32/64 bit
    compatibility. -/
def emit_lea (r : ireg) (addr : addrmode) : EmitM Unit :=
  if Archi.ptr64 then emit_leaq r addr else emit (.Pleal r addr)

/-- `addressing_of_builtin_arg`: translate a builtin argument into an
    addressing mode (OCaml `assert false` → error). -/
def addressing_of_builtin_arg : BuiltinArg preg → EmitM addrmode
  | .BA (.IR r) => pure (linear_addr r 0)
  | .BA_addrstack ofs => pure (linear_addr RSP (POfs.unsigned ofs))
  | .BA_addrglobal id ofs => pure (global_addr id ofs)
  | .BA_addptr (.BA (.IR r)) (.BA_int n) => pure (linear_addr r (I32.signed n))
  | .BA_addptr (.BA (.IR r)) (.BA_long n) => pure (linear_addr r (I64.signed n))
  | _ => throw "Asmexpand.addressing_of_builtin_arg: unsupported builtin argument"

/-! ### Handling of memcpy

  Unaligned memory accesses are quite fast on IA32, so use large memory
  accesses regardless of alignment. -/

/-- Total version of the inner `copy src dst sz` loop from
    `expand_builtin_memcpy_small`.  The OCaml loop decreases a nonnegative
    size by at least one on every recursive call.  We expose that measure as
    explicit fuel, so termination is checked by the kernel instead of being
    hidden behind `partial def`.  The public wrapper supplies `sz.toNat + 1`;
    the zero-fuel branch is therefore unreachable for the intended call but
    remains an explicit error for malformed direct uses. -/
private def memcpy_small_copy_fuel (fuel : Nat) (ffpu : Bool)
    (src dst : addrmode) (sz : Int) : EmitM Unit :=
  match fuel with
  | 0 => throw "Asmexpand.memcpy_small_copy: fuel exhausted"
  | fuel + 1 => do
    if sz ≥ 8 && Archi.ptr64 then
      emit (.Pmovq_rm RCX src)
      emit (.Pmovq_mr dst RCX)
      memcpy_small_copy_fuel fuel ffpu
        (offset_addressing src _8z) (offset_addressing dst _8z) (sz - 8)
    else if sz ≥ 8 && ffpu then
      emit (.Pmovsq_rm XMM7 src)
      emit (.Pmovsq_mr dst XMM7)
      memcpy_small_copy_fuel fuel ffpu
        (offset_addressing src _8z) (offset_addressing dst _8z) (sz - 8)
    else if sz ≥ 4 then
      emit (.Pmovl_rm RCX src)
      emit (.Pmovl_mr dst RCX)
      memcpy_small_copy_fuel fuel ffpu
        (offset_addressing src _4z) (offset_addressing dst _4z) (sz - 4)
    else if sz ≥ 2 then
      emit (.Pmovw_rm RCX src)
      emit (.Pmovw_mr dst RCX)
      memcpy_small_copy_fuel fuel ffpu
        (offset_addressing src _2z) (offset_addressing dst _2z) (sz - 2)
    else if sz ≥ 1 then
      emit (.Pmovb_rm RCX src)
      emit (.Pmovb_mr dst RCX)
      memcpy_small_copy_fuel fuel ffpu
        (offset_addressing src _1z) (offset_addressing dst _1z) (sz - 1)
    else
      pure ()

/-- The OCaml-compatible entry point for the small-copy loop. -/
def memcpy_small_copy (ffpu : Bool) (src dst : addrmode) (sz : Int) :
    EmitM Unit :=
  memcpy_small_copy_fuel (sz.toNat + 1) ffpu src dst sz

/-- `expand_builtin_memcpy_small sz al src dst`. -/
def expand_builtin_memcpy_small (sz _al : Int) (src dst : BuiltinArg preg) :
    EmitM Unit := do
  let src ← addressing_of_builtin_arg src
  let dst ← addressing_of_builtin_arg dst
  memcpy_small_copy (ffpu := true) src dst sz

/-- `expand_builtin_memcpy_big sz al src dst`. -/
def expand_builtin_memcpy_big (sz _al : Int) (src dst : BuiltinArg preg) :
    EmitM Unit := do
  if src ≠ .BA (.IR RSI) then emit_lea RSI (← addressing_of_builtin_arg src)
  if dst ≠ .BA (.IR RDI) then emit_lea RDI (← addressing_of_builtin_arg dst)
  -- TODO: movsq?
  emit (.Pmovl_ri RCX (I32.repr (sz / 4)))
  emit .Prep_movsl
  if sz % 4 ≥ 2 then emit .Pmovsw
  if sz % 2 ≥ 1 then emit .Pmovsb

/-- `expand_builtin_memcpy sz al args`. -/
def expand_builtin_memcpy (sz al : Int) (args : List (BuiltinArg preg)) :
    EmitM Unit := do
  let (dst, src) ←
    match args with
    | [d, s] => pure (d, s)
    | _ => throw "Asmexpand.expand_builtin_memcpy: ill-formed arguments"
  if sz ≤ 32 then expand_builtin_memcpy_small sz al src dst
  else expand_builtin_memcpy_big sz al src dst

/-! ### Handling of volatile reads and writes -/

/-- `expand_builtin_vload_common chunk addr res`. -/
def expand_builtin_vload_common (chunk : MemoryChunk) (addr : addrmode)
    (res : BuiltinRes preg) : EmitM Unit :=
  match chunk, res with
  | .Mbool, .BR (.IR res) | .Mint8unsigned, .BR (.IR res) =>
    emit (.Pmovzb_rm res addr)
  | .Mint8signed, .BR (.IR res) =>
    emit (.Pmovsb_rm res addr)
  | .Mint16unsigned, .BR (.IR res) =>
    emit (.Pmovzw_rm res addr)
  | .Mint16signed, .BR (.IR res) =>
    emit (.Pmovsw_rm res addr)
  | .Mint32, .BR (.IR res) =>
    emit (.Pmovl_rm res addr)
  | .Mint64, .BR (.IR res) =>
    emit (.Pmovq_rm res addr)
  | .Mint64, .BR_splitlong (.BR (.IR res1)) (.BR (.IR res2)) => do
    let addr' := offset_addressing addr _4z
    if !Asmgen.addressing_mentions addr res2 then
      emit (.Pmovl_rm res2 addr)
      emit (.Pmovl_rm res1 addr')
    else
      emit (.Pmovl_rm res1 addr')
      emit (.Pmovl_rm res2 addr)
  | .Mfloat32, .BR (.FR res) =>
    emit (.Pmovss_fm res addr)
  | .Mfloat64, .BR (.FR res) =>
    emit (.Pmovsd_fm res addr)
  | _, _ =>
    throw "Asmexpand.expand_builtin_vload_common: ill-formed volatile load"

/-- `expand_builtin_vload chunk args res`. -/
def expand_builtin_vload (chunk : MemoryChunk) (args : List (BuiltinArg preg))
    (res : BuiltinRes preg) : EmitM Unit :=
  match args with
  | [addr] => do
    expand_builtin_vload_common chunk (← addressing_of_builtin_arg addr) res
  | _ =>
    throw "Asmexpand.expand_builtin_vload: ill-formed arguments"

/-- `expand_builtin_vstore_common chunk addr src tmp`. -/
def expand_builtin_vstore_common (chunk : MemoryChunk) (addr : addrmode)
    (src : BuiltinArg preg) (tmp : ireg) : EmitM Unit :=
  match chunk, src with
  | .Mbool, .BA (.IR src) | .Mint8signed, .BA (.IR src)
  | .Mint8unsigned, .BA (.IR src) =>
    if Archi.ptr64 || Asmgen.low_ireg src then
      emit (.Pmovb_mr addr src)
    else do
      emit (.Pmov_rr tmp src)
      emit (.Pmovb_mr addr tmp)
  | .Mint16signed, .BA (.IR src) | .Mint16unsigned, .BA (.IR src) =>
    emit (.Pmovw_mr addr src)
  | .Mint32, .BA (.IR src) =>
    emit (.Pmovl_mr addr src)
  | .Mint64, .BA (.IR src) =>
    emit (.Pmovq_mr addr src)
  | .Mint64, .BA_splitlong (.BA (.IR src1)) (.BA (.IR src2)) => do
    let addr' := offset_addressing addr _4z
    emit (.Pmovl_mr addr src2)
    emit (.Pmovl_mr addr' src1)
  | .Mfloat32, .BA (.FR src) =>
    emit (.Pmovss_mf addr src)
  | .Mfloat64, .BA (.FR src) =>
    emit (.Pmovsd_mf addr src)
  | _, _ =>
    throw "Asmexpand.expand_builtin_vstore_common: ill-formed volatile store"

/-- `expand_builtin_vstore chunk args`. -/
def expand_builtin_vstore (chunk : MemoryChunk) (args : List (BuiltinArg preg)) :
    EmitM Unit :=
  match args with
  | [addr, src] => do
    let addr ← addressing_of_builtin_arg addr
    expand_builtin_vstore_common chunk addr src
      (if Asmgen.addressing_mentions addr RAX then RCX else RAX)
  | _ => throw "Asmexpand.expand_builtin_vstore: ill-formed arguments"

/-! ### Handling of varargs -/

/-- `next_arg_locations ir fr ofs tyl`: SysV x86-64 argument assignment
    (6 integer registers, 8 XMM registers, 8-byte stack slots). -/
def next_arg_locations (ir fr ofs : Int) : List Typ → Int × Int × Int
  | [] => (ir, fr, ofs)
  | .Tint :: l | .Tlong :: l | .Tany32 :: l | .Tany64 :: l =>
    if ir < 6 then next_arg_locations (ir + 1) fr ofs l
    else next_arg_locations ir fr (ofs + 8) l
  | .Tfloat :: l | .Tsingle :: l =>
    if fr < 8 then next_arg_locations ir (fr + 1) ofs l
    else next_arg_locations ir fr (ofs + 8) l

/-- `current_function_stacksize`: lives in `Emitter.current_function_stacksize`. -/
def get_current_function_stacksize : EmitM Int := do
  return (← get).current_function_stacksize

/-- `current_function_stacksize := v`. -/
def set_current_function_stacksize (v : Int) : EmitM Unit :=
  modify fun s => { s with current_function_stacksize := v }

/-- `expand_builtin_va_start_32 r` (32-bit; unreachable on x86-64).
    `PrintAsmaux.current_function_stacksize` is `Emitter.current_function_stacksize`. -/
def expand_builtin_va_start_32 (r : ireg) : EmitM Unit := do
  if !(← is_current_function_variadic) then
    throw "Fatal error: va_start used in non-vararg function"
  let stacksize ← get_current_function_stacksize
  let ofs : Int32 :=
    I32.add (I32.add (I32.repr stacksize) (I32.repr 4))
      (I32.mul (I32.repr 4)
        (I32.repr (size_arguments (← get_current_function_sig))))
  emit (.Pleal RAX (linear_addr RSP (I32.unsigned ofs)))
  emit (.Pmovl_mr (linear_addr r _0z) RAX)

/-- `expand_builtin_va_start_elf64 r`.  `r` points to the following struct:
    ```
    struct {
      unsigned int gp_offset;
      unsigned int fp_offset;
      void *overflow_arg_area;
      void *reg_save_area;
    }
    ```
    `gp_offset` is initialized to `ir * 8`, `fp_offset` to
    `6 * 8 + fr * 16`, `overflow_arg_area` to `sp + current stacksize + ofs`,
    `reg_save_area` to `sp + current stacksize - 16 - save area size
    (6 * 8 + 8 * 16)`. -/
def expand_builtin_va_start_elf64 (r : ireg) : EmitM Unit := do
  if !(← is_current_function_variadic) then
    throw "Fatal error: va_start used in non-vararg function"
  let (ir, fr, ofs) := next_arg_locations 0 0 0 (← get_current_function_args)
  let stacksize ← get_current_function_stacksize
  let gp_offset : Int32 := I32.repr (ir * 8)
  let fp_offset : Int32 := I32.repr (6 * 8 + fr * 16)
  let overflow_arg_area : Int64 := I64.add (I64.repr stacksize) (I64.repr ofs)
  let reg_save_area : Int64 := I64.sub (I64.repr stacksize) (I64.repr 192)
  if r = RAX then throw "Asmexpand.expand_builtin_va_start_elf64: r = RAX"
  emit (.Pmovl_ri RAX gp_offset)
  emit (.Pmovl_mr (linear_addr r _0z) RAX)
  emit (.Pmovl_ri RAX fp_offset)
  emit (.Pmovl_mr (linear_addr r _4z) RAX)
  emit_leaq RAX (linear_addr RSP (I64.unsigned overflow_arg_area))
  emit (.Pmovq_mr (linear_addr r _8z) RAX)
  emit_leaq RAX (linear_addr RSP (I64.unsigned reg_save_area))
  emit (.Pmovq_mr (linear_addr r _16z) RAX)

/-- `expand_builtin_va_start_win64 r` (Windows x64; unreachable here). -/
def expand_builtin_va_start_win64 (r : ireg) : EmitM Unit := do
  if !(← is_current_function_variadic) then
    throw "Fatal error: va_start used in non-vararg function"
  let num_args : Int := (← get_current_function_args).length
  let stacksize ← get_current_function_stacksize
  let ofs : Int64 := I64.add (I64.repr stacksize) (I64.mul (I64.repr 8) (I64.repr num_args))
  emit_leaq RAX (linear_addr RSP (I64.unsigned ofs))
  emit (.Pmovq_mr (linear_addr r _0z) RAX)

/-! ### FMA operations

  `vfmadd<i><j><k> r1, r2, r3` performs `r1 := ri * rj + rk`, hence
  - `vfmadd132 r1, r2, r3` performs `r1 := r1 * r3 + r2`
  - `vfmadd213 r1, r2, r3` performs `r1 := r2 * r1 + r3`
  - `vfmadd231 r1, r2, r3` performs `r1 := r2 * r3 + r1` -/

/-- `expand_fma args res i132 i213 i231`. -/
def expand_fma (args : List (BuiltinArg preg)) (res : BuiltinRes preg)
    (i132 i213 i231 : freg → freg → freg → Instruction) : EmitM Unit :=
  match args, res with
  | [.BA (.FR a1), .BA (.FR a2), .BA (.FR a3)], .BR (.FR res) =>
    if res = a1 then emit (i132 a1 a3 a2)       -- a1 * a2 + a3
    else if res = a2 then emit (i213 a2 a1 a3)  -- a1 * a2 + a3
    else if res = a3 then emit (i231 a3 a1 a2)  -- a1 * a2 + a3
    else do
      emit (.Pmovsd_ff res a3)
      emit (i231 res a1 a2)                     -- a1 * a2 + res
  | _, _ =>
    throw "ill-formed fma builtin"

/-! ### Handling of compiler-inlined builtins -/

/-- `expand_builtin_inline name args res`. -/
def expand_builtin_inline (name : String) (args : List (BuiltinArg preg))
    (res : BuiltinRes preg) : EmitM Unit :=
  match name, args, res with
  -- Integer arithmetic
  | "__builtin_bswap", [.BA (.IR a1)], .BR (.IR res)
  | "__builtin_bswap32", [.BA (.IR a1)], .BR (.IR res) => do
    if a1 ≠ res then emit (.Pmov_rr res a1)
    emit (.Pbswap32 res)
  | "__builtin_bswap64", [.BA (.IR a1)], .BR (.IR res) => do
    if a1 ≠ res then emit (.Pmov_rr res a1)
    emit (.Pbswap64 res)
  | "__builtin_bswap64", [.BA_splitlong (.BA (.IR ah)) (.BA (.IR al))],
                         .BR_splitlong (.BR (.IR rh)) (.BR (.IR rl)) => do
    if !(ah = RAX && al = RDX && rh = RDX && rl = RAX) then
      throw "Asmexpand: __builtin_bswap64 (splitlong): unexpected registers"
    emit (.Pbswap32 RAX)
    emit (.Pbswap32 RDX)
  | "__builtin_bswap16", [.BA (.IR a1)], .BR (.IR res) => do
    if a1 ≠ res then emit (.Pmov_rr res a1)
    emit (.Pbswap16 res)
  | "__builtin_clz", [.BA (.IR a1)], .BR (.IR res) => do
    emit (.Pbsrl res a1)
    emit (.Pxorl_ri res (I32.repr 31))
  | "__builtin_clzl", [.BA (.IR a1)], .BR (.IR res) => do
    if !Archi.ptr64 then
      emit (.Pbsrl res a1)
      emit (.Pxorl_ri res (I32.repr 31))
    else
      emit (.Pbsrq res a1)
      emit (.Pxorl_ri res (I32.repr 63))
  | "__builtin_clzll", [.BA (.IR a1)], .BR (.IR res) => do
    emit (.Pbsrq res a1)
    emit (.Pxorl_ri res (I32.repr 63))
  | "__builtin_clzll", [.BA_splitlong (.BA (.IR ah)) (.BA (.IR al))], .BR (.IR res) => do
    let lbl1 ← new_label
    let lbl2 ← new_label
    emit (.Ptestl_rr ah ah)
    emit (.Pjcc .Cond_e lbl1)
    emit (.Pbsrl res ah)
    emit (.Pxorl_ri res (I32.repr 31))
    emit (.Pjmp_l lbl2)
    emit (.Plabel lbl1)
    emit (.Pbsrl res al)
    emit (.Pxorl_ri res (I32.repr 63))
    emit (.Plabel lbl2)
  | "__builtin_ctz", [.BA (.IR a1)], .BR (.IR res) =>
    emit (.Pbsfl res a1)
  | "__builtin_ctzl", [.BA (.IR a1)], .BR (.IR res) =>
    if !Archi.ptr64 then emit (.Pbsfl res a1)
    else emit (.Pbsfq res a1)
  | "__builtin_ctzll", [.BA (.IR a1)], .BR (.IR res) =>
    emit (.Pbsfq res a1)
  | "__builtin_ctzll", [.BA_splitlong (.BA (.IR ah)) (.BA (.IR al))], .BR (.IR res) => do
    let lbl1 ← new_label
    let lbl2 ← new_label
    emit (.Ptestl_rr al al)
    emit (.Pjcc .Cond_e lbl1)
    emit (.Pbsfl res al)
    emit (.Pjmp_l lbl2)
    emit (.Plabel lbl1)
    emit (.Pbsfl res ah)
    emit (.Paddl_ri res (I32.repr 32))
    emit (.Plabel lbl2)
  -- Float arithmetic
  | "__builtin_fsqrt", [.BA (.FR a1)], .BR (.FR res)
  | "__builtin_sqrt", [.BA (.FR a1)], .BR (.FR res) =>
    emit (.Psqrtsd res a1)
  | "__builtin_fmadd", _, _ =>
    expand_fma args res .Pfmadd132 .Pfmadd213 .Pfmadd231
  | "__builtin_fmsub", _, _ =>
    expand_fma args res .Pfmsub132 .Pfmsub213 .Pfmsub231
  | "__builtin_fnmadd", _, _ =>
    expand_fma args res .Pfnmadd132 .Pfnmadd213 .Pfnmadd231
  | "__builtin_fnmsub", _, _ =>
    expand_fma args res .Pfnmsub132 .Pfnmsub213 .Pfnmsub231
  -- 64-bit integer arithmetic (32-bit target only)
  | "__builtin_negl", [.BA_splitlong (.BA (.IR ah)) (.BA (.IR al))],
                      .BR_splitlong (.BR (.IR rh)) (.BR (.IR rl)) => do
    if !(ah = RDX && al = RAX && rh = RDX && rl = RAX) then
      throw "Asmexpand: __builtin_negl: unexpected registers"
    emit (.Pnegl RAX)
    emit (.Padcl_ri RDX _0)
    emit (.Pnegl RDX)
  | "__builtin_addl", [.BA_splitlong (.BA (.IR ah)) (.BA (.IR al)),
                       .BA_splitlong (.BA (.IR bh)) (.BA (.IR bl))],
                       .BR_splitlong (.BR (.IR rh)) (.BR (.IR rl)) => do
    if !(ah = RDX && al = RAX && bh = RCX && bl = RBX && rh = RDX && rl = RAX) then
      throw "Asmexpand: __builtin_addl: unexpected registers"
    emit (.Paddl_rr RAX RBX)
    emit (.Padcl_rr RDX RCX)
  | "__builtin_subl", [.BA_splitlong (.BA (.IR ah)) (.BA (.IR al)),
                       .BA_splitlong (.BA (.IR bh)) (.BA (.IR bl))],
                       .BR_splitlong (.BR (.IR rh)) (.BR (.IR rl)) => do
    if !(ah = RDX && al = RAX && bh = RCX && bl = RBX && rh = RDX && rl = RAX) then
      throw "Asmexpand: __builtin_subl: unexpected registers"
    emit (.Psubl_rr RAX RBX)
    emit (.Psbbl_rr RDX RCX)
  | "__builtin_mull", [.BA (.IR a), .BA (.IR b)],
                      .BR_splitlong (.BR (.IR rh)) (.BR (.IR rl)) => do
    if !(a = RAX && b = RDX && rh = RDX && rl = RAX) then
      throw "Asmexpand: __builtin_mull: unexpected registers"
    emit (.Pmull_r RDX)
  -- Memory accesses
  | "__builtin_read16_reversed", [.BA (.IR a1)], .BR (.IR res) => do
    emit (.Pmovzw_rm res (linear_addr a1 _0z))
    emit (.Pbswap16 res)
  | "__builtin_read32_reversed", [.BA (.IR a1)], .BR (.IR res) => do
    emit (.Pmovl_rm res (linear_addr a1 _0z))
    emit (.Pbswap32 res)
  | "__builtin_write16_reversed", [.BA (.IR a1), .BA (.IR a2)], _ => do
    let tmp := if a1 = RCX then RDX else RCX
    if a2 ≠ tmp then emit (.Pmov_rr tmp a2)
    emit (.Pbswap16 tmp)
    emit (.Pmovw_mr (linear_addr a1 _0z) tmp)
  | "__builtin_write32_reversed", [.BA (.IR a1), .BA (.IR a2)], _ => do
    let tmp := if a1 = RCX then RDX else RCX
    if a2 ≠ tmp then emit (.Pmov_rr tmp a2)
    emit (.Pbswap32 tmp)
    emit (.Pmovl_mr (linear_addr a1 _0z) tmp)
  -- Vararg stuff
  | "__builtin_va_start", [.BA (.IR a)], _ => do
    if a ≠ RDX then throw "Asmexpand: __builtin_va_start: argument not in RDX"
    if Archi.win64 then expand_builtin_va_start_win64 a
    else if Archi.ptr64 then expand_builtin_va_start_elf64 a
    else expand_builtin_va_start_32 a
  -- Synchronization
  | "__builtin_membar", [], _ =>
    pure ()
  -- No operation
  | "__builtin_nop", [], _ =>
    emit .Pnop
  -- Optimization hint
  | "__builtin_unreachable", [], _ =>
    pure ()
  -- Catch-all
  | _, _, _ =>
    throw ("unrecognized builtin " ++ name)

/-! ### Calls to variadic functions -/

/-- `fixup_funcall_elf64 sg`: for x86-64 ELF, register AL must contain the
    number of XMM registers used for parameter passing.  To be on the safe
    side, do the same if the called function is unprototyped. -/
def fixup_funcall_elf64 (sg : Signature) : EmitM Unit := do
  if sg.sig_cc.cc_vararg.isSome || sg.sig_cc.cc_unproto then
    let (_ir, fr, _ofs) := next_arg_locations 0 0 0 (proj_sig_args sg)
    emit (.Pmovl_ri RAX (I32.repr fr))

/-- `copy_fregs_to_iregs args fr ir` (Windows x64: FP arguments passed in FP
    registers must also be passed in integer registers). -/
def copy_fregs_to_iregs : List Typ → List freg → List ireg → EmitM Unit
  | .Tfloat :: args, f1 :: fr, i1 :: ir | .Tsingle :: args, f1 :: fr, i1 :: ir => do
    emit (.Pmovq_rf i1 f1)
    copy_fregs_to_iregs args fr ir
  | _ :: args, _ :: fr, _ :: ir =>
    copy_fregs_to_iregs args fr ir
  | _, _, _ =>
    pure ()

/-- `fixup_funcall_win64 sg`. -/
def fixup_funcall_win64 (sg : Signature) : EmitM Unit := do
  if sg.sig_cc.cc_vararg.isSome then
    copy_fregs_to_iregs (proj_sig_args sg) [XMM0, XMM1, XMM2, XMM3] [RCX, RDX, R8, R9]

/-- `fixup_funcall sg`. -/
def fixup_funcall (sg : Signature) : EmitM Unit :=
  if Archi.ptr64 then
    if Archi.win64 then fixup_funcall_win64 sg else fixup_funcall_elf64 sg
  else pure ()

/-! ## Expansion of instructions -/

/-- Signature of the `__compcert_va_saveregs` helper:
    `{sig_args = []; sig_res = Xvoid; sig_cc = cc_default}`. -/
def va_saveregs_sig : Signature :=
  { sig_args := [], sig_res := .Xvoid, sig_cc := cc_default }

/-- `expand_instruction instr`. -/
def expand_instruction [InternStringOracle] (instr : Instruction) : EmitM Unit :=
  match instr with
  | .Pallocframe sz _ofs_ra ofs_link =>
    if Archi.win64 then do
      let sz := sp_adjustment_win64 sz
      if ← is_current_function_variadic then
        -- Save parameters passed in registers in reserved stack area
        emit (.Pcall_s (intern_string "__compcert_va_saveregs") va_saveregs_sig)
      -- Allocate frame
      emit (.Psubq_ri RSP (I64.repr sz))
      emit (.Pcfi_adjust (I32.repr sz))
      -- Stack chaining
      let addr1 := linear_addr RSP (sz + 8)
      let addr2 := linear_addr RSP (POfs.unsigned ofs_link)
      emit_leaq RAX addr1
      emit (.Pmovq_mr addr2 RAX)
      set_current_function_stacksize (sz + 8)
    else if Archi.ptr64 then do
      let (sz, save_regs) ← sp_adjustment_elf64 sz
      -- Allocate frame
      emit (.Psubq_ri RSP (I64.repr sz))
      emit (.Pcfi_adjust (I32.repr sz))
      if save_regs ≥ 0 then
        -- Save the registers
        emit_leaq R10 (linear_addr RSP save_regs)
        emit (.Pcall_s (intern_string "__compcert_va_saveregs") va_saveregs_sig)
      -- Stack chaining
      let fullsz := sz + 8
      let addr1 := linear_addr RSP fullsz
      let addr2 := linear_addr RSP (POfs.unsigned ofs_link)
      emit_leaq RAX addr1
      emit (.Pmovq_mr addr2 RAX)
      set_current_function_stacksize fullsz
    else do
      let sz := sp_adjustment_32 sz
      -- Allocate frame
      emit (.Psubl_ri RSP (I32.repr sz))
      emit (.Pcfi_adjust (I32.repr sz))
      -- Stack chaining
      let addr1 := linear_addr RSP (sz + 4)
      let addr2 := linear_addr RSP (POfs.unsigned ofs_link)
      emit (.Pleal RAX addr1)
      emit (.Pmovl_mr addr2 RAX)
      set_current_function_stacksize sz
  | .Pfreeframe sz _ofs_ra _ofs_link =>
    if Archi.win64 then do
      let sz := sp_adjustment_win64 sz
      emit (.Paddq_ri RSP (I64.repr sz))
    else if Archi.ptr64 then do
      let (sz, _) ← sp_adjustment_elf64 sz
      emit (.Paddq_ri RSP (I64.repr sz))
    else do
      let sz := sp_adjustment_32 sz
      emit (.Paddl_ri RSP (I32.repr sz))
  | .Pjmp_s _ sg | .Pjmp_r _ sg | .Pcall_s _ sg | .Pcall_r _ sg => do
    fixup_funcall sg
    emit instr
  | .Pbuiltin ef args res =>
    match ef with
    | .EF_builtin name _sg =>
      expand_builtin_inline name args res
    | .EF_vload chunk =>
      expand_builtin_vload chunk args res
    | .EF_vstore chunk =>
      expand_builtin_vstore chunk args
    | .EF_memcpy sz al =>
      expand_builtin_memcpy sz al args
    | .EF_annot_val kind txt targ =>
      expand_annot_val kind txt targ args res
    | .EF_annot _ _ _ | .EF_debug _ _ _ | .EF_inline_asm _ _ _ =>
      emit instr
    | _ =>
      throw "Asmexpand.expand_instruction: unexpected external function in Pbuiltin"
  | _ => emit instr

/-! ## DWARF register numbering -/

/-- `int_reg_to_dwarf_32` (`assert false` on R8–R15 → `-1`). -/
def int_reg_to_dwarf_32 : ireg → Int
  | RAX => 0
  | RBX => 3
  | RCX => 1
  | RDX => 2
  | RSI => 6
  | RDI => 7
  | RBP => 5
  | RSP => 4
  | _ => -1

/-- `int_reg_to_dwarf_64`. -/
def int_reg_to_dwarf_64 : ireg → Int
  | RAX => 0
  | RDX => 1
  | RCX => 2
  | RBX => 3
  | RSI => 4
  | RDI => 5
  | RBP => 6
  | RSP => 7
  | R8 => 8
  | R9 => 9
  | R10 => 10
  | R11 => 11
  | R12 => 12
  | R13 => 13
  | R14 => 14
  | R15 => 15

/-- `int_reg_to_dwarf`. -/
def int_reg_to_dwarf : ireg → Int :=
  if Archi.ptr64 then int_reg_to_dwarf_64 else int_reg_to_dwarf_32

/-- `float_reg_to_dwarf_32` (`assert false` on XMM8–XMM15 → `-1`). -/
def float_reg_to_dwarf_32 : freg → Int
  | XMM0 => 21
  | XMM1 => 22
  | XMM2 => 23
  | XMM3 => 24
  | XMM4 => 25
  | XMM5 => 26
  | XMM6 => 27
  | XMM7 => 28
  | _ => -1

/-- `float_reg_to_dwarf_64`. -/
def float_reg_to_dwarf_64 : freg → Int
  | XMM0 => 17
  | XMM1 => 18
  | XMM2 => 19
  | XMM3 => 20
  | XMM4 => 21
  | XMM5 => 22
  | XMM6 => 23
  | XMM7 => 24
  | XMM8 => 25
  | XMM9 => 26
  | XMM10 => 27
  | XMM11 => 28
  | XMM12 => 29
  | XMM13 => 30
  | XMM14 => 31
  | XMM15 => 32

/-- `float_reg_to_dwarf`. -/
def float_reg_to_dwarf : freg → Int :=
  if Archi.ptr64 then float_reg_to_dwarf_64 else float_reg_to_dwarf_32

/-- `preg_to_dwarf` (`assert false` on PC/ST0/CR/RA → `-1`). -/
def preg_to_dwarf : preg → Int
  | .IR r => int_reg_to_dwarf r
  | .FR r => float_reg_to_dwarf r
  | _ => -1

/-! ## Whole functions and programs -/

/-- `expand_function id fn`: `Errors.OK` of the expanded function, or
    `Errors.Error` on `Error s` (here: any `throw`). -/
def expand_function [CompilerOptions] [InternStringOracle]
    (hooks : DebugHooks := {}) (id : Ident) (fn : Function) : Res Function :=
  let m : EmitM Function := do
    set_current_function fn
    expand hooks id (int_reg_to_dwarf RSP) preg_to_dwarf expand_instruction fn.fn_code
    get_current_function
  match m.run' with
  | .ok tf => .ok tf
  | .error s => .error (msg s)

/-- `expand_fundef id fd`. -/
def expand_fundef [CompilerOptions] [InternStringOracle]
    (hooks : DebugHooks := {}) (id : Ident) : fundef → Res fundef
  | .Internal f =>
    match expand_function hooks id f with
    | .ok tf => .ok (.Internal tf)
    | .error msg => .error msg
  | .External ef => .ok (.External ef)

/-- `expand_program p`: `AST.transform_partial_program2 expand_fundef
    (fun id v -> Errors.OK v) p`. -/
def expand_program [CompilerOptions] [InternStringOracle]
    (hooks : DebugHooks := {}) (p : Asm.program) : Res Asm.program :=
  transform_partial_program2 (expand_fundef hooks) (fun _ v => .ok v) p

/-! ## Explicit debug-state entry point -/

/-- Successful output of debug-aware assembly expansion. -/
structure ExpansionResult : Type where
  program : Asm.program
  debugState : Debug.DebugInformation.State

/-- Expand one function while applying the source `Debug.*` callbacks to an
    explicit collector state. -/
def expand_functionWithDebug [CompilerOptions] [InternStringOracle]
    (id : Ident) (fn : Function)
    (debugState : Debug.DebugInformation.State := Debug.DebugInformation.initial_state)
    (debug : Debug.DebugInformation.Implem := Debug.DebugInformation.default_debug) :
    Res (Function × Debug.DebugInformation.State) :=
  let hooks := DebugHooks.ofDebugInformation debug
  let m : EmitM Function := do
    set_current_function fn
    expand hooks id (int_reg_to_dwarf RSP) preg_to_dwarf expand_instruction fn.fn_code
    get_current_function
  match m.runWithDebug debugState with
  | .ok result => .ok result
  | .error s => .error (msg s)

/-- Expand one function definition and return the updated collector state. -/
def expand_fundefWithDebug [CompilerOptions] [InternStringOracle]
    (id : Ident) (fd : fundef)
    (debugState : Debug.DebugInformation.State := Debug.DebugInformation.initial_state)
    (debug : Debug.DebugInformation.Implem := Debug.DebugInformation.default_debug) :
    Res (fundef × Debug.DebugInformation.State) :=
  match fd with
  | .Internal fn =>
    match expand_functionWithDebug id fn debugState debug with
    | .ok (tf, state) => .ok (.Internal tf, state)
    | .error messages => .error messages
  | .External ef => .ok (.External ef, debugState)

/-- Source-order traversal underlying `expand_programWithDebug`. -/
private def expand_globdefsWithDebug [CompilerOptions] [InternStringOracle]
    (debug : Debug.DebugInformation.Implem) :
    List (Ident × Globdef fundef Unit) → Debug.DebugInformation.State →
      Res (List (Ident × Globdef fundef Unit) × Debug.DebugInformation.State)
  | [], state => .ok ([], state)
  | (id, .Gfun fd) :: rest, state =>
    match expand_fundefWithDebug id fd state debug with
    | .error messages =>
      .error (.MSG "In function " :: .CTX id :: .MSG ": " :: messages)
    | .ok (tfd, state') =>
      match expand_globdefsWithDebug debug rest state' with
      | .error messages => .error messages
      | .ok (trest, finalState) =>
        .ok ((id, .Gfun tfd) :: trest, finalState)
  | (id, .Gvar v) :: rest, state =>
    match expand_globdefsWithDebug debug rest state with
    | .error messages => .error messages
    | .ok (trest, finalState) =>
      .ok ((id, .Gvar v) :: trest, finalState)

/-- Expand a program and expose the post-expansion debug collector state.
    The legacy `expand_program` remains unchanged and defaults to no-op hooks. -/
def expand_programWithDebug [CompilerOptions] [InternStringOracle]
    (p : Asm.program)
    (debugState : Debug.DebugInformation.State := Debug.DebugInformation.initial_state)
    (debug : Debug.DebugInformation.Implem := Debug.DebugInformation.default_debug) :
    Res ExpansionResult :=
  match expand_globdefsWithDebug debug p.prog_defs debugState with
  | .error messages => .error messages
  | .ok (defs, finalState) =>
    .ok { program := ⟨defs, p.prog_public, p.prog_main⟩,
          debugState := finalState }

/-! ## Debug-bookkeeping guards -/

private def debugGuardInstruction (kind : Nat) (text : Ident)
    (args : List (BuiltinArg preg)) : Instruction :=
  .Pbuiltin (.EF_debug (Pos.ofNat kind) text []) args .BR_none

/-- Exercise all five callbacks through the public debug-aware program API.
    The inserted real instructions force three successive generated labels,
    making callback order observable in the returned ranges. -/
private def debugBookkeepingGuardState : Option Debug.DebugInformation.State :=
  let functionId := Pos.ofNat 10
  let rangeVariable := Pos.ofNat 11
  let stackVariable := Pos.ofNat 12
  let scopeId : Int := 9
  let scopeDebugId : Int := 41
  let fn : Function :=
    { fn_sig := signature_main
      fn_code :=
        [ debugGuardInstruction 6 functionId [.BA_int (I32.repr scopeId)]
        , debugGuardInstruction 3 rangeVariable [.BA (.IR RAX)]
        , .Pnop
        , debugGuardInstruction 4 rangeVariable []
        , debugGuardInstruction 5 stackVariable [.BA (.IR RBX)]
        , .Pnop
        , debugGuardInstruction 6 functionId []
        , .Pret ] }
  let program : Asm.program :=
    ⟨[(functionId, .Gfun (.Internal fn))], [functionId], functionId⟩
  let initialState : Debug.DebugInformation.State :=
    { Debug.DebugInformation.initial_state with
      atom_to_scope := [((functionId, scopeId), scopeDebugId)] }
  letI : CompilerOptions :=
    { optimForSize := false
      propagateFloatConstants := false
      generateFloatConstants := false
      vaStrict := false
      optimTailcalls := false
      optimConstprop := false
      optimCSE := false
      optimRedundancy := false
      thumb := false
      debug := true }
  letI : InternStringOracle := { intern_string := fun _ => Pos.xH }
  match expand_programWithDebug program initialState with
  | .ok result => some result.debugState
  | .error _ => none

/- `open_scope` then `close_scope` records the first and third labels. -/
#guard
  match debugBookkeepingGuardState with
  | some state =>
    match state.scope_ranges with
    | [(scope, [range])] =>
      scope == 41 && range.start_addr == some (Pos.ofNat 1) &&
        range.end_addr == some (Pos.ofNat 3)
    | _ => false
  | none => false

/- `start_live_range` then `end_live_range` records the first and second
    labels, before the later stack-variable callback. -/
#guard
  match debugBookkeepingGuardState with
  | some state =>
    match state.var_locations with
    | [_stackEntry,
       ((functionId, var), .RangeLoc [range])] =>
      functionId == Pos.ofNat 10 && var == Pos.ofNat 11 &&
        range.range_start == some (Pos.ofNat 1) &&
        range.range_end == some (Pos.ofNat 2) &&
        range.var_loc == (7, .BA 0)
    | _ => false
  | none => false

/- The kind-5 callback runs last and installs the function-wide location at
    the head of the returned collector table. -/
#guard
  match debugBookkeepingGuardState with
  | some state =>
    match state.var_locations with
    | [((functionId, var), .FunctionLoc location), _rangeEntry] =>
      functionId == Pos.ofNat 10 && var == Pos.ofNat 12 &&
        location == (7, .BA 3)
    | _ => false
  | none => false

end Asmexpand
end LCC
