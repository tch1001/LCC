/- Run with lake env lean tests/AArch64Expand.lean -/
import LCC.AArch64.PrintAsm

namespace LCC.AArch64.Expand
open Asm

def sig0 : Signature := ⟨[], .Xint, cc_default⟩
def vararg (args : List Xtype) : Signature := ⟨args, .Xint, { cc_default with cc_vararg := some 1 }⟩

def text (abi : Archi.AbiKind) (sg : Signature) (c : Code) : Option String :=
  match expand_function abi ⟨sg, c⟩ with
  | .error _ => none
  | .ok f => match (f.fn_code.mapM (TargetPrinter.instruction ⟨abi, {}⟩)).run {} with
    | .ok (l, _) => some (String.join l)
    | .error _ => none

/-- A frame of `sz` bytes with its link slot at `l`. -/
def frame (sz l : Int) : Code :=
  [.Pallocframe sz (POfs.repr l) (POfs.repr (l + 8)), .Pfreeframe sz (POfs.repr l), .Pret .X30]

def code (abi : Archi.AbiKind) (sg : Signature) (c : Code) : Option Code :=
  match expand_function abi ⟨sg, c⟩ with
  | .ok f => some f.fn_code
  | .error _ => none

-- The usual prologue and epilogue.
#guard text .AAPCS64 sig0 (frame 16 0) == some
  "\tmov\tx15, sp\n\tstp\tx15, x30, [sp, #-16]!\n\t.cfi_adjust_cfa_offset\t16\n\tadd\tsp, sp, #16\n\tret\tx30\n"
-- Upstream leaves the stack pointer at 8 modulo 16 for a moment here, which is
-- harmless: STP itself still addresses through an aligned stack pointer.
#guard text .Apple { sig0 with sig_args := [] } (frame 48 8) == some
  "\tmov\tx15, sp\n\tstp\tx15, x30, [sp, #-40]!\n\t.cfi_adjust_cfa_offset\t40\n\tsub\tsp, sp, #8\n\t.cfi_adjust_cfa_offset\t8\n\tadd\tsp, sp, #48\n\tret\tx30\n"
-- Upstream: sub sp, sp, #824; stp x15, x30, [sp, #0]; sub sp, sp, #8.
#guard (text .AAPCS64 sig0 (frame 832 8)).map (·.startsWith
  "\tmov\tx15, sp\n\tsub\tsp, sp, #832\n\t.cfi_adjust_cfa_offset\t832\n\tstp\tx15, x30, [sp, #8]\n") == some true
#guard (text .AAPCS64 sig0 (frame 4096 520)).map (·.startsWith
  "\tmov\tx15, sp\n\tsub\tsp, sp, #4096\n\t.cfi_adjust_cfa_offset\t4096\n\tadd\tx16, sp, #520\n\tstp\tx15, x30, [x16, #0]\n") == some true
-- Ill-formed frames are refused: misaligned size, link outside, separated slots.
#guard text .AAPCS64 sig0 (frame 24 0) == none
#guard text .AAPCS64 sig0 (frame 16 8) == none
#guard text .AAPCS64 sig0 [.Pallocframe 32 POfs.zero (POfs.repr 16)] == none

-- A variadic AAPCS64 function saves the remaining argument registers.
#guard (code .AAPCS64 (vararg [.Xint, .Xfloat]) (frame 16 0)).map List.length == some 17
#guard (code .Apple (vararg [.Xint, .Xfloat]) (frame 16 0)).map List.length == some 5
#guard next_arg_locations .Apple 0 0 0 (List.replicate 9 .Tint ++ [.Tlong, .Tint]) == (8, 0, 20)
#guard next_arg_locations .AAPCS64 0 0 0 (List.replicate 9 .Tint ++ [.Tlong, .Tint]) == (8, 0, 24)

-- Builtins outside the ported set are errors, not silently dropped.
#guard text .AAPCS64 sig0 [.Pbuiltin (.EF_builtin "__builtin_unknown" sig0) [] .BR_none] == none
#guard text .AAPCS64 sig0 [.Pbuiltin (.EF_builtin "__builtin_va_start" sig0) [.BA (.IR .X0)] .BR_none] == none

/-- `n` no-ops between a branch and its target. -/
def far (i : Instruction) (n : Nat) : Code := i :: List.replicate n .Pnop ++ [.Plabel .xH]

def lengths (c : Code) : Option Nat := (code .AAPCS64 sig0 c).map List.length

-- Conditional branches are lengthened exactly when the target is out of reach.
#guard lengths (far (.Ptbz .W .X0 3 .xH) 8190) == some 8192
#guard lengths (far (.Ptbz .W .X0 3 .xH) 8191) == some 8195
#guard lengths (far (.Pcbz .W .X0 .xH) 8191) == some 8193
#guard (code .AAPCS64 sig0 (far (.Ptbz .W .X0 3 .xH) 8191)).map (·.take 3) ==
  some [.Ptbnz .W .X0 3 (.xO .xH), .Pb .xH, .Plabel (.xO .xH)]

-- FMOV immediates.
#guard TargetPrinter.fmov_float64 (Float.to_bits (Float.of_int 1)) == "1.0000000"
#guard TargetPrinter.fmov_float64 (0x3fc0000000000000 : Int64) == "0.1250000"
#guard TargetPrinter.fmov_float64 (0xc03f000000000000 : Int64) == "-31.0000000"
#guard TargetPrinter.fmov_float32 (0x3e080000 : Int32) == "0.1328125"
#guard !TargetPrinter.is_immediate_float64 0

end LCC.AArch64.Expand
