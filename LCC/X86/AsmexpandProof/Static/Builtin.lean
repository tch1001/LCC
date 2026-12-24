/-
  The code that the compiler emits for structure copies, square roots and
  byte swaps, as a function of the operands.
-/
import LCC.X86.AsmexpandProof.Raw

namespace LCC.AsmexpandProof.Static
open Asm Asmexpand Ireg

/-- The address that an operand of a copy denotes. -/
def addressOf : BuiltinArg preg → Option addrmode
  | .BA (.IR r) => some (linear_addr r 0)
  | .BA_addrstack ofs => some (linear_addr RSP (POfs.unsigned ofs))
  | .BA_addrglobal id ofs => some (global_addr id ofs)
  | .BA_addptr (.BA (.IR r)) (.BA_long n) => some (linear_addr r (I64.signed n))
  | _ => none

/-- The address does not use the register. -/
def avoids (r : ireg) : addrmode → Bool
  | .Addrmode b x _ => decide (b ≠ some r) && decide (x.map Prod.fst ≠ some r)

/-! ## Small copies: through RCX, in pieces of 8, 4, 2 and 1 bytes -/

/-- The sizes of the pieces of `n` bytes. -/
def widths (n : Nat) : List Nat :=
  List.replicate (n / 8) 8 ++ (if n % 8 ≥ 4 then [4] else []) ++ (if n % 4 ≥ 2 then [2] else []) ++
    if n % 2 ≥ 1 then [1] else []

/-- One piece. -/
def piece (src dst : addrmode) : Nat → Instruction × Instruction
  | 8 => (.Pmovq_rm RCX src, .Pmovq_mr dst RCX)
  | 4 => (.Pmovl_rm RCX src, .Pmovl_mr dst RCX)
  | 2 => (.Pmovw_rm RCX src, .Pmovw_mr dst RCX)
  | _ => (.Pmovb_rm RCX src, .Pmovb_mr dst RCX)

def smallCopy (src dst : addrmode) : List Nat → code
  | [] => []
  | w :: ws => (piece src dst w).1 :: (piece src dst w).2 ::
      smallCopy (Asmexpand.offset_addressing src w) (Asmexpand.offset_addressing dst w) ws

/-! ## Large copies: with string moves -/

/-- Put an address into a register. -/
def point (r : ireg) (a : BuiltinArg preg) (am : addrmode) : code :=
  if a = .BA (.IR r) then [] else [.Pleaq r am]

def largeCopy (n : Nat) (src dst : BuiltinArg preg) (sa da : addrmode) : code :=
  point RSI src sa ++ (point RDI dst da ++ (.Pmovl_ri RCX (I32.repr (n / 4 : Nat)) :: .Prep_movsl ::
    ((if n % 4 ≥ 2 then [.Pmovsw] else []) ++ if n % 2 ≥ 1 then [.Pmovsb] else [])))

/-- Operands that `largeCopy` can load into registers one after the other. -/
def largeOk (n : Nat) (sa da : addrmode) : Bool :=
  decide ((n / 4 : Nat) ≤ I32.max_unsigned) && avoids RSI da && (Asmgen.normalize_addrmode_64 sa).2.isNone &&
    (Asmgen.normalize_addrmode_64 da).2.isNone

/-! ## Accesses to volatile objects -/

/-- The load of `chunk` into `r`. -/
def loadOf : MemoryChunk → preg → addrmode → Option Instruction
  | .Mbool, .IR r, a | .Mint8unsigned, .IR r, a => some (.Pmovzb_rm r a)
  | .Mint8signed, .IR r, a => some (.Pmovsb_rm r a)
  | .Mint16unsigned, .IR r, a => some (.Pmovzw_rm r a)
  | .Mint16signed, .IR r, a => some (.Pmovsw_rm r a)
  | .Mint32, .IR r, a => some (.Pmovl_rm r a)
  | .Mint64, .IR r, a => some (.Pmovq_rm r a)
  | .Mfloat32, .FR r, a => some (.Pmovss_fm r a)
  | .Mfloat64, .FR r, a => some (.Pmovsd_fm r a)
  | _, _, _ => none

/-- The store of `chunk` from `r`. -/
def storeOf : MemoryChunk → preg → addrmode → Option Instruction
  | .Mbool, .IR r, a | .Mint8signed, .IR r, a | .Mint8unsigned, .IR r, a => some (.Pmovb_mr a r)
  | .Mint16signed, .IR r, a | .Mint16unsigned, .IR r, a => some (.Pmovw_mr a r)
  | .Mint32, .IR r, a => some (.Pmovl_mr a r)
  | .Mint64, .IR r, a => some (.Pmovq_mr a r)
  | .Mfloat32, .FR r, a => some (.Pmovss_mf a r)
  | .Mfloat64, .FR r, a => some (.Pmovsd_mf a r)
  | _, _, _ => none

/-- They are ordinary accesses if no global variable is volatile. -/
def watched : Instruction → Bool
  | .Pbuiltin (.EF_vload _) _ _ | .Pbuiltin (.EF_vstore _) _ _ => true
  | _ => false

/-! ## All builtins -/

/-- Copy the argument to the register of the result if it is another one. -/
def moveTo (r s : ireg) : code := if s ≠ r then [.Pmov_rr r s] else []

/-- The code of a builtin. It is `none` for the builtins that the proof does
    not cover. -/
def inline (ef : ExternalFunction) (args : List (BuiltinArg preg)) (res : BuiltinRes preg) : Option code :=
  match ef, args, res with
  | .EF_memcpy sz _, [d, s], .BR_none =>
    match addressOf s, addressOf d with
    | some sa, some da =>
      if sz ≤ 0 then none
      else if sz ≤ 32 then
        if avoids RCX sa && avoids RCX da then some (smallCopy sa da (widths sz.toNat)) else none
      else if largeOk sz.toNat sa da then some (largeCopy sz.toNat s d sa da) else none
    | _, _ => none
  | .EF_builtin name sg, [.BA (.FR a)], .BR (.FR r) =>
    match lookup_builtin_function name sg with
    | some (.BI_standard .BI_fsqrt) =>
      if name = "__builtin_sqrt" ∨ name = "__builtin_fsqrt" then some [.Psqrtsd r a] else none
    | _ => none
  | .EF_builtin name sg, [.BA (.IR a)], .BR (.IR r) =>
    match lookup_builtin_function name sg with
    | some (.BI_standard .BI_i32_bswap) =>
      if name = "__builtin_bswap" ∨ name = "__builtin_bswap32" then some (moveTo r a ++ [.Pbswap32 r]) else none
    | some (.BI_standard .BI_i64_bswap) =>
      if name = "__builtin_bswap64" then some (moveTo r a ++ [.Pbswap64 r]) else none
    | _ => none
  | .EF_vload chunk, [a], .BR r =>
    match addressOf a with
    | some am => (loadOf chunk r am).map fun i => [i]
    | none => none
  | .EF_vstore chunk, [a, .BA r], .BR_none =>
    match addressOf a with
    | some am => (storeOf chunk r am).map fun i => [i]
    | none => none
  | _, _, _ => none

/-- Builtins whose code consists of pieces. -/
def small : ExternalFunction → Bool
  | .EF_memcpy sz _ => decide (sz ≤ 32)
  | _ => false

/-- Every second instruction starts a piece. -/
def alternate {α : Type} : List α → List Bool
  | _ :: _ :: l => true :: false :: alternate l
  | [_] => [false]
  | [] => []

theorem alternate_length {α : Type} : ∀ l : List α, (alternate l).length = l.length
  | [] => rfl
  | [_] => rfl
  | _ :: _ :: l => by simp only [alternate, List.length_cons, alternate_length l]

end LCC.AsmexpandProof.Static
