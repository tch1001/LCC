/-
  Register file and instruction set of CompCert aarch64/Asm.v.
  Move-wide instructions use a 16-bit literal and nonnegative bit position.
-/
import LCC.AArch64.Conventions1
import LCC.Common.Globalenvs

namespace LCC.AArch64.Asm

inductive Ireg where
  | X0 | X1 | X2 | X3 | X4 | X5 | X6 | X7
  | X8 | X9 | X10 | X11 | X12 | X13 | X14 | X15
  | X16 | X17 | X18 | X19 | X20 | X21 | X22 | X23
  | X24 | X25 | X26 | X27 | X28 | X29 | X30
  deriving DecidableEq, Repr

inductive Freg where
  | D0 | D1 | D2 | D3 | D4 | D5 | D6 | D7
  | D8 | D9 | D10 | D11 | D12 | D13 | D14 | D15
  | D16 | D17 | D18 | D19 | D20 | D21 | D22 | D23
  | D24 | D25 | D26 | D27 | D28 | D29 | D30 | D31
  deriving DecidableEq, Repr


inductive Ireg0 where
  | RR0 (r : Ireg)
  | XZR
  deriving DecidableEq, Repr

inductive Iregsp where
  | RR1 (r : Ireg)
  | XSP
  deriving DecidableEq, Repr

instance : Coe Ireg Ireg0 := ⟨Ireg0.RR0⟩
instance : Coe Ireg Iregsp := ⟨Iregsp.RR1⟩

inductive Crbit where
  | CN | CZ | CC | CV
  deriving DecidableEq, Repr

inductive Preg where
  | IR (r : Ireg)
  | FR (r : Freg)
  | CR (c : Crbit)
  | SP
  | PC
  deriving DecidableEq, Repr

def preg_of_iregsp : Iregsp → Preg
  | .RR1 r => .IR r
  | .XSP => .SP

def preg_of : Mreg → Preg
  | .R0 => .IR .X0 | .R1 => .IR .X1 | .R2 => .IR .X2
  | .R3 => .IR .X3 | .R4 => .IR .X4 | .R5 => .IR .X5
  | .R6 => .IR .X6 | .R7 => .IR .X7 | .R8 => .IR .X8
  | .R9 => .IR .X9 | .R10 => .IR .X10 | .R11 => .IR .X11
  | .R12 => .IR .X12 | .R13 => .IR .X13 | .R14 => .IR .X14
  | .R15 => .IR .X15 | .R17 => .IR .X17 | .R19 => .IR .X19
  | .R20 => .IR .X20 | .R21 => .IR .X21 | .R22 => .IR .X22
  | .R23 => .IR .X23 | .R24 => .IR .X24 | .R25 => .IR .X25
  | .R26 => .IR .X26 | .R27 => .IR .X27 | .R28 => .IR .X28
  | .R29 => .IR .X29 | .F0 => .FR .D0 | .F1 => .FR .D1
  | .F2 => .FR .D2 | .F3 => .FR .D3 | .F4 => .FR .D4
  | .F5 => .FR .D5 | .F6 => .FR .D6 | .F7 => .FR .D7
  | .F8 => .FR .D8 | .F9 => .FR .D9 | .F10 => .FR .D10
  | .F11 => .FR .D11 | .F12 => .FR .D12 | .F13 => .FR .D13
  | .F14 => .FR .D14 | .F15 => .FR .D15 | .F16 => .FR .D16
  | .F17 => .FR .D17 | .F18 => .FR .D18 | .F19 => .FR .D19
  | .F20 => .FR .D20 | .F21 => .FR .D21 | .F22 => .FR .D22
  | .F23 => .FR .D23 | .F24 => .FR .D24 | .F25 => .FR .D25
  | .F26 => .FR .D26 | .F27 => .FR .D27 | .F28 => .FR .D28
  | .F29 => .FR .D29 | .F30 => .FR .D30 | .F31 => .FR .D31

def mreg_of : Preg → Option Mreg
  | .IR .X0 => some .R0 | .IR .X1 => some .R1 | .IR .X2 => some .R2
  | .IR .X3 => some .R3 | .IR .X4 => some .R4 | .IR .X5 => some .R5
  | .IR .X6 => some .R6 | .IR .X7 => some .R7 | .IR .X8 => some .R8
  | .IR .X9 => some .R9 | .IR .X10 => some .R10 | .IR .X11 => some .R11
  | .IR .X12 => some .R12 | .IR .X13 => some .R13 | .IR .X14 => some .R14
  | .IR .X15 => some .R15 | .IR .X17 => some .R17 | .IR .X19 => some .R19
  | .IR .X20 => some .R20 | .IR .X21 => some .R21 | .IR .X22 => some .R22
  | .IR .X23 => some .R23 | .IR .X24 => some .R24 | .IR .X25 => some .R25
  | .IR .X26 => some .R26 | .IR .X27 => some .R27 | .IR .X28 => some .R28
  | .IR .X29 => some .R29 | .FR .D0 => some .F0 | .FR .D1 => some .F1
  | .FR .D2 => some .F2 | .FR .D3 => some .F3 | .FR .D4 => some .F4
  | .FR .D5 => some .F5 | .FR .D6 => some .F6 | .FR .D7 => some .F7
  | .FR .D8 => some .F8 | .FR .D9 => some .F9 | .FR .D10 => some .F10
  | .FR .D11 => some .F11 | .FR .D12 => some .F12 | .FR .D13 => some .F13
  | .FR .D14 => some .F14 | .FR .D15 => some .F15 | .FR .D16 => some .F16
  | .FR .D17 => some .F17 | .FR .D18 => some .F18 | .FR .D19 => some .F19
  | .FR .D20 => some .F20 | .FR .D21 => some .F21 | .FR .D22 => some .F22
  | .FR .D23 => some .F23 | .FR .D24 => some .F24 | .FR .D25 => some .F25
  | .FR .D26 => some .F26 | .FR .D27 => some .F27 | .FR .D28 => some .F28
  | .FR .D29 => some .F29 | .FR .D30 => some .F30 | .FR .D31 => some .F31
  | _ => none

theorem mreg_of_preg (r : Mreg) : mreg_of (preg_of r) = some r := by
  cases r <;> rfl

theorem preg_of_injective : Function.Injective preg_of := by
  intro x y h
  exact Option.some.inj ((mreg_of_preg x).symm.trans ((congrArg mreg_of h).trans (mreg_of_preg y)))

theorem preg_not_reserved (r : Mreg) :
    preg_of r ≠ .IR .X16 ∧ preg_of r ≠ .IR .X18 ∧ preg_of r ≠ .IR .X30 ∧
    preg_of r ≠ .SP ∧ preg_of r ≠ .PC := by
  cases r <;> decide

abbrev Label := Pos
inductive Isize where
  | W | X
  deriving DecidableEq, Repr

inductive Fsize where
  | S | D
  deriving DecidableEq, Repr

inductive Testcond where
  | TCeq | TCne | TChs | TClo | TCmi | TCpl
  | TChi | TCls | TCge | TClt | TCgt | TCle
  deriving DecidableEq, Repr

inductive Addressing where
  | ADimm (base : Iregsp) (n : Int64)
  | ADreg (base : Iregsp) (r : Ireg)
  | ADlsl (base : Iregsp) (r : Ireg) (n : Int32)
  | ADsxt (base : Iregsp) (r : Ireg) (n : Int32)
  | ADuxt (base : Iregsp) (r : Ireg) (n : Int32)
  | ADadr (base : Iregsp) (id : Ident) (ofs : Ptrofs)
  | ADpostincr (base : Iregsp) (n : Int64)
  | ADpreincr (base : Iregsp) (n : Int64)
  deriving DecidableEq, Repr

inductive ShiftOp where
  | SOnone
  | SOlsl (n : Int32)
  | SOlsr (n : Int32)
  | SOasr (n : Int32)
  | SOror (n : Int32)
  deriving DecidableEq, Repr

inductive ExtendOp where
  | EOsxtb (n : Int32)
  | EOsxth (n : Int32)
  | EOsxtw (n : Int32)
  | EOuxtb (n : Int32)
  | EOuxth (n : Int32)
  | EOuxtw (n : Int32)
  | EOuxtx (n : Int32)
  deriving DecidableEq, Repr

inductive Instruction where
  | Pb (lbl : Label)
  | Pbc (c : Testcond) (lbl : Label)
  | Pbl (id : Ident) (sg : Signature)
  | Pbs (id : Ident) (sg : Signature)
  | Pblr (r : Ireg) (sg : Signature)
  | Pbr (r : Ireg) (sg : Signature)
  | Pret (r : Ireg)
  | Pcbnz (sz : Isize) (r : Ireg) (lbl : Label)
  | Pcbz (sz : Isize) (r : Ireg) (lbl : Label)
  | Ptbnz (sz : Isize) (r : Ireg) (n : Int32) (lbl : Label)
  | Ptbz (sz : Isize) (r : Ireg) (n : Int32) (lbl : Label)
  | Pldrw (rd : Ireg) (a : Addressing)
  | Pldrw_a (rd : Ireg) (a : Addressing)
  | Pldrx (rd : Ireg) (a : Addressing)
  | Pldrx_a (rd : Ireg) (a : Addressing)
  | Pldrb (sz : Isize) (rd : Ireg) (a : Addressing)
  | Pldrsb (sz : Isize) (rd : Ireg) (a : Addressing)
  | Pldrh (sz : Isize) (rd : Ireg) (a : Addressing)
  | Pldrsh (sz : Isize) (rd : Ireg) (a : Addressing)
  | Pldrzw (rd : Ireg) (a : Addressing)
  | Pldrsw (rd : Ireg) (a : Addressing)
  | Pldp (rd1 rd2 : Ireg) (a : Addressing)
  | Pstrw (rs : Ireg) (a : Addressing)
  | Pstrw_a (rs : Ireg) (a : Addressing)
  | Pstrx (rs : Ireg) (a : Addressing)
  | Pstrx_a (rs : Ireg) (a : Addressing)
  | Pstrb (rs : Ireg) (a : Addressing)
  | Pstrh (rs : Ireg) (a : Addressing)
  | Pstp (rs1 rs2 : Ireg) (a : Addressing)
  | Paddimm (sz : Isize) (rd : Iregsp) (r1 : Iregsp) (n : Int)
  | Psubimm (sz : Isize) (rd : Iregsp) (r1 : Iregsp) (n : Int)
  | Pcmpimm (sz : Isize) (r1 : Ireg) (n : Int)
  | Pcmnimm (sz : Isize) (r1 : Ireg) (n : Int)
  | Pmov (rd : Iregsp) (r1 : Iregsp)
  | Pandimm (sz : Isize) (rd : Ireg) (r1 : Ireg0) (n : Int)
  | Peorimm (sz : Isize) (rd : Ireg) (r1 : Ireg0) (n : Int)
  | Porrimm (sz : Isize) (rd : Ireg) (r1 : Ireg0) (n : Int)
  | Ptstimm (sz : Isize) (r1 : Ireg) (n : Int)
  | Pmovz (sz : Isize) (rd : Ireg) (n : BitVec 16) (pos : Nat)
  | Pmovn (sz : Isize) (rd : Ireg) (n : BitVec 16) (pos : Nat)
  | Pmovk (sz : Isize) (rd : Ireg) (n : BitVec 16) (pos : Nat)
  | Padrp (rd : Ireg) (id : Ident) (ofs : Ptrofs)
  | Paddadr (rd : Ireg) (r1 : Ireg) (id : Ident) (ofs : Ptrofs)
  | Psbfiz (sz : Isize) (rd : Ireg) (r1 : Ireg) (r : Int32) (s : Int)
  | Psbfx (sz : Isize) (rd : Ireg) (r1 : Ireg) (r : Int32) (s : Int)
  | Pubfiz (sz : Isize) (rd : Ireg) (r1 : Ireg) (r : Int32) (s : Int)
  | Pubfx (sz : Isize) (rd : Ireg) (r1 : Ireg) (r : Int32) (s : Int)
  | Padd (sz : Isize) (rd : Ireg) (r1 : Ireg0) (r2 : Ireg) (s : ShiftOp)
  | Psub (sz : Isize) (rd : Ireg) (r1 : Ireg0) (r2 : Ireg) (s : ShiftOp)
  | Pcmp (sz : Isize) (r1 : Ireg0) (r2 : Ireg) (s : ShiftOp)
  | Pcmn (sz : Isize) (r1 : Ireg0) (r2 : Ireg) (s : ShiftOp)
  | Paddext (rd : Iregsp) (r1 : Iregsp) (r2 : Ireg) (x : ExtendOp)
  | Psubext (rd : Iregsp) (r1 : Iregsp) (r2 : Ireg) (x : ExtendOp)
  | Pcmpext (r1 : Ireg) (r2 : Ireg) (x : ExtendOp)
  | Pcmnext (r1 : Ireg) (r2 : Ireg) (x : ExtendOp)
  | Pand (sz : Isize) (rd : Ireg) (r1 : Ireg0) (r2 : Ireg) (s : ShiftOp)
  | Pbic (sz : Isize) (rd : Ireg) (r1 : Ireg0) (r2 : Ireg) (s : ShiftOp)
  | Peon (sz : Isize) (rd : Ireg) (r1 : Ireg0) (r2 : Ireg) (s : ShiftOp)
  | Peor (sz : Isize) (rd : Ireg) (r1 : Ireg0) (r2 : Ireg) (s : ShiftOp)
  | Porr (sz : Isize) (rd : Ireg) (r1 : Ireg0) (r2 : Ireg) (s : ShiftOp)
  | Porn (sz : Isize) (rd : Ireg) (r1 : Ireg0) (r2 : Ireg) (s : ShiftOp)
  | Ptst (sz : Isize) (r1 : Ireg0) (r2 : Ireg) (s : ShiftOp)
  | Pasrv (sz : Isize) (rd : Ireg) (r1 r2 : Ireg)
  | Plslv (sz : Isize) (rd : Ireg) (r1 r2 : Ireg)
  | Plsrv (sz : Isize) (rd : Ireg) (r1 r2 : Ireg)
  | Prorv (sz : Isize) (rd : Ireg) (r1 r2 : Ireg)
  | Pcls (sz : Isize) (rd r1 : Ireg)
  | Pclz (sz : Isize) (rd r1 : Ireg)
  | Prev (sz : Isize) (rd r1 : Ireg)
  | Prev16 (sz : Isize) (rd r1 : Ireg)
  | Prbit (sz : Isize) (rd r1 : Ireg)
  | Pcsel (rd : Ireg) (r1 r2 : Ireg) (c : Testcond)
  | Pcset (rd : Ireg) (c : Testcond)
  | Pmadd (sz : Isize) (rd : Ireg) (r1 r2 : Ireg) (r3 : Ireg0)
  | Pmsub (sz : Isize) (rd : Ireg) (r1 r2 : Ireg) (r3 : Ireg0)
  | Psmulh (rd : Ireg) (r1 r2 : Ireg)
  | Pumulh (rd : Ireg) (r1 r2 : Ireg)
  | Psdiv (sz : Isize) (rd : Ireg) (r1 r2 : Ireg)
  | Pudiv (sz : Isize) (rd : Ireg) (r1 r2 : Ireg)
  | Pldrs (rd : Freg) (a : Addressing)
  | Pldrd (rd : Freg) (a : Addressing)
  | Pldrd_a (rd : Freg) (a : Addressing)
  | Pstrs (rs : Freg) (a : Addressing)
  | Pstrd (rs : Freg) (a : Addressing)
  | Pstrd_a (rs : Freg) (a : Addressing)
  | Pfmov (rd r1 : Freg)
  | Pfmovimms (rd : Freg) (f : Float32')
  | Pfmovimmd (rd : Freg) (f : Float)
  | Pfmovi (fsz : Fsize) (rd : Freg) (r1 : Ireg0)
  | Pfcvtds (rd r1 : Freg)
  | Pfcvtsd (rd r1 : Freg)
  | Pfcvtzs (isz : Isize) (fsz : Fsize) (rd : Ireg) (r1 : Freg)
  | Pfcvtzu (isz : Isize) (fsz : Fsize) (rd : Ireg) (r1 : Freg)
  | Pscvtf (fsz : Fsize) (isz : Isize) (rd : Freg) (r1 : Ireg)
  | Pucvtf (fsz : Fsize) (isz : Isize) (rd : Freg) (r1 : Ireg)
  | Pfabs (sz : Fsize) (rd r1 : Freg)
  | Pfneg (sz : Fsize) (rd r1 : Freg)
  | Pfsqrt (sz : Fsize) (rd r1 : Freg)
  | Pfadd (sz : Fsize) (rd r1 r2 : Freg)
  | Pfdiv (sz : Fsize) (rd r1 r2 : Freg)
  | Pfmul (sz : Fsize) (rd r1 r2 : Freg)
  | Pfnmul (sz : Fsize) (rd r1 r2 : Freg)
  | Pfsub (sz : Fsize) (rd r1 r2 : Freg)
  | Pfmadd (sz : Fsize) (rd r1 r2 r3 : Freg)
  | Pfmsub (sz : Fsize) (rd r1 r2 r3 : Freg)
  | Pfnmadd (sz : Fsize) (rd r1 r2 r3 : Freg)
  | Pfnmsub (sz : Fsize) (rd r1 r2 r3 : Freg)
  | Pfmax (sz : Fsize) (rd r1 r2 : Freg)
  | Pfmin (sz : Fsize) (rd r1 r2 : Freg)
  | Pfcmp (sz : Fsize) (r1 r2 : Freg)
  | Pfcmp0 (sz : Fsize) (r1 : Freg)
  | Pfsel (rd r1 r2 : Freg) (cond : Testcond)
  | Pallocframe (sz : Int) (linkofs : Ptrofs) (retaddrofs : Ptrofs)
  | Pfreeframe (sz : Int) (linkofs : Ptrofs)
  | Plabel (lbl : Label)
  | Ploadsymbol (rd : Ireg) (id : Ident)
  | Pcvtsw2x (rd : Ireg) (r1 : Ireg)
  | Pcvtuw2x (rd : Ireg) (r1 : Ireg)
  | Pcvtx2w (rd : Ireg)
  | Pbtbl (r1 : Ireg) (tbl : List Label)
  | Pbuiltin (ef : ExternalFunction) (args : List (BuiltinArg Preg)) (res : BuiltinRes Preg)
  | Pnop
  | Pcfi_adjust (ofs : Int32)
  | Pcfi_rel_offset (ofs : Int32)
  deriving DecidableEq

abbrev Code := List Instruction
structure Function where
  fn_sig : Signature
  fn_code : Code

abbrev Fundef := LCC.Fundef Function
abbrev Program := LCC.Program Fundef Unit
abbrev Genv := LCC.Genv.T Fundef Unit
abbrev Regset := Preg → Val

def ir0w (rs : Regset) : Ireg0 → Val
  | .RR0 r => rs (.IR r)
  | .XZR => .Vint I32.zero

def ir0x (rs : Regset) : Ireg0 → Val
  | .RR0 r => rs (.IR r)
  | .XZR => .Vlong I64.zero

def set (rs : Regset) (r : Preg) (v : Val) : Regset :=
  fun p => if p = r then v else rs p

def nextinstr (rs : Regset) := set rs .PC (Val.offset_ptr (rs .PC) POfs.one)

/-- `nextinstr` for compiled code, which would otherwise compute the next
    program counter whenever some register is read. -/
def nextinstr_lazy (rs : Regset) : Regset
  | .PC => Val.offset_ptr (rs .PC) POfs.one
  | r => rs r

@[csimp] theorem nextinstr_eq_lazy : @nextinstr = @nextinstr_lazy := by
  funext rs r
  cases r <;> rfl

def undef_flags (rs : Regset) : Preg → Val
  | .CR _ => .Vundef
  | r => rs r

def undef_regs (l : List Preg) (rs : Regset) :=
  l.foldl (fun t r => set t r .Vundef) rs

def undef_caller_save_regs (rs : Regset) : Regset :=
  fun p =>
    match p, mreg_of p with
    | .SP, _ => rs p
    | _, some r => if is_callee_save r then rs p else .Vundef
    | _, none => .Vundef

theorem undef_caller_save_regs_preg (rs : Regset) (r : Mreg) :
    undef_caller_save_regs rs (preg_of r) =
      if is_callee_save r then rs (preg_of r) else .Vundef := by
  cases r <;> rfl

end LCC.AArch64.Asm
