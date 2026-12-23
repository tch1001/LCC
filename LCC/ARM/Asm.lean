/- CompCert arm/Asm.v syntax. Includes the pseudo-instructions for
   the pre-expansion language and the post-expansion printing forms.
   The two copy instructions are not in CompCert. They belong to the
   semantics of expanded code (Expanded, Inline). -/
import LCC.ARM.Mach

namespace LCC.ARM.Asm

inductive Ireg where
  | IR0 | IR1 | IR2 | IR3 | IR4 | IR5 | IR6 | IR7
  | IR8 | IR9 | IR10 | IR11 | IR12 | IR13 | IR14
  deriving DecidableEq, Repr, Inhabited

inductive Freg where
  | FR0 | FR1 | FR2 | FR3 | FR4 | FR5 | FR6 | FR7
  | FR8 | FR9 | FR10 | FR11 | FR12 | FR13 | FR14 | FR15
  deriving DecidableEq, Repr, Inhabited

inductive Sreg where
  | SR0 | SR1 | SR2 | SR3 | SR4 | SR5 | SR6 | SR7
  | SR8 | SR9 | SR10 | SR11 | SR12 | SR13 | SR14 | SR15
  | SR16 | SR17 | SR18 | SR19 | SR20 | SR21 | SR22 | SR23
  | SR24 | SR25 | SR26 | SR27 | SR28 | SR29 | SR30 | SR31
  deriving DecidableEq, Repr, Inhabited

inductive Crbit where
  | CN | CZ | CC | CV
  deriving DecidableEq, Repr

inductive Preg where
  | IR : Ireg → Preg
  | FR : Freg → Preg
  | CR : Crbit → Preg
  | PC
  deriving DecidableEq, Repr

def SP := Ireg.IR13
def RA := Ireg.IR14

def preg_of : Mreg → Preg
  | .R0 => .IR .IR0
  | .R1 => .IR .IR1
  | .R2 => .IR .IR2
  | .R3 => .IR .IR3
  | .R4 => .IR .IR4
  | .R5 => .IR .IR5
  | .R6 => .IR .IR6
  | .R7 => .IR .IR7
  | .R8 => .IR .IR8
  | .R9 => .IR .IR9
  | .R10 => .IR .IR10
  | .R11 => .IR .IR11
  | .R12 => .IR .IR12
  | .F0 => .FR .FR0
  | .F1 => .FR .FR1
  | .F2 => .FR .FR2
  | .F3 => .FR .FR3
  | .F4 => .FR .FR4
  | .F5 => .FR .FR5
  | .F6 => .FR .FR6
  | .F7 => .FR .FR7
  | .F8 => .FR .FR8
  | .F9 => .FR .FR9
  | .F10 => .FR .FR10
  | .F11 => .FR .FR11
  | .F12 => .FR .FR12
  | .F13 => .FR .FR13
  | .F14 => .FR .FR14
  | .F15 => .FR .FR15

theorem preg_of_injective : Function.Injective preg_of := by
  intro r s
  cases r <;> cases s <;> decide

theorem preg_of_data (r : Mreg) :
    preg_of r ≠ .PC ∧ preg_of r ≠ .IR SP ∧ preg_of r ≠ .IR RA ∧
      ∀ b, preg_of r ≠ .CR b := by
  cases r <;> exact ⟨by decide, by decide, by decide, by intro b; cases b <;> decide⟩

inductive ShiftOp where
  | SOimm : Int32 → ShiftOp
  | SOreg : Ireg → ShiftOp
  | SOlsl : Ireg → Int32 → ShiftOp
  | SOlsr : Ireg → Int32 → ShiftOp
  | SOasr : Ireg → Int32 → ShiftOp
  | SOror : Ireg → Int32 → ShiftOp
  deriving DecidableEq, Repr

inductive Testcond where
  | TCeq
  | TCne
  | TChs
  | TClo
  | TCmi
  | TCpl
  | TChi
  | TCls
  | TCge
  | TClt
  | TCgt
  | TCle
  deriving DecidableEq, Repr

inductive CodeConstant where
  | Float32 : Pos → Float32' → CodeConstant
  | Float64 : Pos → Float → CodeConstant
  | Symbol : Pos → Ident → Ptrofs → CodeConstant
  deriving DecidableEq, Repr

inductive Instruction where
  | Padd : Ireg → Ireg → ShiftOp → Instruction
  | Pand : Ireg → Ireg → ShiftOp → Instruction
  | Pasr : Ireg → Ireg → Ireg → Instruction
  | Pb : Pos → Instruction
  | Pbc : Testcond → Pos → Instruction
  | Pbsymb : Ident → Signature → Instruction
  | Pbreg : Ireg → Signature → Instruction
  | Pblsymb : Ident → Signature → Instruction
  | Pblreg : Ireg → Signature → Instruction
  | Pbic : Ireg → Ireg → ShiftOp → Instruction
  | Pcmp : Ireg → ShiftOp → Instruction
  | Pcmn : Ireg → ShiftOp → Instruction
  | Peor : Ireg → Ireg → ShiftOp → Instruction
  | Pldr : Ireg → Ireg → ShiftOp → Instruction
  | Pldr_a : Ireg → Ireg → ShiftOp → Instruction
  | Pldrb : Ireg → Ireg → ShiftOp → Instruction
  | Pldrh : Ireg → Ireg → ShiftOp → Instruction
  | Pldrsb : Ireg → Ireg → ShiftOp → Instruction
  | Pldrsh : Ireg → Ireg → ShiftOp → Instruction
  | Plsl : Ireg → Ireg → Ireg → Instruction
  | Plsr : Ireg → Ireg → Ireg → Instruction
  | Pmla : Ireg → Ireg → Ireg → Ireg → Instruction
  | Pmov : Ireg → ShiftOp → Instruction
  | Pmovw : Ireg → Int32 → Instruction
  | Pmovt : Ireg → Int32 → Instruction
  | Pmul : Ireg → Ireg → Ireg → Instruction
  | Pmvn : Ireg → ShiftOp → Instruction
  | Porr : Ireg → Ireg → ShiftOp → Instruction
  | Ppush : List Ireg → Instruction
  | Prsb : Ireg → Ireg → ShiftOp → Instruction
  | Psbfx : Ireg → Ireg → Int32 → Int32 → Instruction
  | Pstr : Ireg → Ireg → ShiftOp → Instruction
  | Pstr_a : Ireg → Ireg → ShiftOp → Instruction
  | Pstrb : Ireg → Ireg → ShiftOp → Instruction
  | Pstrh : Ireg → Ireg → ShiftOp → Instruction
  | Psdiv : Ireg → Ireg → Ireg → Instruction
  | Psmull : Ireg → Ireg → Ireg → Ireg → Instruction
  | Psub : Ireg → Ireg → ShiftOp → Instruction
  | Pudiv : Ireg → Ireg → Ireg → Instruction
  | Pumull : Ireg → Ireg → Ireg → Ireg → Instruction
  | Pfcpyd : Freg → Freg → Instruction
  | Pfabsd : Freg → Freg → Instruction
  | Pfnegd : Freg → Freg → Instruction
  | Pfaddd : Freg → Freg → Freg → Instruction
  | Pfdivd : Freg → Freg → Freg → Instruction
  | Pfmuld : Freg → Freg → Freg → Instruction
  | Pfsubd : Freg → Freg → Freg → Instruction
  | Pflid : Freg → Float → Instruction
  | Pfcmpd : Freg → Freg → Instruction
  | Pfcmpzd : Freg → Instruction
  | Pfsitod : Freg → Ireg → Instruction
  | Pfuitod : Freg → Ireg → Instruction
  | Pftosizd : Ireg → Freg → Instruction
  | Pftouizd : Ireg → Freg → Instruction
  | Pfabss : Freg → Freg → Instruction
  | Pfnegs : Freg → Freg → Instruction
  | Pfadds : Freg → Freg → Freg → Instruction
  | Pfdivs : Freg → Freg → Freg → Instruction
  | Pfmuls : Freg → Freg → Freg → Instruction
  | Pfsubs : Freg → Freg → Freg → Instruction
  | Pflis : Freg → Float32' → Instruction
  | Pfcmps : Freg → Freg → Instruction
  | Pfcmpzs : Freg → Instruction
  | Pfsitos : Freg → Ireg → Instruction
  | Pfuitos : Freg → Ireg → Instruction
  | Pftosizs : Ireg → Freg → Instruction
  | Pftouizs : Ireg → Freg → Instruction
  | Pfcvtsd : Freg → Freg → Instruction
  | Pfcvtds : Freg → Freg → Instruction
  | Pfldd : Freg → Ireg → Int32 → Instruction
  | Pfldd_a : Freg → Ireg → Int32 → Instruction
  | Pflds : Freg → Ireg → Int32 → Instruction
  | Pfstd : Freg → Ireg → Int32 → Instruction
  | Pfstd_a : Freg → Ireg → Int32 → Instruction
  | Pfsts : Freg → Ireg → Int32 → Instruction
  | Pallocframe : Int → Ptrofs → Instruction
  | Pfreeframe : Int → Ptrofs → Instruction
  | Plabel : Pos → Instruction
  | Ploadsymbol : Ireg → Ident → Ptrofs → Instruction
  | Pmovite : Testcond → Ireg → ShiftOp → ShiftOp → Instruction
  | Pfmovite : Testcond → Freg → Freg → Freg → Instruction
  | Pbtbl : Ireg → List Pos → Instruction
  | Pbuiltin : ExternalFunction → List (BuiltinArg Preg) → BuiltinRes Preg → Instruction
  | Padc : Ireg → Ireg → ShiftOp → Instruction
  | Pcfi_adjust : Int32 → Instruction
  | Pcfi_rel_offset : Int32 → Instruction
  | Pclz : Ireg → Ireg → Instruction
  | Pfsqrt : Freg → Freg → Instruction
  | Prev : Ireg → Ireg → Instruction
  | Prev16 : Ireg → Ireg → Instruction
  | Prsc : Ireg → Ireg → ShiftOp → Instruction
  | Psbc : Ireg → Ireg → ShiftOp → Instruction
  | Pnop
  | Padds : Ireg → Ireg → ShiftOp → Instruction
  | Psubs : Ireg → Ireg → ShiftOp → Instruction
  | Prsbs : Ireg → Ireg → ShiftOp → Instruction
  | Pdmb
  | Pdsb
  | Pisb
  | Pbne : Pos → Instruction
  | Pldr_p : Ireg → Ireg → ShiftOp → Instruction
  | Pldrb_p : Ireg → Ireg → ShiftOp → Instruction
  | Pldrh_p : Ireg → Ireg → ShiftOp → Instruction
  | Pstr_p : Ireg → Ireg → ShiftOp → Instruction
  | Pstrb_p : Ireg → Ireg → ShiftOp → Instruction
  | Pstrh_p : Ireg → Ireg → ShiftOp → Instruction
  | Pfcpy_fs : Freg → Sreg → Instruction
  | Pfcpy_sf : Sreg → Freg → Instruction
  | Pfcpy_fii : Freg → Ireg → Ireg → Instruction
  | Pfcpy_fi : Freg → Ireg → Instruction
  | Pfcpy_iif : Ireg → Ireg → Freg → Instruction
  | Pfcpy_if : Ireg → Freg → Instruction
  | Pconstants : List CodeConstant → Instruction
  | Ploadsymbol_imm : Ireg → Ident → Ptrofs → Instruction
  | Pflid_lbl : Freg → Pos → Float → Instruction
  | Pflis_lbl : Freg → Pos → Float32' → Instruction
  | Pflid_imm : Freg → Float → Instruction
  | Pflis_imm : Freg → Float32' → Instruction
  | Ploadsymbol_lbl : Ireg → Pos → Ident → Ptrofs → Instruction
  /-- A load and a store of `w` bytes, from `[s, #a]` to `[d, #b]`. -/
  | Pcopy (w : Nat) (s : Ireg) (a : Int32) (d : Ireg) (b : Int32) : Instruction
  /-- A load and a store with post-increment, and a decrement of `IR14`. -/
  | Pcopy_p (w : Nat) (s d : Ireg) : Instruction
  deriving DecidableEq, Repr

abbrev Code := List Instruction

structure Function where
  fn_sig : Signature
  fn_code : Code
  deriving DecidableEq, Repr

abbrev Fundef := LCC.Fundef Function
abbrev Program := ARM.Program Fundef Unit

end LCC.ARM.Asm
