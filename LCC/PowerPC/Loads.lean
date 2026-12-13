/-
  Integer D-form loads from target-indexed CompCert memory. GPRs carry
  abstract values, including block pointers with 32-bit offsets.
-/
import LCC.PowerPC.Targetproof

namespace LCC.PowerPC.Loads

open Encoding
abbrev Regs (c : Config) := Asm.GPR → Target.Value c.target

inductive Kind where
  | s8 | u8 | s16 | u16 | word
  deriving Repr, DecidableEq

def chunk : Kind → MemoryChunk
  | .s8 => .Mint8signed
  | .u8 => .Mint8unsigned
  | .s16 => .Mint16signed
  | .u16 => .Mint16unsigned
  | .word => .Mint32

def select : MemoryChunk → Option Kind
  | .Mint8signed => some .s8
  | .Mint8unsigned => some .u8
  | .Mint16signed => some .s16
  | .Mint16unsigned => some .u16
  | .Mint32 => some .word
  | _ => none

theorem select_chunk (k : Kind) : select (chunk k) = some k := by cases k <;> rfl

theorem chunk_select {ch : MemoryChunk} {k : Kind} (h : select ch = some k) : chunk k = ch := by
  cases ch <;> simp only [select, Option.some.injEq, reduceCtorEq] at h
  all_goals first | contradiction | (subst k; rfl)

/-- Only the EABI R3 base and result form is used here. The signed byte
    sequence requires two instructions. -/
inductive Instruction where
  | Plbz (d : Int16)
  | Plhz (d : Int16)
  | Plha (d : Int16)
  | Plwz (d : Int16)
  | Pextsb
  deriving DecidableEq, Repr

def lower (d : Int16) : Kind → List Instruction
  | .s8 => [.Plbz d, .Pextsb]
  | .u8 => [.Plbz d]
  | .s16 => [.Plha d]
  | .u16 => [.Plhz d]
  | .word => [.Plwz d]

def encode : Instruction → Int32
  | .Plbz d => dform 34 3 3 d
  | .Plhz d => dform 40 3 3 d
  | .Plha d => dform 42 3 3 d
  | .Plwz d => dform 32 3 3 d
  | .Pextsb => Encoding.encode (.Pextsb 3 3)

def decode (n : Int32) : Option Instruction :=
  let (op, tail) := fields 6 26 n
  let (dst, tail) := fields 5 21 tail
  let (base, d) := fields 5 16 tail
  if dst = 3 ∧ base = 3 then
    match op.toNat with
    | 34 => some (.Plbz d)
    | 40 => some (.Plhz d)
    | 42 => some (.Plha d)
    | 32 => some (.Plwz d)
    | 31 => if d = 0x774 then some .Pextsb else none
    | _ => none
  else none

theorem decode_encode (i : Instruction) : decode (encode i) = some i := by
  cases i <;> simp only [decode, encode, dform, fields_append] <;> rfl

def effective {t : Target} (base : Target.Value t) (d : Int16) :=
  base.add (.int (d.signExtend 32))

def extendByte {t : Target} : Target.Value t → Target.Value t
  | .int v => .int (I32.sign_ext 8 v)
  | _ => .undef

def write {c : Config} (rs : Regs c) (v : Target.Value c.target) : Regs c :=
  fun r => if r = 3 then v else rs r

def load {c : Config} (m : Target.Memory c.target) (rs : Regs c)
    (ch : MemoryChunk) (d : Int16) : Option (Regs c) :=
  (m.loadv ch (effective (rs 3) d)).map (write rs)

def exec {c : Config} (m : Target.Memory c.target) (rs : Regs c) :
    Instruction → Option (Regs c)
  | .Plbz d => load m rs .Mint8unsigned d
  | .Plhz d => load m rs .Mint16unsigned d
  | .Plha d => load m rs .Mint16signed d
  | .Plwz d => load m rs .Mint32 d
  | .Pextsb => some (write rs (extendByte (rs 3)))

def emit (k : Kind) (d : Int16) : List Byte :=
  ((lower d k).map encode ++ [blr]).flatMap bytes

def runBytes (c : Config) (m : Target.Memory c.target) (image : List Byte) (rs : Regs c) :=
  (parseWith decode image).bind (fun code => code.foldlM (exec m) rs)

def sig : Signature := ⟨[.Xptr], .Xint, cc_default⟩

theorem abi (c : Config) :
    loc_arguments c sig = [.One (.R .R3)] ∧ loc_result sig = .One .R3 := ⟨rfl,rfl⟩

/-- Reject offsets which do not fit the signed displacement field. -/
def address (param : Ident) : Cminor.Expr → Option Int16
  | .Evar id => if id = param then some 0 else none
  | .Ebinop .Oadd (.Evar id) (.Econst (.Ointconst ofs)) =>
    let d := ofs.setWidth 16
    if id = param ∧ d.signExtend 32 = ofs then some d else none
  | _ => none

def inspect (f : Cminor.Function) : Option (Kind × Int16) :=
  if f.fn_sig = sig ∧ f.fn_vars = [] ∧ f.fn_stackspace = 0 then
    match f.fn_params, Leaf.returnExpr f.fn_body with
    | [param], some (.Eload ch a) => do
      let k ← select ch
      let d ← address param a
      return (k,d)
    | _, _ => none
  else none

def compile (f : Cminor.Function) : Option (List Byte) :=
  (inspect f).map fun p => emit p.1 p.2

end LCC.PowerPC.Loads
