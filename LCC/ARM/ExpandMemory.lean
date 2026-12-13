/- Memory builtins from CompCert arm/Asmexpand.ml. -/
import LCC.ARM.Asmgen

namespace LCC.ARM.Asmexpand
open Asm Instruction Ireg ShiftOp Asmgen

abbrev Arg := ARM.BuiltinArg Preg
abbrev Result := BuiltinRes Preg

def addImmediate (cfg : Config) (dst src : Ireg) (n : Int32) : Code :=
  if dst = src ∧ n = 0 then [] else addimm cfg dst src n []

def offsetInRange (cfg : Config) (chunk : MemoryChunk) (ofs : Int32) : Bool :=
  match chunk with
  | .Mint8signed | .Mint16signed | .Mint16unsigned => mk_immed_mem_small ofs == ofs
  | .Mbool | .Mint8unsigned | .Mint32 => mk_immed_mem_word cfg ofs == ofs
  | .Mfloat32 | .Mfloat64 => mk_immed_mem_float ofs == ofs
  | .Mint64 => mk_immed_mem_word cfg ofs == ofs &&
    mk_immed_mem_word cfg (ofs+4) == ofs+4
  | _ => false

def memAddress (cfg : Config) (chunk : MemoryChunk) (arg : Arg) :
    Res (Code × Ireg × Int32) :=
  let offset (r : Ireg) (n : Int32) :=
    if offsetInRange cfg chunk n then ([], r, n)
    else (addImmediate cfg IR14 r n, IR14, 0)
  match arg with
  | .BA (.IR r) => .ok ([], r, 0)
  | .BA_addrstack ofs => .ok (offset IR13 ofs)
  | .BA_addrglobal id ofs => .ok ([Ploadsymbol IR14 id ofs], IR14, 0)
  | .BA_addptr (.BA (.IR r)) (.BA_int ofs) => .ok (offset r ofs)
  | _ => .error (msg "ARM volatile memory address")

def wordOffsets (big : Bool) (ofs : Int32) : Int32 × Int32 :=
  if big then (ofs, ofs+4) else (ofs+4, ofs)

def vload (cfg : Config) (c : MemoryChunk) (base : Ireg) (ofs : Int32) (res : Result) :
    Res Code :=
  match c, res with
  | .Mbool, .BR (.IR r) | .Mint8unsigned, .BR (.IR r) => .ok [Pldrb r base (SOimm ofs)]
  | .Mint8signed, .BR (.IR r) => .ok [Pldrsb r base (SOimm ofs)]
  | .Mint16unsigned, .BR (.IR r) => .ok [Pldrh r base (SOimm ofs)]
  | .Mint16signed, .BR (.IR r) => .ok [Pldrsh r base (SOimm ofs)]
  | .Mint32, .BR (.IR r) => .ok [Pldr r base (SOimm ofs)]
  | .Mfloat32, .BR (.FR f) => .ok [Pflds f base ofs]
  | .Mfloat64, .BR (.FR f) => .ok [Pfldd f base ofs]
  | .Mint64, .BR_splitlong (.BR (.IR hi)) (.BR (.IR lo)) =>
    let (h,l) := wordOffsets cfg.big_endian ofs
    let readHi := Pldr hi base (SOimm h)
    let readLo := Pldr lo base (SOimm l)
    .ok (if base = lo then [readHi,readLo] else [readLo,readHi])
  | _, _ => .error (msg "ARM volatile load")

def vstore (cfg : Config) (c : MemoryChunk) (base : Ireg) (ofs : Int32) (src : Arg) :
    Res Code :=
  match c, src with
  | .Mbool, .BA (.IR r) | .Mint8signed, .BA (.IR r) | .Mint8unsigned, .BA (.IR r) =>
    .ok [Pstrb r base (SOimm ofs)]
  | .Mint16unsigned, .BA (.IR r) | .Mint16signed, .BA (.IR r) => .ok [Pstrh r base (SOimm ofs)]
  | .Mint32, .BA (.IR r) => .ok [Pstr r base (SOimm ofs)]
  | .Mfloat32, .BA (.FR f) => .ok [Pfsts f base ofs]
  | .Mfloat64, .BA (.FR f) => .ok [Pfstd f base ofs]
  | .Mint64, .BA_splitlong (.BA (.IR hi)) (.BA (.IR lo)) =>
    let (h,l) := wordOffsets cfg.big_endian ofs
    .ok [Pstr lo base (SOimm l), Pstr hi base (SOimm h)]
  | _, _ => .error (msg "ARM volatile store")

private def inSmallRange (n : Int32) : Bool := I32.signed n ≥ -128 && I32.signed n ≤ 128

def smallArg (cfg : Config) (sz : Int) (tmp : Ireg) : Arg → Res (Code × Ireg × Int32)
  | .BA (.IR r) => .ok ([], r, 0)
  | .BA_addrstack ofs =>
    if inSmallRange ofs && inSmallRange (ofs + I32.repr sz) then .ok ([], IR13, ofs)
    else .ok (addImmediate cfg tmp IR13 ofs, tmp, 0)
  | _ => .error (msg "ARM small memcpy address")

/-- A VFP load or store requires word alignment. Even when the first
    byte is unaligned we can always finish with byte transfers. -/
def smallCopy (al : Nat) (src dst : Ireg) (a b : Int32) (n : Nat) : Code :=
  if h : n ≥ 8 ∧ al ≥ 4 then
    Pfldd .FR7 src a :: Pfstd .FR7 dst b :: smallCopy al src dst (a+8) (b+8) (n-8)
  else if h : n ≥ 4 ∧ al ≥ 4 then
    Pldr IR14 src (SOimm a) :: Pstr IR14 dst (SOimm b) :: smallCopy al src dst (a+4) (b+4) (n-4)
  else if h : n ≥ 2 ∧ al ≥ 2 then
    Pldrh IR14 src (SOimm a) :: Pstrh IR14 dst (SOimm b) :: smallCopy al src dst (a+2) (b+2) (n-2)
  else if h : n ≥ 1 then
    Pldrb IR14 src (SOimm a) :: Pstrb IR14 dst (SOimm b) :: smallCopy al src dst (a+1) (b+1) (n-1)
  else []
termination_by n

def largeArg (cfg : Config) (tmp : Ireg) : Arg → Res Code
  | .BA (.IR r) => .ok (if tmp = r then [] else [Pmov tmp (SOreg r)])
  | .BA_addrstack ofs => .ok (addImmediate cfg tmp IR13 ofs)
  | _ => .error (msg "ARM large memcpy address")

def largeCopy (cfg : Config) (lbl : Pos) (sz al : Int) (src dst : Ireg) : Code :=
  let (load,store,width) :=
    if al ≥ 4 then (Pldr_p IR12 src (SOimm 4), Pstr_p IR12 dst (SOimm 4), 4)
    else if al = 2 then (Pldrh_p IR12 src (SOimm 2), Pstrh_p IR12 dst (SOimm 2), 2)
    else (Pldrb_p IR12 src (SOimm 1), Pstrb_p IR12 dst (SOimm 1), 1)
  loadimm cfg IR14 (I32.repr (sz / width))
    [Plabel lbl, load, Psubs IR14 IR14 (SOimm 1), store, Pbne lbl]

def memcpy (cfg : Config) (lbl : Pos) (sz al : Int) (dst src : Arg) : Res Code := do
  if sz < 0 ∨ sz > I32.max_unsigned ∨ al ∉ ([1,2,4,8] : List Int) ∨ sz % al ≠ 0 then
    .error (msg "ARM memcpy size or alignment")
  else
    let s := if dst = .BA (.IR IR2) then IR3 else IR2
    if sz ≤ 32 then
      let d := if src = .BA (.IR IR3) then IR2 else IR3
      let (a,rs,os) ← smallArg cfg sz s src
      let (b,rd,od) ← smallArg cfg sz d dst
      return a ++ b ++ smallCopy al.toNat rs rd os od sz.toNat
    else
      let d := if s = IR2 then IR3 else IR2
      let a ← largeArg cfg s src
      let b ← largeArg cfg d dst
      return a ++ b ++ largeCopy cfg lbl sz al s d

end LCC.ARM.Asmexpand
