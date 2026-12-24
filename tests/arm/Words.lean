/- Random A32 instruction words with their effect on the machine of
   `LCC/ARM/Machine/Exec.lean`, for tests/arm-words.py, which executes the same
   words in an emulator.

     lake env lean --run tests/arm/Words.lean TARGET SEED COUNT

   The theorems about memory images and executables are about this machine, so
   the test is about `A32.advance`: fetch, decode and execute. Each line has the
   word, the state before and the state after it: r0 to r14, the program
   counter, d0 to d15, the flags N, Z, C, V of the processor and of the
   floating-point status register, and the bytes of memory that changed, all in
   hexadecimal. `none` stands for a word that the machine does not execute in
   that state.

   Memory holds the same pattern everywhere, and the word at the program
   counter. Every instruction that `Inst` has is chosen with all values of its
   fields, also those for which the processor does something else. -/
import LCC.ARM.Machine.Exec
import LCC.ARM.Archi

namespace LCC.ARM.WordsTest
open LCC.ARM.A32

abbrev R := StateM Nat

def next (n : Nat) : R Nat := modifyGet fun s =>
  let s := (s * 6364136223846793005 + 1442695040888963407) % 2^64
  ((s / 2^30) % n,s)

def pick [Inhabited α] (xs : List α) : R α := do return xs[← next xs.length]!

def bv (w n : Nat) : R (BitVec w) := return BitVec.ofNat w (← next n)
def coin : R Bool := return (← next 2) = 0

def word : R (BitVec 32) := do
  if (← next 2) = 0 then
    pick [0,1,2,31,32,33,0xff,0x100,0x8000,0xffff,0x10000,0x7fffffff,0x80000000,0x80000001,0xfffffffe,0xffffffff]
  else bv 32 (2^32)

def bits32 : R (BitVec 32) := do
  match ← next 4 with
  | 0 => word
  | 1 => return (Float32'.of_int (← word)).to_bits
  | 2 => pick [0,0x80000000,0x3f800000,0xbf800000,0x7f800000,0xff800000,0x7fc00001,0xffc00abc,0x7f800001,0xffa00000,
      1,0x007fffff,0x00800000,0x7f7fffff,0x4effffff,0x4f000000,0xcf000000,0xcf000001,0x4f7fffff,0x4f800000]
  | _ => return BitVec.ofNat 32 (0x3e000000 + (← next 0x04000000))

def bits64 : R (BitVec 64) := do
  match ← next 5 with
  | 0 => return (← word) ++ (← word)
  | 1 => return (Float.of_int (← word)).to_bits
  | 2 => pick [0,0x8000000000000000,0x3ff0000000000000,0xbff0000000000000,0x7ff0000000000000,0xfff0000000000000,
      0x7ff8000000000001,0xfff8000000000abc,0x7ff0000000000001,0xfff4000000000000,1,0x000fffffffffffff,
      0x7fefffffffffffff,0x41dfffffffc00000,0x41dfffffffe00000,0x41e0000000000000,0xc1e0000000000000,
      0xc1e0000000200000,0x41efffffffe00000,0x41f0000000000000,0xbfe0000000000000,0x3fefffffffffffff,
      0x47efffffe0000000,0x47efffffefffffff,0x47effffff0000000,0x3690000000000000,0x3690000000000001,0x380fffffffffffff]
  | 3 => return (← bits32) ++ (← bits32)
  | _ => return BitVec.ofNat 32 (0x3f000000 + (← next 0x02000000)) ++ (← word)

instance : Inhabited Alu := ⟨.and⟩
instance : Inhabited Mul := ⟨.mul⟩
instance : Inhabited Unary := ⟨.clz⟩
instance : Inhabited Half := ⟨.strh⟩
instance : Inhabited Index := ⟨.off⟩
instance : Inhabited Fp2 := ⟨.add⟩
instance : Inhabited Fp1 := ⟨.abs⟩
instance : Inhabited Inst := ⟨.fflags⟩

/-- Mostly not the program counter. -/
def reg : R Reg := do if (← next 12) = 0 then return 15 else bv 4 15

def anyReg : R Reg := bv 4 16

def operand : R Operand := do
  match ← next 3 with
  | 0 => return .imm (← bv 4 16) (← bv 8 256)
  | 1 => return .shift (← reg) (← bv 2 4) (← bv 5 32)
  | _ => return .shiftReg (← reg) (← bv 2 4) (← reg)

def index : R Index := pick [.off,.post,.pre]

/-- An instruction, registers that hold an address, and registers that hold
    a small number. -/
structure Test where
  inst : Inst
  bases : List Reg := []
  small : List Reg := []
  store : Bool := false

def integer : R Test := do
  match ← next 10 with
  | 0 | 1 | 2 | 3 =>
    let o ← operand
    let small := match o with | .shiftReg _ _ s => [s] | _ => []
    return ⟨.alu (← pick Alu.all) (← coin) (← reg) (← reg) o,[],small,false⟩
  | 4 =>
    let o ← operand
    let small := match o with | .shiftReg _ _ s => [s] | _ => []
    return ⟨.cmp (← coin) (← reg) o,[],small,false⟩
  | 5 => return ⟨.wide (← coin) (← bv 16 65536) (← reg),[],[],false⟩
  | 6 => return ⟨.mul (← pick [.mul,.mla,.umull,.smull]) (← reg) (← if (← coin) then pure 0 else reg) (← reg) (← reg),[],[],false⟩
  | 7 => return ⟨.div (← coin) (← reg) (← reg) (← reg),[],[],false⟩
  | 8 => return ⟨.unary (← pick [.clz,.rev,.rev16]) (← reg) (← reg),[],[],false⟩
  | _ => return ⟨.sbfx (← reg) (← reg) (← bv 5 32) (← bv 5 32),[],[],false⟩

def memory : R Test := do
  match ← next 3 with
  | 0 =>
    let (load,n) := (← coin,← reg)
    let wide ← coin
    let o ← if (← coin) then Offset.imm <$> bv 12 (if wide then 4096 else 64)
      else pure (Offset.shift (← reg) (← bv 2 4) (← bv 5 (if wide then 32 else 4)))
    let small := match o with | .shift m _ _ => [m] | _ => []
    return ⟨.mem load (← coin) (← coin) (← index) n (← reg) o,[n],small,!load⟩
  | 1 =>
    let (op,n) := (← pick [Half.strh,.ldrh,.ldrsb,.ldrsh],← reg)
    let o ← if (← coin) then Offset8.imm <$> bv 8 256 else Offset8.reg <$> reg
    let small := match o with | .reg m => [m] | _ => []
    return ⟨.half op (← coin) (← index) n (← reg) o,[n],small,!op.load⟩
  | _ =>
    let (load,n,wide) := (← coin,← reg,← coin)
    return ⟨.fmem load (← coin) (← coin) (← bv 8 (if wide then 256 else 16)) n (← anyReg),[n],[],!load⟩

def float : R Test := do
  match ← next 9 with
  | 0 | 1 => return ⟨.fp2 (← pick [.add,.sub,.mul,.div]) (← coin) (← anyReg) (← anyReg) (← anyReg),[],[],false⟩
  | 2 | 3 | 4 =>
    return ⟨.fp1 (← pick [.abs,.neg,.sqrt,.cmp,.cvt,.ofInt,.ofIntu,.toInt,.toIntu]) (← coin) (← anyReg) (← anyReg),[],[],false⟩
  | 5 => return ⟨.fcmpz (← coin) (← anyReg),[],[],false⟩
  | 6 => return ⟨← pick [.fmovd (← anyReg) (← anyReg),.fmovs (← bv 5 32) (← bv 5 32),.fflags],[],[],false⟩
  | 7 => return ⟨.core (← coin) (← bv 5 32) (← reg),[],[],false⟩
  | _ => return ⟨.core2 (← coin) (← reg) (← reg) (← anyReg),[],[],false⟩

def jumps : R Test := do
  let far ← coin
  if (← coin) then return ⟨.branch (← coin) (← bv 24 (if far then 2^24 else 64)),[],[],false⟩
  else return ⟨.jump (← coin) (← reg),[],[],false⟩

def test : R Test := do
  match ← next 10 with
  | 0 | 1 | 2 | 3 => integer
  | 4 | 5 | 6 => memory
  | 7 | 8 => float
  | _ => jumps

/-! ## States -/

def data : Nat := 0x20000000
def code : Nat := 0x10800

/-- What memory holds where nothing else was put. -/
def pattern (a : Address) : BitVec 8 := BitVec.ofNat 8 (a.toNat * 167 + a.toNat / 256 * 13 + 89)

def initial (w : Word) (t : Test) : R MState := do
  let mut x : Reg → BitVec 32 := fun _ => 0
  for i in List.range 15 do
    let v ← word
    x := upd x (BitVec.ofNat 4 i) v
  for i in t.small do
    let (keep,large,v) := (← next 4,← coin,← next 16)
    if keep ≠ 0 then x := upd x i (BitVec.ofNat 32 (if large then 3 * v else v))
  for i in t.bases do
    let (keep,k,odd,o) := (← next 8,← next 64,← next 8,← next 4)
    if keep ≠ 0 then x := upd x i (BitVec.ofNat 32 (data + k * 4 - 128 + (if odd = 0 then o else 0)))
  let mut d : Reg → BitVec 64 := fun _ => 0
  for i in List.range 16 do
    let v ← bits64
    d := upd d (BitVec.ofNat 4 i) v
  let flags : Flags := ⟨← coin,← coin,← coin,← coin⟩
  let fflags : Flags := ⟨← coin,← coin,← coin,← coin⟩
  let pc : Address := BitVec.ofNat 32 code
  let mem : Memory := fun a =>
    if a = pc then w.setWidth 8 else if a = pc + 1 then (w >>> 8).setWidth 8
    else if a = pc + 2 then (w >>> 16).setWidth 8 else if a = pc + 3 then (w >>> 24).setWidth 8 else pattern a
  return ⟨x,pc,d,flags,fflags,mem⟩

/-! ## Printing -/

def hex (digits n : Nat) : String :=
  let s := String.ofList (Nat.toDigits 16 n)
  "".pushn '0' (digits - s.length) ++ s

def printFlags (f : Flags) : String := String.join ([f.n,f.z,f.c,f.v].map fun b => if b then "1" else "0")

def printState (s : MState) : String :=
  " ".intercalate ((List.range 15).map (fun i => hex 8 (s.x (BitVec.ofNat 4 i)).toNat) ++ [hex 8 s.pc.toNat] ++
    (List.range 16).map (fun i => hex 16 (s.d (BitVec.ofNat 4 i)).toNat) ++ [printFlags s.flags,printFlags s.fflags])

/-- The addresses that the emulator has: a page of code, and 16 KiB of data. -/
def mapped (all : Bool) : List Nat :=
  if all then (List.range 0x1000).map (0x10000 + ·) ++ (List.range 0x4000).map (data - 0x2000 + ·)
  else (List.range 8).map (code - 4 + ·) ++ (List.range 256).map (data - 128 + ·)

def changes (all : Bool) (s s' : MState) : String :=
  ",".intercalate ((mapped all).filterMap fun a =>
    let a' : Address := BitVec.ofNat 32 a
    if s'.mem a' = s.mem a' then none else some (hex 8 a ++ ":" ++ hex 2 (s'.mem a').toNat))

def one (t : Target) : R String := do
  let c ← if (← next 3) = 0 then pure 14 else bv 4 15
  let x ← test
  let w := x.inst.encode c
  let s ← initial w x
  let head := hex 8 w.toNat ++ "|" ++ printState s ++ "|"
  match decode w with
  | none => return head ++ "undecoded|"
  | some _ =>
    match advance t s with
    | none => return head ++ "none|"
    | some s' => return head ++ printState s' ++ "|" ++ changes x.store s s'

def configs : List (String × Config) :=
  [("armv6-eabi",⟨.armv6,false,.eabi,false,by decide⟩),("armv7a-eabihf",⟨.armv7a,false,.hardfloat,false,by decide⟩),
   ("armv7a-eabi",⟨.armv7a,false,.eabi,false,by decide⟩),("armv7r-eabihf",⟨.armv7r,false,.hardfloat,false,by decide⟩)]

def main (args : List String) : IO UInt32 := do
  let [target,seed,count] := args | IO.eprintln "usage: TARGET SEED COUNT"; return 2
  let some cfg := configs.lookup target | IO.eprintln s!"unknown target {target}"; return 2
  let mut state := seed.toNat!
  for _ in List.range count.toNat! do
    let (line,s) := (one cfg.target).run state
    state := s
    IO.println line
  return 0

end LCC.ARM.WordsTest

def main := LCC.ARM.WordsTest.main
