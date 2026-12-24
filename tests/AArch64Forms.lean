/- Instructions of every form of `Machine.Inst`, for tests/aarch64-forms.py.

   usage: lean --run tests/AArch64Forms.lean gen SEED COUNT OUT
          lean --run tests/AArch64Forms.lean decode WORDS OUT
          lean --run tests/AArch64Forms.lean exec CASES OUT

   `gen` writes, for each constructor of `Inst` and each choice of its
   operations and flags, COUNT instructions with random and extreme operand
   fields: the word in decimal, a tab, and the instruction as `Repr` prints it.
   `decode` does the same for the words of a file, one decimal number per
   line; a word that is not decoded gives `unknown`.

   `exec` runs single words. A line of CASES has decimal numbers: the word,
   the program counter, SP, X0 to X30, D0 to D31, NZCV as four bits, and
   addresses. The byte of memory at address `a` is
   `(37 * a + 11 * (a / 256) + 5) mod 256`. The answer is the next state in the
   same order with the 16 bytes at each of the addresses, a `|`, and the
   accesses of the instruction (`r` or `w`, address, size); or `undefined`, or
   `unknown` for a word that is not decoded. -/
import LCC.AArch64.Machine.Rights

namespace LCC.AArch64.Machine

abbrev Gen := StateM StdGen

def below (n : Nat) : Gen Nat := fun g => randNat g 0 (n - 1)

/-- A field of `w` bits: often zero, one, the largest values or the sign bit. -/
def field (w : Nat) : Gen (BitVec w) := do
  let k ← below 12
  let v ← below (2 ^ w)
  return BitVec.ofNat w <|
    match k with
    | 0 => 0 | 1 => 1 | 2 => 2 ^ w - 1 | 3 => 2 ^ w - 2 | 4 => 2 ^ (w - 1) | 5 => 2 ^ (w - 1) - 1
    | _ => v

/-- A register number; 31 and the registers with a role are frequent. -/
def reg : Gen Reg := do
  let k ← below 10
  let v ← below 32
  return BitVec.ofNat 5 <|
    match k with
    | 0 => 31 | 1 => 30 | 2 => 29 | 3 => 0 | 4 => 16
    | _ => v

def bools : List Bool := [false, true]

def each {A B : Type} (l : List A) (f : A → List B) : List B := l.flatMap f

def accesses : List Access := Access.all
def indexes : List Index := [.off, .post, .pre]
def logics : List Logic := [.and, .orr, .eor, .ands]
def shifts : List (BitVec 2) := [0, 1, 2, 3]

/-- One generator for each choice of the operations and flags. -/
def forms : List (Gen Inst) :=
  (bools.map fun page => do return .adr page (← field 21) (← reg))
  ++ (each bools fun sf => each bools fun sub => each bools fun flags => bools.map fun shift => do
        return .addImm sf sub flags shift (← field 12) (← reg) (← reg))
  ++ (each bools fun sf => logics.map fun op => do
        return .logicImm sf op (← field 1) (← field 6) (← field 6) (← reg) (← reg))
  ++ (each bools fun sf => [Wide.movn, .movz, .movk].map fun op => do
        return .moveWide sf op (← field 2) (← field 16) (← reg))
  ++ (each bools fun sf => [Field.sbfm, .bfm, .ubfm].map fun op => do
        return .bitfield sf op (← field 1) (← field 6) (← field 6) (← reg) (← reg))
  ++ ((List.range 16).map fun c => do return .branchCond (BitVec.ofNat 4 c) (← field 19))
  ++ (bools.map fun link => do return .branch link (← field 26))
  ++ (each bools fun sf => bools.map fun nonzero => do return .compareBranch sf nonzero (← field 19) (← reg))
  ++ (bools.map fun nonzero => do return .testBranch nonzero (← field 6) (← field 14) (← reg))
  ++ ([Jump.br, .blr, .ret].map fun op => do return .jump op (← reg))
  ++ [pure .nop]
  ++ (each indexes fun idx => bools.map fun load => do return .pair idx load (← field 7) (← reg) (← reg) (← reg))
  ++ (accesses.map fun a => do return .memImm a (← field 12) (← reg) (← reg))
  ++ (each accesses fun a => indexes.map fun idx => do return .memIdx a idx (← field 9) (← reg) (← reg))
  ++ (each accesses fun a => each bools fun scaled => (List.range 8).map fun ext => do
        return .memReg a (← reg) (BitVec.ofNat 3 ext) scaled (← reg) (← reg))
  ++ (each bools fun sf => each logics fun op => each shifts fun shift => bools.map fun invert => do
        return .logicReg sf op shift invert (← reg) (← field 6) (← reg) (← reg))
  ++ (each bools fun sf => each bools fun sub => each bools fun flags => shifts.map fun shift => do
        return .addReg sf sub flags shift (← reg) (← field 6) (← reg) (← reg))
  ++ (each bools fun sf => each bools fun sub => each bools fun flags => (List.range 8).map fun ext => do
        return .addExt sf sub flags (← reg) (BitVec.ofNat 3 ext) (← field 3) (← reg) (← reg))
  ++ (each bools fun sf => each bools fun inc => (List.range 16).map fun c => do
        return .select sf inc (← reg) (BitVec.ofNat 4 c) (← reg) (← reg))
  ++ (each bools fun sf => [Alu2.udiv, .sdiv, .lslv, .lsrv, .asrv, .rorv].map fun op => do
        return .alu2 sf op (← reg) (← reg) (← reg))
  ++ (each bools fun sf => [Alu1.rbit, .rev16, .rev, .clz, .cls].map fun op => do return .alu1 sf op (← reg) (← reg))
  ++ ([Mul.madd false, .madd true, .msub false, .msub true, .smulh, .umulh].map fun op => do
        return .mul op (← reg) (← reg) (← reg) (← reg))
  ++ ([Float1.mov false, .mov true, .abs false, .abs true, .neg false, .neg true, .sqrt false, .sqrt true, .toSingle,
        .toDouble].map fun op => do return .float1 op (← reg) (← reg))
  ++ (each bools fun dbl => [Float2.mul, .div, .add, .sub, .max, .min, .nmul].map fun op => do
        return .float2 dbl op (← reg) (← reg) (← reg))
  ++ (each bools fun dbl => each bools fun negate => bools.map fun sub => do
        return .float3 dbl negate sub (← reg) (← reg) (← reg) (← reg))
  ++ (bools.map fun dbl => do return .floatCmp dbl (← reg) (← reg))
  ++ (bools.map fun dbl => do return .floatCmpZero dbl (← reg))
  ++ (bools.map fun dbl => do return .floatImm dbl (← field 8) (← reg))
  ++ (each bools fun dbl => (List.range 16).map fun c => do
        return .floatSelect dbl (← reg) (BitVec.ofNat 4 c) (← reg) (← reg))
  ++ (each bools fun sf => each bools fun dbl => bools.map fun unsigned => do
        return .floatOfInt sf dbl unsigned (← reg) (← reg))
  ++ (each bools fun sf => each bools fun dbl => bools.map fun unsigned => do
        return .intOfFloat sf dbl unsigned (← reg) (← reg))
  ++ (bools.map fun dbl => do return .floatOfBits dbl (← reg) (← reg))
  ++ (bools.map fun dbl => do return .bitsOfFloat dbl (← reg) (← reg))

def text (i : Inst) : String := (repr i).pretty 100000

def generate (seed count : Nat) (h : IO.FS.Handle) : IO Unit := do
  let mut g := mkStdGen seed
  for form in forms do
    for _ in List.range count do
      let (i, g') := form g
      g := g'
      h.putStrLn s!"{i.encode.toNat}\t{text i}"

def pattern (a : Address) : BitVec 8 := BitVec.ofNat 8 (37 * a.toNat + 11 * (a.toNat / 256) + 5)

def answer (line : String) : String := Id.run do
  let v := ((line.splitOn " ").map String.toNat!).toArray
  let bits := v[66]!
  let s : MState :=
    { x := fun r => BitVec.ofNat 64 v[3 + r.toNat]!
      sp := BitVec.ofNat 64 v[2]!, pc := BitVec.ofNat 64 v[1]!
      d := fun r => BitVec.ofNat 64 v[34 + r.toNat]!
      flags := ⟨bits.testBit 3, bits.testBit 2, bits.testBit 1, bits.testBit 0⟩
      mem := pattern }
  let w : Word := BitVec.ofNat 32 v[0]!
  match decode w with
  | none => return "unknown"
  | some i =>
    if i.encode ≠ w then return "wrong encoding"
    match exec i s with
    | none => return "undefined"
    | some s' =>
      let f := s'.flags
      let nzcv := 8 * f.n.toNat + 4 * f.z.toNat + 2 * f.c.toNat + f.v.toNat
      let mut out := [s'.sp.toNat, s'.pc.toNat]
      for k in List.range 31 do out := (s'.x (BitVec.ofNat 5 k)).toNat :: out
      for k in List.range 32 do out := (s'.d (BitVec.ofNat 5 k)).toNat :: out
      out := nzcv :: out
      for a in v[67:] do out := readBytes s'.mem (BitVec.ofNat 64 a) 16 :: out
      let touched := (touches i s).map fun t => s!"{if t.write then "w" else "r"} {t.address.toNat} {t.size}"
      return " ".intercalate (out.reverse.map toString) ++ " | " ++ " ".intercalate touched

end LCC.AArch64.Machine

open LCC.AArch64.Machine in
def main : List String → IO UInt32
  | ["gen", seed, count, out] => do
    generate seed.toNat! count.toNat! (← IO.FS.Handle.mk out .write)
    return 0
  | ["decode", words, out] => do
    let h ← IO.FS.Handle.mk out .write
    for line in (← IO.FS.lines words) do
      let w : Word := BitVec.ofNat 32 line.toNat!
      h.putStrLn <| match decode w with
        | none => "unknown"
        | some i => if i.encode = w then text i else "wrong encoding"
    return 0
  | ["exec", cases, out] => do
    let h ← IO.FS.Handle.mk out .write
    for line in (← IO.FS.lines cases) do h.putStrLn (answer line)
    return 0
  | _ => do IO.eprintln "usage: gen SEED COUNT OUT | decode WORDS OUT | exec CASES OUT"; return 2
