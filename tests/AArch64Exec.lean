/- Execute single A64 words from given states, for tests/aarch64-exec.py.

   usage: lean --run tests/AArch64Exec.lean CASES OUT

   Each line of CASES has decimal numbers: the word, the program counter, SP,
   X0 to X30, D0 to D31, NZCV as four bits, and addresses. The byte of memory
   at address `a` is `(37 * a + 11 * (a / 256) + 5) mod 256`. The answer is the
   next state in the same form, with the 16 bytes at each of the addresses. -/
import LCC.AArch64.Machine.Exec

namespace LCC.AArch64.Machine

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
      return " ".intercalate (out.reverse.map toString)

end LCC.AArch64.Machine

def main : List String → IO UInt32
  | [cases, out] => do
    let h ← IO.FS.Handle.mk out .write
    for line in (← IO.FS.lines cases) do h.putStrLn (LCC.AArch64.Machine.answer line)
    return 0
  | _ => do IO.eprintln "usage: CASES OUT"; return 2
