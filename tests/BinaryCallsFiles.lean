/- Differential check of linked programs with calls. Native exit status is
   read after the machine run and never used as an input to it. -/
import LCC.X86.Binary.Check
import LCC.X86.Binary.Calls.Visit
import LCC.X86.Binary.Calls.Witness

open LCC LCC.Binary LCC.Binary.Calls

private def fail (msg : String) : IO α := throw (IO.userError msg)

private def flagPattern (mask : Nat) : Calls.Flags
  | .CF => mask.testBit 0
  | .ZF => mask.testBit 1
  | .OF => mask.testBit 2
  | .SF => mask.testBit 3
  | .PF => mask.testBit 4

/-- All states of the expanded execution, the final one last. -/
private partial def follow (ge : Asm.genv) (st : Asm.State) (seen : Array Asm.State) :
    Array Asm.State × Asm.State :=
  match AsmexpandProof.tick AsmexpandProof.exec ge st with
  | some st' => follow ge (tidy st') (seen.push st)
  | none => (seen,st)

/-- Memory outside the given regions of `old`, inside them from arrays. -/
@[noinline] private def region (old : Machine.Mem) (parts : List (Nat × Array Nat)) (a : Nat) : Nat :=
  match parts.find? fun x => decide (x.1 ≤ a ∧ a - x.1 < x.2.size) with
  | some x => x.2.getD (a - x.1) 0
  | none => old a

private def cells (m : Machine.Mem) (lo n : Nat) : Array Nat := (Array.range n).map fun i => m (lo+i)

private def tabulateMem (m : Machine.Mem) (ranges : List (Nat × Nat)) : List (Nat × Array Nat) :=
  ranges.map fun x => (x.1,cells m x.1 x.2)

/-- Tabulate registers and flags, which are functions as well. -/
private def tabulated (s : Calls.State) : Calls.State :=
  let regs := (Array.range 16).map fun i => s.regs (Fin.ofNat 16 i)
  let flags := #[s.flags .ZF,s.flags .CF,s.flags .PF,s.flags .SF,s.flags .OF]
  { s with
    regs := fun r => regs.getD r.val 0
    flags := fun | .ZF => flags.getD 0 false | .CF => flags.getD 1 false | .PF => flags.getD 2 false
                 | .SF => flags.getD 3 false | .OF => flags.getD 4 false }

/-- Replay from the caller used in the proof of inhabitation, with other
    registers, flags, stack contents, addresses and undefined flags. -/
private def replay (T : List Fn) (V : List Var) (main : Fn) (last : LCC.Mem) (pcs : Array Nat) (depth : Nat)
    (n : LCC.Int32) (seed : Nat) : IO Unit := do
  let bias := seed * 0x10000000
  let sp := 0x7fffffffe008 - seed*24
  let ra := 0x7fff00001234 + seed
  let junk (i : Nat) : LCC.Int64 := BitVec.ofNat 64 ((seed+i) * 0x9e3779b97f4a7c15)
  let before : State := ⟨0,fun r => junk r.val,flagPattern (seed*7),fun a => (a*37 + seed) % 256⟩
  let entry := callerState (pieces T V) main.addr bias sp ra before
  let lo := sp - depth
  let data := V.map fun v => (bias + v.addr,v.bytes.length)
  let old := region entry.mem (tabulateMem entry.mem ((lo,sp + 64 - lo) :: data))
  let mut s := entry
  let mut count := 0
  for pc in pcs do
    if s.regs rsp == entry.regs rsp + 8 then fail "returned too early"
    unless s.rip == BitVec.ofNat 64 (bias+pc) do fail s!"machine at {s.rip}, expected {bias+pc}"
    let some t := (Calls.step (flagPattern (seed*19+count*13)) s).map tabulated | fail s!"step failed at {pc}"
    count := count+1
    -- Writes outside this region are found by the check of the last state,
    -- which only then drops the chain of single writes.
    if count % 64 == 0 then
      for a in [lo-16:lo] do unless t.mem a == old a do fail "write below the measured depth"
      for a in [sp:sp+16] do unless t.mem a == old a do fail "write above the return slot"
      s := { t with mem := region old (tabulateMem t.mem ((lo,depth) :: data)) }
    else s := t
  unless s.regs rsp == entry.regs rsp + 8 && s.rip == BitVec.ofNat 64 ra && low (s.regs 0) == n do
    fail "concrete return value, address or stack pointer disagrees"
  for r in callee do
    unless s.regs r == entry.regs r do fail s!"register {r.val} was not restored"
  for a in [lo-64:lo] do unless s.mem a == old a do fail "write below the measured depth"
  for a in [sp:sp+64] do unless s.mem a == old a do fail "write above the return slot"
  -- The variables end with the contents of the Asm memory.
  for v in V do
    for i in [0:v.bytes.length] do
      match cell last v.block i with
      | .Byte b => unless s.mem (bias + v.addr + i) == b.toNat do fail "variable differs from Asm"
      | _ => pure ()

private def changed (b : ByteArray) (i : Nat) (bit : UInt8) : ByteArray := b.set! i (b[i]! ^^^ bit)

private def damaged (T : List Fn) (id : Ident) (i : Nat) (bit : Nat) : List Fn :=
  T.map fun f => if f.id = id then { f with body := f.body.set i (f.body[i]! ^^^ bit) } else f

private def checkPair (source preprocessed object image status : String) : IO Unit := do
  let .ok (t,_) := Driver.FrontendHook.run {} source (← IO.FS.readFile preprocessed)
    | fail s!"frontend failed on {source}"
  let atoms := t.c2cState.atoms
  let .ok p := expanded (traceResult t) atoms {} | fail s!"backend failed on {source}"
  let obj ← IO.FS.readBinFile object
  let exe ← IO.FS.readBinFile image
  let u : Input := ⟨names atoms,p,obj,exe⟩
  unless Calls.check (names atoms) p obj exe do fail s!"rejected {image}"
  let some (T,V) := table u | fail "no table"
  let some main := T.find? fun f => f.id = p.prog_main | fail "no main"
  let some st := AsmexpandProof.start p | fail "no startup state"
  let (sts,last) := follow (Genv.globalenv p) st #[]
  let some n := AsmexpandProof.exitResult last | fail s!"expanded Asm did not return for {source}"
  let some depth := depthOf p (sts.size+1) | fail "no depth"
  let long := 20000 < sts.size
  unless long || (depthOf p sts.size).isNone do fail "depth accepted on exhaustion"
  unless (n.toNat % 256) == (← IO.FS.readFile status).trimAscii.toString.toNat?.getD 256 do
    fail s!"machine and native status differ for {image}"
  let .State _ memory := last
  let pcs := sts.flatMap fun st => (addresses T st).toArray
  for seed in [0:if long then 1 else 3] do replay T V main memory pcs depth n seed
  -- One changed bit at every byte of code, in the object, the image or both.
  let mut mutations := 0
  let mut equivalent := 0
  for f in T do
    let some ⟨s,_⟩ := locate u f.id | fail "unlocated"
    for i in [0:f.body.length] do
      let bit : UInt8 := 1 <<< (UInt8.ofNat (i % 8))
      let o := if i % 3 = 1 then obj else changed obj (s.obj.off obj + i) bit
      let e := if i % 3 = 0 then exe else changed exe (s.exe.off exe + i) bit
      if Calls.check (names atoms) p o e then
        fail s!"accepted modified bytes in {image} at {names atoms f.id}+{i}"
      mutations := mutations+1
      -- The certificates alone, which only decode the bytes of the image.
      -- They accept redundant encodings, such as a scale without an index.
      let T' := damaged T f.id i bit.toNat
      if certified p T' V then
        let some main' := T'.find? fun f => f.id = p.prog_main | fail "no main"
        unless long do replay T' V main' memory pcs depth n 5
        equivalent := equivalent+1
      else mutations := mutations+1
  for v in V do
    let some ⟨s,_⟩ := locateData u v.id | fail "unlocated"
    for i in [0:v.bytes.length] do
      let bit : UInt8 := 1 <<< (UInt8.ofNat (i % 8))
      let o := if i % 3 = 1 then obj else changed obj (s.obj.off obj + i) bit
      let e := if i % 3 = 0 then exe else changed exe (s.exe.off exe + i) bit
      if Calls.check (names atoms) p o e then fail s!"accepted modified variable {names atoms v.id}+{i}"
      mutations := mutations+1
  IO.println s!"{source} {image} returned {n.toInt} in {pcs.size} instructions of {T.length} functions, {V.length} variables, depth {depth}, rejected {mutations} mutations, {equivalent} redundant encodings"

def main : List String → IO Unit
  | [] => pure ()
  | source::preprocessed::object::image::status::rest => do
      checkPair source preprocessed object image status
      (← IO.getStdout).flush
      main rest
  | _ => fail "expected groups of source, preprocessed, object, image and status paths"
