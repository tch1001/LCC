/- Differential check of linked programs with calls. Native exit status is
   read after the machine run and never used as an input to it. A program
   is checked as a pair of object and image, and again as an image alone.
   Local or zero-initialized variables are supported by the latter only.
   Programs which store through pointers to local variables are accepted
   with their run, and the static check has to refuse them. -/
import LCC.X86.Binary.Check
import LCC.X86.Binary.Calls.Visit
import LCC.X86.Binary.Calls.Image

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
  -- Absolute addresses in the image are right at one place only.
  let bias := if T.any Fn.fixed then 0 else seed * 0x10000000
  let sp := 0x7fffffffe008 - seed*24
  let ra := 0x7fff00001234 + seed
  let junk (i : Nat) : LCC.Int64 := BitVec.ofNat 64 ((seed+i) * 0x9e3779b97f4a7c15)
  let before : State := ⟨0,fun r => junk r.val,flagPattern (seed*7),fun a => (a*37 + seed) % 256⟩
  let entry := callerState (pieces T V bias) main.addr bias sp ra before
  let lo := sp - depth
  let data := V.map fun v => (bias + v.addr,v.size)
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
    for i in [0:v.size] do
      match cell last v.block i with
      | .Byte b => unless s.mem (bias + v.addr + i) == b.toNat do fail "variable differs from Asm"
      | .Fragment (.Vptr b o) _ k =>
        let some a := (V.find? fun v => decide (v.block = b)).map Var.addr <|>
          (T.find? fun f => decide (f.block = b)).map Fn.addr | fail "variable holds another address"
        unless s.mem (bias + v.addr + i) == byteOf (BitVec.ofNat 64 (bias + a) + o).toNat (7-k) do
          fail "address in a variable differs from Asm"
      | _ => pure ()

private def changed (b : ByteArray) (i : Nat) (bit : UInt8) : ByteArray := b.set! i (b[i]! ^^^ bit)

private def damaged (T : List Fn) (id : Ident) (i : Nat) (bit : Nat) : List Fn :=
  T.map fun f => if f.id = id then { f with body := f.body.set i (f.body[i]! ^^^ bit) } else f

/-- The execution of the expanded Asm, for comparison. -/
private structure Expected where
  p : Asm.program
  last : LCC.Mem
  states : Array Asm.State
  result : LCC.Int32
  depth : Nat
  /-- Whether conditions on the run are needed. -/
  guarded : Bool

private def Expected.pcs (x : Expected) (T : List Fn) : Array Nat :=
  x.states.flatMap fun st => (addresses T st).toArray

private def Expected.long (x : Expected) : Bool := 20000 < x.states.size

private def Expected.run (x : Expected) (T : List Fn) (V : List Var) (seeds : List Nat) : IO Unit := do
  let some main := T.find? fun f => f.id = x.p.prog_main | fail "no main"
  let pcs := x.pcs T
  for seed in seeds do replay T V main x.last pcs x.depth x.result seed

private def Expected.pair (x : Expected) (nm : Ident → String) (obj exe : ByteArray) : Bool :=
  if x.guarded then checkRun nm x.p obj exe (x.states.size+1) == some x.depth else Calls.check nm x.p obj exe

private def Expected.image (x : Expected) (nm : Ident → String) (exe : ByteArray) : Bool :=
  if x.guarded then checkImageRun nm x.p exe (x.states.size+1) == some x.depth else checkImage nm x.p exe

private def expect (source : String) (p : Asm.program) (guarded : Bool) : IO Expected := do
  let some st := AsmexpandProof.start p | fail "no startup state"
  let (sts,last) := follow (Genv.globalenv p) st #[]
  let some n := AsmexpandProof.exitResult last | fail s!"expanded Asm did not return for {source}"
  let some depth := depthOf p (sts.size+1) | fail "no depth"
  let .State _ memory := last
  let x : Expected := ⟨p,memory,sts,n,depth,guarded⟩
  unless x.long || (depthOf p sts.size).isNone do fail "depth accepted on exhaustion"
  return x

private def bit (i : Nat) : UInt8 := 1 <<< (UInt8.ofNat (i % 8))

/-- One changed bit at every byte of code and data, in the object, the
    image or both. Changes of the image are also given to the certificates
    alone, which only decode its bytes. They accept redundant encodings, such
    as a scale without an index. -/
private def checkPair (nm : Ident → String) (x : Expected) (obj exe : ByteArray) : IO (Nat × Nat) := do
  let p := x.p
  let u : Input := ⟨nm,p,obj,exe⟩
  unless x.pair nm obj exe do fail "rejected pair"
  if x.guarded then
    if Calls.check nm p obj exe then fail "conditions are not needed"
    if (checkRun nm p obj exe x.states.size).isSome then fail "accepted on exhaustion"
  let some (T,V) := Calls.table u | fail "no table"
  x.run T V (if x.long then [0] else [0,1,2])
  let mut mutations := 0
  let mut equivalent := 0
  let mut regions := []
  for f in T do
    let some ⟨s,_⟩ := locate u f.id | fail "unlocated"
    regions := (f.id,s,f.body.length) :: regions
    for i in [0:f.body.length] do
      let T' := damaged T f.id i (bit i).toNat
      if certified p T' V then
        unless x.long do x.run T' V [5]
        equivalent := equivalent+1
      else mutations := mutations+1
  for v in V do
    let some ⟨s,_⟩ := locateData u v.id | fail "unlocated"
    regions := (v.id,s,v.size) :: regions
  for (id,s,n) in regions do
    for i in [0:n] do
      let o := if i % 3 = 1 then obj else changed obj (s.obj.off obj + i) (bit i)
      let e := if i % 3 = 0 then exe else changed exe (s.exe.off exe + i) (bit i)
      if x.pair nm o e then fail s!"accepted modified {nm id}+{i}"
      mutations := mutations+1
  return (mutations,equivalent)

private def checkAlone (nm : Ident → String) (x : Expected) (exe : ByteArray) : IO String := do
  let p := x.p
  let u : Calls.Image := ⟨nm,p,exe⟩
  unless x.image nm exe do fail "rejected image"
  if x.guarded then
    if checkImage nm p exe then fail "conditions are not needed"
    if (checkImageRun nm p exe x.states.size).isSome then fail "accepted on exhaustion"
  let some (T,V) := u.table | fail "no table"
  let report := s!"{(x.pcs T).size} instructions of {T.length} functions, {V.length} variables, depth {x.depth}"
  if x.long then return report
  x.run T V [0,1,2]
  let mut mutations := 0
  let mut equivalent := 0
  for (id,n,type) in T.map (fun f => (f.id,f.body.length,2)) ++ V.map fun v => (v.id,v.size,1) do
    let some ⟨(s,g),_⟩ := u.at type id | fail "unlocated"
    for i in [0:n] do
      let e := changed exe (g.off + (s.addr - g.addr) + i) (bit i)
      let written := (relocations exe).any (Relocation.covers (s.addr + i))
      if g.addr + g.filed ≤ s.addr + i then pure ()
      else if type = 1 && !written then
        if x.image nm e then fail s!"accepted modified variable {nm id}+{i}"
        mutations := mutations+1
      -- Every accepted image has to behave as the original.
      else if x.image nm e then
        let some (T',V') := Image.table ⟨nm,p,e⟩ | fail "no table"
        x.run T' V' [5]
        equivalent := equivalent+1
      else mutations := mutations+1
  -- Every bit of the relocation table which gives an address to a variable.
  if let (some a,some n) := (tag exe 7,tag exe 8) then
    if let some g := (segments exe).find? fun g => decide (g.Contains a n) then
      for k in [0:n/24] do
        let r := loadedWord exe (a + 24*k)
        if V.any fun v => decide (v.addr ≤ r ∧ r < v.addr + v.size) then
          for i in [0:192] do
            if x.image nm (changed exe (g.off + (a - g.addr) + 24*k + i/8) (bit i)) then
              fail s!"accepted modified relocation {k}+{i}"
            mutations := mutations+1
  return s!"{report}, image: {mutations} mutations rejected, {equivalent} redundant encodings"

private def checkFiles (mode source preprocessed object image status : String) : IO Unit := do
  let .ok (t,_) := Driver.FrontendHook.run {} source (← IO.FS.readFile preprocessed)
    | fail s!"frontend failed on {source}"
  let atoms := t.c2cState.atoms
  let .ok p := expanded (traceResult t) atoms {} | fail s!"backend failed on {source}"
  let obj ← IO.FS.readBinFile object
  let exe ← IO.FS.readBinFile image
  let x ← expect source p (mode = "run" || mode = "run-image")
  unless (x.result.toNat % 256) == (← IO.FS.readFile status).trimAscii.toString.toNat?.getD 256 do
    fail s!"machine and native status differ for {image}"
  let report := s!"{source} {image} returned {x.result.toInt} in {← checkAlone (names atoms) x exe}"
  if mode = "pair" || mode = "run" then
    let (mutations,equivalent) ← checkPair (names atoms) x obj exe
    IO.println s!"{report}, pair: {mutations} rejected, {equivalent} redundant"
  else
    if x.pair (names atoms) obj exe then fail s!"unexpected support by the pair check of {source}"
    IO.println report

def main : List String → IO Unit
  | [] => pure ()
  | mode::source::preprocessed::object::image::status::rest => do
      checkFiles mode source preprocessed object image status
      (← IO.getStdout).flush
      main rest
  | _ => fail "expected groups of mode, source, preprocessed, object, image and status"
