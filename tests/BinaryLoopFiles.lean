/- Differential check of supplied artifacts. Native exit status is consulted
   after execution, never used as an input to the projected machine. -/
import LCC.X86.Binary.Check
import LCC.X86.Binary.Loop.Concrete

open LCC LCC.Binary

private def fail (msg : String) : IO α := throw (IO.userError msg)

private def changed (b : ByteArray) (i : Nat) : ByteArray := b.set! i (b[i]! ^^^ 1)

private def flagPattern (mask : Nat) : Machine.Flags
  | .CF => mask.testBit 0
  | .ZF => mask.testBit 1
  | .OF => mask.testBit 2
  | .SF => mask.testBit 3
  | .PF => mask.testBit 4

/-- Replay from loaded memory with different caller layouts, registers,
    initial flags and dynamic values of undefined flags. -/
private def replay (exe : ByteArray) (s : Elf.Symbol) (pcs : List Nat)
    (n : LCC.Int32) (seed : Nat) : IO Unit := do
  let bias := seed * 0x10000000
  let base := bias + s.addr
  let sp := 0x7fffffffe008 - seed*16
  let ra := 0x7fff00001234 + seed
  let incoming : LCC.Int64 := BitVec.ofNat 64 (seed * 0x9e3779b97f4a7c15)
  let m := Machine.image exe s bias sp ra
  let some frame := Machine.run 3 ⟨base,sp,incoming.toNat,m⟩ | fail "prologue failed"
  unless frame.rip == base+13 && frame.rsp == sp-8 && frame.rax == sp+8 do
    fail "incorrect prologue"
  let mut c := Loop.startBody sp (fun _ => incoming) (flagPattern (seed*7))
  let mut count := 0
  for pc in (pcs.drop 3).take (pcs.length-5) do
    unless pc == c.pc do fail "concrete PC disagrees with trace"
    let bytes := Machine.fetch frame.mem (base+c.pc) (s.size-c.pc)
    let choices := flagPattern (seed*19+count*13)
    let some next := Loop.concreteStep bytes s.size choices c | fail "body step failed"
    c := next
    count := count+1
  unless pcs.drop (pcs.length-2) == [c.pc,c.pc+4] do fail "incorrect epilogue PC"
  let some ret := Machine.run 2 ⟨base+c.pc,frame.rsp,(c.regs .ax).toNat,frame.mem⟩
    | fail "concrete return failed"
  unless ret.rsp == sp+8 && ret.rip == ra && BitVec.ofNat 32 ret.rax == n do
    fail "concrete return value, address or stack pointer disagrees"

private def checkPair (source preprocessed object image status : String) : IO Unit := do
  let .ok (t,_) := Driver.FrontendHook.run {} source (← IO.FS.readFile preprocessed)
    | fail s!"frontend failed on {source}"
  let atoms := t.c2cState.atoms
  let .ok p := expanded (traceResult t) atoms {} | fail s!"backend failed on {source}"
  let obj ← IO.FS.readBinFile object
  let exe ← IO.FS.readBinFile image
  let some ⟨s,_⟩ := locate ⟨names atoms,p,obj,exe⟩ p.prog_main | fail "missing main"
  let check := Loop.evaluate 4096 (names atoms) p
  let some (pcs,n) := check obj exe | fail s!"execution failed for {image}"
  unless (n.toNat % 256) == (← IO.FS.readFile status).trimAscii.toString.toNat?.getD 256 do
    fail s!"machine and native status differ for {image}"
  unless Loop.execute pcs.length exe s.exe == some (pcs,n) do fail "exact fuel rejected"
  unless (Loop.execute (pcs.length-1) exe s.exe).isNone do fail "insufficient fuel accepted"
  for seed in [0:4] do replay exe s.exe pcs n seed
  let bytes := s.exe.bytes exe
  let mut mutations := 0
  for pc in pcs.eraseDups do
    let some instr := Loop.decode (bytes.drop pc) | continue
    -- Change an encoded operand, including every executed displacement.
    let i := pc + instr.size - 1
    let o := changed obj (s.obj.off obj + i)
    let e := changed exe (s.exe.off exe + i)
    unless (check o exe).isNone && (check obj e).isNone && (check o e).isNone do
      fail s!"accepted modified bytes in {image} at offset {i}"
    mutations := mutations+3
  if mutations = 0 then fail "body never decoded"
  -- Bypass the structural check and test frame recognition directly.
  for i in [0,s.exe.size-2,s.exe.size-1] do
    let e := changed exe (s.exe.off exe + i)
    unless (Loop.execute 4096 e s.exe).isNone do fail "accepted damaged frame"
    mutations := mutations+1
  IO.println s!"{source} {image} returned {n.toInt} in {pcs.length} instructions, rejected {mutations} mutations"

def main : List String → IO Unit
  | [] => pure ()
  | source::preprocessed::object::image::status::rest => do
      checkPair source preprocessed object image status
      main rest
  | _ => fail "expected groups of source, preprocessed, object, image and status paths"
