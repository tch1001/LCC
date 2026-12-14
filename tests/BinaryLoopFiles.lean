/- Differential check of supplied artifacts. Native exit status is consulted
   after execution, never used as an input to the projected machine. -/
import LCC.X86.Binary.Check
import LCC.X86.Binary.Loop

open LCC LCC.Binary

private def fail (msg : String) : IO α := throw (IO.userError msg)

private def changed (b : ByteArray) (i : Nat) : ByteArray := b.set! i (b[i]! ^^^ 1)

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
