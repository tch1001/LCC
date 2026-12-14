/-
  Proof dependencies plus executable checks under the standard file
  profile. For these fixtures we also require the independent machine
  interpreter to reproduce the old result when the old checker accepts.
-/
import LCC.Driver.Integration.LoopCandidate
import LCC.Driver.Integration.Emit

open LCC LCC.Integration

#print axioms LoopSource.check_iff
#print axioms LoopSource.check_sound
#print axioms LoopSource.check_returns
#print axioms LoopSource.Verified.behaviors
#print axioms LoopSource.Verified.completed
#print axioms LoopSource.compatible
#print axioms LoopSource.emits
#print axioms compileCFile_expanded

def main (paths : List String) : IO Unit := do
  if paths.isEmpty then throw (IO.userError "expected input transcripts")
  for input in paths do
    let stem := (input.dropEnd 2).toString
    let name := (System.FilePath.mk stem).fileName.getD stem
    let src ← IO.FS.readBinFile ("tests/c/" ++ name)
    let raw ← IO.FS.readBinFile input
    let some source := withSourceBytes src some | throw (IO.userError s!"source encoding {name}")
    let some text := withSourceBytes raw some | throw (IO.userError s!"transcript encoding {name}")
    let obj ← IO.FS.readBinFile (stem ++ ".o")
    let exe ← IO.FS.readBinFile (stem ++ ".exe")
    let some o := LoopSource.check {} 1024 {} input source text obj exe
      | throw (IO.userError s!"rejected linked program {name}")
    let some (pcs,r) := Binary.Loop.evaluate 1024 o.names o.program obj exe
      | throw (IO.userError s!"byte execution failed for {name}")
    unless r == o.result && LoopSource.observe {} input source 1024 == some r do
      throw (IO.userError s!"wrong return {name}")
    if let some old := checkCandidate {} 1024 {} input source text obj exe then
      unless old.result == r && old.assembly {} == o.assembly {} do
        throw (IO.userError s!"inconsistent old and new acceptance {name}")
    for (tag, verdict) in [
        ("budget", LoopSource.check {} 1 {} input source text obj exe),
        ("transcript", LoopSource.check {} 1024 {} input source (text ++ "int z;\n") obj exe),
        ("object", LoopSource.check {} 1024 {} input source text exe exe),
        ("image", LoopSource.check {} 1024 {} input source text obj obj)] do
      if verdict.isSome then throw (IO.userError s!"accepted invalid {tag} {name}")
    IO.println s!"{name} checked {pcs.length} instructions, EAX = {r.toNat}"
