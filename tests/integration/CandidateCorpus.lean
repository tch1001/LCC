/-
  End-to-end acceptance under the default CheckSource profile. Input
  triples come from tests/binary-corpus.sh. The freestanding environment
  has no supplied headers. This differs from the stage-specific corpus
  test with explicit CompCert and test header fixtures.
-/
import LCC.Driver.Integration.CheckedSource

open LCC LCC.Integration

def main (paths : List String) : IO Unit := do
  let mut spelling := 0
  let mut original := []
  let mut checked := []
  for input in paths do
    let stem := (input.dropEnd 2).toString
    let name := (System.FilePath.mk stem).fileName.getD stem
    let src ← IO.FS.readBinFile ("tests/c/" ++ name)
    let raw ← IO.FS.readBinFile input
    let some source := withSourceBytes src some | throw (IO.userError s!"source encoding {name}")
    let some transcript := withSourceBytes raw some | throw (IO.userError s!"transcript encoding {name}")
    if (Cparser.Preprocess.validate {} source transcript).isSome then
      spelling := spelling + 1
    let obj ← IO.FS.readBinFile (stem ++ ".o")
    let exe ← IO.FS.readBinFile (stem ++ ".exe")
    let old := checkCandidate {} 1024 {} input source transcript obj exe
    if let some o := old then
      unless observe {} input source == some o.result do
        throw (IO.userError s!"source observation mismatch {name}")
      original := name :: original
    let result := CheckedSource.candidate {} 1024 {} input source transcript obj exe
    if old.isSome && result.isNone then throw (IO.userError s!"lost original acceptance {name}")
    if let some o := result then
      if let some before := old then
        unless before.result == o.result && before.assembly {} == o.assembly {} do
          throw (IO.userError s!"changed earlier verdict {name}")
      else
        unless LoopSource.observe {} input source 1024 == some o.result do
          throw (IO.userError s!"loop observation mismatch {name}")
      IO.println s!"Checked source and image {name} returning EAX = {o.result.toNat}"
      checked := name :: checked
  IO.println s!"Default profile accepted {spelling}/{paths.length} preprocessing transcripts"
  IO.println s!"Checked source through linked bytes for {checked.length}/{paths.length} default-option programs"
  unless paths.length == 74 && original.contains "01_return42.c" &&
      original.contains "02_arith.c" && checked.contains "03_if_while.c" &&
      checked.contains "04_for_break_continue.c" do
    throw (IO.userError "incomplete artifact coverage or lost basic source validation")
