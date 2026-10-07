#!/usr/bin/env bash
set -euo pipefail

root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT

probe="$work/DiagnosticsSmoke.lean"
cat > "$probe" <<'LEAN'
import LCC.Cparser.Diagnostics

namespace DiagnosticsSmoke

open LCC.Cparser.Diagnostics

def fail (message : String) : IO α :=
  throw (IO.userError message)

def expect (label : String) (condition : Bool) : IO Unit :=
  if condition then pure () else fail s!"diagnostics smoke test failed: {label}"

def rendered (result : Except Abort (α × DiagState)) : List String :=
  Diag.renderedMessages result

def testLocations : IO Unit := do
  let path := "dir with space/a%b\\c.c"
  let warningMessage : Message :=
    { kind := .WarningMsg, loc := (path, 17), key := some "-Wliteral-range",
      text := "out of range" }
  expect "default location and literal path"
    (warningMessage.render ==
      "dir with space/a%b\\c.c:17: warning: out of range [-Wliteral-range]")
  expect "MSVC location" (warningMessage.render .MSVC ==
    "dir with space/a%b\\c.c(17): warning: out of range [-Wliteral-range]")
  expect "vi location" (warningMessage.render .Vi ==
    "dir with space/a%b\\c.c +17: warning: out of range [-Wliteral-range]")
  expect "file location omits line"
    (pp_loc .Default (file_loc path) == "dir with space/a%b\\c.c: ")
  expect "unknown location" (pp_loc .Default no_loc == "ccomp: ")
  expect "cabs unknown location"
    (pp_loc .Default ("cabs loc unknown", 99) == "ccomp: ")

def testErrorLimits : IO Unit := do
  let limitTwo := Diag.run (do
    error ("first.c", 1) "first"
    error ("second.c", 2) "second"
    error ("unreachable.c", 3) "unreachable") { max_error := 2 }
  match limitTwo with
  | .ok _ => fail "diagnostics smoke test failed: second error must abort at max 2"
  | .error abort =>
      expect "max 2 count" (abort.state.num_errors == 2)
      expect "max 2 stops immediately" (abort.state.messages.size == 2)
      expect "max 2 output" (rendered limitTwo ==
        ["first.c:1: error: first", "second.c:2: error: second"])
  let limitOne := Diag.run (error ("one.c", 4) "only") { max_error := 1 }
  match limitOne with
  | .ok _ => fail "diagnostics smoke test failed: first error must abort at max 1"
  | .error abort => expect "max 1 count" (abort.state.num_errors == 1)
  let unlimited := Diag.run (do
    error ("many.c", 1) "one"
    error ("many.c", 2) "two"
    error ("many.c", 3) "three") { max_error := 0 }
  match unlimited with
  | .error _ => fail "diagnostics smoke test failed: max 0 must be unlimited"
  | .ok (_, state) =>
      expect "unlimited count" (state.num_errors == 3)
      expect "unlimited buffering" (state.messages.size == 3)

def testWarningsAndFatal : IO Unit := do
  let warningState := ({} : DiagState).warning_as_error .Unused_variable
  let warningResult := Diag.run
    (warning ("warn.c", 8) .Unused_variable "unused") warningState
  match warningResult with
  | .error _ => fail "diagnostics smoke test failed: nonfatal -Werror warning aborted"
  | .ok (_, state) =>
      expect "warning-as-error count" (state.num_errors == 1 && state.num_warnings == 0)
      expect "warning-as-error key" (rendered warningResult ==
        ["warn.c:8: error: unused [-Werror,-Wunused-variable]"])
  let warningAtLimit := Diag.run
    (warning ("warn.c", 9) .Unused_variable "still nonfatal")
    { warningState with max_error := 1 }
  match warningAtLimit with
  | .error _ =>
      fail "diagnostics smoke test failed: -Werror must not consult max_error"
  | .ok (_, state) =>
      expect "warning-as-error contributes to error count" (state.num_errors == 1)
  let suppressed := Diag.run
    (warning ("quiet.c", 1) .Unused_variable "unused")
  match suppressed with
  | .error _ => fail "diagnostics smoke test failed: suppressed warning aborted"
  | .ok (_, state) =>
      expect "suppressed warning count"
        (state.num_errors == 0 && state.num_warnings == 0 && state.messages.isEmpty)
  let fatalState := { warningState with error_fatal := true }
  let fatalResult := Diag.run (do
    warning ("fatal.c", 5) .Unused_variable "fatal warning"
    warning ("unreachable.c", 6) .Unnamed "unreachable") fatalState
  match fatalResult with
  | .ok _ => fail "diagnostics smoke test failed: fatal warning must abort"
  | .error abort =>
      expect "fatal warning count" (abort.state.num_errors == 1)
      expect "fatal warning termination" (abort.state.messages.size == 1)

def testRawAndSummary : IO Unit := do
  let checked := Diag.run (do
    error ("bad.c", 3) "bad"
    check_errors)
  match checked with
  | .ok _ => fail "diagnostics smoke test failed: check_errors must abort"
  | .error abort =>
      expect "check_errors resets count" (abort.state.num_errors == 0)
      expect "bare buffered summary" (rendered checked ==
        ["bad.c:3: error: bad", "1 error detected."])
  let raw : Except Abort (Unit × DiagState) :=
    Diag.run (fatal_error_raw "parser details\n")
  match raw with
  | .ok _ => fail "diagnostics smoke test failed: fatal_error_raw must abort"
  | .error abort =>
      expect "raw fatal count" (abort.state.num_errors == 1)
      expect "raw fatal formatting" (rendered raw ==
        ["parser details\nFatal error; compilation aborted."])
  let summarized := Diag.run (do
    error ("summary.c", 2) "bad"
    error_summary)
  match summarized with
  | .error _ => fail "diagnostics smoke test failed: error_summary aborted"
  | .ok (line, state) =>
      expect "error_summary result" (line == some "1 error detected.")
      expect "error_summary resets count" (state.num_errors == 0)
      expect "error_summary buffers output" (rendered summarized ==
        ["summary.c:2: error: bad", "1 error detected."])

def run : IO Unit := do
  testLocations
  testErrorLimits
  testWarningsAndFatal
  testRawAndSummary
  IO.println "diagnostics smoke checks passed"

end DiagnosticsSmoke

def main : IO Unit := DiagnosticsSmoke.run
LEAN

cd "$root"
flock /tmp/lcc-wave134-build.lock lake env lean --run "$probe"
