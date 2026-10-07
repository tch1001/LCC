#!/usr/bin/env bash
set -euo pipefail

root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
overlay="$work/lean-overlay"
mkdir -p "$overlay/LCC"
cp -rs "$root/.lake/build/lib/lean/LCC/." "$overlay/LCC/"
unlink "$overlay/LCC/Cparser/Diagnostics.olean"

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

def renderedTerminal (result : Except Abort (α × DiagState)) : List String :=
  Diag.renderedTerminalMessages result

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

def testColor : IO Unit := do
  let warningMessage : Message :=
    { kind := .WarningMsg, loc := ("color.c", 7), key := some "-Wliteral-range",
      text := "out of range" }
  let errorMessage : Message :=
    { kind := .ErrorMsg, loc := no_loc, key := none, text := "bad" }
  expect "plain rendering remains uncolored"
    (warningMessage.render == "color.c:7: warning: out of range [-Wliteral-range]" &&
      !warningMessage.render.contains '\x1b')
  expect "warning ANSI boundaries" (warningMessage.renderColor ==
    "\x1b[1mcolor.c:7:\x1b[0m \x1b[35;1mwarning:\x1b[0m " ++
      "\x1b[1mout of range [-Wliteral-range]\x1b[0m")
  expect "error ANSI boundaries" (errorMessage.renderColor ==
    "\x1b[1mccomp:\x1b[0m \x1b[31;1merror:\x1b[0m \x1b[1mbad\x1b[0m")
  let rawMessage : Message :=
    { kind := .FatalErrorMsg, loc := no_loc, key := none,
      text := "raw\nmessage", raw := true }
  expect "raw output is never colored"
    (rawMessage.renderColor == "raw\nmessage" && !rawMessage.renderColor.contains '\x1b')
  expect "TTY color capability"
    (terminalSupportsColor true (some "xterm-256color"))
  expect "non-TTY disables color"
    (!terminalSupportsColor false (some "xterm-256color"))
  expect "dumb terminal disables color" (!terminalSupportsColor true (some "dumb"))
  expect "empty terminal disables color" (!terminalSupportsColor true (some ""))
  expect "missing terminal disables color" (!terminalSupportsColor true none)
  let colored := Diag.run (error ("color.c", 8) "bad") { color_diagnostics := true }
  expect "plain buffer API remains parseable"
    (rendered colored == ["color.c:8: error: bad"])
  expect "terminal buffer API honors color"
    (renderedTerminal colored ==
      ["\x1b[1mcolor.c:8:\x1b[0m \x1b[31;1merror:\x1b[0m \x1b[1mbad\x1b[0m"])
  let disabled := Diag.run (process_option "-fno-diagnostics-color")
    { color_diagnostics := true }
  match disabled with
  | .error _ => fail "diagnostics smoke test failed: disabling color aborted"
  | .ok (recognized, state) =>
      expect "disable color option" (recognized && !state.color_diagnostics)
  let positive := Diag.run (process_option "-fdiagnostics-color")
  match positive with
  | .error _ => fail "diagnostics smoke test failed: color option aborted"
  | .ok (recognized, state) =>
      expect "positive color option does not force incapable output"
        (recognized && !state.color_diagnostics)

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
  testColor
  testErrorLimits
  testWarningsAndFatal
  testRawAndSummary
  IO.println "diagnostics smoke checks passed"

end DiagnosticsSmoke

def main : IO Unit := DiagnosticsSmoke.run
LEAN

runtimeColorChecks() {
  local compiler="${LCC:-$root/.lake/build/bin/lcc}"
  local config="${COMPCERT_CONFIG:-$root/../compcert.ini}"
  local escape=$'\033'

  command -v script >/dev/null 2>&1 || {
    printf '%s\n' 'diagnostics runtime color checks require script(1)' >&2
    exit 1
  }
  command -v timeout >/dev/null 2>&1 || {
    printf '%s\n' 'diagnostics runtime color checks require timeout(1)' >&2
    exit 1
  }
  test -x "$compiler"
  test -r "$config"

  printf '%s\n' \
    'char *pointer = 1;' \
    'int main(void) { return pointer != 0; }' > "$work/color-probe.c"

  runPty() {
    local term="$1"
    local output="$2"
    shift 2
    local command
    local quoted
    printf -v command 'TERM=%q COMPCERT_CONFIG=%q' "$term" "$config"
    for argument in "$compiler" "$@"; do
      printf -v quoted '%q' "$argument"
      command+=" $quoted"
    done
    timeout --kill-after=2s 30s script -qefc "$command" "$output" >/dev/null
  }

  TERM=xterm-256color COMPCERT_CONFIG="$config" \
    timeout --kill-after=2s 30s "$compiler" \
      -fdiagnostics-color -Wwave134-color-probe -S "$work/color-probe.c" \
      -o "$work/plain.s" >"$work/plain.out" 2>"$work/plain.err"
  grep -Eiq 'warning|unknown warning' "$work/plain.err"
  grep -Fq 'color-probe.c' "$work/plain.err"
  if grep -Fq "$escape" "$work/plain.err"; then
    printf '%s\n' 'diagnostics pipe output unexpectedly contains ANSI escapes' >&2
    exit 1
  fi

  runPty xterm-256color "$work/xterm.typescript" \
    -fdiagnostics-color -Wwave134-color-probe -S "$work/color-probe.c" \
    -o "$work/xterm.s"
  grep -Eiq 'warning|unknown warning' "$work/xterm.typescript"
  grep -Fq "$escape" "$work/xterm.typescript"
  grep -F 'color-probe.c' "$work/xterm.typescript" > "$work/xterm-frontend-lines"
  grep -Fq "$escape" "$work/xterm-frontend-lines"

  runPty dumb "$work/dumb.typescript" \
    -fdiagnostics-color -Wwave134-color-probe -S "$work/color-probe.c" \
    -o "$work/dumb.s"
  grep -Eiq 'warning|unknown warning' "$work/dumb.typescript"
  grep -Fq 'color-probe.c' "$work/dumb.typescript"
  if grep -Fq "$escape" "$work/dumb.typescript"; then
    printf '%s\n' 'TERM=dumb diagnostics unexpectedly contain ANSI escapes' >&2
    exit 1
  fi

  runPty xterm-256color "$work/disabled.typescript" \
    -fno-diagnostics-color -Wwave134-color-probe -S "$work/color-probe.c" \
    -o "$work/disabled.s"
  grep -Eiq 'warning|unknown warning' "$work/disabled.typescript"
  grep -Fq 'color-probe.c' "$work/disabled.typescript"
  if grep -Fq "$escape" "$work/disabled.typescript"; then
    printf '%s\n' '-fno-diagnostics-color did not suppress ANSI escapes' >&2
    exit 1
  fi

  printf '%s\n' 'diagnostics runtime color checks passed'
}

cd "$root"
lean_path="$(lake env printenv LEAN_PATH)"
lean_bin="$(command -v lean)"
flock /tmp/lcc-wave134-build.lock \
  env LEAN_PATH="$overlay:$lean_path" "$lean_bin" -DwarningAsError=true \
    -o "$overlay/LCC/Cparser/Diagnostics.olean" LCC/Cparser/Diagnostics.lean
flock /tmp/lcc-wave134-build.lock \
  env LEAN_PATH="$overlay:$lean_path" "$lean_bin" --run "$probe"

if [ "${DIAGNOSTICS_RUNTIME_CHECK:-1}" = 1 ]; then
  runtimeColorChecks
else
  printf '%s\n' \
    'diagnostics runtime color checks skipped (DIAGNOSTICS_RUNTIME_CHECK=0)'
fi
