/-
  LCC — Lean C Compiler
  UNVERIFIED GLUE.  Entry point of the `lcc` executable, corresponding to the
  `let _ = Printexc.record_backtrace ... main ()` tail of CompCert's
  `driver/Driver.ml`.

  The import closure is deliberately narrow — the pure driver layer
  (`LCC.Driver.Driver`), the verified compiler (`LCC.Driver.Compiler`), the
  x86 expander, the assembly printer and the backend-oracle instances, all
  reached through `LCC.Driver.Pipeline`.  It must **not** import `LCC`, whose
  proof files depend on Mathlib and would drag the entire Mathlib closure into
  native compilation; see `docs/progress/Pipeline.md`.

  The C front end (`Cparser.Parse`, `Cparser.Elab`, `Cfrontend.C2C`) is now
  wired through `LCC.Pipeline.parse_c_file`; see
  `docs/progress/Frontend-e2e.md`.
-/
import LCC.Driver.Pipeline
import LCC.Driver.PipelineTest

open LCC

/-! ## Configuration

CompCert reads `compcert.ini` and dies if it cannot find it.  The Lean
executable is usually run from a build tree with no `compcert.ini` next to
it, and `Configuration.defaultConfig` already *is* the x86-64 ELF/Linux
target this port is compiled for, so a missing file falls back to that
default instead of being fatal. -/

/-- `Commandline.parse_cmdline` and `Configuration.search_argv` both index
    from 1, like OCaml's `Sys.argv`.  Lean's `main` receives the arguments
    without the program name, so it is put back here; forgetting this silently
    drops the first option. -/
def commandLine (argv : List String) : List String := "lcc" :: argv

def loadConfiguration (argv : List String) : IO Configuration.Config := do
  let exeDir ← try pure (← IO.appPath).toString catch _ => pure "."
  let cwd ← try pure (← IO.currentDir).toString catch _ => pure "."
  let envConfig ← IO.getEnv "COMPCERT_CONFIG"
  match ← Configuration.loadLocated (commandLine argv).toArray envConfig cwd exeDir with
  | .ok config => pure config
  | .error _ => pure Configuration.defaultConfig

/-! ## Backend self-test

`lcc --backend-selftest [dir]` compiles the hand-built
`int main(void) { return 42; }` compilation unit of
`LCC/Driver/PipelineTest.lean` all the way to an executable and runs it.  It
exercises `Compiler.transf_c_program` → `Asmexpand.expand_program` →
`PrintAsm.print_program` → `as`/`ld` without needing the front end. -/

def runProcess (cmd : String) (args : List String) : IO (Nat × String × String) := do
  let output ← IO.Process.output { cmd := cmd, args := args.toArray }
  pure (output.exitCode.toNat, output.stdout, output.stderr)

def backendSelftest (directory : String) : IO UInt32 := do
  match LCC.PipelineTest.assembly with
  | .error message =>
      IO.eprintln s!"backend self-test: compilation failed: {message}"
      pure 1
  | .ok assembly => do
    let base := System.FilePath.mk directory
    IO.FS.createDirAll base
    let asmFile := base / "lcc_selftest.s"
    let exeFile := base / "lcc_selftest"
    IO.FS.writeFile asmFile assembly
    IO.println s!"backend self-test: wrote {asmFile}"
    let (code, _, err) ← runProcess "gcc" ["-o", exeFile.toString, asmFile.toString]
    if code != 0 then
      IO.eprintln s!"backend self-test: gcc failed ({code}): {err}"
      return 1
    let (status, _, _) ← runProcess exeFile.toString []
    IO.println s!"backend self-test: {exeFile} exited with status {status}"
    if status == 42 then
      IO.println "backend self-test: OK"
      pure 0
    else
      IO.eprintln s!"backend self-test: expected exit status 42, got {status}"
      pure 1

/-! ## Driver -/

def reportError (message : String) : IO UInt32 := do
  IO.eprintln s!"lcc: error: {message}"
  pure 1

def runDriver (argv : List String) : IO UInt32 := do
  let config ← loadConfiguration argv
  match Driver.parse (commandLine argv) config {} with
  | .error error => reportError error.message
  | .ok state =>
    if state.helpRequested then
      IO.print (Driver.usage_string config)
      return 0
    match state.common.versionRequest with
    | some toolName =>
        IO.print (CommonOptions.version_string toolName)
        return 0
    | none =>
    match Driver.compilation_plan state with
    | .error error => reportError error.message
    | .ok plan =>
        try
          Pipeline.runPlan state plan config Pipeline.defaultFrontEnd argv
          pure 0
        catch e =>
          -- The front end has already printed its diagnostics; CompCert's
          -- `main` exits with status 2 when `Diagnostics.Abort` escapes.
          if toString e == Pipeline.frontEndErrorMessage then pure 2
          else reportError (toString e)

def main (argv : List String) : IO UInt32 := do
  match argv with
  | ["--backend-selftest"] => backendSelftest "."
  | ["--backend-selftest", directory] => backendSelftest directory
  | _ => runDriver argv
