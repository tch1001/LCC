/- Executable entry point for the Lean port of CompCert `clightgen`. -/
import LCC.Export.Runtime
import LCC.Lib.Responsefile

open LCC

def clightgenCommandLine (argv : List String) : List String :=
  "clightgen" :: argv

def loadClightgenConfiguration (argv : List String) : IO Configuration.Config := do
  let app ← try IO.appPath catch _ => pure (System.FilePath.mk ".")
  let executableDirectory := app.parent.getD (System.FilePath.mk ".") |>.toString
  let cwd ← try pure (← IO.currentDir).toString catch _ => pure "."
  let environment ← IO.getEnv "COMPCERT_CONFIG"
  let arguments := (clightgenCommandLine argv).toArray
  match ← Configuration.locateConfigFile arguments environment cwd executableDirectory with
  | some filename =>
      match ← Configuration.loadFile filename with
      | .ok config => pure config
      | .error error => throw (IO.userError error.message)
  | none =>
      if (Configuration.search_argv "-conf" arguments).isSome ||
          (Configuration.search_argv "-target" arguments).isSome || environment.isSome then
        throw (IO.userError "cannot find compcert.ini configuration file")
      else
        pure Configuration.defaultConfig

def clightgenError (message : String) : IO UInt32 := do
  IO.eprintln s!"clightgen: error: {message}"
  pure 2

def runClightgen (argv : List String) : IO UInt32 := do
  try
    let expanded ← Responsefile.expandArgs argv
    let arguments ← match expanded with
      | .ok arguments => pure arguments
      | .error error => throw (IO.userError error.message)
    let config ← loadClightgenConfiguration arguments
    match ExportDriver.parse (clightgenCommandLine arguments) config
        (Clightgen.initialState config) with
    | .error error => clightgenError error.message
    | .ok state =>
        if state.helpRequested then
          IO.print (ExportDriver.usage_string config)
          return 0
        match state.common.versionRequest with
        | some toolName =>
            IO.print (CommonOptions.version_string toolName)
            return 0
        | none =>
            Clightgen.run state config
            pure 0
  catch error =>
    if toString error == Clightgen.frontEndErrorMessage then pure 2
    else clightgenError (toString error)

def main (argv : List String) : IO UInt32 :=
  runClightgen argv
