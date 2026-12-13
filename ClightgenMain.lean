/- Executable entry point for the Lean port of CompCert `clightgen`. -/
import LCC.Export.Runtime
import LCC.Lib.Responsefile
import LCC.Driver.Target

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

private def clightgenExitRequested (state : ExportDriver.State) : Bool :=
  state.helpRequested || state.common.versionRequest.isSome

/-- Parse until an option requests immediate successful exit.  The OCaml
    help/version actions call `exit 0` while `parse_cmdline` is still walking
    the arguments, so later malformed options are deliberately not observed. -/
private def parseClightgenArguments
    (spec : List (Commandline.pattern × Commandline.action ExportDriver.State)) :
    List String → ExportDriver.State → Except Commandline.CmdError ExportDriver.State
  | [], state => .ok state
  | argument :: rest, state =>
      if clightgenExitRequested state then
        .ok state
      else
        match Commandline.find_action argument spec with
        | none => .error (.unknown argument)
        | some (.Set update) => parseClightgenArguments spec rest (update state)
        | some (.Unset update) => parseClightgenArguments spec rest (update state)
        | some (.Self update) =>
            parseClightgenArguments spec rest (update argument state)
        | some (.SelfResult update) =>
            match update argument state with
            | .ok state => parseClightgenArguments spec rest state
            | .error error => .error error
        | some (.String update) =>
            match rest with
            | value :: remaining =>
                parseClightgenArguments spec remaining (update value state)
            | [] => .error (.expectsArgument argument)
        | some (.Integer update) =>
            match rest with
            | value :: remaining =>
                match value.toInt? with
                | some number =>
                    parseClightgenArguments spec remaining (update number state)
                | none => .error (.integerArgument argument value)
            | [] => .error (.expectsArgument argument)
        | some .Ignore =>
            match rest with
            | _ :: remaining => parseClightgenArguments spec remaining state
            | [] => .error (.expectsArgument argument)
        | some (.Unit update) => parseClightgenArguments spec rest (update state)

def parseClightgenCommandLine (arguments : List String)
    (config : Configuration.Config)
    (initial : ExportDriver.State := Clightgen.initialState config) :
    Except Commandline.CmdError ExportDriver.State :=
  parseClightgenArguments (ExportDriver.actions config) arguments initial

def initializeClightgenDiagnosticsColor
    (state : ExportDriver.State) : IO ExportDriver.State := do
  let stderr ← IO.getStderr
  let stderrIsTty ← stderr.isTty
  let term ← IO.getEnv "TERM"
  let enabled := Cparser.Diagnostics.terminalSupportsColor stderrIsTty term
  pure { state with common := { state.common with diagnostics :=
    { state.common.diagnostics with color_diagnostics := enabled } } }

def runClightgen (argv : List String) : IO UInt32 := do
  try
    let expanded ← Responsefile.expandArgs argv
    let arguments ← match expanded with
      | .ok arguments => pure arguments
      | .error error => throw (IO.userError error.message)
    let config ← loadClightgenConfiguration arguments
    let requested := Configuration.search_argv "-target" (clightgenCommandLine arguments).toArray
    match Configuration.validateRequest config requested with
    | .ok () => pure ()
    | .error message => throw (IO.userError message)
    let initial ← initializeClightgenDiagnosticsColor (Clightgen.initialState config)
    match parseClightgenCommandLine arguments config initial with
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
            for message in state.common.diagnostics.messages do
              IO.eprintln (if state.common.diagnostics.color_diagnostics then
                message.renderColor state.common.diagnostics.diagnostics_format
              else message.render state.common.diagnostics.diagnostics_format)
            if state.common.diagnostics.num_errors > 0 then return 2
            let state := { state with common := { state.common with
              diagnostics := { state.common.diagnostics with messages := #[] } } }
            Clightgen.run state config
            pure 0
  catch error =>
    if toString error == Clightgen.frontEndErrorMessage then pure 2
    else clightgenError (toString error)

def main (argv : List String) : IO UInt32 :=
  runClightgen argv

private def parsedHelpBeforeError : Bool :=
  match parseClightgenCommandLine ["-help", "-unknown"] Configuration.defaultConfig with
  | .ok state => state.helpRequested
  | .error _ => false

private def parsedVersionBeforeError : Bool :=
  match parseClightgenCommandLine ["--version", "-unknown"] Configuration.defaultConfig with
  | .ok state => state.common.versionRequest == some ExportDriver.tool_name
  | .error _ => false

private def errorBeforeHelp : Bool :=
  match parseClightgenCommandLine ["-unknown", "-help"] Configuration.defaultConfig with
  | .error (.invalid _) => true
  | _ => false

private def helpConsumedAsOutput : Bool :=
  match parseClightgenCommandLine ["-o", "-help"] Configuration.defaultConfig with
  | .ok state => !state.helpRequested && state.common.flags.option_o == some "-help"
  | .error _ => false

#guard parsedHelpBeforeError
#guard parsedVersionBeforeError
#guard errorBeforeHelp
#guard helpConsumedAsOutput
