/-
  LCC — Lean C Compiler
  UNVERIFIED GLUE.  Executable glue for the backend half of the compiler,
  playing the role of the parts of CompCert's `driver/Driver.ml` that are
  *outside* the pure command-line layer already ported in
  `LCC/Driver/Driver.lean`:

  * `compile_csyntax` is `Driver.compile_c_ast` minus its front end: the
    verified compiler trace, then the x86 pseudo-instruction expander
    `Asmexpand.expand_program`, then the ELF assembly printer
    `PrintAsm.print_program`.  It is pure (`Except String String`); the IO
    layer writes enabled typed trace artifacts before finishing expansion.
  * `runPlan` executes a `Driver.CompilationPlan` — preprocessing, C-to-
    assembly, assembling, linking — over the real filesystem, using
    `Frontend.preprocess`, `Assembler.assemble` and `Linker.linker`.

  * `parse_c_file` is `driver/Frontend.ml`'s function of the same name:
    `Parse.preprocessed_file` (check → `Parse.parse_string` →
    `Elab.elab_file` → `Parse.transform_program`) followed by
    `C2C.convertProgram`, with the `Diagnostics.Diag` state run here and
    its messages printed to stderr.

  See `PipelineProof` for the verified boundaries. File IO occurs in the
  second half.
-/
import LCC.Driver.Compiler
import LCC.Driver.CompilerTraceIO
import LCC.Driver.CompilerProfile
import LCC.Driver.InterpRuntime
import LCC.Driver.Timing
import LCC.Debug.Runtime
import LCC.Driver.FrontendHook
import LCC.Backend.RTLgenaux
import LCC.Backend.Selectionaux
import LCC.Backend.Inliningaux
import LCC.Backend.Linearizeaux
import LCC.Backend.Regalloc
import LCC.Backend.RegallocProfile
import LCC.Driver.Driver
import LCC.X86.Asmexpand
import LCC.Backend.PrintAsm
import LCC.Cfrontend.Atoms
import LCC.Cparser.Parse
import LCC.Cparser.Elab
import LCC.Cfrontend.C2C
import LCC.Cfrontend.PrintCsyntax

namespace LCC
namespace Pipeline

open LCC.Driver (Artifact LinkInput PlanAction CompilationPlan)

/-! ## Error rendering

`Errors.errmsg` is a list of fragments; `CTX`/`POS` carry idents, which the
OCaml driver prints through `Camlcoq.extern_atom`.  Here the atom table is
an explicit argument (see `LCC/Cfrontend/Atoms.lean`). -/

/-- Render one `Errors.errcode`, as `Driveraux.print_error` does. -/
def errcodeToString (atoms : Atoms.Table) : Errcode → String
  | .MSG s => s
  | .CTX id => Atoms.extern_atom atoms id
  | .POS id => toString id.toNat

/-- Render an `Errors.errmsg` the way CompCert's `Driveraux.print_error`
    does: fragments concatenated, `CTX`/`POS` resolved through the atom
    table. -/
def errmsgToString (atoms : Atoms.Table) (m : Errmsg) : String :=
  String.join (m.map (errcodeToString atoms))

/-! ## Options -/

/-- Everything the backend glue needs beyond the program itself.  CompCert
    reads all of this from `Clflags`/`Configuration` globals. -/
structure Options : Type where
  /-- `Clflags` (defaults are CompCert's initial flag values). -/
  flags : Clflags := Clflags.defaultFlags
  /-- `Configuration` (defaults are the x86-64 ELF/Linux target). -/
  config : Configuration.Config := Configuration.defaultConfig
  /-- `Commandline.argv.(1..)`, echoed in the `# Command line:` banner. -/
  argv : List String := []
  /-- `Diagnostics`' global refs, as configured by `-W…`/`-fdiagnostics-…`
      (`CommonOptions.State.diagnostics`). -/
  diagnostics : Cparser.Diagnostics.DiagState := {}
  deriving Inhabited

/-- `SelectOp.symbol_is_relocatable`, from `x86/extractionMachdep.v`:

    ```
    match Configuration.system with
    | "macos" -> C2C.atom_is_external
    | "cygwin" -> if Archi.ptr64 then C2C.atom_is_external else (fun _ -> false)
    | _ -> C2C.atom_needs_GOT_access
    ```

    Both branches read `C2C.decl_atom`, which is the table the front end
    fills, so it is an argument here.  This is what puts (or does not put)
    `@PLT` on calls, and what makes `Constprop` use `Oindirectsymbol`. -/
def symbolIsRelocatable (opts : Options) (declAtom : LCC.C2C.AtomTable) :
    Ident → Bool :=
  match opts.config.system with
  | "macos" => LCC.C2C.atom_is_external opts.flags declAtom
  | "cygwin" =>
      if Archi.ptr64 then LCC.C2C.atom_is_external opts.flags declAtom
      else fun _ => false
  | _ => LCC.C2C.atom_needs_GOT_access opts.flags declAtom

/-- `PrintAsm.get_section_names`: `C2C.atom_sections` for a function is the
    triple `[text; literal; jumptable]`; anything else selects the printer's
    fallback. -/
def functionSections (declAtom : LCC.C2C.AtomTable) (id : Ident) :
    Option (Sections.SectionName × Sections.SectionName × Sections.SectionName) :=
  match LCC.C2C.atom_sections declAtom id with
  | [text, literal, jumptable] => some (text, literal, jumptable)
  | _ => none

/-- `PrintAsm.print_var`: `C2C.atom_sections` for a variable is a
    singleton; anything else selects `Section_data Init`. -/
def variableSection (declAtom : LCC.C2C.AtomTable) (id : Ident) :
    Option Sections.SectionName :=
  match LCC.C2C.atom_sections declAtom id with
  | [section_] => some section_
  | _ => none

/-- The `PrintAsmaux.Config` corresponding to a set of options, a finished
    atom table and the `C2C.decl_atom` table the front end filled.

    The `atom_*` fields are exactly the `C2C` per-atom queries of
    `LCC/Common/Sections.lean`; with the default (empty) `decl_atom` they
    answer as OCaml's `Not_found` branches do, which is what a hand-built
    unit such as `LCC/Driver/PipelineTest.lean` needs. -/
def printerConfig (atoms : Atoms.Table) (opts : Options := {})
    (declAtom : LCC.C2C.AtomTable := LCC.C2C.emptyAtoms) : PrintAsmaux.Config :=
  { atomTable := Atoms.extern_atom atoms
    atom_is_static := LCC.C2C.atom_is_static declAtom
    atom_alignof := LCC.C2C.atom_alignof declAtom
    atom_location := fun id =>
      let (file, line) := Cfrontend.C2C.atom_location declAtom id
      if file == "" && line == -1 then none else some (file, line.toNat)
    atom_is_iso_inline_definition := LCC.C2C.atom_is_iso_inline_definition declAtom
    atom_literal := Cfrontend.C2C.atom_literal declAtom
    fun_sections := functionSections declAtom
    var_section := variableSection declAtom
    symbol_is_relocatable := symbolIsRelocatable opts declAtom
    option_g := opts.flags.option_g
    option_S := opts.flags.option_S
    option_dasm := opts.flags.option_dasm
    option_fcommon := opts.flags.option_fcommon
    option_falignfunctions := opts.flags.option_falignfunctions
    asm_supports_cfi := opts.config.asmSupportsCfi
    system := opts.config.system
    version := Version.version
    buildnr := Version.buildnr
    tag := Version.tag
    branch := Version.branch
    argv := opts.argv }

#guard (printerConfig {} { flags := { option_S := true } }).option_S
#guard (printerConfig {} { flags := { option_dasm := true } }).option_dasm
#guard (printerConfig {} { config :=
    { Configuration.defaultConfig with system := "cygwin" } }).system == "cygwin"

/-! ## The pure backend pipeline

`Compiler.transf_c_program` needs eight oracle instances.  Seven have global
defaults (see `docs/progress/Backend-oracles.md`); the two that are
per-compilation-unit are supplied here from the atom table:

* `SimplExpr.FreshIdentOracle` = `Camlcoq.first_unused_ident`;
* `Asmexpandaux.InternStringOracle` = `Camlcoq.intern_string`, read-only
  (`Atoms.Table.toOracle`). -/

/-- The names `Asmexpand` interns while expanding pseudo-instructions.  On
    x86 there is exactly one, `Pcall_s (intern_string "__compcert_va_saveregs")`
    in `x86/Asmexpand.ml` (`expand_builtin_va_start_32`/`_64`); it is *not*
    among the symbols `C2C` declares, so it is unknown to the front end's
    atom table.

    OCaml's `Camlcoq.intern_string` allocates a fresh atom for it, and at
    that point `next_atom` still holds `first_unused_ident ()` — nothing has
    been interned since `C2C` finished, because the verified passes generate
    their temporaries from that base without touching `Camlcoq`.  So the
    name gets exactly the atom `Atoms.Table.toOracle` already returns for an
    unknown name; registering it here just teaches `extern_atom` (and hence
    the printer) the name, turning `call ($66)@PLT` into
    `call __compcert_va_saveregs@PLT`.  The table `SimplExpr.FreshIdentOracle`
    reads is deliberately the *unextended* one, as in CompCert. -/
def asmexpandInternedNames : List String := ["__compcert_va_saveregs"]

/-- The atom table the assembly printer reads: the front end's, plus the
    names `Asmexpand` interns (see `asmexpandInternedNames`). -/
def withExpanderAtoms (atoms : Atoms.Table) : Atoms.Table :=
  asmexpandInternedNames.foldl (fun t s => (Atoms.intern_string t s).2) atoms

/-- `Camlcoq.first_unused_ident` over an explicit atom table.  This is the
    instance `docs/progress/Backend-oracles.md` lists as missing; it is
    installed locally rather than globally because the table is
    per-compilation-unit. -/
@[reducible] def freshIdentOracle (atoms : Atoms.Table) : SimplExpr.FreshIdentOracle where
  first_unused_ident _ := Atoms.first_unused_ident atoms

/-- Run CompCert's verified C-to-Asm passes once while retaining every typed
    extraction-printer hook reached before success or failure. -/
def compile_csyntaxTrace (p : Csyntax.program) (atoms : Atoms.Table)
    (opts : Options := {}) (declAtom : LCC.C2C.AtomTable := LCC.C2C.emptyAtoms)
    (allocatorConfig : IRC.Config := IRC.defaultConfig) :
    CompilerTrace.Run Asm.program :=
  letI : CompilerOptions := Clflags.compilerOptions opts.flags
  letI : SimplExpr.FreshIdentOracle := freshIdentOracle atoms
  letI : SelectOp.SymbolRelocationOracle :=
    ⟨symbolIsRelocatable opts declAtom⟩
  letI : Selection.IfConversionHeuristic :=
    Backend.Selectionaux.mkIfConversionHeuristic
      { option_fifconversion := opts.flags.option_fifconversion
        option_Obranchless := opts.flags.option_Obranchless }
  letI : Inlining.InliningOracle :=
    Inliningaux.mkInliningOracle { flags := opts.flags, atoms := declAtom }
  letI : SplitLong.HelperFunctions := (SplitLong.mkHelperFunctions atoms).1
  letI : Allocation.RegallocOracle := ⟨Regalloc.regalloc_with_config allocatorConfig⟩
  CompilerTrace.transf_c_program p

/-- Effectful timing counterpart using the same per-unit compiler oracles. -/
def compile_csyntaxProfile (profile : CompilerProfile.Config)
    (program : Csyntax.program) (atoms : Atoms.Table) (opts : Options)
    (declAtom : LCC.C2C.AtomTable)
    (allocatorConfig : IRC.Config := IRC.defaultConfig) : IO (CompilerTrace.Run Asm.program) :=
  letI : CompilerOptions := Clflags.compilerOptions opts.flags
  letI : SimplExpr.FreshIdentOracle := freshIdentOracle atoms
  letI : SelectOp.SymbolRelocationOracle := ⟨symbolIsRelocatable opts declAtom⟩
  letI : Selection.IfConversionHeuristic :=
    Backend.Selectionaux.mkIfConversionHeuristic
      { option_fifconversion := opts.flags.option_fifconversion
        option_Obranchless := opts.flags.option_Obranchless }
  letI : Inlining.InliningOracle :=
    Inliningaux.mkInliningOracle { flags := opts.flags, atoms := declAtom }
  letI : SplitLong.HelperFunctions := (SplitLong.mkHelperFunctions atoms).1
  letI : Allocation.RegallocOracle := ⟨Regalloc.regalloc_with_config allocatorConfig⟩
  let detailed :=
    { profile with
      allocationOracle := profile.allocationOracle.orElse (fun _ =>
        some (fun name function => RegallocProfile.run profile name function allocatorConfig)) }
  CompilerProfile.transf_c_program detailed program

/-- Finish a traced verified compiler result with the unverified x86
    pseudo-instruction expander and assembly renderer. -/
def finish_csyntax (compiler : Res Asm.program) (atoms : Atoms.Table)
    (opts : Options := {}) (declAtom : LCC.C2C.AtomTable := LCC.C2C.emptyAtoms) :
    Except String String :=
  letI : CompilerOptions := Clflags.compilerOptions opts.flags
  letI : Asmexpandaux.InternStringOracle := Atoms.Table.toOracle atoms
  match compiler with
  | .error message => .error (errmsgToString atoms message)
  | .ok program =>
      match Asmexpand.expand_program (hooks := {}) program with
      | .error message => .error (errmsgToString atoms message)
      | .ok asm =>
          .ok (PrintAsm.renderProgram
            (printerConfig (withExpanderAtoms atoms) opts declAtom) asm)

/-- Consume the real frontend collector when finishing a debug compilation. -/
def finish_translation (compiler : Res Asm.program)
    (frontend : Cfrontend.C2C.State) (opts : Options) (cwd : String)
    (sources : List (String × String) := []) :
    Except String String :=
  if !opts.flags.option_g then
    finish_csyntax compiler frontend.atoms opts frontend.decl_atom
  else
    letI : CompilerOptions := Clflags.compilerOptions opts.flags
    letI : Asmexpandaux.InternStringOracle := Atoms.Table.toOracle frontend.atoms
    match compiler with
    | .error message => .error (errmsgToString frontend.atoms message)
    | .ok program =>
        let generation := Debug.Runtime.generationConfig opts.flags opts.config cwd
          frontend.debugState
        let printerAtoms := withExpanderAtoms frontend.atoms
        let base : Debug.PrintAsmAdapter.Config :=
          { asm := printerConfig printerAtoms opts frontend.decl_atom }
        match Debug.Runtime.expandAndRenderWithSources generation frontend printerAtoms base
            sources program with
        | .ok assembly => .ok assembly
        | .error (.expansion messages) => .error (errmsgToString frontend.atoms messages)
        | .error (.generation message) => .error message

/-- `PrintClight.temp_name`: prepend `$` to registered source names, while an
    unregistered compiler-generated temporary is exactly `$<positive>`. -/
def clightTempName (atoms : Atoms.Table) (id : Ident) : String :=
  match PTree.get id atoms.string_of_atom with
  | some name => "$" ++ name
  | none => "$" ++ toString id.toNat

private def clightTempGuard : Ident × Atoms.Table :=
  Atoms.intern_string {} "source"

#guard clightTempName clightTempGuard.2 clightTempGuard.1 == "$source"
#guard clightTempName clightTempGuard.2
  (Atoms.first_unused_ident clightTempGuard.2) == "$2"

/-- Rendering inputs for the typed extraction-printer events of one source. -/
def compilerTraceConfig (opts : Options) (sourcename : String)
    (atoms : Atoms.Table) (declAtom : LCC.C2C.AtomTable) :
    CompilerTrace.RenderConfig :=
  { atom := Atoms.extern_atom atoms
    temp := clightTempName atoms
    atomIsStatic := LCC.C2C.atom_is_static declAtom
    clightLiteral := fun id =>
      match Cfrontend.C2C.atom_literal declAtom id with
      | .String_literal => .String_literal
      | _ => .No_literal
    clightVersion := .Clight1
    destinations := CompilerTrace.Destinations.forSource opts.flags sourcename }

/-- CompCert C to x86-64 ELF assembly text.

    `Driver.compile_c_ast` in OCaml, minus the front end and minus the file
    write:

    ```
    let compile_c_ast sourcename csyntax ofile =
      let asm = match Compiler.apply_partial
          (Compiler.transf_c_program csyntax) Asmexpand.expand_program with
        | Errors.OK asm -> asm
        | Errors.Error msg -> ... in
      ... PrintAsm.print_program oc asm ...
    ``` -/
def compile_csyntax (p : Csyntax.program) (atoms : Atoms.Table)
    (opts : Options := {}) (declAtom : LCC.C2C.AtomTable := LCC.C2C.emptyAtoms) :
    Except String String :=
  finish_csyntax (compile_csyntaxTrace p atoms opts declAtom).outcome
    atoms opts declAtom

/-! ## IO layer

Everything below performs process and filesystem effects, exactly as
`driver/Driver.ml` does. -/

/-! ### Diagnostic runtime initialization -/

/-- Initialize OCaml `Diagnostics.color_diagnostics`: colour is available only
    when stderr is a TTY and `TERM` is set to a nonempty value other than
    `dumb`. This must run before command-line parsing so
    `-fno-diagnostics-color` can clear the detected capability; upstream's
    positive option deliberately does not force colour on an incapable
    stream. -/
def initializeDiagnosticsColor (state : Driver.State) : IO Driver.State := do
  let stderr ← IO.getStderr
  let stderrIsTty ← stderr.isTty
  let term ← IO.getEnv "TERM"
  let enabled := Cparser.Diagnostics.terminalSupportsColor stderrIsTty term
  pure { state with common := { state.common with diagnostics :=
    { state.common.diagnostics with color_diagnostics := enabled } } }

/-! ### The C front end

`driver/Frontend.ml`'s `parse_c_file`, `cparser/Parse.ml`'s
`preprocessed_file` and `cfrontend/C2C.ml`'s `convertProgram`, in that
order.  OCaml's global state is threaded explicitly:

* `Diagnostics`' refs are `Cparser.Diagnostics.DiagState`, run here;
* `Env.Init` (`Env.set_builtins C2C.builtins`) is a value, shared by
  `Elab` (through `Elab.ElabState.initial`) and `C2C.convertProgram`;
* `Env.gensym` is `Elab.ElabState.gensym`, seeded with the counter
  `set_builtins` left behind;
* `Camlcoq`'s atom table is `C2C.State.atoms`, returned to the caller
  because `PrintAsm` and the backend oracles read it.
-/

/-- OCaml `Env.set_builtins Builtins.builtins` at program start: the
    initial environment holding the compiler builtins, plus the identifier
    counter it consumed. -/
def initialEnv : Cparser.Env.Initial × Cparser.Env.Gensym :=
  Driver.FrontendHook.initialEnvironment

/-- `Parse.preprocessed_file` followed by `C2C.convertProgram`, in the
    diagnostics monad.

    ```
    read_file sourcefile
    |> check_preprocessed name |> check_errors
    |> parse_string name |> Elab.elab_file |> check_errors
    |> transform_program ~unblock ~switch_norm ~struct_passing ~packed_structs
    |> check_errors
    |> C2C.convertProgram
    ```

    `Frontend.parse_c_file` fixes `unblock = true` and
    `switch_norm = if !option_funstructured_switch then `Full else `Partial`
    (`some true` / `some false` here). -/
def frontEnd (flags : Clflags) (sourcename text : String) :
    Cparser.Diagnostics.Diag (LCC.C.program × Csyntax.program × Cfrontend.C2C.State) := do
  let translation ← Driver.FrontendHook.translate flags sourcename text
  pure (translation.cAst, translation.csyntax, translation.c2cState)

/-- The exception message `parse_c_file` throws after printing the
    diagnostics of a failed compilation.  `LCCMain` turns it into exit
    status 2, which is what `Driver.ml` returns when `Diagnostics.Abort`
    escapes.  The diagnostics themselves are already on stderr, so the
    driver must not print this text. -/
def frontEndErrorMessage : String := Driver.FrontendHook.frontEndErrorMessage

/-- The front end proper: everything CompCert does between the
    preprocessor output and `Compiler.transf_c_program`.

    The atom table is returned alongside the program because LCC has no
    global `Camlcoq` tables: the printer and the backend oracles read it
    (see `LCC/Cfrontend/Atoms.lean`). -/
structure FrontEnd : Type where
  /-- `Parse.preprocessed_file` ∘ `C2C.convertProgram`: preprocessed
      source text to a complete retained translation, including Elab and C2C
      debug state plus the atom tables read by the backend. -/
  parse : (opts : Options) → (sourcename : String) → (text : String) →
    IO Driver.FrontendHook.Translation

/-- `-dparse` / `-dc`: the two frontend dumps `Driver.compile_c_file` arms
    with `set_dest`. Backend and allocator dumps are written separately. -/
def writeDumps (opts : Options) (sourcename : String)
    (cAst : LCC.C.program) (csyntax : Csyntax.program) (atoms : Atoms.Table)
    (declAtom : LCC.C2C.AtomTable) : IO Unit := do
  if opts.flags.option_dparse then
    IO.FS.writeFile
      ⟨Driveraux.output_filename opts.flags false sourcename ".parsed.c"⟩
      (Cparser.Cprint.print_if cAst)
  if opts.flags.option_dcmedium then
    -- `cfrontend/PrintCsyntax.ml` reads two `C2C` oracles: `atom_is_static`
    -- (the `static`/`extern` linkage of the forward declarations) and
    -- `atom_literal` (whether a `Gvar` initializer is printed as a quoted
    -- string).  With the structure defaults the dump declared every
    -- `static` as `extern` and printed every string literal as a list of
    -- `.byte`-style integers.  `String_literal` alone selects the quoted
    -- form; OCaml compares `= C2C.String_literal`, so a wide string keeps
    -- the composite-initializer form.
    let config : PrintCsyntax.PrintConfig :=
      { atom := Atoms.extern_atom atoms
        atom_is_static := LCC.C2C.atom_is_static declAtom
        atom_literal := fun id =>
          match Cfrontend.C2C.atom_literal declAtom id with
          | .String_literal => .String_literal
          | _ => .No_literal }
    IO.FS.writeFile
      ⟨Driveraux.output_filename opts.flags false sourcename ".compcert.c"⟩
      (PrintCsyntax.print_program_with config csyntax)

/-- `Frontend.parse_c_file`: run `frontEnd` over the preprocessed text,
    print every diagnostic it produced on stderr (CompCert prints them as
    they are emitted; they are buffered here), and either return the complete
    retained frontend translation or fail.

    `Driver.ml` lets `Diagnostics.Abort` escape to `main`, which exits with
    status 2; here the abort becomes `frontEndErrorMessage`, which
    `LCCMain` maps to the same status after `runPlan`'s `finally` has
    removed the temporaries. -/
def parse_c_file (opts : Options) (sourcename : String) (text : String) :
    IO Driver.FrontendHook.Translation := do
  let result := Driver.FrontendHook.run
    { flags := opts.flags, diagnostics := opts.diagnostics } sourcename text
  let lines := Cparser.Diagnostics.Diag.renderedTerminalMessages result
  let lines := match result with
    | .error abort =>
        if abort.state.num_errors > 0 then
          lines ++ [Cparser.Diagnostics.summary_line abort.state.num_errors]
        else lines
    | .ok _ => lines
  let stderr ← IO.getStderr
  for line in lines do stderr.putStrLn line
  match result with
  | .error _ => throw (IO.userError frontEndErrorMessage)
  | .ok (translation, _) => do
      writeDumps opts sourcename translation.cAst translation.csyntax
        translation.c2cState.atoms translation.c2cState.decl_atom
      pure translation

/-- The default front end. -/
def defaultFrontEnd : FrontEnd := { parse := parse_c_file }

/-- Names of the temporary files a plan has materialised so far, keyed by the
    plan's stable temporary identity (`Driver.Artifact.temporary`). -/
abbrev Temporaries := Std.HashMap Nat System.FilePath

/-- The mutable part of a plan execution: allocated temporaries. -/
structure Session : Type where
  temporaries : IO.Ref Temporaries
  timers : IO.Ref Timing.TimingState
  profilePasses : Bool := false
  frontEnd : FrontEnd
  state : Driver.State
  config : Configuration.Config
  argv : List String

def Session.flags (s : Session) : Clflags := s.state.common.flags

/-- Source-compatible CPU milliseconds used for the `-timings` summary. -/
private def cpuTimeMs : IO Nat := do
  let usage ← Std.Internal.UV.System.getrusage
  pure (usage.userTime.toNat + usage.systemTime.toNat)

/-- Route pass timings to the per-plan accumulator and optional diagnostics. -/
def Session.profileConfig (session : Session) : CompilerProfile.Config :=
  { clockMs := if session.flags.option_timings then cpuTimeMs else IO.monoMsNow
    emit := fun event => do
      if session.profilePasses then CompilerProfile.Config.stderr.emit event
      match event with
      | .started _ => pure ()
      | .finished stage elapsedMs =>
          if session.flags.option_timings then
            (Timing.add_to_timer stage elapsedMs).run session.timers }

def Session.options (s : Session) : Options :=
  { flags := s.flags, config := s.config, argv := s.argv
    diagnostics := s.state.common.diagnostics }

/-- Resolve an artifact to a file name.  `"-"` denotes standard output, the
    same convention `Frontend.preprocess` uses.  Temporaries are created on
    first use and reused afterwards, so the two references to a plan's `.s`
    file (produce, then assemble) name the same file. -/
def Session.artifactPath (s : Session) : Artifact → IO String
  | .stdout => pure "-"
  | .named path => pure path
  | .temporary identity suffix => do
      match (← s.temporaries.get)[identity]? with
      | some file => pure file.toString
      | none =>
          let file ← Driveraux.tmp_file suffix
          s.temporaries.modify (·.insert identity file)
          pure file.toString

/-- Remove every temporary the run created (`Driver.ml`'s `at_exit` /
    `safe_remove` on the temporary list). -/
def Session.cleanup (s : Session) : IO Unit := do
  for (_, file) in (← s.temporaries.get).toList do
    Driveraux.safe_remove file

/-- Write assembly text to a named file or to standard output. -/
def emitAssembly (path text : String) : IO Unit :=
  if path == "-" then IO.print text else IO.FS.writeFile ⟨path⟩ text

private def dumpDestinationText (destination : CompilerTraceIO.Destination) : String :=
  s!"{CompilerTraceIO.stageName destination.stage}='{destination.filename}'"

private def dumpDestinationsText (destinations : List CompilerTraceIO.Destination) : String :=
  String.intercalate ", " (destinations.map dumpDestinationText)

/-- Render the complete failed dump receipt rather than losing the prefix
    that reached the filesystem before the error. -/
def dumpFailureMessage (failure : CompilerTraceIO.Failure) : String :=
  let written :=
    if failure.written.isEmpty then "none"
    else dumpDestinationsText failure.written
  let unwritten :=
    if failure.unwritten.isEmpty then "none"
    else dumpDestinationsText failure.unwritten
  s!"{failure.error.message}; written: {written}; unwritten: {unwritten}"

#guard dumpFailureMessage
    { written := [{ stage := .clight, filename := "unit.light.c" }]
      error := .io { stage := .cminor, filename := "unit.cm" } "permission denied"
      unwritten :=
        [{ stage := .cminor, filename := "unit.cm" },
         { stage := .rtl 0, filename := "unit.rtl.0" }] } ==
  "cannot write Cminor dump to 'unit.cm': permission denied; " ++
  "written: Clight='unit.light.c'; " ++
  "unwritten: Cminor='unit.cm', RTL 0='unit.rtl.0'"

private def removeFailedAssembly (output : String) : IO Unit := do
  if output != "-" then Driveraux.safe_remove ⟨output⟩

private def loadDebugSources (frontend : Cfrontend.C2C.State) :
    IO (List (String × String)) := do
  let mut sources := []
  for filename in Debug.Runtime.sourceFilesToLoad frontend do
    try
      sources := (filename, ← IO.FS.readFile ⟨filename⟩) :: sources
    catch _ => pure ()
  pure sources.reverse

/-- The allocator must see the register reservations of this translation. -/
def allocatorOptions (translation : Driver.FrontendHook.Translation) : IRC.Config :=
  { reserved_registers := translation.c2cState.pragmaMetadata.reserved_registers }

/-- The traced candidate and its diagnostic text are computed together. -/
def traceAllocation (handle : IO.FS.Handle) (config : IRC.Config)
    (_ : Ident) (function : RTL.Function) : IO (Res LTL.Function) := do
  let allocated ← IO.lazyPure fun _ => Regalloc.regalloc_with_trace function true config
  if let some output := allocated.trace then
    handle.putStr output
    handle.flush
  pure allocated.result

/-- Select the actual oracle and instrumentation for one command-line unit. -/
def compileTranslation (s : Session) (sourcename : String)
    (translation : Driver.FrontendHook.Translation) : IO (CompilerTrace.Run Asm.program) :=
  let program := translation.csyntax
  let atoms := translation.c2cState.atoms
  let declAtom := translation.c2cState.decl_atom
  let allocatorConfig := allocatorOptions translation
  if s.flags.option_dalloctrace then
    let destination := Driveraux.output_filename s.flags false sourcename ".alloctrace"
    IO.FS.withFile ⟨destination⟩ .write fun handle =>
      let profile := { s.profileConfig with
        allocationOracle := some (traceAllocation handle allocatorConfig) }
      compile_csyntaxProfile profile program atoms s.options declAtom allocatorConfig
  else if s.flags.option_timings || s.profilePasses then
    compile_csyntaxProfile s.profileConfig program atoms s.options declAtom allocatorConfig
  else pure (compile_csyntaxTrace program atoms s.options declAtom allocatorConfig)

/-- The preprocessed translation unit may be provided on standard input. -/
def readPreprocessed (path : String) : IO String := do
  if path == "-" then (← IO.getStdin).readToEnd
  else IO.FS.readFile ⟨path⟩

/-- `Driver.compile_c_file`: preprocessed source in, assembly file out. -/
def compileCFile (s : Session) (sourcename preprocessed output : String) : IO Unit := do
  let text ← readPreprocessed preprocessed
  let translation ← (Timing.timeIO s.flags "C frontend"
    (fun _ => s.frontEnd.parse s.options sourcename text) ()).run s.timers
  let atoms := translation.c2cState.atoms
  let declAtom := translation.c2cState.decl_atom
  let trace ← compileTranslation s sourcename translation
  let traced ← CompilerTraceIO.writeRun
    (compilerTraceConfig s.options sourcename atoms declAtom) trace
  match traced.dumps with
  | .error failure => do
      removeFailedAssembly output
      let compilerFailure := match traced.compiler with
        | .ok _ => ""
        | .error message =>
            "; compiler also failed: " ++ errmsgToString atoms message
      throw (IO.userError
        s!"{sourcename}: {dumpFailureMessage failure}{compilerFailure}")
  | .ok _ =>
      let cwd := (← IO.currentDir).toString
      let sources ← loadDebugSources translation.c2cState
      let rendered ← (Timing.timeIO s.flags "Assembly emission"
        (fun _ => IO.lazyPure fun _ =>
          finish_translation traced.compiler translation.c2cState s.options cwd sources) ()).run s.timers
      match rendered with
      | .error message => do
          removeFailedAssembly output
          throw (IO.userError s!"{sourcename}: {message}")
      | .ok assembly => emitAssembly output assembly

/-- Execute one planned phase, retaining an interpreter process exit code. -/
def runAction (s : Session) : PlanAction → IO (Option UInt32)
  | .preprocess source output => do
      Driveraux.ensure_inputfile_exists source
      Frontend.preprocess source (← s.artifactPath output) s.state.common s.config
      pure none
  | .compileC source preprocessed output => do
      compileCFile s source (← s.artifactPath preprocessed) (← s.artifactPath output)
      pure none
  | .interpret source preprocessed => do
      let executionFuel ← match s.state.interpreterFuel with
        | some limit => pure limit
        | none => throw (IO.userError "-interp requires -interp-fuel N")
      let maxStringBytes ← match s.state.interpreterStringLimit with
        | some limit => pure limit
        | none => throw (IO.userError "-interp requires -interp-string-limit N")
      let input ← s.artifactPath preprocessed
      let text ← if input == "-" then (← IO.getStdin).readToEnd
        else IO.FS.readFile ⟨input⟩
      let translation ← s.frontEnd.parse s.options source text
      let mode := match s.state.interpreterMode with
        | .First => Interp.Mode.First
        | .Random => Interp.Mode.Random
        | .All => Interp.Mode.All
      let result ← InterpRuntime.runDetailed
        { executionFuel, maxStringBytes, mode, trace := s.state.interpreterTrace }
        translation.csyntax translation.c2cState.atoms
      match result.completion with
      | .allCompleted => pure none
      | completion => pure (some completion.exitStatus)
  | .assemble input output => do
      Assembler.assemble (← s.artifactPath input) (← s.artifactPath output)
        s.flags s.config
      pure none
  | .link executable files => do
      let names ← files.mapM fun
        | .artifact file => s.artifactPath file
        | .argument text => pure text
      Linker.linker (← s.artifactPath executable) names s.flags s.config
      pure none

/-- Execute a whole `Driver.CompilationPlan`, then delete the temporaries —
    including on failure, as CompCert's `at_exit` handler does. -/
def runPlan (state : Driver.State) (plan : CompilationPlan)
    (config : Configuration.Config := Configuration.defaultConfig)
    (frontEnd : FrontEnd := defaultFrontEnd) (argv : List String := []) : IO UInt32 := do
  let temporaries ← IO.mkRef ({} : Temporaries)
  let timers ← IO.mkRef ({} : Timing.TimingState)
  let profilePasses := (← IO.getEnv "LCC_PROFILE_PASSES") == some "1"
  let session : Session := { temporaries, timers, profilePasses, frontEnd, state, config, argv }
  try
    (Timing.timeIO session.flags "Total compilation time" (fun _ => do
      for action in plan.actions do
        match ← runAction session action with
        | some status => return status
        | none => pure ()
      pure 0) ()).run timers
  finally
    try session.cleanup
    finally (Timing.print_timers session.flags).run timers

end Pipeline
end LCC
