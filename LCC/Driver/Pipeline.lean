/-
  LCC — Lean C Compiler
  UNVERIFIED GLUE.  Executable glue for the backend half of the compiler,
  playing the role of the parts of CompCert's `driver/Driver.ml` that are
  *outside* the pure command-line layer already ported in
  `LCC/Driver/Driver.lean`:

  * `compile_csyntax` is `Driver.compile_c_ast` minus its front end: the
    verified `Compiler.transf_c_program`, then the x86 pseudo-instruction
    expander `Asmexpand.expand_program`, then the ELF assembly printer
    `PrintAsm.print_program`.  It is pure (`Except String String`).
  * `runPlan` executes a `Driver.CompilationPlan` — preprocessing, C-to-
    assembly, assembling, linking — over the real filesystem, using
    `Frontend.preprocess`, `Assembler.assemble` and `Linker.linker`.

  The front end (`Cparser.Elab`, `Cfrontend.C2C`) is being written in
  parallel and is *not* imported here; the single hook it has to fill is
  `FrontEnd.parse` / `parse_c_file` below, marked `FRONT-END HOOK`.

  Nothing in this file is imported by a proof; `IO` is confined to the
  second half.
-/
import LCC.Driver.Compiler
import LCC.Backend.RTLgenaux
import LCC.Backend.Selectionaux
import LCC.Backend.Inliningaux
import LCC.Backend.Linearizeaux
import LCC.Backend.Regalloc
import LCC.Driver.Driver
import LCC.X86.Asmexpand
import LCC.Backend.PrintAsm
import LCC.Cfrontend.Atoms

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
  deriving Inhabited

/-- The `PrintAsmaux.Config` corresponding to a set of options and a finished
    atom table.  The `atom_*` fields are the `C2C` per-atom attributes; until
    `C2C` is wired they keep their CompCert-neutral defaults, which is exactly
    what a unit with no `static`/`section`/`aligned` declarations produces. -/
def printerConfig (atoms : Atoms.Table) (opts : Options := {}) : PrintAsmaux.Config :=
  { atomTable := Atoms.extern_atom atoms
    option_g := opts.flags.option_g
    option_fcommon := opts.flags.option_fcommon
    option_falignfunctions := opts.flags.option_falignfunctions
    asm_supports_cfi := opts.config.asmSupportsCfi
    version := Version.version
    buildnr := Version.buildnr
    tag := Version.tag
    branch := Version.branch
    argv := opts.argv }

/-! ## The pure backend pipeline

`Compiler.transf_c_program` needs eight oracle instances.  Seven have global
defaults (see `docs/progress/Backend-oracles.md`); the two that are
per-compilation-unit are supplied here from the atom table:

* `SimplExpr.FreshIdentOracle` = `Camlcoq.first_unused_ident`;
* `Asmexpandaux.InternStringOracle` = `Camlcoq.intern_string`, read-only
  (`Atoms.Table.toOracle`). -/

/-- `Camlcoq.first_unused_ident` over an explicit atom table.  This is the
    instance `docs/progress/Backend-oracles.md` lists as missing; it is
    installed locally rather than globally because the table is
    per-compilation-unit. -/
@[reducible] def freshIdentOracle (atoms : Atoms.Table) : SimplExpr.FreshIdentOracle where
  first_unused_ident _ := Atoms.first_unused_ident atoms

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
    (opts : Options := {}) : Except String String :=
  letI : CompilerOptions := Clflags.compilerOptions opts.flags
  letI : SimplExpr.FreshIdentOracle := freshIdentOracle atoms
  letI : Asmexpandaux.InternStringOracle := Atoms.Table.toOracle atoms
  match Compiler.apply_partial (Compiler.transf_c_program p)
      (Asmexpand.expand_program (hooks := {})) with
  | .error m => .error (errmsgToString atoms m)
  | .ok asm => .ok (PrintAsm.renderProgram (printerConfig atoms opts) asm)

/-! ## IO layer

Everything below performs process and filesystem effects, exactly as
`driver/Driver.ml` does. -/

/-- FRONT-END HOOK.

    The C front end — `Cparser.Parse` (lexer + verified LR parser, already
    ported), `Cparser.Elab` (`Cabs` → `C.program`) and `Cfrontend.C2C`
    (`C.program` → `Csyntax.program` + the atom table) — is being completed
    in parallel.  Wiring it means providing this one record; nothing else in
    this file or in `LCCMain.lean` changes.

    The atom table is returned alongside the program because LCC has no
    global `Camlcoq` tables: the printer and the backend oracles read it
    (see `LCC/Cfrontend/Atoms.lean`). -/
structure FrontEnd : Type where
  /-- `Parse.preprocessed_file` ∘ `Elab.elab_file` ∘ `C2C.convertProgram`:
      preprocessed source text to CompCert C plus its atom table. -/
  parse : (sourcename : String) → (text : String) → IO (Csyntax.program × Atoms.Table)

/-- FRONT-END HOOK, default implementation.

    `LCC.Cparser.Parse.parse_preprocessed_text` already produces the `Cabs`
    translation unit for this text, and is deliberately *not* called here:
    `LCC/Cparser/Parse.lean` imports `Mathlib.Data.Nat.Log` (for the
    `parser_log_fuel` monotonicity lemma), which drags ~1770 Mathlib modules
    into the executable's native-compilation closure.  See
    `docs/progress/Pipeline.md`.  Once `Elab`/`C2C` land, replace this
    definition's body by

    ```
    let ast ← IO.ofExcept (Parse.parse_preprocessed_text sourcename text)
    let (p, atoms) ← IO.ofExcept (C2C.convertProgram (Elab.elab_file ast))
    pure (p, atoms)
    ```

    and add the two imports. -/
def parse_c_file (sourcename : String) (_text : String) :
    IO (Csyntax.program × Atoms.Table) :=
  throw (IO.userError
    s!"{sourcename}: front end (Elab/C2C) not wired yet — \
       LCC.Pipeline.parse_c_file is a stub; the backend (Compiler → Asmexpand \
       → PrintAsm) is reachable through LCC.Pipeline.compile_csyntax")

/-- The default front end: the not-yet-wired stub above. -/
def defaultFrontEnd : FrontEnd := { parse := parse_c_file }

/-- Names of the temporary files a plan has materialised so far, keyed by the
    plan's stable temporary identity (`Driver.Artifact.temporary`). -/
abbrev Temporaries := Std.HashMap Nat System.FilePath

/-- The mutable part of a plan execution: allocated temporaries. -/
structure Session : Type where
  temporaries : IO.Ref Temporaries
  frontEnd : FrontEnd
  state : Driver.State
  config : Configuration.Config
  argv : List String

def Session.flags (s : Session) : Clflags := s.state.common.flags

def Session.options (s : Session) : Options :=
  { flags := s.flags, config := s.config, argv := s.argv }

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

/-- `Driver.compile_c_file`: preprocessed source in, assembly file out. -/
def compileCFile (s : Session) (sourcename preprocessed output : String) : IO Unit := do
  let text ←
    if preprocessed == "-" then (← IO.getStdin).readToEnd
    else IO.FS.readFile ⟨preprocessed⟩
  let (program, atoms) ← s.frontEnd.parse sourcename text
  match compile_csyntax program atoms s.options with
  | .error message =>
      if output != "-" then Driveraux.safe_remove ⟨output⟩
      throw (IO.userError s!"{sourcename}: {message}")
  | .ok assembly => emitAssembly output assembly

/-- Execute one planned phase. -/
def runAction (s : Session) : PlanAction → IO Unit
  | .preprocess source output => do
      Driveraux.ensure_inputfile_exists source
      Frontend.preprocess source (← s.artifactPath output) s.state.common s.config
  | .compileC source preprocessed output => do
      compileCFile s source (← s.artifactPath preprocessed) (← s.artifactPath output)
  | .interpret source _ =>
      throw (IO.userError
        s!"{source}: -interp is not available in this build (LCC.Driver.Interp is \
           not linked into the executable)")
  | .assemble input output => do
      Assembler.assemble (← s.artifactPath input) (← s.artifactPath output)
        s.flags s.config
  | .link executable files => do
      let names ← files.mapM fun
        | .artifact file => s.artifactPath file
        | .argument text => pure text
      Linker.linker (← s.artifactPath executable) names s.flags s.config

/-- Execute a whole `Driver.CompilationPlan`, then delete the temporaries —
    including on failure, as CompCert's `at_exit` handler does. -/
def runPlan (state : Driver.State) (plan : CompilationPlan)
    (config : Configuration.Config := Configuration.defaultConfig)
    (frontEnd : FrontEnd := defaultFrontEnd) (argv : List String := []) : IO Unit := do
  let temporaries ← IO.mkRef ({} : Temporaries)
  let session : Session := { temporaries, frontEnd, state, config, argv }
  try
    for action in plan.actions do
      runAction session action
  finally
    session.cleanup

end Pipeline
end LCC
