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

  * `parse_c_file` is `driver/Frontend.ml`'s function of the same name:
    `Parse.preprocessed_file` (check → `Parse.parse_string` →
    `Elab.elab_file` → `Parse.transform_program`) followed by
    `C2C.convertProgram`, with the `Diagnostics.Diag` state run here and
    its messages printed to stderr.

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
  letI : CompilerOptions := Clflags.compilerOptions opts.flags
  letI : SimplExpr.FreshIdentOracle := freshIdentOracle atoms
  letI : Asmexpandaux.InternStringOracle := Atoms.Table.toOracle atoms
  letI : SelectOp.SymbolRelocationOracle :=
    ⟨symbolIsRelocatable opts declAtom⟩
  -- `Selectionaux.if_conversion_heuristic` reads two `Clflags` refs.
  letI : Selection.IfConversionHeuristic :=
    Backend.Selectionaux.mkIfConversionHeuristic
      { option_fifconversion := opts.flags.option_fifconversion
        option_Obranchless := opts.flags.option_Obranchless }
  -- `Inliningaux.should_inline` reads `Clflags` *and* `C2C.decl_atom`
  -- (`atom_inline`, `atom_is_static`); with the default empty table no
  -- `static` function is ever inlined, which is the whole of the
  -- `-finline-functions-called-once` heuristic.
  letI : Inlining.InliningOracle :=
    Inliningaux.mkInliningOracle { flags := opts.flags, atoms := declAtom }
  -- `Selection.get_helpers` must find the same atoms `C2C` gave the fifteen
  -- `__compcert_i64_*` `EF_runtime` declarations.
  letI : SplitLong.HelperFunctions := (SplitLong.mkHelperFunctions atoms).1
  match Compiler.apply_partial (Compiler.transf_c_program p)
      (Asmexpand.expand_program (hooks := {})) with
  | .error m => .error (errmsgToString atoms m)
  | .ok asm =>
      .ok (PrintAsm.renderProgram
        (printerConfig (withExpanderAtoms atoms) opts declAtom) asm)

/-! ## IO layer

Everything below performs process and filesystem effects, exactly as
`driver/Driver.ml` does. -/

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
  Id.run (StateT.run
    (Cparser.Env.set_builtins (m := StateT Cparser.Env.Gensym Id)
      Cfrontend.C2C.builtins) {})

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
  Cparser.Diagnostics.reset
  -- `Diagnostics.fatal_error_raw` appends `"Fatal error; compilation
  -- aborted.\n"` to its format string, whose callers all end in a newline.
  let text ← match Cparser.Parse.check_preprocessed sourcename text with
    | .ok t => pure t
    | .error m => Cparser.Diagnostics.fatal_error_raw (m ++ "\n")
  let ast ← match Cparser.Parse.parse_string sourcename text with
    | .ok a => pure a
    | .error m => Cparser.Diagnostics.fatal_error_raw (m ++ "\n")
  let (init, gensym) := initialEnv
  let (p, _) ← StateT.run (Cparser.Elab.elab_file ast)
    { gensym := gensym, initial := init }
  Cparser.Diagnostics.check_errors
  let p ← Cparser.Parse.transform_program true
    (some flags.option_funstructured_switch)
    flags.option_fstruct_passing flags.option_fpacked_structs p
  Cparser.Diagnostics.check_errors
  let (csyntax, st) ← StateT.run
    (Cfrontend.C2C.convertProgram init Cfrontend.C2C.process_pragma p)
    { flags := flags }
  pure (p, csyntax, st)

/-- The exception message `parse_c_file` throws after printing the
    diagnostics of a failed compilation.  `LCCMain` turns it into exit
    status 2, which is what `Driver.ml` returns when `Diagnostics.Abort`
    escapes.  The diagnostics themselves are already on stderr, so the
    driver must not print this text. -/
def frontEndErrorMessage : String := "lcc: front-end errors (already reported)"

/-- The front end proper: everything CompCert does between the
    preprocessor output and `Compiler.transf_c_program`.

    The atom table is returned alongside the program because LCC has no
    global `Camlcoq` tables: the printer and the backend oracles read it
    (see `LCC/Cfrontend/Atoms.lean`). -/
structure FrontEnd : Type where
  /-- `Parse.preprocessed_file` ∘ `C2C.convertProgram`: preprocessed
      source text to CompCert C, the `Camlcoq` atom table and the
      `C2C.decl_atom` attribute table the assembly printer reads. -/
  parse : (opts : Options) → (sourcename : String) → (text : String) →
    IO (Csyntax.program × Atoms.Table × LCC.C2C.AtomTable)

/-- `-dparse` / `-dc`: the two dumps `Driver.compile_c_file` arms with
    `set_dest` that this build can produce cheaply.  `-dclight`, `-dcminor`,
    `-drtl`, `-dltl`, `-dmach` and `-dalloctrace` go through
    `Compiler.CompilerPrinters`, whose Lean signature is
    `program → Unit` (a pure, effect-free hook); wiring them needs an
    `IO`-carrying printer class and is left for later. -/
def writeDumps (opts : Options) (sourcename : String)
    (cAst : LCC.C.program) (csyntax : Csyntax.program) (atoms : Atoms.Table) :
    IO Unit := do
  if opts.flags.option_dparse then
    IO.FS.writeFile
      ⟨Driveraux.output_filename opts.flags false sourcename ".parsed.c"⟩
      (Cparser.Cprint.print_if cAst)
  if opts.flags.option_dcmedium then
    IO.FS.writeFile
      ⟨Driveraux.output_filename opts.flags false sourcename ".compcert.c"⟩
      (PrintCsyntax.print_program (Atoms.extern_atom atoms) csyntax)

/-- `Frontend.parse_c_file`: run `frontEnd` over the preprocessed text,
    print every diagnostic it produced on stderr (CompCert prints them as
    they are emitted; they are buffered here), and either return the
    CompCert C program with its atom table or fail.

    `Driver.ml` lets `Diagnostics.Abort` escape to `main`, which exits with
    status 2; here the abort becomes `frontEndErrorMessage`, which
    `LCCMain` maps to the same status after `runPlan`'s `finally` has
    removed the temporaries. -/
def parse_c_file (opts : Options) (sourcename : String) (text : String) :
    IO (Csyntax.program × Atoms.Table × LCC.C2C.AtomTable) := do
  let result := Cparser.Diagnostics.Diag.run (frontEnd opts.flags sourcename text)
    { opts.diagnostics with messages := #[] }
  let stderr ← IO.getStderr
  for message in Cparser.Diagnostics.Diag.renderedMessages result do
    stderr.putStrLn message
  match result with
  | .error abort => do
      -- `Driver.ml`: `| Abort -> error_summary (); exit 2`.  `check_errors`
      -- has already recorded its own summary and reset the counter, so this
      -- only fires for `fatal_error`/`fatal_error_raw`.
      if abort.state.num_errors > 0 then
        stderr.putStrLn (Cparser.Diagnostics.summary_line abort.state.num_errors)
      throw (IO.userError frontEndErrorMessage)
  | .ok ((cAst, csyntax, st), _) => do
      writeDumps opts sourcename cAst csyntax st.atoms
      pure (csyntax, st.atoms, st.decl_atom)

/-- The default front end. -/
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

/-- `Driver.compile_c_file`: preprocessed source in, assembly file out. -/
def compileCFile (s : Session) (sourcename preprocessed output : String) : IO Unit := do
  let text ←
    if preprocessed == "-" then (← IO.getStdin).readToEnd
    else IO.FS.readFile ⟨preprocessed⟩
  let (program, atoms, declAtom) ← s.frontEnd.parse s.options sourcename text
  match compile_csyntax program atoms s.options declAtom with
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
