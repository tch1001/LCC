/- The files that the options -dparse, -dc, -dclight, -dcminor, -drtl, -dltl
   and -dmach of CompCert's driver ask for (Driver.compile_c_file): names and
   texts for one unit. The printers are not verified. The programs printed
   after the front end are those of the verified compiler: `trace_outcome`. -/
import LCC.AArch64.CompilerTrace
import LCC.AArch64.Pipeline
import LCC.Driver.Driveraux

namespace LCC.AArch64.Dumps
open Pipeline

/-- `Pipeline.withOracles` for a stage with any result. -/
def withOracles {T : Type} (o : Options) (s : Source)
    (stage : [ABI] → [CompilerOptions] → [SimplExpr.FreshIdentOracle] →
      [Selection.IfConversionHeuristic] → [Inlining.InliningOracle] →
      [Allocation.RegallocOracle] → Asmgen.Symbols → Csyntax.program → T) : T :=
  letI : ABI := ⟨o.abi⟩
  letI : CompilerOptions := Clflags.compilerOptions o.flags
  letI : SimplExpr.FreshIdentOracle := ⟨fun _ => Atoms.first_unused_ident s.atoms⟩
  letI : Selection.IfConversionHeuristic := Selectionaux.mkIfConversionHeuristic
    { option_fifconversion := o.flags.option_fifconversion
      option_Obranchless := o.flags.option_Obranchless }
  letI : Inlining.InliningOracle :=
    Inliningaux.mkInliningOracle { flags := o.flags, atoms := s.decls }
  letI : Allocation.RegallocOracle :=
    ⟨Regalloc.regalloc_with_config { reserved_registers := s.reserved }⟩
  stage (symbols o s) s.program

/-- The compilation of `Pipeline.compile` with the programs in between. -/
def trace (o : Options) (s : Source) : CompilerTrace.Run Asm.Program :=
  withOracles o s CompilerTrace.transf_c_program

/-- The traced run ends as `Pipeline.compile` does: with the same assembly
    program or the same error. -/
theorem trace_outcome (o : Options) (s : Source) :
    (match (trace o s).outcome with
      | .ok p => .ok p
      | .error m => .error (message s.atoms m)) = compile o s := by
  simp only [trace, withOracles, compile, Pipeline.withOracles,
    CompilerTrace.transf_c_program_outcome]
  split <;> (rename_i h; rw [h])

/-- The names of the unit for the printers. -/
def names (s : Source) : CompilerTrace.Names where
  atom := Atoms.extern_atom s.atoms
  temp id := match PTree.get id s.atoms.string_of_atom with
    | some name => "$" ++ name
    | none => "$" ++ toString id.toNat
  static := C2C.atom_is_static s.decls
  literal id := match Cfrontend.C2C.atom_literal s.decls id with
    | .String_literal => .String_literal
    | _ => .No_literal

/-- Names and texts of the files for the programs after the front end, in
    the order in which CompCert writes them. A run that fails gives the
    files before the failure. -/
def backend (o : Options) (name : String) (s : Source) : List (String × String) :=
  let f := o.flags
  if f.option_dclight || f.option_dcminor || f.option_drtl || f.option_dltl || f.option_dmach then
    ((trace o s).events.filter (·.wanted f)).map fun e =>
      let (suffix, text) := e.render (names s)
      (Driveraux.output_filename f false name suffix, text)
  else []

/-- Names and texts of the files of -dparse (the C program after the
    transformations of the parser) and -dc (the CompCert C program). -/
def frontEnd (o : Options) (name text : String) : List (String × String) :=
  letI : ABI := ⟨o.abi⟩
  if o.flags.option_dparse || o.flags.option_dcmedium then
    match FrontendHook.run { flags := o.flags, diagnostics := o.diagnostics } name text with
    | .ok (t, _) =>
      let n := names (source t)
      (if o.flags.option_dparse then
        [(Driveraux.output_filename o.flags false name ".parsed.c",
          Cparser.Cprint.print_if t.cAst)] else []) ++
      (if o.flags.option_dcmedium then
        [(Driveraux.output_filename o.flags false name ".compcert.c",
          PrintCsyntax.print_program_with
            { atom := n.atom, atom_is_static := n.static, atom_literal := n.literal }
            t.csyntax)] else [])
    | .error _ => []
  else []

end LCC.AArch64.Dumps
