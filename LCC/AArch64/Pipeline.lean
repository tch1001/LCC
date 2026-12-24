/- The executable AArch64 compiler: the verified translation of Compiler.lean
   with the per-unit oracles of the driver, then expansion and printing.
   Counterpart of LCC/Driver/Pipeline.lean for one unit without -g. -/
import LCC.AArch64.Compiler
import LCC.AArch64.ExpandedBackend
import LCC.AArch64.FrontendHook
import LCC.AArch64.Inliningaux
import LCC.AArch64.Linearizeaux
import LCC.AArch64.PrintAsm
import LCC.AArch64.RTLgenaux
import LCC.AArch64.Regalloc
import LCC.AArch64.Selectionaux

namespace LCC.AArch64.Pipeline

structure Options where
  abi : Archi.AbiKind
  flags : Clflags := Clflags.defaultFlags
  diagnostics : LCC.Cparser.Diagnostics.DiagState := {}
  /-- The command line, for the header of the assembly file. -/
  argv : List String := []

/-- What the C2C translation of a file leaves for the later stages. -/
structure Source where
  program : Csyntax.program
  atoms : Atoms.Table
  decls : LCC.C2C.AtomTable
  /-- Registers reserved by a pragma, which the allocator must not use. -/
  reserved : List Mreg

def source (t : FrontendHook.Translation) : Source :=
  ⟨t.csyntax, t.c2cState.atoms, t.c2cState.decl_atom,
    t.c2cState.pragmaMetadata.reserved_registers⟩

def message (atoms : Atoms.Table) (m : Errmsg) : String :=
  String.join (m.map fun
    | .MSG s => s
    | .CTX p | .POS p => Atoms.extern_atom atoms p)

/-- The C front end with the type sizes, the signedness of char and the
    builtins of the ABI. It is not verified. The result comes with the
    warnings, a failure with all diagnostics. -/
def parse (o : Options) (name text : String) : Except (List String) (Source × List String) :=
  letI : ABI := ⟨o.abi⟩
  match FrontendHook.run { flags := o.flags, diagnostics := o.diagnostics } name text with
  | r@(.ok (t, _)) => .ok (source t, FrontendHook.diagnosticLines r)
  | r => .error (FrontendHook.diagnosticLines r)

/-- `Asmgen.symbol_is_aligned` and `symbol_is_relocatable` as extracted. -/
def symbols (o : Options) (s : Source) : Asmgen.Symbols where
  relocatable := match o.abi with
    | .Apple => C2C.atom_is_external o.flags s.decls
    | .AAPCS64 => C2C.atom_needs_GOT_access o.flags s.decls
  aligned id size := C2C.atom_is_aligned s.decls id size.toNat
  alignment id := (C2C.atom_alignof s.decls id).getD 8

/-- A stage of the verified compiler with the oracles for the unit. -/
def withOracles {T : Type} (o : Options) (s : Source)
    (stage : [ABI] → [CompilerOptions] → [SimplExpr.FreshIdentOracle] →
      [Selection.IfConversionHeuristic] → [Inlining.InliningOracle] →
      [Allocation.RegallocOracle] → Asmgen.Symbols → Csyntax.program → Res T) : Except String T :=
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
  match stage (symbols o s) s.program with
  | .ok t => .ok t
  | .error m => .error (message s.atoms m)

/-- The program that `Compiler.transf_c_program_correct` is about. -/
def compile (o : Options) (s : Source) : Except String Asm.Program :=
  withOracles o s Compiler.transf_c_program

/-- Bytes of stack that the program needs at most, with those for library
    functions, a multiple of 16. The result is 0 if the call graph gives no
    bound. -/
def stackSize (o : Options) (s : Source) : Except String Int := do
  let linear ← withOracles o s Compiler.lower
  match Stacking.transf_program (abi := ⟨o.abi⟩) linear with
  | .ok p => .ok (match PTree.get p.prog_main (Expand.stackNeed o.abi p) with
    | some n => (n + 15) / 16 * 16 + Expanded.libraryStack
    | none => 0)
  | .error m => .error (message s.atoms m)

def printer (o : Options) (s : Source) : TargetPrinter.Target where
  abi := o.abi
  cfg :=
    { atomTable := Atoms.extern_atom s.atoms
      atom_is_static := C2C.atom_is_static s.decls
      atom_alignof := C2C.atom_alignof s.decls
      atom_is_iso_inline_definition := C2C.atom_is_iso_inline_definition s.decls
      atom_literal := Cfrontend.C2C.atom_literal s.decls
      fun_sections := fun id => match C2C.atom_sections s.decls id with
        | [text, literal, jumptable] => some (text, literal, jumptable)
        | _ => none
      var_section := fun id => match C2C.atom_sections s.decls id with
        | [data] => some data
        | _ => none
      option_fcommon := o.flags.option_fcommon
      option_falignfunctions := o.flags.option_falignfunctions
      asm_supports_cfi := o.abi == .AAPCS64
      argv := o.argv }

/-- Assembly text. The expansion of the covered programs is proved in
    ExpandedCompiler; the printer is not verified. -/
def assembly (o : Options) (s : Source) : Except String String := do
  let p ← compile o s
  match PrintAsm.emit (printer o s) p with
  | .ok text => .ok text
  | .error m => .error (message s.atoms m)

end LCC.AArch64.Pipeline
