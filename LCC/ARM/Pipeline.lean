/- The executable ARM compiler from preprocessed C: the verified translation
   of ExpandedC with the oracles of the driver for the unit, then printing.
   The front end up to CompCert C and the printer are not verified. -/
import LCC.ARM.AsmC
import LCC.ARM.Constants
import LCC.ARM.ExpandedC
import LCC.ARM.Linearizeaux
import LCC.ARM.PrintAsm
import LCC.ARM.Upper.FrontendHook
import LCC.ARM.Upper.Inliningaux
import LCC.ARM.Upper.Regalloc
import LCC.ARM.Upper.RTLgenaux
import LCC.ARM.Upper.Selectionaux

namespace LCC.ARM.Pipeline

open Upper (Conf)

structure Options where
  cfg : Config
  flags : Clflags := Clflags.defaultFlags
  diagnostics : LCC.Cparser.Diagnostics.DiagState := {}

/-- What the C2C translation of a file leaves for the later stages. -/
structure Source (cfg : Config) where
  program : @ExpandedC.Program ⟨cfg⟩
  atoms : Atoms.Table
  decls : LCC.C2C.AtomTable
  /-- Registers reserved by a pragma, which the allocator must not use. -/
  reserved : List Mreg

def message (atoms : Atoms.Table) (m : Errmsg) : String :=
  String.join (m.map fun
    | .MSG s => s
    | .CTX p | .POS p => Atoms.extern_atom atoms p)

/-- The C front end with the data model and the builtins of the target. The
    result comes with the warnings, a failure with all diagnostics. -/
def parse (o : Options) (name text : String) : Except (List String) (Source o.cfg × List String) :=
  letI : Conf := ⟨o.cfg⟩
  match Upper.FrontendHook.run { flags := o.flags, diagnostics := o.diagnostics } name text with
  | r@(.ok (t, _)) =>
    .ok (⟨t.csyntax, t.c2cState.atoms, t.c2cState.decl_atom, t.c2cState.pragmaMetadata.reserved_registers⟩,
      Upper.FrontendHook.diagnosticLines r)
  | r => .error (Upper.FrontendHook.diagnosticLines r)

/-- A stage of the verified compiler with the oracles for the unit. -/
def withOracles {T : Type} (o : Options) (s : Source o.cfg)
    (stage : [Conf] → [CompilerOptions] → [Upper.SimplExpr.FreshIdentOracle] →
      [Upper.Selection.IfConversionHeuristic] → [Upper.RTLgen.BranchPredictionOracle] →
      [Upper.Inlining.InliningOracle] → [Upper.Allocation.RegallocOracle] → Linearize.Oracle →
      ExpandedC.Program → Res T) : Except String T :=
  letI : Conf := ⟨o.cfg⟩
  letI : CompilerOptions := { Clflags.compilerOptions o.flags with thumb := o.cfg.thumb }
  letI : Upper.SimplExpr.FreshIdentOracle := ⟨fun _ => Atoms.first_unused_ident s.atoms⟩
  letI : Upper.Selection.IfConversionHeuristic := Upper.Selectionaux.mkIfConversionHeuristic
    { option_fifconversion := o.flags.option_fifconversion
      option_Obranchless := o.flags.option_Obranchless }
  letI : Upper.Inlining.InliningOracle :=
    Upper.Inliningaux.mkInliningOracle { flags := o.flags, atoms := s.decls }
  letI : Upper.Allocation.RegallocOracle :=
    ⟨Upper.Regalloc.regalloc_with_config { reserved_registers := s.reserved }⟩
  match stage Linearizeaux.enumerate_aux s.program with
  | .ok t => .ok t
  | .error m => .error (message s.atoms m)

/-- The program that `ExpandedC.compile_backward` is about. -/
def compile (o : Options) (s : Source o.cfg) : Except String Asm.Program :=
  withOracles o s ExpandedC.compileWith

/-- The program that `ExpandedC.build_backward` is about: `size` bytes of
    stack are enough for it. -/
def build (o : Options) (size : Int) (s : Source o.cfg) : Except String Asm.Program :=
  withOracles o s fun oracle => ExpandedC.buildWith oracle size

/-- The text of the program of `AsmC.compile_backward` after an expansion that
    is not verified. This is the guarantee that CompCert gives. -/
def compileUnexpanded (o : Options) (s : Source o.cfg) : Except String Asm.Program :=
  withOracles o s fun oracle p => AsmC.compileWith oracle p >>= Asmexpand.expand_program o.cfg

def placement (o : Options) (s : Source cfg) (id : Ident) : TargetPrinter.Placement where
  align := LCC.C2C.atom_alignof s.decls id
  section_ := (LCC.C2C.atom_sections s.decls id).head?
  skip := LCC.C2C.atom_is_iso_inline_definition s.decls id
  common := o.flags.option_fcommon

/-- The text of a program for `s`. The placement of constants is checked
    (`Constants.expandProgram_placed`). -/
def print (o : Options) (s : Source o.cfg) (p : Asm.Program) : Except String String :=
  match (do
    let p ← Constants.expandProgram o.cfg o.flags.option_Osize p
    TargetPrinter.printProgram o.cfg (Atoms.extern_atom s.atoms) p (placement o s)) with
  | .ok text => .ok text
  | .error m => .error (message s.atoms m)

structure Output where
  text : String
  /-- Why the expansion is not verified, if it is not. -/
  unverified : Option String := none

/-- Compile a unit. With `size` it is a complete program that must run in
    `size` bytes of stack. With `fallback` a unit outside of the verified
    expansion is compiled with the guarantee that CompCert gives. -/
def run (o : Options) (size : Option Int) (fallback : Bool) (s : Source o.cfg) : Except String Output :=
  match (match size with | some n => build o n s | none => compile o s) with
  | .ok p => do return { text := ← print o s (Inline.renderProgram o.cfg p) }
  | .error e =>
    if fallback then do return { text := ← print o s (← compileUnexpanded o s), unverified := some e } else .error e

end LCC.ARM.Pipeline
