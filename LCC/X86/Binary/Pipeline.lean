/- A pure opt-in gate for the non-debug backend. Keep this module separate
   from the file checker, which only needs the Asm syntax and ELF bytes. -/
import LCC.Driver.Pipeline
import LCC.X86.Binary.Validate

namespace LCC.Binary

def expanded (result : Res Asm.program) (atoms : Atoms.Table) (opts : Pipeline.Options) :
    Res Asm.program :=
  letI : CompilerOptions := Clflags.compilerOptions opts.flags
  letI : Asmexpandaux.InternStringOracle := Atoms.Table.toOracle atoms
  match result with
  | .error msg => .error msg
  | .ok p => Asmexpand.expand_program (hooks := {}) p

def names (atoms : Atoms.Table) : Ident → String :=
  Atoms.extern_atom (Pipeline.withExpanderAtoms atoms)

theorem expanded_rendered {result atoms opts p} (decl : C2C.AtomTable)
    (h : expanded result atoms opts = .ok p) :
    Pipeline.finish_csyntax result atoms opts decl =
      .ok (PrintAsm.renderProgram (Pipeline.printerConfig
        (Pipeline.withExpanderAtoms atoms) opts decl) p) := by
  cases result with
  | error => contradiction
  | ok _ =>
    unfold expanded at h
    dsimp only at h
    unfold Pipeline.finish_csyntax
    dsimp only
    rw [h]

def validateResult (result : Res Asm.program) (atoms : Atoms.Table) (opts : Pipeline.Options)
    (obj exe : ByteArray) : Bool :=
  match expanded result atoms opts with
  | .error _ => false
  | .ok p => validate (names atoms) p obj exe

/-- The checked expanded program is exactly the one rendered by the real
    backend. No need to parse a human-readable dump or trust assembly text. -/
theorem validateResult_sound {result atoms opts obj exe} (decl : C2C.AtomTable)
    (h : validateResult result atoms opts obj exe = true) :
    ∃ p, expanded result atoms opts = .ok p ∧
      Pipeline.finish_csyntax result atoms opts decl =
        .ok (PrintAsm.renderProgram (Pipeline.printerConfig
          (Pipeline.withExpanderAtoms atoms) opts decl) p) ∧
      Valid (names atoms) p obj exe := by
  unfold validateResult at h
  split at h
  · contradiction
  next p he => exact ⟨p,he,expanded_rendered decl he,validate_sound h⟩

/-- Instantiate at Pipeline.compile_csyntax with its default allocator.
    For pragma-reserved registers pass the actual trace to validateResult. -/
theorem validateCompilation {c atoms opts decl obj exe}
    (h : validateResult (Pipeline.compile_csyntaxTrace c atoms opts decl).outcome
      atoms opts obj exe = true) :
    ∃ p, Pipeline.compile_csyntax c atoms opts decl =
        .ok (PrintAsm.renderProgram (Pipeline.printerConfig
          (Pipeline.withExpanderAtoms atoms) opts decl) p) ∧
      Valid (names atoms) p obj exe := by
  obtain ⟨p,_,hr,hv⟩ := validateResult_sound decl h
  exact ⟨p,hr,hv⟩

end LCC.Binary
