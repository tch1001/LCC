/-
  Check untrusted object and executable bytes against the very same
  expanded program justified by the source proof.
-/
import LCC.Driver.Integration.Grammar
import LCC.X86.Binary.Pipeline

namespace LCC.Integration

open Cparser

def Output.assembly (o : Output) (opts : Pipeline.Options) : String :=
  let state := o.trees.tr.c2cState
  PrintAsm.renderProgram (Pipeline.printerConfig
    (Pipeline.withExpanderAtoms state.atoms) opts state.decl_atom) o.program

def Output.names (o : Output) : Ident → String :=
  Binary.names o.trees.tr.c2cState.atoms

/-- This API checks files supplied by the caller. No property of the
    producer of those files is assumed. -/
def checkFiles (opts : Pipeline.Options) (fuel : Nat) (env : Preprocess.Env)
    (name source : String) (obj exe : ByteArray) : Option Output := do
  let o ← compileUnit opts fuel env name source
  if Binary.validate o.names o.program obj exe then some o else none

variable {opts : Pipeline.Options} {fuel : Nat} {env : Preprocess.Env}
  {name source : String} {obj exe : ByteArray} {o : Output}

theorem checkFiles_iff : checkFiles opts fuel env name source obj exe = some o ↔
    compileUnit opts fuel env name source = some o ∧
    Binary.validate o.names o.program obj exe = true := by
  simp [checkFiles, Option.bind_eq_some_iff]

/-- A success names all of the intermediate results together. The
    semantic guarantee ends at expanded Asm. The file guarantee describes
    the code, symbols, relocations and mappings in the supplied bytes. -/
structure Verified [ExternalCalls] (opts : Pipeline.Options) (env : Preprocess.Env)
    (name source : String) (o : Output) (obj exe : ByteArray) : Prop where
  derivation : ∃ text, Preprocess.Translates env source text ∧
    Parsed name text o.trees.parsed ∧ Execution opts name text o.trees
  typing : ElabProof.TypedProgram o.trees.parsed o.trees.typed
  observation : observe env name source = some o.result
  behaviors : TypedResult o.trees o.result o.program
  simulation : Smallstep.BackwardSimulation (Csem.semantics o.trees.tr.csyntax)
    (AsmexpandProof.semantics o.program)
  render : ∀ cwd sources, Pipeline.finish_translation
    (traceResult opts o.trees.tr) o.trees.tr.c2cState opts cwd sources = .ok (o.assembly opts)
  files : Binary.Valid o.names o.program obj exe

theorem checkFiles_sound [ExternalCalls]
    (h : checkFiles opts fuel env name source obj exe = some o) :
    Verified opts env name source o obj exe := by
  obtain ⟨hu, hf⟩ := checkFiles_iff.mp h
  obtain ⟨text, hp, hc, he, ht⟩ := compileUnit_iff.mp hu
  obtain ⟨typed, agree⟩ := ElabProof.validate_sound he
  have result := compileTyped_sound ht
  have hs := agree.trans result.before
  have hq := (compileTyped_iff.mp ht).2.2
  exact ⟨⟨text, Preprocess.run_sound hp, hc.parsed, hc⟩, typed,
    by simp [observe, hp, hc.2.2.1, Except.toOption, hs],
    result, compileExpanded_correct hq, compileExpanded_render hq, Binary.validate_sound hf⟩

end LCC.Integration
