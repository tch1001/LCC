/- An optional two-step interface. Emit a checked listing before assembly,
   then verify untrusted object and image bytes against the same source. -/
import LCC.Driver.Integration.Language

namespace LCC.Integration

open Cparser

/-- Decode the raw file once. Invalid and noncanonical UTF-8 fail closed. -/
def withSourceBytes (bytes : ByteArray) (f : String → Option α) : Option α := do
  let source ← (Lexer.decodeUtf8Bytes bytes.toList).toOption
  f source

theorem withSourceBytes_iff {bytes : ByteArray} {f : String → Option α} {x : α} :
    withSourceBytes bytes f = some x ↔ ∃ source, source.toUTF8 = bytes ∧ f source = some x := by
  simp only [withSourceBytes, bind, Option.bind_eq_some_iff]
  apply exists_congr
  intro source
  rw [← Lexer.decodeUtf8Bytes_iff]
  cases Lexer.decodeUtf8Bytes bytes.toList <;> simp [Except.toOption]

def prepareLeaf (opts : Pipeline.Options) (fuel : Nat) (env : Preprocess.Env)
    (name source : String) : Option Output := do
  let o ← compileUnit opts fuel env name source
  if o.leaf && PrintAsmProof.check (o.printer opts) o.program (o.assembly opts)
    then some o else none

variable {opts : Pipeline.Options} {fuel : Nat} {env : Preprocess.Env}
    {name source : String} {obj exe : ByteArray} {o : Output}

theorem prepareLeaf_iff :
    prepareLeaf opts fuel env name source = some o ↔
    compileUnit opts fuel env name source = some o ∧ o.leaf = true ∧
    PrintAsmProof.check (o.printer opts) o.program (o.assembly opts) = true := by
  simp [prepareLeaf, Option.bind_eq_some_iff]

theorem checkLeaf_iff :
    checkLeaf opts fuel env name source obj exe = some o ↔
      prepareLeaf opts fuel env name source = some o ∧
      Binary.validate o.names o.program obj exe = true := by
  simp [checkLeaf, Option.bind_eq_some_iff, checkFiles_iff, prepareLeaf_iff,
    and_assoc, and_left_comm, and_comm]

/-- The listing produced before any assembler runs separately recovers
    the very program with the unique return described by the source. -/
theorem prepareLeaf_sound [ExternalCalls]
    (h : prepareLeaf opts fuel env name source = some o) :
    SourceReturns env name source o.result ∧
    PrintAsmProof.decode (o.printer opts) (PrintAsmProof.guide o.program) (o.assembly opts) =
      some o.program ∧
    (∀ beh, ProgramBehaves (AsmexpandProof.semantics o.program) beh ↔
      ∃ n, SourceReturns env name source n ∧ beh = .Terminates E0 n) := by
  obtain ⟨hu, _, hp⟩ := prepareLeaf_iff.mp h
  obtain ⟨text, hr, hex, he, htyped⟩ := compileUnit_iff.mp hu
  have eval := (ElabProof.validate_sound he).2.trans (compileTyped_sound htyped).before
  have obs : observe env name source = some o.result := by
    simp [observe, hr, hex.2.2.1, Except.toOption, eval]
  have compiled : compile opts fuel env name source = some o.program := by simp [compile, hu]
  exact ⟨.of_observe obs, PrintAsmProof.check_sound hp, compile_returns compiled⟩

end LCC.Integration
