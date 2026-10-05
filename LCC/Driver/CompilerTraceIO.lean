/-
  LCC — Lean C Compiler
  Explicit IO boundary for the pure typed dumps in `CompilerTrace`.

  The traced compiler keeps every reached printer event even when a later
  pass returns an error.  This module renders and writes that retained prefix
  without consulting process-global destinations.  Write failures are values:
  callers receive both the successfully written prefix and the artifacts that
  were not written.
-/

import LCC.Driver.CompilerTrace

namespace LCC
namespace CompilerTraceIO

open CompilerTrace

/-- The identifying, content-free part of a rendered dump artifact. -/
structure Destination : Type where
  stage : Stage
  filename : String
  deriving Repr, DecidableEq

/-- Project an artifact to the information useful in write receipts. -/
def Destination.ofArtifact (artifact : Artifact) : Destination :=
  { stage := artifact.stage, filename := artifact.filename }

/-- A stable diagnostic label for a typed printer hook. -/
def stageName : Stage → String
  | .clight => "Clight"
  | .cminor => "Cminor"
  | .rtl pass => "RTL " ++ toString pass
  | .ltl => "LTL"
  | .mach => "Mach"

/-- Failures detected before or during dump output. -/
inductive Error : Type where
  /-- An empty path is rejected before any artifact is written. -/
  | emptyFilename (stage : Stage)
  /-- Textually equal paths are rejected before either can overwrite the
      other.  `first` is the earlier stage in trace order. -/
  | duplicateFilename (filename : String) (first second : Stage)
  /-- The filesystem writer failed for one artifact. -/
  | io (destination : Destination) (detail : String)
  deriving Repr, DecidableEq

/-- Human-readable text for an explicit adapter error. -/
def Error.message : Error → String
  | .emptyFilename stage =>
      s!"empty dump destination for {stageName stage}"
  | .duplicateFilename filename first second =>
      s!"dump destination '{filename}' is shared by {stageName first} and {stageName second}"
  | .io destination detail =>
      s!"cannot write {stageName destination.stage} dump to '{destination.filename}': {detail}"

/-- A failed write retains a complete receipt for the deterministic prefix.

    `unwritten` starts with the artifact whose write failed for an IO error.
    A validation error happens before IO, so every requested destination is
    unwritten in that case. -/
structure Failure : Type where
  written : List Destination
  error : Error
  unwritten : List Destination
  deriving Repr, DecidableEq

/-- Success returns destinations in write order.  Failure records the same
    prefix explicitly instead of throwing it away inside `Except`. -/
abbrev WriteResult := Except Failure (List Destination)

/-- An injectable file operation.  Supplying it explicitly keeps tests and
    embedding drivers independent of process-global state. -/
abbrev WriteFile := System.FilePath → String → IO Unit

private def destinations (artifacts : List Artifact) : List Destination :=
  artifacts.map Destination.ofArtifact

private def validateArtifactsAux (seen : List Destination) :
    List Artifact → Except Error Unit
  | [] => .ok ()
  | artifact :: rest =>
      let destination := Destination.ofArtifact artifact
      if destination.filename.isEmpty then
        .error (.emptyFilename destination.stage)
      else
        match seen.find? (fun earlier => earlier.filename == destination.filename) with
        | some earlier =>
            .error (.duplicateFilename destination.filename earlier.stage destination.stage)
        | none => validateArtifactsAux (destination :: seen) rest

/-- Validate the whole write plan before performing IO.

    This preflight rejects empty and duplicate textual destinations.  It does
    not reorder artifacts: successful validation returns the original list. -/
def validateArtifacts (artifacts : List Artifact) : Except Error (List Artifact) := do
  validateArtifactsAux [] artifacts
  pure artifacts

private def writeValidated (writeFile : WriteFile)
    (writtenRev : List Destination) : List Artifact → IO WriteResult
  | [] => pure (.ok writtenRev.reverse)
  | artifact :: rest => do
      let destination := Destination.ofArtifact artifact
      let writeError ←
        try
          writeFile (System.FilePath.mk destination.filename) artifact.contents
          pure none
        catch error =>
          pure (some (toString error))
      match writeError with
      | some detail =>
          pure (.error
            { written := writtenRev.reverse
              error := .io destination detail
              unwritten := destination :: destinations rest })
      | none =>
          writeValidated writeFile (destination :: writtenRev) rest

/-- Write rendered artifacts sequentially in trace order.

    Validation is all-or-nothing and precedes IO.  Filesystem execution is
    fail-fast; its result names the written prefix and unattempted suffix. -/
def writeArtifactsWith (writeFile : WriteFile)
    (artifacts : List Artifact) : IO WriteResult := do
  match validateArtifacts artifacts with
  | .error error =>
      pure (.error
        { written := []
          error
          unwritten := destinations artifacts })
  | .ok validated =>
      writeValidated writeFile [] validated

/-- Write rendered artifacts with Lean's filesystem writer.  Expected
    filesystem exceptions are converted to `Error.io`. -/
def writeArtifacts (artifacts : List Artifact) : IO WriteResult :=
  writeArtifactsWith IO.FS.writeFile artifacts

/-- Render selected typed events and write them in event order. -/
def writeEventsWith (writeFile : WriteFile) (config : RenderConfig)
    (events : List CompilerTrace.Event) : IO WriteResult :=
  writeArtifactsWith writeFile (renderEvents config events)

/-- Render selected typed events and write them with the filesystem writer. -/
def writeEvents (config : RenderConfig)
    (events : List CompilerTrace.Event) : IO WriteResult :=
  writeArtifacts (renderEvents config events)

/-- The two independent observable results of adapting a traced run.

    In particular, a compiler error does not erase a successful dump receipt,
    and a dump write error does not hide the compiler's own `Res`. -/
structure RunResult (A : Type u) : Type u where
  dumps : WriteResult
  compiler : Res A

/-- Write every artifact whose hook was reached, regardless of the eventual
    compiler result.  Rendering and destinations come only from `config`. -/
def writeRunWith (writeFile : WriteFile) (config : RenderConfig)
    (run : CompilerTrace.Run A) : IO (RunResult A) := do
  let dumps ← writeArtifactsWith writeFile (run.artifacts config)
  pure { dumps, compiler := run.outcome }

/-- Filesystem-backed adapter for a complete traced compiler run. -/
def writeRun (config : RenderConfig)
    (run : CompilerTrace.Run A) : IO (RunResult A) :=
  writeRunWith IO.FS.writeFile config run

/-! ## Focused pure guards -/

private def guardArtifact (stage : Stage) (filename : String) : Artifact :=
  { stage, filename, contents := stageName stage }

private def guardArtifacts : List Artifact :=
  [ guardArtifact .clight "demo.light.c"
  , guardArtifact .cminor "demo.cm"
  , guardArtifact (.rtl 0) "demo.rtl.0"
  , guardArtifact (.rtl 1) "demo.rtl.1" ]

#guard match validateArtifacts guardArtifacts with
  | .ok _ => true
  | .error _ => false

#guard match validateArtifacts
    [guardArtifact .clight "", guardArtifact .cminor "demo.cm"] with
  | .error (.emptyFilename .clight) => true
  | _ => false

#guard match validateArtifacts
    [guardArtifact (.rtl 0) "demo.rtl", guardArtifact (.rtl 1) "demo.rtl"] with
  | .error (.duplicateFilename filename (.rtl first) (.rtl second)) =>
      filename == "demo.rtl" && first == 0 && second == 1
  | _ => false

#guard destinations guardArtifacts =
  [ { stage := .clight, filename := "demo.light.c" }
  , { stage := .cminor, filename := "demo.cm" }
  , { stage := .rtl 0, filename := "demo.rtl.0" }
  , { stage := .rtl 1, filename := "demo.rtl.1" } ]

end CompilerTraceIO
end LCC
