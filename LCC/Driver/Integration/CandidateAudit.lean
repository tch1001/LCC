/-
  Explain the first stop in the existing source-to-ELF checker. Erasing
  the diagnostic must reproduce the original output, including failures.
-/
import LCC.Driver.Integration.Candidate

namespace LCC.Integration.CandidateAudit

open Cparser

inductive Stop where
  | source | directives | transcript | spelling | canonical
  | parser | frontend | main | typedMain | statements | candidateTyping
  | transforms | converter | expansion | frame | printer | binary
  deriving Repr, BEq

private def demand (r : Stop) (x : Option α) : Except Stop α :=
  match x with
  | some a => .ok a
  | none => .error r

private def checked (r : Stop) (b : Bool) : Except Stop Unit :=
  if b then .ok () else .error r

private def pre (env : Preprocess.Env) (source candidate : String) : Except Stop String := do
  let _ ← demand .source (Preprocess.readSource env.file source)
  let expected ← demand .directives (Preprocess.preprocess env source)
  let actual ← demand .transcript (Preprocess.candidateSpelling candidate)
  checked .spelling (actual == expected)
  let text := Preprocess.render expected
  let out ← demand .canonical (Preprocess.tokens text)
  checked .canonical (Preprocess.spellings out == expected)
  return text

/-- Require the actual Elab checker before considering backend evidence. -/
def inspect (opts : Pipeline.Options) (fuel : Nat) (env : Preprocess.Env)
    (name source candidate : String) (obj exe : ByteArray) : Except Stop Output := do
  let text ← pre env source candidate
  let ast ← demand .parser (Parse.parse_string name text).toOption
  let c ← demand .frontend (capture opts name candidate)
  let stage := if (ElabProof.sourceBody ast).isNone then Stop.main
    else if (ElabProof.targetBody c.typed).isNone then .typedMain else .statements
  checked stage (ElabProof.validate ast c.typed)
  checked .candidateTyping (ElabProof.validate c.parsed c.typed)
  checked .transforms (TransformProof.validate c.typed c.tr.cAst)
  let n ← demand .converter (Cfrontend.C2CProof.validate c.tr.cAst c.tr.csyntax)
  let q ← demand .expansion (compileExpanded opts c.tr fuel)
  let o : Output := ⟨c, n, q⟩
  checked .frame o.leaf
  checked .printer (PrintAsmProof.check (o.printer opts) q (o.assembly opts))
  checked .binary (Binary.validate o.names q obj exe)
  return o

private theorem bind_erase (x : Except Stop α) (f : α → Except Stop β) :
    (x >>= f).toOption = x.toOption.bind fun a => (f a).toOption := by
  cases x <;> rfl

private theorem demand_erase (r : Stop) (x : Option α) :
    (demand r x).toOption = x := by cases x <;> rfl

private theorem checked_erase (r : Stop) (b : Bool) (f : Unit → Option α) :
    (checked r b).toOption.bind f = if b then f () else none := by
  cases b <;> rfl

private theorem guard_bind (b : Bool) (f : Unit → Option α) :
    (guard b : Option Unit).bind f = if b then f () else none := by
  cases b <;> rfl

private theorem pure_erase (a : α) : (pure a : Except Stop α).toOption = some a := rfl

private theorem pre_erase (env : Preprocess.Env) (source candidate : String) :
    (pre env source candidate).toOption = Preprocess.validate env source candidate := by
  simp only [pre, bind_erase, demand_erase, checked_erase]
  cases h : Preprocess.readSource env.file source with
  | none => simp [Preprocess.validate, Preprocess.preprocess, h]
  | some _ =>
    simp only [Option.bind_some, Preprocess.validate, Option.bind_eq_bind]
    congr 1
    funext x
    congr 1
    funext y
    simp only [guard_bind, pure_erase]
    rfl

theorem inspect_erase (opts : Pipeline.Options) (fuel : Nat) (env : Preprocess.Env)
    (name source candidate : String) (obj exe : ByteArray) :
    (inspect opts fuel env name source candidate obj exe).toOption =
      checkCandidate opts fuel env name source candidate obj exe := by
  simp only [inspect, bind_erase, pre_erase, demand_erase, checked_erase, pure_erase,
    checkCandidate, Option.bind_eq_bind]
  congr 1
  funext text
  congr 1
  funext ast
  congr 1
  funext c
  simp only [compileTyped, Option.bind_eq_bind, Bool.and_eq_true]
  by_cases a : ElabProof.validate ast c.typed = true <;>
    by_cases b : ElabProof.validate c.parsed c.typed = true <;>
    by_cases t : TransformProof.validate c.typed c.tr.cAst = true <;>
    simp [a,b,t,Option.bind_assoc]
  congr 1
  funext n
  congr 1
  funext q
  split <;> simp_all
  split <;> simp_all

variable {opts : Pipeline.Options} {fuel : Nat} {env : Preprocess.Env}
  {name source candidate : String} {obj exe : ByteArray}

/-- A rejection cannot discard a valid checked execution. -/
theorem rejected_iff :
    (∃ reason, inspect opts fuel env name source candidate obj exe = .error reason) ↔
      checkCandidate opts fuel env name source candidate obj exe = none := by
  rw [← inspect_erase]
  cases inspect opts fuel env name source candidate obj exe <;> simp [Except.toOption]

theorem accepted_iff {o : Output} :
    inspect opts fuel env name source candidate obj exe = .ok o ↔
      checkCandidate opts fuel env name source candidate obj exe = some o := by
  rw [← inspect_erase]
  cases inspect opts fuel env name source candidate obj exe <;> simp [Except.toOption]

theorem inspect_sound [ExternalCalls] {o : Output}
    (h : inspect opts fuel env name source candidate obj exe = .ok o) :
    CandidateResult opts fuel env name source candidate o obj exe :=
  checkCandidate_sound (accepted_iff.mp h)

end LCC.Integration.CandidateAudit
