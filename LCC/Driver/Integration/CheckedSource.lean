/-
  Command profile for the two verified source languages. Preserve
  successful constant-frame checks before trying structured loops.
-/
import LCC.Driver.Integration.LoopCandidate
import LCC.Driver.Integration.Emit

namespace LCC.Integration.CheckedSource

open Cparser

def emit (opts : Pipeline.Options) (fuel : Nat) (env : Preprocess.Env)
    (name source : String) : Option Output :=
  match prepareLeaf opts fuel env name source with
  | some o => some o
  | none => do
    let text ← Preprocess.run env source
    LoopSource.prepare opts fuel env name source text

def verify (opts : Pipeline.Options) (fuel : Nat) (env : Preprocess.Env)
    (name source : String) (obj exe : ByteArray) : Option Output :=
  match checkLeaf opts fuel env name source obj exe with
  | some o => some o
  | none => do
    let text ← Preprocess.run env source
    LoopSource.check opts fuel env name source text obj exe

def candidate (opts : Pipeline.Options) (fuel : Nat) (env : Preprocess.Env)
    (name source text : String) (obj exe : ByteArray) : Option Output :=
  match checkCandidate opts fuel env name source text obj exe with
  | some o => some o
  | none => LoopSource.check opts fuel env name source text obj exe

variable {opts : Pipeline.Options} {fuel : Nat} {env : Preprocess.Env}
  {name source text : String} {obj exe : ByteArray} {o : Output}

theorem emit_preserves (h : prepareLeaf opts fuel env name source = some o) :
    emit opts fuel env name source = some o := by simp [emit, h]

theorem verify_preserves (h : checkLeaf opts fuel env name source obj exe = some o) :
    verify opts fuel env name source obj exe = some o := by simp [verify, h]

theorem candidate_preserves
    (h : checkCandidate opts fuel env name source text obj exe = some o) :
    candidate opts fuel env name source text obj exe = some o := by simp [candidate, h]

theorem candidate_iff [ExternalCalls] :
    candidate opts fuel env name source text obj exe = some o ↔
    checkCandidate opts fuel env name source text obj exe = some o ∨
      LoopSource.check opts fuel env name source text obj exe = some o := by
  unfold candidate
  split
  · rename_i out h
    constructor
    · intro eq
      exact Or.inl (h.trans eq)
    · rintro (a | b)
      · exact h.symm.trans a
      · rw [LoopSource.compatible h b]
  · rename_i h
    simp [h]

theorem candidate_sound [ExternalCalls]
    (h : candidate opts fuel env name source text obj exe = some o) :
    CandidateResult opts fuel env name source text o obj exe ∨
      LoopSource.Verified opts fuel env name source text o obj exe :=
  (candidate_iff.mp h).imp checkCandidate_sound LoopSource.check_sound

theorem verify_sound [ExternalCalls]
    (h : verify opts fuel env name source obj exe = some o) :
    (Verified opts env name source o obj exe ∧
      PrintAsmProof.decode (o.printer opts) (PrintAsmProof.guide o.program)
        (o.assembly opts) = some o.program ∧ ByteExecution o obj exe) ∨
    ∃ candidate, Preprocess.run env source = some candidate ∧
      LoopSource.Verified opts fuel env name source candidate o obj exe := by
  unfold verify at h
  split at h
  · rename_i _ ok
    exact Or.inl (checkLeaf_sound (ok.trans h))
  · obtain ⟨txt, hp, hc⟩ := Option.bind_eq_some_iff.mp h
    exact Or.inr ⟨txt, hp, LoopSource.check_sound hc⟩

theorem emit_sound [ExternalCalls]
    (h : emit opts fuel env name source = some o) :
    PrintAsmProof.decode (o.printer opts) (PrintAsmProof.guide o.program)
      (o.assembly opts) = some o.program ∧
    (SourceReturns env name source o.result ∨ LoopSource.Returns env name source o.result) ∧
    ∀ b, ProgramBehaves (AsmexpandProof.semantics o.program) b ↔
      b = .Terminates E0 o.result := by
  unfold emit at h
  split at h
  · rename_i _ ok
    obtain ⟨hr, hl, hb⟩ := prepareLeaf_sound (ok.trans h)
    refine ⟨hl, Or.inl hr, fun b => ?_⟩
    rw [hb]
    constructor
    · rintro ⟨r, hx, eq⟩
      rwa [hr.unique hx]
    · exact fun eq => ⟨_, hr, eq⟩
  · obtain ⟨_, _, hc⟩ := Option.bind_eq_some_iff.mp h
    have v := LoopSource.prepare_sound hc
    exact ⟨v.listing, Or.inr v.input.sourceReturn, v.expanded⟩

end LCC.Integration.CheckedSource
