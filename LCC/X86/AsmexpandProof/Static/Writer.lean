/-
  External functions that write memory satisfy the conditions of the proof
  about the expanded code, for the calls whose arguments have the declared
  types.
-/
import LCC.X86.AsmexpandProof.Writer
import LCC.X86.AsmexpandProof.Static.Typed

namespace LCC.AsmexpandProof.Static

open LCC.Cparser.CSemantics.Objects

/-- The functions for arguments of the declared types. -/
def guardedWriter (W : Writer) : Writer := fun name sg as =>
  if argsHave as (proj_sig_args sg) then W name sg as else .fail

variable {W : Writer} {name : String} {sg : Signature} {ge : Senv.T} {vs : List Val} {m m' : Mem} {t : Trace} {v : Val}

theorem guardedWriter_iff : (guardedWriter W).sem name sg ge vs m t v m' ↔
    W.sem name sg ge vs m t v m' ∧ Val.has_type_list vs (proj_sig_args sg) := by
  rw [Writer.sem_iff, Writer.sem_iff]
  constructor
  · rintro ⟨as, a, X, Y, has, hr, rest⟩
    unfold guardedWriter at hr
    split at hr
    · next typed => exact ⟨⟨as, a, X, Y, has, hr, rest⟩, (argsHave_iff has).mp typed⟩
    · cases hr
  · rintro ⟨⟨as, a, X, Y, has, hr, rest⟩, typed⟩
    refine ⟨as, a, X, Y, has, ?_, rest⟩
    unfold guardedWriter
    rw [if_pos ((argsHave_iff has).mpr typed)]
    exact hr

theorem restricts_guardedWriter (W : Writer) : Restricts W.calls (guardedWriter W).calls :=
  ⟨fun h typed => guardedWriter_iff.mpr ⟨h, typed⟩, id⟩

/-- **The source semantics and the machine agree on functions that write.** -/
theorem changes_writer (W : Writer) : @Changes (guardedWriter W).calls (Open.change W) := by
  letI := (guardedWriter W).calls
  refine ⟨fun h => ?_, Open.change_grow, fun hm hvs h _ => Open.change_inject hm (inject_list_forall2 hvs) h⟩
  obtain ⟨h, typed⟩ := guardedWriter_iff.mp h
  obtain ⟨ps, h, run⟩ := Open.change_sem.mp h
  exact ⟨ps, h, run, typed⟩

theorem allowed_change [Mode] {W : Writer} (h : Mode.writes = some (Open.change W)) (F : Open.Meaning) :
    @Allowed _ (guardedWriter W).calls F := by
  letI := (guardedWriter W).calls
  refine ⟨fun no => ?_, fun no => ?_, fun {G} e => ?_⟩
  · cases h.symm.trans no
  · cases h.symm.trans no
  · cases h.symm.trans e
    exact changes_writer W

end LCC.AsmexpandProof.Static
