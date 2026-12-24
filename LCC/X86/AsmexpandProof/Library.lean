/-
  Meanings of external functions which read bytes at their pointer arguments
  and print a line, the same as in the typed source semantics.
-/
import LCC.X86.AsmexpandProof.External
import LCC.Cparser.ObjectModel

namespace LCC.AsmexpandProof

open LCC.Cparser.CSemantics.Objects (Library events)

/-- Result and events of a call. Nothing is written. -/
def Open.meaning (X : Library) : Open.Meaning := fun name sg vs m =>
  (X.model name sg vs m).map fun r => (r.1,events r.2.2)

/-- This is the relation which stands for external functions in every
    CompCert semantics under `X.calls`. -/
theorem Open.meaning_iff {X : Library} {name : String} {sg : Signature} {ge : Senv.T} {vs : List Val}
    {m m' : Mem} {v : Val} {t : Trace} :
    X.sem name sg ge vs m t v m' ↔ Open.meaning X name sg vs m = some (v,t) ∧ m' = m := by
  constructor
  · intro h
    obtain ⟨_,_,_,_,_,_,_,hm,_⟩ := Library.sem_iff.mp h
    obtain ⟨Y,h,rfl⟩ := h
    exact ⟨by rw [meaning, h]; rfl,hm⟩
  · rintro ⟨h,rfl⟩
    obtain ⟨⟨v',m₁,Y⟩,hm,he⟩ := Option.map_eq_some_iff.mp h
    injection he with h1 h2
    obtain ⟨_,_,_,_,_,_,_,h3,_⟩ := Library.model_iff.mp hm
    exact ⟨Y,by rw [hm, ← h1, h3],h2.symm⟩

end LCC.AsmexpandProof
