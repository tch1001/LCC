/- Byte-level refinement for the EABI integer leaf compiler. -/
import LCC.PowerPC.Encoding
import LCC.PowerPC.Leafproof

namespace LCC.PowerPC.Encoding

open Asm

/-- From the actual emitted bytes, reconstruct the Cminor call with the
    result in R3. The assembler and the text printer are outside the proof. -/
theorem compileBytes_correct [ExternalCalls] (ge : Cminor.genv) (m : Mem)
    (f : Cminor.Function) (rs : Regset) (image : List Byte) (hc : compileBytes f = some image) :
    Leaf.supported f ∧ ∃ rs', runBytes image rs = some rs' ∧ Leaf.Preserves rs rs' Leaf.workRegs ∧
      ∃ m', Cminor.EvalFuncall ge m (.Internal f) (Leaf.inputs rs (Leaf.args f))
        E0 m' (.Vint (rs' 3)) := by
  obtain ⟨code, hcode, rfl⟩ := Option.map_eq_some_iff.mp hc
  obtain ⟨hs, hp, he⟩ := Leaf.compile_correct ge m f rs code hcode
  exact ⟨hs, run code rs, by simp [runBytes, parse_emit], hp, he⟩

end LCC.PowerPC.Encoding
