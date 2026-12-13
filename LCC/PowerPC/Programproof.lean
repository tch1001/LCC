/- Whole-program semantic result for the PowerPC integer fragment. -/
import LCC.PowerPC.Program
import LCC.PowerPC.Encodingproof
import LCC.Common.Behaviors

namespace LCC.PowerPC.Main

open Asm

theorem compile_correct [ExternalCalls] (p : Cminor.program)
    (image : List Byte) (hc : compile p = some image) (rs : Regset) :
    ∃ rs', Encoding.runBytes image rs = some rs' ∧ Leaf.Preserves rs rs' Leaf.workRegs ∧
      ProgramBehaves (Cminor.semantics p) (.Terminates E0 (rs' 3)) := by
  unfold compile at hc
  split at hc
  next hfunctions =>
    obtain ⟨m, hm⟩ := Genv.init_mem_exists p (by
      intro id v h
      have := List.all_eq_true.mp hfunctions _ h
      contradiction)
    dsimp only at hc
    split at hc
    next => contradiction
    next b hsymbol =>
      split at hc
      next f hfun =>
        split at hc
        next h =>
          obtain ⟨_, rs', hr, hp, m', he⟩ :=
            Encoding.compileBytes_correct (Genv.globalenv p) m f rs image hc
          have hnil : Leaf.inputs rs (Leaf.args f) = [] := by
            simp only [Leaf.inputs, Leaf.args, h.2, List.length_nil, List.take_zero, List.map_nil]
          rw [hnil] at he
          have hi : Cminor.InitialState p (.Callstate (.Internal f) [] .Kstop m) :=
            .initial_state_intro b _ _ hm hsymbol hfun h.1
          have hf : Cminor.FinalState (.Returnstate (.Vint (rs' 3)) .Kstop m') (rs' 3) :=
            .final_state_intro _ _
          exact ⟨rs', hr, hp, .program_runs _ _ hi
            (.state_terminates _ _ _ (Cminor.eval_funcall_steps he .Kstop trivial) hf)⟩
        next => contradiction
      next => contradiction
  next => contradiction

end LCC.PowerPC.Main
