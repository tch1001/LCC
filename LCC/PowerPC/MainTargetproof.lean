/- Whole-program execution of the selected PowerPC Cminor model. -/
import LCC.PowerPC.Compilerproof
import LCC.PowerPC.Targetproof
import LCC.Target.CminorProgram

namespace LCC.PowerPC.Main

open Asm Target.Cminor

private theorem alloc_functions (t : Target) (ge : Cminor.genv)
    (gs : List (Ident × Globdef Cminor.fundef Unit)) (m : Mem)
    (h : gs.all functionOnly = true) :
    t.allocGlobals ge m gs = Genv.alloc_globals ge m gs := by
  induction gs generalizing m with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨hd, hs⟩ := h
    obtain ⟨id, gd⟩ := g
    cases gd with
    | Gvar => contradiction
    | Gfun f =>
      simp only [Target.allocGlobals, Genv.alloc_globals, Target.allocGlobal, Genv.alloc_global,
        ih _ hs]

/-- A finite run with no possible external requests can be replayed
    using the fuelled interpreter. We use this only after proving the leaf
    theorem for arbitrary external effects. -/
private theorem replay (t : Target) (ge : Cminor.genv) (s s' : Cminor.State) (tr : Trace)
    (n : Int32) (m : Mem)
    (h : Leaf.steps t (fun _ _ _ _ _ _ => False) ge s tr s')
    (hf : result s' = some (n,m)) :
    ∃ fuel, runSilent t ge fuel s = some (n,m) := by
  induction h with
  | refl => exact ⟨0,hf⟩
  | @step s₁ s₂ s₃ _ _ _ step _ _ ih =>
    obtain ⟨fuel, hr⟩ := ih hf
    refine ⟨fuel + 1, ?_⟩
    cases hp : prepare t ge s₁ with
    | none => rw [hp] at step; cases step
    | some req =>
      rw [hp] at step
      cases step with
      | silent => simp only [runSilent, hp, hr]
      | external _ hfalse => contradiction

theorem compile_execute (c : Config) (p : Cminor.program)
    (image : List Byte) (hc : compile p = some image) (rs : Regset) :
    ∃ rs', Encoding.runBytes image rs = some rs' ∧ Leaf.Preserves rs rs' Leaf.workRegs ∧
      ∃ fuel m, execute c.target p fuel = some (rs' 3, m) := by
  unfold compile at hc
  split at hc
  next hfunctions =>
    obtain ⟨m, hm⟩ := Genv.init_mem_exists p (by
      intro id v h
      have := List.all_eq_true.mp hfunctions _ h
      contradiction)
    have him : c.target.initMem p = some m := by
      rw [Target.initMem, alloc_functions _ _ _ _ hfunctions]
      exact hm
    dsimp only at hc
    split at hc
    next => contradiction
    next b hsymbol =>
      split at hc
      next f hfun =>
        split at hc
        next h =>
          obtain ⟨_, rs', hr, hp, m', _, he⟩ := Encoding.compileBytes_target c
            (fun _ _ _ _ _ _ => False) (Genv.globalenv p) m f .Kstop rs image hc
          have hnil : Leaf.inputs rs (Leaf.args f) = [] := by
            simp only [Leaf.inputs, Leaf.args, h.2, List.length_nil, List.take_zero, List.map_nil]
          rw [hnil] at he
          obtain ⟨fuel, hr'⟩ := replay c.target _ _ _ _ (rs' 3) m' he rfl
          refine ⟨rs',hr,hp,fuel,m',?_⟩
          simp only [execute, initial, him, hsymbol, hfun, Target.cminorSig, h.1, ↓reduceIte,
            bind, Option.bind_some, hr']
        next => contradiction
      next => contradiction
  next => contradiction

theorem compile_target (c : Config) (eff : Cminor.genv → Effects) (p : Cminor.program)
    (image : List Byte) (hc : compile p = some image) (rs : Regset) :
    ∃ rs', Encoding.runBytes image rs = some rs' ∧ Leaf.Preserves rs rs' Leaf.workRegs ∧
      ProgramBehaves (withEffects c.target eff p) (.Terminates E0 (rs' 3)) := by
  obtain ⟨rs',hr,hp,_,_,he⟩ := compile_execute c p image hc rs
  exact ⟨rs',hr,hp,execute_sound eff he⟩

end LCC.PowerPC.Main

namespace LCC.PowerPC.Compiler
open Asm

/-- The very Cminor program returned by the frontend runs to completion
    on the selected machine, with the same return code as the PowerPC
    instruction bytes. The source-side simulation is compile_correct. -/
theorem compile_execute [CompilerOptions] [SimplExpr.FreshIdentOracle]
    (c : Config) (p : Csyntax.program) (image : List Byte)
    (hc : compile c.target p = some image) (rs : Regset) :
    ∃ q rs', lower p = some q ∧ Encoding.runBytes image rs = some rs' ∧
      Leaf.Preserves rs rs' Leaf.workRegs ∧
      ∃ fuel m, Target.Cminor.execute c.target q fuel = some (rs' 3, m) := by
  simp only [compile, Config.roundtrip] at hc
  split at hc
  next =>
    obtain ⟨q,hq,hmain⟩ := Option.bind_eq_some_iff.mp hc
    obtain ⟨rs',hr,hp,he⟩ := Main.compile_execute c q image hmain rs
    exact ⟨q,rs',hq,hr,hp,he⟩
  next => contradiction

end LCC.PowerPC.Compiler
