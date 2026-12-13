/-
  LCC — Lean C Compiler
  Expose the scalar closed-main proof boundary through the source adapter.
  Replay identifies the exact frontend result. Semantic refinement starts
  at the resulting Csyntax program.
-/
import LCC.X86.ScalarMain

namespace LCC.X86.ScalarSource

open Cparser

theorem frontend_spec {filename text : String} {u : Driver.FrontendHook.Translation}
    (h : frontend filename text = .ok u) :
    ∃ checked defs ds,
      Parse.check_preprocessed filename text = .ok checked ∧
      Parse.parse_string filename checked = .ok defs ∧
      defs.isEmpty = false ∧ defs.all scalarDefinition = true ∧
      Driver.FrontendHook.run {} filename checked = .ok (u, ds) := by
  unfold frontend at h
  cases hc : Parse.check_preprocessed filename text with
  | error msg => rw [hc] at h; contradiction
  | ok checked =>
    rw [hc] at h
    dsimp only [bind, Bind.bind, Except.bind] at h
    cases hd : Parse.parse_string filename checked with
    | error msg => rw [hd] at h; contradiction
    | ok defs =>
      rw [hd] at h
      dsimp only at h
      split at h <;> try contradiction
      rename_i hs
      simp at hs
      cases hr : Driver.FrontendHook.run {} filename checked with
      | error msg => rw [hr] at h; contradiction
      | ok p =>
        obtain ⟨u', ds⟩ := p
        rw [hr] at h
        obtain rfl := Except.ok.inj h
        exact ⟨checked, defs, ds, rfl, hd, by simpa using hs.1, by simpa using hs.2, hr⟩

def compileCheckedMain (t : Target) (filename text : String) : Except String String := do
  match t with
  | .x86_32 _ | .x86_64 .cygwin => pure ()
  | _ => throw "checked main expects IA32 or Win64"
  let u ← frontend filename text
  let some asm := checkedMain t u.csyntax u.c2cState.atoms
    | throw "expected a supported unit with an internal int main(void)"
  return asm

theorem compileCheckedMain_spec {t : Target} {filename text asm : String}
    (h : compileCheckedMain t filename text = .ok asm) :
    ∃ u, frontend filename text = .ok u ∧
      checkedMain t u.csyntax u.c2cState.atoms = some asm ∧
      compile t filename text = .ok asm := by
  unfold compileCheckedMain at h
  split at h <;> try contradiction
  all_goals
    dsimp only [bind, Bind.bind, Except.bind, pure, Pure.pure, Except.pure] at h
    cases hu : frontend filename text with
    | error msg => rw [hu] at h; contradiction
    | ok u =>
      rw [hu] at h
      dsimp only at h
      split at h <;> try contradiction
      rename_i out hc
      obtain rfl := Except.ok.inj h
      obtain ⟨cm, _, _, hcm, he, _⟩ := checkedMain_spec hc
      refine ⟨u, rfl, hc, ?_⟩
      simp [compile, hu, Driver.FrontendHook.Translation.toCallbackOutput, hcm, he,
        bind, Bind.bind, Except.bind]

/-- A closed IA32 source invocation uses exactly the normal adapter's
    output. Its emitted entry instruction list terminates with a result
    of the resulting safe shared Csyntax program. -/
theorem source_ia32 [ExternalCalls] {sys : X86_32.System} {filename text asm : String}
    (h : compileCheckedMain (.x86_32 sys) filename text = .ok asm) :
    ∃ u, frontend filename text = .ok u ∧ compile (.x86_32 sys) filename text = .ok asm ∧
      ∀ [Cstrategy.StrategyDecisions (Csem.globalenv u.csyntax)],
      (∀ beh, ProgramBehaves (Csem.semantics u.csyntax) beh → not_wrong beh) →
      ∀ (s : X86_32.State) (ra : Int32) (tail : X86_32.Stack), s.stack = some ra :: tail →
      ∃ (cm : Cminor.program) (f : Cminor.Function) (g : X86_32.Function) (s' : X86_32.State)
        (pre post : String),
        toCminor u.csyntax u.c2cState.atoms = .ok cm ∧
        PTree.get cm.prog_main (prog_defmap cm) = some (.Gfun (.Internal f)) ∧
        ScalarLeaf.ia32 f = some g ∧
        asm = pre ++ g.text (Atoms.extern_atom u.c2cState.atoms cm.prog_main) ++ post ∧
        X86_32.runCode g.asm.fn_code s = some (ra, s') ∧ s'.stack = tail ∧
        ProgramBehaves (Csem.semantics u.csyntax) (.Terminates E0 s'.ax) := by
  obtain ⟨u, hf, hc, hout⟩ := compileCheckedMain_spec h
  refine ⟨u, hf, hout, ?_⟩
  intro decisions safe s ra tail hs
  obtain ⟨cm, f, g, s', pre, post, hcm, he, _, hg, ht, hr, _, htail, hb⟩ :=
    checked_ia32_refinement hc safe s ra tail hs
  exact ⟨cm, f, g, s', pre, post, hcm, he, hg, ht, hr, htail, hb⟩

/-- The corresponding result for a Cygwin entry, including the 64-bit PC. -/
theorem source_win64 [ExternalCalls] {filename text asm : String}
    (h : compileCheckedMain (.x86_64 .cygwin) filename text = .ok asm) :
    ∃ u, frontend filename text = .ok u ∧ compile (.x86_64 .cygwin) filename text = .ok asm ∧
      ∀ [Cstrategy.StrategyDecisions (Csem.globalenv u.csyntax)],
      (∀ beh, ProgramBehaves (Csem.semantics u.csyntax) beh → not_wrong beh) →
      ∀ (s : X86_32.State) (ra : Int64) (tail : X86_32.Stack),
        s.stack = some (I64.loword ra) :: some (I64.hiword ra) :: tail →
      ∃ (cm : Cminor.program) (f : Cminor.Function) (g : X86_64.Win64.Function)
        (r : Int32) (pre post : String),
        toCminor u.csyntax u.c2cState.atoms = .ok cm ∧
        PTree.get cm.prog_main (prog_defmap cm) = some (.Gfun (.Internal f)) ∧
        ScalarLeaf.win64 f = some g ∧
        asm = pre ++ g.text (Atoms.extern_atom u.c2cState.atoms cm.prog_main) ++ post ∧
        (∀ regs, X86_64.Win64.runCode g.asm regs s = some (ra, .Vint r, tail)) ∧
        ProgramBehaves (Csem.semantics u.csyntax) (.Terminates E0 r) := by
  obtain ⟨u, hf, hc, hout⟩ := compileCheckedMain_spec h
  refine ⟨u, hf, hout, ?_⟩
  intro decisions safe s ra tail hs
  obtain ⟨cm, f, g, s', pre, post, hcm, he, _, hg, _, ht, _, _, hr, _, hb⟩ :=
    checked_win64_refinement hc safe s ra tail hs
  exact ⟨cm, f, g, s'.ax, pre, post, hcm, he, hg, ht, hr, hb⟩

end LCC.X86.ScalarSource
