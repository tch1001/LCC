/-
  LCC — Lean C Compiler
  Closed scalar main behavior for the experimental IA32 and Win64 bodies.
  The source endpoint is the shared Csyntax semantics. Text is identified
  as the rendering of a particular compiled function, without assuming a
  semantics for the assembler or for host execution.
-/
import LCC.X86.ScalarSource
import LCC.X86.Win64Decode
import LCC.X86_32.Decode
import LCC.Common.Behaviors

namespace LCC.X86.ScalarSource

/-- Factor the existing strategy simulation through determinate Cminor. -/
theorem cminor_backward [ExternalCalls] {p : Csyntax.program} {atoms : Atoms.Table}
    {cm : Cminor.program} [Cstrategy.StrategyDecisions (Csem.globalenv p)]
    (h : toCminor p atoms = .ok cm) :
    Smallstep.BackwardSimulation (Csem.semantics p) (Cminor.semantics cm) := by
  have strong : Smallstep.StronglyReceptive (Cstrategy.semantics p) := by
    rcases Cstrategy.semantics_strongly_receptive p with ⟨hr, ht⟩
    exact ⟨hr, fun s t s' hs => ht s t s' hs⟩
  have det := Cminor.semantics_determinate cm
  have forward := Smallstep.factor_forward_simulation (toCminor_correct h) det.sd_traces
  have back := Smallstep.forward_to_backward_simulation _ _ forward
    (Smallstep.atomic_receptive strong) det
  have src := Smallstep.factor_backward_simulation (Cstrategy.strategy_simulation p)
    (Csem.semantics_single_events p) strong.ssr_well_behaved
  exact Smallstep.compose_backward_simulation det.sd_traces src back

theorem emit_coverage {t : Target} {atoms : Atoms.Table} {cm : Cminor.program}
    {id : Ident} {f : Cminor.Function} {asm : String}
    (h : emitScalarProgram t atoms cm = .ok asm)
    (hm : PTree.get id (prog_defmap cm) = some (.Gfun (.Internal f))) :
    ∃ txt pre post, asm = pre ++ txt ++ post ∧
      emitFunction t (Atoms.extern_atom atoms id) f = some txt := by
  unfold emitScalarProgram at h
  cases hh : emitDefs t atoms cm.prog_defs with
  | error msg => rw [hh] at h; contradiction
  | ok pieces =>
    obtain ⟨txt, ht, he⟩ := emitDefs_coverage hh (in_prog_defmap hm)
    obtain ⟨pre, post, rfl⟩ := List.append_of_mem ht
    have hne : (pre ++ txt :: post).isEmpty = false := by cases pre <;> rfl
    rw [hh] at h
    dsimp only [bind, Bind.bind, Except.bind] at h
    rw [hne] at h
    have heq : String.join (pre ++ txt :: post) = asm := Except.ok.inj h
    rw [String.join_append, String.join_cons, ← String.append_assoc] at heq
    exact ⟨txt, String.join pre, String.join post, heq.symm, he⟩

section Main

variable [ExternalCalls] {p : Csyntax.program} {atoms : Atoms.Table}
  {cm : Cminor.program} [Cstrategy.StrategyDecisions (Csem.globalenv p)]
  {f : Cminor.Function} {m : Mem} {asm : String}

private theorem source_main (hcm : toCminor p atoms = .ok cm)
    (hm : PTree.get cm.prog_main (prog_defmap cm) = some (.Gfun (.Internal f)))
    (hsig : f.fn_sig = signature_main) (hmem : Genv.init_mem cm = some m)
    {m' : Mem} {r : Int32}
    (hr : Smallstep.Plus Cminor.Step (Genv.globalenv cm)
      (.Callstate (.Internal f) [] .Kstop m) E0 (.Returnstate (.Vint r) .Kstop m')) :
    ∃ beh, ProgramBehaves (Csem.semantics p) beh ∧ behavior_improves beh (.Terminates E0 r) := by
  obtain ⟨b, hb, hf⟩ := (Genv.find_def_symbol cm).mp hm
  have hi : Cminor.InitialState cm (.Callstate (.Internal f) [] .Kstop m) :=
    .initial_state_intro b (.Internal f) m hmem hb (Genv.find_funct_ptr_iff.mpr hf) hsig
  have ht : ProgramBehaves (Cminor.semantics cm) (.Terminates E0 r) :=
    .program_runs _ _ hi (.state_terminates _ _ _ (Smallstep.plus_star Cminor.Step hr)
      (Cminor.FinalState.final_state_intro r m'))
  exact backward_simulation_behavior_improves (cminor_backward hcm) ht

/-- A checked, emitted IA32 main terminates in the word-stack model,
    restores the stack and returns an integer improving a source behavior.
    All premises refer to actual compiler results, entry lookup, source
    initialization, or the machine call frame. -/
theorem ia32_main {sys : X86_32.System} (hcm : toCminor p atoms = .ok cm)
    (he : emitScalarProgram (.x86_32 sys) atoms cm = .ok asm)
    (hm : PTree.get cm.prog_main (prog_defmap cm) = some (.Gfun (.Internal f)))
    (hsig : f.fn_sig = signature_main) (hmem : Genv.init_mem cm = some m)
    (s : X86_32.State) (ra : Int32) (tail : X86_32.Stack)
    (hs : s.stack = some ra :: tail) :
    ∃ (g : X86_32.Function) (s' : X86_32.State) (pre post : String) (beh : ProgramBehavior),
      ScalarLeaf.ia32 f = some g ∧ asm = pre ++ g.text (Atoms.extern_atom atoms cm.prog_main) ++ post ∧
      X86_32.runCode g.asm.fn_code s = some (ra, s') ∧ g.run s = some (ra, s') ∧ s'.stack = tail ∧
      ProgramBehaves (Csem.semantics p) beh ∧ behavior_improves beh (.Terminates E0 s'.ax) := by
  obtain ⟨txt, pre, post, htxt, hfunc⟩ := emit_coverage he hm
  obtain ⟨_, g, hg, rfl⟩ := emit_ia32 hfunc
  obtain ⟨v, m', s', hsteps, ht, hr, htail, hv⟩ :=
    ScalarLeaf.ia32_correct hg (Genv.globalenv cm) m .Kstop [] (by rw [hsig]; rfl)
      s ra tail hs
  rw [hsig] at ht
  change v.typ = .Tint at ht
  cases v with
  | int x =>
    change s'.ax = x at hv
    subst x
    obtain ⟨beh, hb⟩ := source_main hcm hm hsig hmem hsteps
    obtain ⟨_, _, hc⟩ := Option.bind_eq_some_iff.mp hg
    obtain ⟨_, _, _, _, henc, _⟩ := X86_32.compile_spec hc
    exact ⟨g, s', pre, post, beh, hg, htxt, (X86_32.runCode_asm henc s).trans hr, hr, htail, hb⟩
  | _ => contradiction

/-- Win64 body variant. Main takes no arguments, so no homing instructions
    are needed. The machine theorem ends before the hardware return. -/
theorem win64_main (hcm : toCminor p atoms = .ok cm)
    (he : emitScalarProgram (.x86_64 .cygwin) atoms cm = .ok asm)
    (hm : PTree.get cm.prog_main (prog_defmap cm) = some (.Gfun (.Internal f)))
    (hsig : f.fn_sig = signature_main) (hmem : Genv.init_mem cm = some m)
    (s : X86_32.State) (ra : Int64) (tail : X86_32.Stack)
    (hs : s.stack = some (I64.loword ra) :: some (I64.hiword ra) :: tail) :
    ∃ (g : X86_64.Win64.Function) (s' : X86_32.State) (pre post : String) (beh : ProgramBehavior),
      ScalarLeaf.win64 f = some g ∧ g.stores = [] ∧
      asm = pre ++ g.text (Atoms.extern_atom atoms cm.prog_main) ++ post ∧
      X86_32.exec g.body s = some s' ∧ s'.stack = s.stack ∧
      ProgramBehaves (Csem.semantics p) beh ∧ behavior_improves beh (.Terminates E0 s'.ax) := by
  obtain ⟨txt, pre, post, htxt, hfunc⟩ := emit_coverage he hm
  obtain ⟨_, g, hg, rfl⟩ := emit_win64 hfunc
  obtain ⟨m', s', hsteps, hr, htail⟩ :=
    ScalarLeaf.win64_correct hg (Genv.globalenv cm) m .Kstop [] (by rw [hsig]; rfl)
      s [] ra tail hs
  obtain ⟨e, _, hcg⟩ := Option.bind_eq_some_iff.mp hg
  obtain ⟨_, _, _, _, hgs, hhome, _⟩ := X86_64.Win64.compile_spec hcg
  change g.signature = f.fn_sig at hgs
  change X86_64.Win64.home f.fn_sig = some g.stores at hhome
  rw [hgs, hsig] at hsteps
  rw [hsig] at hhome
  have noStores : g.stores = [] := (Option.some.inj
    (show some [] = some g.stores from hhome)).symm
  obtain ⟨beh, hb⟩ := source_main hcm hm hsig hmem (r := s'.ax) hsteps
  exact ⟨g, s', pre, post, beh, hg, noStores, htxt, hr, htail, hb⟩

end Main

/-- Discharge the executable entry, signature, and memory checks for a
    standalone scalar program. Library compilation need not require main. -/
def checkedMain (t : Target) (p : Csyntax.program) (atoms : Atoms.Table) : Option String := do
  let .ok cm := toCminor p atoms | none
  let some (.Gfun (.Internal f)) := PTree.get cm.prog_main (prog_defmap cm) | none
  guard (f.fn_sig = signature_main)
  let some _ := Genv.init_mem cm | none
  let .ok asm := emitScalarProgram t atoms cm | none
  return asm

theorem checkedMain_spec {t : Target} {p : Csyntax.program} {atoms : Atoms.Table}
    {asm : String} (h : checkedMain t p atoms = some asm) :
    ∃ cm f m, toCminor p atoms = .ok cm ∧ emitScalarProgram t atoms cm = .ok asm ∧
      PTree.get cm.prog_main (prog_defmap cm) = some (.Gfun (.Internal f)) ∧
      f.fn_sig = signature_main ∧ Genv.init_mem cm = some m := by
  unfold checkedMain guard at h
  split at h <;> try contradiction
  rename_i cm hcm
  split at h <;> try contradiction
  rename_i f hf
  split at h <;> try contradiction
  rename_i hsig
  dsimp only [bind, Bind.bind, Option.bind, pure, Pure.pure] at h
  split at h <;> try contradiction
  rename_i m hm
  split at h <;> try contradiction
  rename_i a ha
  obtain rfl := Option.some.inj h
  exact ⟨cm, f, m, hcm, ha, hf, hsig, hm⟩

private theorem safe_result [ExternalCalls] {p : Csyntax.program} {b : ProgramBehavior} {r : Int32}
    (hsafe : ∀ beh, ProgramBehaves (Csem.semantics p) beh → not_wrong beh)
    (hb : ProgramBehaves (Csem.semantics p) b)
    (hi : behavior_improves b (.Terminates E0 r)) :
    ProgramBehaves (Csem.semantics p) (.Terminates E0 r) := by
  rcases hi with rfl | ⟨t, rfl, _⟩
  · exact hb
  · exact False.elim (hsafe _ hb)

theorem checked_ia32_refinement [ExternalCalls] {p : Csyntax.program} {atoms : Atoms.Table}
    [Cstrategy.StrategyDecisions (Csem.globalenv p)] {sys : X86_32.System} {asm : String}
    (h : checkedMain (.x86_32 sys) p atoms = some asm)
    (hsafe : ∀ beh, ProgramBehaves (Csem.semantics p) beh → not_wrong beh)
    (s : X86_32.State) (ra : Int32) (tail : X86_32.Stack)
    (hs : s.stack = some ra :: tail) :
    ∃ (cm : Cminor.program) (f : Cminor.Function) (g : X86_32.Function) (s' : X86_32.State)
      (pre post : String),
      toCminor p atoms = .ok cm ∧
      PTree.get cm.prog_main (prog_defmap cm) = some (.Gfun (.Internal f)) ∧
      f.fn_sig = signature_main ∧
      ScalarLeaf.ia32 f = some g ∧ asm = pre ++ g.text (Atoms.extern_atom atoms cm.prog_main) ++ post ∧
      X86_32.runCode g.asm.fn_code s = some (ra, s') ∧ g.run s = some (ra, s') ∧ s'.stack = tail ∧
      ProgramBehaves (Csem.semantics p) (.Terminates E0 s'.ax) := by
  obtain ⟨cm, f, m, hcm, he, hf, ht, hm⟩ := checkedMain_spec h
  obtain ⟨g, s', pre, post, _, hg, htxt, hcode, hr, htail, hb, hi⟩ :=
    ia32_main hcm he hf ht hm s ra tail hs
  exact ⟨cm, f, g, s', pre, post, hcm, hf, ht, hg, htxt, hcode, hr, htail, safe_result hsafe hb hi⟩

theorem checked_win64_refinement [ExternalCalls] {p : Csyntax.program} {atoms : Atoms.Table}
    [Cstrategy.StrategyDecisions (Csem.globalenv p)] {asm : String}
    (h : checkedMain (.x86_64 .cygwin) p atoms = some asm)
    (hsafe : ∀ beh, ProgramBehaves (Csem.semantics p) beh → not_wrong beh)
    (s : X86_32.State) (ra : Int64) (tail : X86_32.Stack)
    (hs : s.stack = some (I64.loword ra) :: some (I64.hiword ra) :: tail) :
    ∃ (cm : Cminor.program) (f : Cminor.Function) (g : X86_64.Win64.Function) (s' : X86_32.State)
      (pre post : String),
      toCminor p atoms = .ok cm ∧
      PTree.get cm.prog_main (prog_defmap cm) = some (.Gfun (.Internal f)) ∧
      f.fn_sig = signature_main ∧
      ScalarLeaf.win64 f = some g ∧ g.stores = [] ∧
      asm = pre ++ g.text (Atoms.extern_atom atoms cm.prog_main) ++ post ∧
      X86_32.exec g.body s = some s' ∧ s'.stack = s.stack ∧
      (∀ regs, X86_64.Win64.runCode g.asm regs s = some (ra, .Vint s'.ax, tail)) ∧
      (∀ regs, g.run regs s = some (ra, .Vint s'.ax, tail)) ∧
      ProgramBehaves (Csem.semantics p) (.Terminates E0 s'.ax) := by
  obtain ⟨cm, f, m, hcm, he, hf, ht, hm⟩ := checkedMain_spec h
  obtain ⟨g, s', pre, post, _, hg, hstores, htxt, hr, htail, hb, hi⟩ :=
    win64_main hcm he hf ht hm s ra tail hs
  have run : ∀ regs, g.run regs s = some (ra, .Vint s'.ax, tail) := by
    obtain ⟨e, _, hc⟩ := Option.bind_eq_some_iff.mp hg
    obtain ⟨_, _, _, _, hsig, _⟩ := X86_64.Win64.compile_spec hc
    change g.signature = f.fn_sig at hsig
    intro regs
    unfold X86_64.Win64.Function.run
    rw [hstores, X86_64.Win64.prologue]
    change (X86_32.exec g.body s).bind _ = _
    rw [hr, hsig, ht]
    simp [htail, hs, I64.ofwords_recompose]
    <;> rfl
  exact ⟨cm, f, g, s', pre, post, hcm, hf, ht, hg, hstores, htxt, hr, htail,
    fun regs => (X86_64.Win64.runCode_asm hg regs s).trans (run regs),
    run, safe_result hsafe hb hi⟩

end LCC.X86.ScalarSource
