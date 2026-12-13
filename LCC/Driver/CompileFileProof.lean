/-
  The file compiler from a successful IO read to its successful call to
  emitAssembly. External operations are observed via their actual normal
  returns, without inventing a semantics for the host filesystem.
-/
import LCC.Driver.PipelineIOProof

namespace LCC.Driver

/-- Invert a normal return, keeping the intermediate IO state. -/
theorem io_bind_ok {m : IO α} {k : α → IO β} {w t : Void IO.RealWorld} {b : β}
    (h : (m >>= k) w = .ok b t) :
    ∃ a u, m w = .ok a u ∧ k a u = .ok b t := by
  change EST.bind m k w = _ at h
  unfold EST.bind at h
  cases he : m w with
  | error e u => rw [he] at h; contradiction
  | ok a u =>
    rw [he] at h
    exact ⟨a, u, rfl, h⟩

/-- Recover either a normal IO return or both the exception and its handler. -/
theorem io_catch_ok {m : IO α} {k : IO.Error → IO α}
    {w t : Void IO.RealWorld} {a : α} (h : tryCatch m k w = .ok a t) :
    m w = .ok a t ∨ ∃ e u, m w = .error e u ∧ k e u = .ok a t := by
  change EST.tryCatch m k w = _ at h
  unfold EST.tryCatch at h
  cases hr : m w with
  | ok v u =>
    rw [hr] at h
    exact .inl h
  | error e u =>
    rw [hr] at h
    exact .inr ⟨e, u, rfl, h⟩

end LCC.Driver

namespace LCC.Pipeline

open Driver (Returns Yields io_bind_ok)
open Driver.FrontendHook (Translation)

private theorem runCatch (m : Timing.TimingM α) (k : IO.Error → Timing.TimingM α)
    (timers : IO.Ref Timing.TimingState) :
    (tryCatch m k).run timers = tryCatch (m.run timers) (fun e => (k e).run timers) := rfl

/-- `Timing.timeIO` can lose a return by throwing, but cannot introduce
    a value or convert an exception into a successful return. -/
theorem timeIO_returns (flags : Clflags) (name : String) (timers : IO.Ref Timing.TimingState)
    (f : α → IO β) (x : α) {p : β → Prop} (h : Returns (f x) p) :
    Returns ((Timing.timeIO flags name f x).run timers) p := by
  unfold Timing.timeIO Timing.timeM
  split
  · exact h
  · rw [ReaderT.run_bind]
    refine Returns.after ?_
    intro start
    rw [runCatch]
    refine Returns.recover ?_ ?_
    · simp only [ReaderT.run_bind, ReaderT.run_pure]
      refine Returns.bind h ?_
      intro result hr
      refine Returns.after ?_
      intro _
      refine Returns.after ?_
      intro _
      exact Returns.pure hr
    · intro e
      simp only [ReaderT.run_bind]
      refine Returns.after ?_
      intro _
      refine Returns.after ?_
      intro _
      exact Returns.fails e

/-- Even with diagnostics, dumps and the front-end failure sentinel, the
    default IO adapter returns only the exact value of the pure translator. -/
theorem parse_c_file_result (opts : Options) (name text : String) :
    Returns (parse_c_file opts name text) (fun tr =>
      ∃ ds, Driver.FrontendHook.run
        { flags := opts.flags, diagnostics := opts.diagnostics } name text = .ok (tr, ds)) := by
  unfold parse_c_file
  refine Returns.after ?_
  intro _
  refine Returns.after ?_
  intro _
  split
  · exact Returns.fails _
  next _ tr ds h =>
    refine Returns.after ?_
    intro _
    refine Returns.pure ?_
    exact ⟨ds, h⟩

/-- A successful file compilation witnesses the actual source read, full
    frontend translation, typed trace with all compiler oracles selected,
    successful dump receipt, checked core simulation, actual expansion and
    renderer inputs, and a normal return of the final assembly write. No
    premise about the source string, flags or instrumented allocator is
    required. The assumption on the frontend selects the one used by LCCMain. -/
theorem compileCFile_correct [ExternalCalls] (s : Session)
    (hfront : s.frontEnd = defaultFrontEnd) (name input output : String)
    {w t : Void IO.RealWorld} (h : compileCFile s name input output w = .ok () t) :
    ∃ text u tr ds asm cwd sources assembly v,
      readPreprocessed input w = .ok text u ∧
      Driver.FrontendHook.run { flags := s.options.flags, diagnostics := s.options.diagnostics }
        name text = .ok (tr, ds) ∧
      (∃ before during after dumps,
        compileTranslation s name tr before = .ok (translationTrace s tr) during ∧
        CompilerTraceIO.writeRun (compilerTraceConfig s.options name tr.c2cState.atoms
          tr.c2cState.decl_atom) (translationTrace s tr) during =
            .ok ⟨.ok dumps, .ok asm⟩ after) ∧
      (translationTrace s tr).outcome = .ok asm ∧
      Smallstep.BackwardSimulation (Csem.semantics tr.csyntax) (Asm.semantics asm) ∧
      Rendered tr.c2cState s.options cwd sources asm assembly ∧
      emitAssembly output assembly v = .ok () t := by
  unfold compileCFile at h
  obtain ⟨text, u, hread, h₁⟩ := io_bind_ok h
  obtain ⟨tr, u₁, hparse, h₂⟩ := io_bind_ok h₁
  rw [hfront] at hparse
  obtain ⟨ds, hrun⟩ := timeIO_returns s.flags "C frontend" s.timers
    (fun _ : Unit => parse_c_file s.options name text) ()
    (parse_c_file_result s.options name text) _ _ _ hparse
  obtain ⟨trace, u₂, htrace, h₃⟩ := io_bind_ok h₂
  have heq := compileTranslation_result s name tr _ _ _ htrace
  subst trace
  obtain ⟨receipt, u₃, hwrite, h₄⟩ := io_bind_ok h₃
  have herase : receipt.compiler = (translationTrace s tr).outcome :=
    writeRun_preserves IO.FS.writeFile _ _ _ _ _ hwrite
  cases hreceipt : receipt.dumps with
  | error e =>
    simp only [hreceipt] at h₄
    obtain ⟨_, _, _, herr⟩ := io_bind_ok h₄
    contradiction
  | ok dumps =>
    simp only [hreceipt] at h₄
    obtain ⟨dir, _, _, h₅⟩ := io_bind_ok h₄
    obtain ⟨sources, _, _, h₆⟩ := io_bind_ok h₅
    obtain ⟨rendered, v, htime, h₇⟩ := io_bind_ok h₆
    have heq' := timeIO_returns s.flags "Assembly emission" s.timers
      (fun _ : Unit => IO.lazyPure fun _ =>
        finish_translation receipt.compiler tr.c2cState s.options dir.toString sources) ()
      (Yields.pure _) _ _ _ htime
    cases rendered with
    | error message =>
      obtain ⟨_, _, _, herr⟩ := io_bind_ok h₇
      contradiction
    | ok assembly =>
      obtain ⟨asm, hasm, hrender⟩ :=
        finish_translation_ok receipt.compiler tr.c2cState s.options dir.toString sources heq'.symm
      have hok := herase.symm.trans hasm
      have hreceipt' : receipt = ⟨.ok dumps, .ok asm⟩ := by
        change CompilerTraceIO.RunResult.mk receipt.dumps receipt.compiler = _
        rw [hreceipt, hasm]
      rw [hreceipt'] at hwrite
      exact ⟨text, u, tr, ds, asm, dir.toString, sources, assembly, v,
        hread, hrun, ⟨u₁, u₂, u₃, dumps, htrace, hwrite⟩, hok, compile_csyntaxTrace_correct tr.csyntax tr.c2cState.atoms
          s.options tr.c2cState.decl_atom (allocatorOptions tr) hok, hrender, h₇⟩

/-- Non-debug mode gives the precise input program for validators of the
    x86 expander, Linux text printer and external object files. -/
theorem compileCFile_plain [ExternalCalls] (s : Session)
    (hfront : s.frontEnd = defaultFrontEnd) (hg : s.options.flags.option_g = false)
    (name input output : String)
    {w t : Void IO.RealWorld} (h : compileCFile s name input output w = .ok () t) :
    ∃ text u tr ds asm expanded assembly v,
      readPreprocessed input w = .ok text u ∧
      Driver.FrontendHook.run { flags := s.options.flags, diagnostics := s.options.diagnostics }
        name text = .ok (tr, ds) ∧
      (translationTrace s tr).outcome = .ok asm ∧
      Smallstep.BackwardSimulation (Csem.semantics tr.csyntax) (Asm.semantics asm) ∧
      @Asmexpand.expand_program (Clflags.compilerOptions s.options.flags)
        (Atoms.Table.toOracle tr.c2cState.atoms) {} asm = .ok expanded ∧
      PrintAsm.renderProgram (printerConfig (withExpanderAtoms tr.c2cState.atoms)
        s.options tr.c2cState.decl_atom) expanded = assembly ∧
      emitAssembly output assembly v = .ok () t := by
  obtain ⟨text, u, tr, ds, asm, _, _, assembly, v, hread, hrun, _, hok, hsim,
    hrender, hemit⟩ := compileCFile_correct s hfront name input output h
  cases hrender with
  | plain _ expanded hexpand hprint =>
    exact ⟨text, u, tr, ds, asm, expanded, assembly, v, hread, hrun, hok, hsim,
      hexpand, hprint, hemit⟩
  | debug enabled _ _ _ => simp [hg] at enabled

end LCC.Pipeline
