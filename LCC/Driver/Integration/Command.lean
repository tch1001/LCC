/-
  Compose the proof over the actual lcc entry point with optional source
  validation. Keep the unrestricted theorem and the checked conclusions
  on the same session and the same input and output actions.
-/
import LCC.Driver.EntryProof
import LCC.Driver.Integration.FileIO
import LCC.Driver.Integration.LoopCandidate

namespace LCC.Integration

open Cparser Pipeline

/-- A successful compiler session supplies the usual Csyntax-to-Asm
    simulation for every requested unit. If the text read in that run is
    the canonical preprocessing of a checked source, its certified listing
    went to the actual emission action. A further file check verifies
    supplied object and image bytes, independently of their producer.
    Noncanonical preprocessor transcripts have a separate cross-check. -/
def CheckedCommand [ExternalCalls] (arguments : List String) (cfg : Configuration.Config)
    (parsed : Driver.State) (plan : Driver.CompilationPlan) : Prop :=
  ∃ s : Session,
    s.state = reported parsed ∧ s.config = cfg ∧ s.frontEnd = defaultFrontEnd ∧
    s.argv = arguments ∧ (∃ a b, PlanReceipt s plan.actions a b) ∧
    ∀ name ∈ Driver.requestedUnits s.state,
      ∃ input output a b text u tr ds asm,
        compileCFile s name input output a = .ok () b ∧
        readPreprocessed input a = .ok text u ∧
        Driver.FrontendHook.run (frontend s.options) name text = .ok (tr, ds) ∧
        (translationTrace s tr).outcome = .ok asm ∧
        Smallstep.BackwardSimulation (Csem.semantics tr.csyntax) (Asm.semantics asm) ∧
        (∀ env source fuel obj exe o,
          checkCandidate s.options fuel env name source text obj exe = some o →
            o.trees.tr = tr ∧ CandidateResult s.options fuel env name source text o obj exe ∧
            ∃ v, emitAssembly output (o.assembly s.options) v = .ok () b) ∧
        (∀ env source fuel obj exe o,
          LoopSource.check s.options fuel env name source text obj exe = some o →
            o.trees.tr = tr ∧ LoopSource.Verified s.options fuel env name source text o obj exe ∧
            ∃ v, emitAssembly output (o.assembly s.options) v = .ok () b) ∧
        ∀ env source, Preprocess.run env source = some text →
          ∀ fuel o, compileUnit s.options fuel env name source = some o →
            o.trees.tr = tr ∧ SourceReturns env name source o.result ∧
            (∃ v, emitAssembly output (o.assembly s.options) v = .ok () b) ∧
            (∀ beh, ProgramBehaves (AsmexpandProof.semantics o.program) beh ↔
              ∃ n, SourceReturns env name source n ∧ beh = .Terminates E0 n) ∧
            ∀ obj exe, checkLeaf s.options fuel env name source obj exe = some o →
              Verified s.options env name source o obj exe ∧ ByteExecution o obj exe

theorem checked_command [ExternalCalls] {arguments cfg parsed plan}
    (h : CompiledCommand arguments cfg parsed plan) : CheckedCommand arguments cfg parsed plan := by
  obtain ⟨s, hs, hc, hf, ha, receipt, hall⟩ := h
  refine ⟨s, hs, hc, hf, ha, receipt, ?_⟩
  intro name hn
  obtain ⟨input, output, a, b, text, u, tr, ds, asm, _, _, _, _, hio, hr, ht, hp, sim, _⟩ :=
    hall name hn
  refine ⟨input, output, a, b, text, u, tr, ds, asm, hio, hr, ht, hp, sim, ?_, ?_, ?_⟩
  · intro env source fuel obj exe o check
    obtain ⟨result, out⟩ := candidate_emits s hf hr hio check
    have same := (Prod.mk.inj (Except.ok.inj (result.execution.1.symm.trans ht))).1
    exact ⟨same, result, out⟩
  · intro env source fuel obj exe o check
    obtain ⟨result, out⟩ := LoopSource.emits s hf hr hio check
    have same := (Prod.mk.inj (Except.ok.inj (result.input.execution.1.symm.trans ht))).1
    exact ⟨same, result, out⟩
  intro env source htext fuel o ho
  obtain ⟨_, hp', hex, he, htyped⟩ := compileUnit_iff.mp ho
  cases Option.some.inj (htext.symm.trans hp')
  have same := (Prod.mk.inj (Except.ok.inj (hex.1.symm.trans ht))).1
  have eval := (ElabProof.validate_sound he).2.trans (compileTyped_sound htyped).before
  have obs : observe env name source = some o.result := by
    simp [observe, htext, hex.2.2.1, Except.toOption, eval]
  have compiled : compile s.options fuel env name source = some o.program := by simp [compile, ho]
  refine ⟨same, .of_observe obs, compileCFile_emits s hf hr htext ho hio, compile_returns compiled, ?_⟩
  intro obj exe check
  obtain ⟨v, _, run⟩ := checkLeaf_sound check
  exact ⟨v, run⟩

/-- A zero exit from the compiled Lean entry point either issues a query
    or test, performs no compilation, interprets, or admits the composition
    above. Target admission is for the actual post-expansion argument list. -/
theorem main_checked [ExternalCalls] (argv : List String) {w t}
    (h : main argv w = .ok 0 t) :
    AuxiliarySuccess argv w t ∨
    ∃ arguments cfg initial parsed u v z,
      Responsefile.expandArgs argv w = .ok (.ok arguments) u ∧
      loadConfiguration arguments u = .ok cfg v ∧
      cfg.target? = some Target.built ∧
      (∀ spelling ∈ Configuration.search_argv "-target" (commandLine arguments).toArray,
        spelling ∈ Target.built.names) ∧
      initializeDiagnosticsColor (initialDriverState cfg) v = .ok initial z ∧
      Driver.parse (commandLine arguments) cfg initial = .ok parsed ∧
      (parsed.helpRequested = true ∨ parsed.common.versionRequest.isSome = true ∨
        (parsed.helpRequested = false ∧ parsed.common.versionRequest = none ∧
         parsed.common.diagnostics.num_errors = 0 ∧
         ∃ plan start, Driver.compilation_plan (reported parsed) = .ok plan ∧
           runPlan (reported parsed) plan cfg defaultFrontEnd arguments start = .ok 0 t ∧
           (parsed.common.flags.option_interp = true ∨ CheckedCommand arguments cfg parsed plan))) := by
  rcases main_correct argv h with query | ⟨args, cfg, ini, parsed, u, v, z,
      hargs, hcfg, valid, hinit, hp, result⟩
  · exact .inl query
  obtain ⟨target, names⟩ := (Configuration.validateRequest_iff ..).mp valid
  refine .inr ⟨args, cfg, ini, parsed, u, v, z, hargs, hcfg, target, names, hinit, hp, ?_⟩
  rcases result with help | version | ⟨hh, hv, he, plan, start, planned, run, action⟩
  · exact .inl help
  · exact .inr (.inl version)
  exact .inr (.inr ⟨hh, hv, he, plan, start, planned, run, action.imp_right checked_command⟩)

end LCC.Integration
