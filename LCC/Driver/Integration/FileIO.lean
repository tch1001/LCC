/-
  Relate normal returns of the unmodified file compiler to an accepted
  checked run on the same text. This observes IO actions, without assigning
  a filesystem semantics to arbitrary runtime primitives.
-/
import LCC.Driver.CompileFileProof
import LCC.Driver.Integration.Execution

namespace LCC.Integration

open Pipeline Cparser

/-- The file driver renders the checked output whenever the frontend
    and checked expansion belong to the very input text it read. -/
theorem compileCFile_expanded [ExternalCalls] (s : Session)
    (hfront : s.frontEnd = defaultFrontEnd) {name input output text : String}
    {fuel : Nat} {o : Output} {w u t : Void IO.RealWorld}
    (hread : readPreprocessed input w = .ok text u)
    (hex : Execution s.options name text o.trees)
    (ht : compileExpanded s.options o.trees.tr fuel = some o.program)
    (hio : compileCFile s name input output w = .ok () t) :
    ∃ v, emitAssembly output (o.assembly s.options) v = .ok () t := by
  obtain ⟨hg, asm, htrace, he, _⟩ :=
    compileExpanded_iff.mp ht
  obtain ⟨_, _, tr, _, p, _, _, v, hr, hrun, hp, _, he', rfl, hv⟩ :=
    compileCFile_plain s hfront hg name input output hio
  rw [hread] at hr
  cases hr
  change Driver.FrontendHook.run (frontend s.options) name text = _ at hrun
  rw [hex.1] at hrun
  cases hrun
  change traceResult s.options o.trees.tr = .ok p at hp
  rw [htrace] at hp
  cases hp
  unfold expand at he
  rw [he] at he'
  cases he'
  exact ⟨v, hv⟩

/-- The file driver renders the checked output whenever the frontend
    and typed compilation belong to the very input text it read. -/
theorem compileCFile_execution [ExternalCalls] (s : Session)
    (hfront : s.frontEnd = defaultFrontEnd) {name input output text : String}
    {fuel : Nat} {o : Output} {w u t : Void IO.RealWorld}
    (hread : readPreprocessed input w = .ok text u)
    (hex : Execution s.options name text o.trees)
    (ht : compileTyped s.options o.trees fuel = some (o.result, o.program))
    (hio : compileCFile s name input output w = .ok () t) :
    ∃ v, emitAssembly output (o.assembly s.options) v = .ok () t :=
  compileCFile_expanded s hfront hread hex (compileTyped_iff.mp ht).2.2 hio

/-- For the canonical preprocessor output the actual file driver sends
    exactly the certified listing to its emission action, also in profiled
    and traced modes. A successful checked run rules out debug mode. -/
theorem compileCFile_emits [ExternalCalls] (s : Session)
    (hfront : s.frontEnd = defaultFrontEnd) {name input output source text : String}
    {env : Preprocess.Env} {fuel : Nat} {o : Output}
    {w u t : Void IO.RealWorld}
    (hread : readPreprocessed input w = .ok text u)
    (hpre : Preprocess.run env source = some text)
    (hc : compileUnit s.options fuel env name source = some o)
    (hio : compileCFile s name input output w = .ok () t) :
    ∃ v, emitAssembly output (o.assembly s.options) v = .ok () t := by
  obtain ⟨_, hp, hex, _, ht⟩ := compileUnit_iff.mp hc
  cases Option.some.inj (hpre.symm.trans hp)
  exact compileCFile_execution s hfront hread hex ht hio

/-- All checks refer to the same source, assembly, object and executable.
    Hardware, loader behavior and system calls are outside this model. -/
theorem compileCFile_leaf [ExternalCalls] (s : Session)
    (hfront : s.frontEnd = defaultFrontEnd) {name input output source text : String}
    {env : Preprocess.Env} {fuel : Nat} {o : Output} {obj exe : ByteArray}
    {w u t : Void IO.RealWorld}
    (hread : readPreprocessed input w = .ok text u)
    (hpre : Preprocess.run env source = some text)
    (hcheck : checkLeaf s.options fuel env name source obj exe = some o)
    (hio : compileCFile s name input output w = .ok () t) :
    Verified s.options env name source o obj exe ∧
    (∃ v, emitAssembly output (o.assembly s.options) v = .ok () t) ∧
    PrintAsmProof.decode (o.printer s.options) (PrintAsmProof.guide o.program)
      (o.assembly s.options) = some o.program ∧
    ByteExecution o obj exe := by
  have ⟨hv, ht⟩ := checkLeaf_sound hcheck
  obtain ⟨_, hf, hx⟩ := Option.bind_eq_some_iff.mp hcheck
  split at hx <;> try contradiction
  cases hx
  exact ⟨hv, compileCFile_emits s hfront hread hpre (checkFiles_iff.mp hf).1 hio, ht⟩

end LCC.Integration
