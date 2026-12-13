/-
  Check an actual, possibly noncanonical, preprocessor transcript. Token
  spelling agreement does not imply that two frontend runs are identical.
  Check both source trees against the real candidate's elaborated program.
-/
import LCC.Cparser.Preprocess.ValidateProof
import LCC.Cparser.Preprocess.Boundary
import LCC.Driver.Integration.Language
import LCC.Driver.Integration.FileIO

namespace LCC.Integration

open Cparser

/-- Compile the supplied raw candidate, retaining its line markers and
    positions. The canonical source contributes an independent typing check. -/
def checkCandidate (opts : Pipeline.Options) (fuel : Nat) (env : Preprocess.Env)
    (name source candidate : String) (obj exe : ByteArray) : Option Output := do
  let text ← Preprocess.validate env source candidate
  let ast ← (Parse.parse_string name text).toOption
  let c ← capture opts name candidate
  if ElabProof.validate ast c.typed && ElabProof.validate c.parsed c.typed then
    let (n, q) ← compileTyped opts c fuel
    let o : Output := ⟨c, n, q⟩
    if o.leaf && PrintAsmProof.check (o.printer opts) q (o.assembly opts) &&
        Binary.validate o.names q obj exe then some o else none
  else none

/-- The same typed tree witnesses both typing judgments. In particular
    no equality between marker-sensitive Cabs trees is assumed. -/
structure CandidateResult [ExternalCalls] (opts : Pipeline.Options) (fuel : Nat)
    (env : Preprocess.Env) (name source candidate : String)
    (o : Output) (obj exe : ByteArray) : Prop where
  validated : ∃ text ast, Preprocess.Validated env source candidate text ∧
    Parse.parse_preprocessed_text name text = .ok ast ∧ ElabProof.TypedProgram ast o.trees.typed
  execution : Execution opts name candidate o.trees
  typing : ElabProof.TypedProgram o.trees.parsed o.trees.typed
  actual : ElabProof.evalProgram o.trees.parsed = some o.result
  sourceReturn : SourceReturns env name source o.result
  compiled : compileTyped opts o.trees fuel = some (o.result, o.program)
  behaviors : TypedResult o.trees o.result o.program
  simulation : Smallstep.BackwardSimulation (Csem.semantics o.trees.tr.csyntax)
    (AsmexpandProof.semantics o.program)
  listing : PrintAsmProof.decode (o.printer opts) (PrintAsmProof.guide o.program)
    (o.assembly opts) = some o.program
  files : Binary.Valid o.names o.program obj exe
  bytes : ByteExecution o obj exe

variable {opts : Pipeline.Options} {fuel : Nat} {env : Preprocess.Env}
  {name source candidate : String} {o : Output} {obj exe : ByteArray}

/-- The file parser's phase check never rejects the canonical text of
    a preprocessing derivation. Thus the actual public text entry has
    exactly the same terminating observations as the grammar relation. -/
theorem sourceReturns_parse_iff {n : Int32} :
    SourceReturns env name source n ↔ ∃ text ast, Preprocess.Translates env source text ∧
      Parse.parse_preprocessed_text name text = .ok ast ∧ ElabProof.evalProgram ast = some n := by
  rw [sourceReturns_iff]
  constructor
  · rintro ⟨budget, h⟩
    obtain ⟨text, hp, hs⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ast, ha, he⟩ := Option.bind_eq_some_iff.mp hs
    have translated : Preprocess.Translates env source text :=
      Preprocess.run_sound (env := {env with fuel := budget}) hp
    have parsed : Parse.parse_string name text = .ok ast := by
      cases hr : Parse.parse_string name text <;> simp [hr, Except.toOption] at ha
      rw [ha]
    exact ⟨text, ast, translated, (Parse.parse_preprocessed_text_iff ..).mpr
      ⟨translated.no_splices, Parse.parse_string_sound parsed⟩, he⟩
  · rintro ⟨text, ast, hp, ha, he⟩
    obtain ⟨budget, hrun⟩ := Preprocess.translates_iff.mp hp
    have parsed := (Parse.parse_string_iff ..).mpr (Parse.parse_preprocessed_text_sound ha).2
    exact ⟨budget, by simp [observe, hrun, parsed, Except.toOption, he]⟩

theorem checkCandidate_sound [ExternalCalls]
    (h : checkCandidate opts fuel env name source candidate obj exe = some o) :
    CandidateResult opts fuel env name source candidate o obj exe := by
  obtain ⟨text, hp, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨ast, ha, h⟩ := Option.bind_eq_some_iff.mp h
  have parsed : Parse.parse_string name text = .ok ast := by
    cases hr : Parse.parse_string name text <;> simp [hr, Except.toOption] at ha
    rw [ha]
  obtain ⟨c, hc, h⟩ := Option.bind_eq_some_iff.mp h
  split at h <;> try contradiction
  rename_i ok
  obtain ⟨canonical, candidateOk⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨⟨n, q⟩, ht, h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  split at h <;> try contradiction
  rename_i passed
  cases h
  obtain ⟨lp, files⟩ := Bool.and_eq_true_iff.mp passed
  obtain ⟨leaf, printer⟩ := Bool.and_eq_true_iff.mp lp
  obtain ⟨typed, eq⟩ := ElabProof.validate_sound canonical
  obtain ⟨candidateTyped, actual⟩ := ElabProof.validate_sound candidateOk
  have result := compileTyped_sound ht
  have sourceEval := eq.trans result.before
  have observed : observe env name source = some n := by
    simp [observe, Preprocess.validate_run hp, parsed, Except.toOption, sourceEval]
  have validated := Preprocess.validate_sound hp
  have checked := (Parse.parse_preprocessed_text_iff ..).mpr
    ⟨validated.translates.no_splices, Parse.parse_string_sound parsed⟩
  refine ⟨⟨text, ast, validated, checked, typed⟩,
    capture_iff.mp hc, candidateTyped, actual.trans result.before,
    .of_observe observed, ht, result, compileExpanded_correct (compileTyped_iff.mp ht).2.2,
    PrintAsmProof.check_sound printer, Binary.validate_sound files, ?_⟩
  exact Output.leaf_executes ⟨c, n, q⟩ result leaf files

/-- The intermediate Asm program has the very same unique behavior.
    This uses the expansion proof for the two actual compiler outputs. -/
theorem CandidateResult.pre_expansion [ExternalCalls]
    (v : CandidateResult opts fuel env name source candidate o obj exe) :
    ∃ p, traceResult opts o.trees.tr = .ok p ∧ expand opts o.trees.tr p = .ok o.program ∧
      ∀ b, ProgramBehaves (Asm.semantics p) b ↔
        ∃ n, SourceReturns env name source n ∧ b = .Terminates E0 n := by
  obtain ⟨_, p, hp, he, hcheck⟩ :=
    compileExpanded_iff.mp (compileTyped_iff.mp v.compiled).2.2
  refine ⟨p, hp, he, fun b => ?_⟩
  rw [AsmexpandProof.behaviors_eq (tp := o.program) (.inl ⟨fuel, hcheck⟩),
    v.behaviors.expanded]
  constructor
  · intro hb
    exact ⟨_, v.sourceReturn, hb⟩
  · rintro ⟨n, hn, hb⟩
    rwa [v.sourceReturn.unique hn]

/-- A source witness and a file-backed memory exist for any 64-bit
    return address, without assuming that the compiler process ran. -/
theorem checkCandidate_runs [ExternalCalls]
    (h : checkCandidate opts fuel env name source candidate obj exe = some o)
    (ra : Nat) (hra : ra < 2^64) :
    ∃ n s sp m, SourceReturns env name source n ∧
      Binary.Located ⟨o.names, o.program, obj, exe⟩ o.program.prog_main s ∧
      sp % 16 = 8 ∧ Binary.Machine.Entry exe s.exe 0 sp ra m ∧
      ∀ a, Binary.Machine.run 6 ⟨s.exe.addr, sp, a, m⟩ =
        some ⟨ra, sp + 8, n.toNat, Binary.Machine.store m (sp - 8) (sp + 8)⟩ := by
  have v := checkCandidate_sound h
  obtain ⟨s, sp, m, run⟩ := v.bytes.runs ra hra
  exact ⟨o.result, s, sp, m, v.sourceReturn, run⟩

/-- The hypothesis uses exactly the text read by the actual file compiler.
    It need not be the canonical output of freestanding preprocessing. -/
theorem candidate_emits [ExternalCalls] (s : Pipeline.Session)
    (hf : s.frontEnd = Pipeline.defaultFrontEnd) {input output : String}
    {a u b : Void IO.RealWorld}
    (hr : Pipeline.readPreprocessed input a = .ok candidate u)
    (hio : Pipeline.compileCFile s name input output a = .ok () b)
    (h : checkCandidate s.options fuel env name source candidate obj exe = some o) :
    CandidateResult s.options fuel env name source candidate o obj exe ∧
      ∃ v, Pipeline.emitAssembly output (o.assembly s.options) v = .ok () b := by
  have result := checkCandidate_sound h
  exact ⟨result, compileCFile_execution s hf hr result.execution result.compiled hio⟩

end LCC.Integration
