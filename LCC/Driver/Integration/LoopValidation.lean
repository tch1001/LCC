/-
  Transfer a single canonical Cabs evaluation across the real Elab and
  C-to-C outputs, through direct C2C conversion and checked expansion.
  The transformed program does not supply the expected result.
-/
import LCC.Driver.Integration.LoopInput
import LCC.Cparser.ElabLoopProof
import LCC.Cparser.TransformLoopDriverProof

namespace LCC.Integration.LoopSource

open Cparser Driver.FrontendHook Cparser.Diagnostics

/-- Replay Elab to recover the actual diagnostics entering transformation.
    Check the five real intermediates against the pre-hoist typed program. -/
def passes (opts : Pipeline.Options) (name : String) (c : Capture) : Bool :=
  match Diag.run ((Elab.elab_file c.parsed).run (elabInput opts.flags name))
      (DiagState.reset { opts.diagnostics with messages := #[] }) with
  | .error _ => false
  | .ok (_, d) => checkLoopTransforms opts.flags initialEnvironment.1 c.tr.elabState c.typed d

variable {opts : Pipeline.Options} {fuel : Nat} {env : Preprocess.Env}
  {name source candidate : String} {c : Capture} {r : Int32}

/-- The captured program and diagnostics identify the exact trace, even
    when location information differs between the two input texts. -/
def Stages (opts : Pipeline.Options) (name : String) (c : Capture) (r : Int32) : Prop :=
  ∃ st d d' t,
    Diag.run ((Elab.elab_file c.parsed).run (elabInput opts.flags name))
      (DiagState.reset { opts.diagnostics with messages := #[] }) = .ok ((c.typed, st), d) ∧
    traceTransforms opts.flags initialEnvironment.1 c.tr.elabState c.typed d = .ok (t, d') ∧
    t.result = ⟨c.tr.cAst, c.tr.unblockEvents⟩ ∧ t.checkLoops c.typed ∧
    ∀ q ∈ [t.unblocked, t.switched, t.packed, t.passed, c.tr.cAst],
      ∃ k, ∀ n ≥ k, CSemantics.Loops.runProgram n q = some r

theorem Stages.transformed (h : Stages opts name c r) :
    CSemantics.Loops.Returns c.tr.cAst r := by
  obtain ⟨_, _, _, _, _, _, _, _, all⟩ := h
  obtain ⟨n, hn⟩ := all c.tr.cAst (by simp)
  exact ⟨n, hn n (Nat.le_refl _)⟩

theorem Input.typed (i : Input opts fuel env name source candidate c r) :
    CSemantics.TypedLoops.runProgram fuel c.typed = some r := by
  obtain ⟨_, _, _, _, ok, observed⟩ := i.canonical
  exact ElabProof.Loops.validate_run ok observed

theorem Input.parsed (i : Input opts fuel env name source candidate c r) :
    ElabProof.Loops.evalProgram fuel c.parsed = some r :=
  ((ElabProof.Loops.validate_sound i.actual).2 _).trans i.typed

theorem Input.stages (i : Input opts fuel env name source candidate c r)
    (checked : passes opts name c) : Stages opts name c r := by
  obtain ⟨_, _, _, st, d, d', helab, _, _, ht, _⟩ := i.execution
  simp only [passes, helab, checkLoopTransforms] at checked
  split at checked
  · rename_i t dd run
    rw [← traceTransforms_erase] at ht
    change Except.map (fun r => (TransformTrace.result r.1, r.2))
        (traceTransforms opts.flags initialEnvironment.1 c.tr.elabState c.typed d) =
        .ok (⟨c.tr.cAst, c.tr.unblockEvents⟩, d') at ht
    rw [run] at ht
    have eq : t.result = ⟨c.tr.cAst, c.tr.unblockEvents⟩ := congrArg Prod.fst (Except.ok.inj ht)
    have all := TransformTrace.checkLoops_sound checked i.typed
    rw [eq] at all
    exact ⟨st, d, dd, t, helab, run, eq, checked, all⟩
  · contradiction

/-- Result supplied by the source observer, with the expanded program
    produced by the actual compiler and a strict assembly readback check. -/
def prepare (opts : Pipeline.Options) (fuel : Nat) (env : Preprocess.Env)
    (name source candidate : String) : Option Output := do
  let (c, r) ← read opts fuel env name source candidate
  if passes opts name c then
    let q ← compileExpanded opts c.tr fuel
    let o : Output := ⟨c, r, q⟩
    if PrintAsmProof.check (o.printer opts) q (o.assembly opts) then some o else none
  else none

structure Prepared [ExternalCalls] (opts : Pipeline.Options) (fuel : Nat)
    (env : Preprocess.Env) (name source candidate : String) (o : Output) : Prop where
  input : Input opts fuel env name source candidate o.trees o.result
  stages : Stages opts name o.trees o.result
  compiled : compileExpanded opts o.trees.tr fuel = some o.program
  behavior : ∃ n, LoopResult opts o.trees n fuel o.result o.program
  listing : PrintAsmProof.decode (o.printer opts) (PrintAsmProof.guide o.program)
    (o.assembly opts) = some o.program

variable {o : Output}

theorem prepare_iff :
    prepare opts fuel env name source candidate = some o ↔
      read opts fuel env name source candidate = some (o.trees, o.result) ∧
      passes opts name o.trees ∧ compileExpanded opts o.trees.tr fuel = some o.program ∧
      PrintAsmProof.check (o.printer opts) o.program (o.assembly opts) := by
  constructor
  · intro h
    obtain ⟨⟨cap, n⟩, hr, h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    split at h <;> try contradiction
    obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.mp h
    split at h <;> try contradiction
    cases h
    exact ⟨hr, by assumption, hq, by assumption⟩
  · rintro ⟨hr, hp, hq, hl⟩
    simp [prepare, hr, hp, hq, hl]

theorem prepare_sound [ExternalCalls]
    (ok : prepare opts fuel env name source candidate = some o) :
    Prepared opts fuel env name source candidate o := by
  obtain ⟨hr, hp, hq, hl⟩ := prepare_iff.mp ok
  have i := read_sound hr
  have stages := i.stages hp
  obtain ⟨n, run⟩ := stages.transformed
  exact ⟨i, stages, hq, ⟨n, compileLoops_sound i.execution
    (compileLoops_iff.mpr ⟨i.main, i.supported, run, hq⟩)⟩, PrintAsmProof.check_sound hl⟩

/-- Exact behavior of the expanded program, including existence. -/
theorem Prepared.expanded [ExternalCalls]
    (h : Prepared opts fuel env name source candidate o) (b : ProgramBehavior) :
    ProgramBehaves (AsmexpandProof.semantics o.program) b ↔ b = .Terminates E0 o.result := by
  obtain ⟨_, behavior⟩ := h.behavior
  exact behavior.expanded b

theorem Prepared.returns [ExternalCalls]
    (h : Prepared opts fuel env name source candidate o) (b : ProgramBehavior) :
    ProgramBehaves (AsmexpandProof.semantics o.program) b ↔
      ∃ r, Returns env name source r ∧ b = .Terminates E0 r := by
  rw [h.expanded]
  constructor
  · exact fun eq => ⟨_, h.input.sourceReturn, eq⟩
  · rintro ⟨r, hr, eq⟩
    rwa [h.input.sourceReturn.unique hr]

end LCC.Integration.LoopSource
