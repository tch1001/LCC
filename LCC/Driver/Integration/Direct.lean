/-
  Direct elaboration and local C2C conversion along the actual pipeline.
  Every C-to-C pass is still translation-validated, using its own output
  and the real diagnostic state. The individual checks imply the endpoint
  check even when enabled switches alter the intermediate syntax.
-/
import LCC.Driver.Integration.Closed
import LCC.Cparser.ElabDirect
import LCC.Driver.Integration.Emit
import LCC.Cparser.TransformDriverProof
import LCC.Cfrontend.C2CLocalCheck

namespace LCC.Integration

open Cparser Cfrontend Driver.FrontendHook Cparser.Diagnostics

variable {opts : Pipeline.Options} {name text source : String} {c : Capture}
  {env : Preprocess.Env} {n : Int32} {fuel : Nat} {q : Asm.program}

private theorem chain {p q r : C.program}
    (a : TransformProof.validate p q) (b : TransformProof.validate q r) :
    TransformProof.validate p r := by
  unfold TransformProof.validate at *
  cases ep : TransformProof.reifyProgram p <;> cases eq : TransformProof.reifyProgram q <;>
    cases er : TransformProof.reifyProgram r <;> simp_all

private theorem endpoints {t : TransformTrace} {p : C.program} (ok : t.check p) :
    TransformProof.validate p t.result.program := by
  simp only [TransformTrace.check, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨u, s⟩, k⟩, b⟩, r⟩ := ok
  exact chain (chain (chain (chain u s) k) b) r

/-- Replay the actual post-elaboration diagnostic state for each pass. -/
def passes (opts : Pipeline.Options) (name : String) (c : Capture) : Bool :=
  match Diag.run ((Elab.elab_file c.parsed).run (elabInput opts.flags name))
      (DiagState.reset { opts.diagnostics with messages := #[] }) with
  | .error _ => false
  | .ok (_, d) => checkTransforms opts.flags initialEnvironment.1 c.tr.elabState c.typed d

/-- No intermediate program or diagnostic state is supplied by the caller. -/
theorem Execution.passes_sound (e : Execution opts name text c) (hp : passes opts name c) :
    TransformProof.validate c.typed c.tr.cAst ∧
    ∃ d d' t,
      traceTransforms opts.flags initialEnvironment.1 c.tr.elabState c.typed d = .ok (t, d') ∧
      t.result = ⟨c.tr.cAst, c.tr.unblockEvents⟩ ∧ t.check c.typed ∧
      CSemantics.evalProgram c.typed = CSemantics.evalProgram t.unblocked ∧
      CSemantics.evalProgram t.unblocked = CSemantics.evalProgram t.switched ∧
      CSemantics.evalProgram t.switched = CSemantics.evalProgram t.packed ∧
      CSemantics.evalProgram t.packed = CSemantics.evalProgram t.passed ∧
      CSemantics.evalProgram t.passed = CSemantics.evalProgram c.tr.cAst := by
  obtain ⟨_, _, _, st, d, d', helab, _, _, ht, _⟩ := e
  simp only [passes, helab, checkTransforms] at hp
  split at hp
  · rename_i t dd run
    rw [← traceTransforms_erase] at ht
    change Except.map (fun r => (TransformTrace.result r.1, r.2))
        (traceTransforms opts.flags initialEnvironment.1 c.tr.elabState c.typed d) =
        .ok (⟨c.tr.cAst, c.tr.unblockEvents⟩, d') at ht
    rw [run] at ht
    have eq : t.result = ⟨c.tr.cAst, c.tr.unblockEvents⟩ := congrArg Prod.fst (Except.ok.inj ht)
    obtain ⟨hu, hs, hk, hb, hr⟩ := TransformTrace.check_sound hp
    have direct := endpoints hp
    rw [eq] at hr direct
    exact ⟨direct, d, dd, t, run, eq, hp, hu, hs, hk, hb, hr⟩
  · contradiction

theorem Execution.direct_elab (e : Execution opts name text c)
    (hs : ElabProof.DirectProgram c.parsed) :
    ElabProof.TypedProgram c.parsed c.typed ∧ ElabProof.validate c.parsed c.typed ∧
      ElabProof.evalProgram c.parsed = CSemantics.evalProgram c.typed := by
  obtain ⟨_, _, _, st, d, _, helab, _⟩ := e
  exact hs.elab_file_sound (st := elabInput opts.flags name) rfl helab

theorem Execution.local_conversion (e : Execution opts name text c)
    (mainName : opts.flags.main_function_name = "main")
    (hc : C2CProof.Direct.localProgram c.tr.cAst)
    (hv : CSemantics.evalProgram c.tr.cAst = some n) :
    C2CProof.validate c.tr.cAst c.tr.csyntax = some n := by
  obtain ⟨_, _, _, _, _, d, _, _, _, _, _, hconvert⟩ := e
  exact C2CProof.Direct.validate_local (events := c.tr.unblockEvents)
    (st := conversionInput opts.flags c.tr.elabState) (st' := c.tr.c2cState)
    (d := d) (d' := c.diagnostics) (C2CProof.Direct.localProgram_sound hc) hv
    C2CProof.Direct.Regular.empty mainName hconvert

/-- The direct conversion result includes automatic locals and assignments.
    This broader version checks elaboration against the parsed syntax. -/
theorem local_compilation [ExternalCalls]
    (prep : Preprocess.Translates env source text)
    (e : Execution opts name text c)
    (mainName : opts.flags.main_function_name = "main")
    (typed : ElabProof.validate c.parsed c.typed)
    (transforms : passes opts name c)
    (shape : C2CProof.Direct.localProgram c.tr.cAst)
    (eval : ElabProof.evalProgram c.parsed = some n)
    (backend : compileExpanded opts c.tr fuel = some q) :
    SourceReturns env name source n ∧ TypedResult c n q ∧
    Preprocess.Sufficient fun budget =>
      compileUnit opts fuel {env with fuel := budget} name source = some ⟨c, n, q⟩ := by
  have parsed : Parse.parse_preprocessed_text name text = .ok c.parsed := by
    simp only [Parse.parse_preprocessed_text, e.2.1, bind, Except.bind, e.2.2.1]
  have before := (ElabProof.validate_sound typed).2.symm.trans eval
  have ht := (e.passes_sound transforms).1
  have after := TransformProof.validate_sound ht before
  have hc := e.local_conversion mainName shape after
  have run := compileTyped_iff.mpr ⟨ht, hc, backend⟩
  obtain ⟨threshold, enough⟩ := prep.complete
  exact ⟨sourceReturns_parse_iff.mpr ⟨text, c.parsed, prep, parsed, eval⟩,
    compileTyped_sound run, threshold, fun budget hb =>
      compileUnit_iff.mpr ⟨text, enough budget hb, e, typed, run⟩⟩

/-- On the direct source grammar the real elaborator and the real C2C
    converter are proved correct without either endpoint validation as a
    premise. The C-to-C and expansion checks remain explicit. -/
theorem direct_compilation [ExternalCalls]
    (prep : Preprocess.Translates env source text)
    (e : Execution opts name text c)
    (mainName : opts.flags.main_function_name = "main")
    (src : ElabProof.DirectProgram c.parsed)
    (transforms : passes opts name c)
    (shape : C2CProof.Direct.localProgram c.tr.cAst)
    (eval : ElabProof.evalProgram c.parsed = some n)
    (backend : compileExpanded opts c.tr fuel = some q) :
    SourceReturns env name source n ∧ TypedResult c n q ∧
    Preprocess.Sufficient fun budget =>
      compileUnit opts fuel {env with fuel := budget} name source = some ⟨c, n, q⟩ :=
  local_compilation prep e mainName (e.direct_elab src).2.1 transforms shape eval backend

/-- This optional route checks each transformation on the actual
    intermediate trees. Use the syntactic elaboration theorem when
    possible, falling back to translation validation for local declarations.
    C2C is always covered by its source-side theorem. -/
def prepareByPass (opts : Pipeline.Options) (fuel : Nat) (env : Preprocess.Env)
    (name source : String) : Option Output := do
  let text ← Preprocess.run env source
  let c ← capture opts name text
  if opts.flags.main_function_name == "main" &&
      (ElabProof.direct c.parsed || ElabProof.validate c.parsed c.typed) &&
      passes opts name c && C2CProof.Direct.localProgram c.tr.cAst then
    let n ← ElabProof.evalProgram c.parsed
    let q ← compileExpanded opts c.tr fuel
    let out : Output := ⟨c, n, q⟩
    if out.leaf && PrintAsmProof.check (out.printer opts) q (out.assembly opts)
      then some out else none
  else none

variable {o : Output}

/-- The pass-specific checker implies every earlier endpoint check on
    the identical program, source and inputs. -/
theorem prepareByPass_refines (h : prepareByPass opts fuel env name source = some o) :
    prepareLeaf opts fuel env name source = some o ∧ passes opts name o.trees ∧
      C2CProof.Direct.localProgram o.trees.tr.cAst := by
  obtain ⟨text, hp, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨c, hc, h⟩ := Option.bind_eq_some_iff.mp h
  split at h <;> try contradiction
  rename_i ok
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨mainName, typed⟩, traced⟩, supported⟩ := ok
  obtain ⟨n, hn, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  split at h <;> try contradiction
  rename_i emitted
  cases h
  have e := capture_iff.mp hc
  have he := typed.elim (fun hd => (e.direct_elab (ElabProof.direct_iff.mp hd)).2.1) id
  have before := (ElabProof.validate_sound he).2.symm.trans hn
  have ht := (e.passes_sound traced).1
  have after := TransformProof.validate_sound ht before
  have hv := e.local_conversion mainName supported after
  exact ⟨prepareLeaf_iff.mpr ⟨compileUnit_iff.mpr
    ⟨text, hp, e, he, compileTyped_iff.mpr ⟨ht, hv, hq⟩⟩,
    Bool.and_eq_true_iff.mp emitted⟩, traced, supported⟩

theorem prepareByPass_sound [ExternalCalls]
    (h : prepareByPass opts fuel env name source = some o) :
    SourceReturns env name source o.result ∧
    TypedResult o.trees o.result o.program ∧
    PrintAsmProof.decode (o.printer opts) (PrintAsmProof.guide o.program) (o.assembly opts) =
      some o.program ∧
    ∀ obj exe, Binary.validate o.names o.program obj exe → ByteExecution o obj exe := by
  have leaf := (prepareByPass_refines h).1
  obtain ⟨src, decoded, _⟩ := prepareLeaf_sound leaf
  obtain ⟨hu, pattern, _⟩ := prepareLeaf_iff.mp leaf
  obtain ⟨_, _, _, _, run⟩ := compileUnit_iff.mp hu
  have typed := compileTyped_sound run
  exact ⟨src, typed, decoded, fun _ _ => o.leaf_executes typed pattern⟩

end LCC.Integration
