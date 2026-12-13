/-
  On the transformed closed grammar the real converter with the driver's
  builtins is known to pass validation. This covers a strict subset of
  the compiler accepted by the executable checker.
-/
import LCC.Driver.Integration.Candidate
import LCC.Cparser.ElabComplete
import LCC.Cfrontend.C2CClosed

namespace LCC.Integration

open Cparser Cfrontend Driver.FrontendHook

variable {opts : Pipeline.Options} {name text source : String} {c : Capture}
  {env : Preprocess.Env} {n : Int32} {fuel : Nat} {q : Asm.program}

/-- The converter on these supported source shapes validates after a
    successful frontend run, including builtins and debug events. -/
theorem Execution.closed_conversion
    (e : Execution opts name text c)
    (mainName : opts.flags.main_function_name = "main")
    (hc : C2CProof.Direct.closedProgram c.tr.cAst)
    (hv : CSemantics.evalProgram c.tr.cAst = some n) :
    C2CProof.validate c.tr.cAst c.tr.csyntax = some n := by
  obtain ⟨_, _, _, _, _, d, _, _, _, _, _, hconvert⟩ := e
  exact C2CProof.Direct.validate_closed (events := c.tr.unblockEvents)
    (st := conversionInput opts.flags c.tr.elabState) (st' := c.tr.c2cState)
    (d := d) (d' := c.diagnostics) hc hv mainName hconvert

/-- Completeness relative to a successful driver prefix, declarative
    typing, transformed syntax and an independently accepted expansion.
    Both the source and transformed-evaluation results are derived.
    The remaining transform validator is an explicit premise. -/
theorem closed_compilation
    (prep : Preprocess.Translates env source text)
    (src : SourceReturns env name source n)
    (e : Execution opts name text c)
    (mainName : opts.flags.main_function_name = "main")
    (typing : ElabProof.TypedProgram c.parsed c.typed)
    (transforms : TransformProof.validate c.typed c.tr.cAst)
    (shape : C2CProof.Direct.closedProgram c.tr.cAst)
    (backend : compileExpanded opts c.tr fuel = some q) :
    Preprocess.Sufficient fun budget =>
      compileUnit opts fuel {env with fuel := budget} name source = some ⟨c, n, q⟩ := by
  obtain ⟨_, _, prep', parsed, eval⟩ := sourceReturns_parse_iff.mp src
  cases prep.unique prep'
  have parser := (Parse.parse_string_iff ..).mpr (Parse.parse_preprocessed_text_sound parsed).2
  cases Except.ok.inj (e.2.2.1.symm.trans parser)
  have valid := ElabProof.validate_complete typing
  have before := (ElabProof.validate_sound valid).2.symm.trans eval
  have after := (TransformProof.validate_eq transforms).symm.trans before
  have converted := e.closed_conversion mainName shape after
  obtain ⟨threshold, enough⟩ := prep.complete
  exact ⟨threshold, fun budget hb => compileUnit_iff.mpr
    ⟨text, enough budget hb, e, valid, compileTyped_iff.mpr ⟨transforms, converted, backend⟩⟩⟩

end LCC.Integration
