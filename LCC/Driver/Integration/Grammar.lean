/-
  The actual spelling and grammar witnesses for the validated Cabs tree.
  The classifier conserves tokens up to the three identifier classes.
-/
import LCC.Driver.Integration.Source
import LCC.Cparser.LexerProof
import LCC.Cparser.ParseProof

namespace LCC.Integration

open Cparser

/-- Unlike an arbitrary list accepted by the parser API, this word has
    one final EOF. No appended token or discarded suffix is needed. -/
def Parsed (name text : String) (ast : List definition) : Prop :=
  Parse.PhaseChecked text ∧
  ∃ raw classified tokens,
    Lexer.Lexed name text raw ∧
    Preparser.Classified raw classified ∧
    Lexer.Merged classified tokens ∧
    Parser.Terminated tokens ∧
    Parse.Derives (Parse.parser_log_fuel tokens) tokens ast

theorem Execution.parsed {opts : Pipeline.Options} {name text : String} {c : Capture}
    (h : Execution opts name text c) : Parsed name text c.parsed := by
  have accepted := Parse.parse_string_sound h.2.2.1
  obtain ⟨raw, classified, tokens, hs, _, hc, hm, he, ht⟩ :=
    Parse.ParsedWith.exact accepted Lexer.tokenize_eof Lexer.concatStringLiterals_eof
  exact ⟨((Parse.check_preprocessed_iff ..).mp h.2.1).2, raw, classified, tokens,
    Lexer.tokenize_sound hs, hc, Lexer.concatStringLiterals_sound hm, he, ht⟩

/-- From raw source to the grammar's semantic value, independently of
    any assumptions about external calls or the host toolchain. -/
theorem compile_derivation {opts : Pipeline.Options} {fuel : Nat} {env : Preprocess.Env}
    {name source : String} {q : Asm.program} (h : compile opts fuel env name source = some q) :
    ∃ text c r, Preprocess.Translates env source text ∧
      Parsed name text c.parsed ∧ Execution opts name text c ∧
      ElabProof.TypedProgram c.parsed c.typed ∧
      ElabProof.evalProgram c.parsed = some r ∧
      compileExpanded opts c.tr fuel = some q := by
  obtain ⟨text, c, r, hp, hc, he, ht⟩ := compile_iff.mp h
  obtain ⟨typed, hsource⟩ := ElabProof.validate_sound he
  obtain ⟨hv, hconv, hq⟩ := compileTyped_iff.mp ht
  have htyped := (TransformProof.validate_eq hv).trans (Cfrontend.C2CProof.validate_iff.mp hconv).1
  exact ⟨text, c, r, Preprocess.run_sound hp, hc.parsed, hc, typed, hsource.trans htyped, hq⟩

end LCC.Integration
