/-
  LCC — Lean C Compiler
  Refinement from the actual preprocessed text driver to the finite
  grammar word and its Cabs semantics. The lexer and literal-merge runs
  are explicit witnesses. No assumption about an external preprocessor.
-/
import LCC.Cparser.ParseTokensProof
import LCC.Cparser.PreparserProof

namespace LCC.Cparser.Parse

open Parser

/-- The concrete stages preceding the LR interpreter, including the
    independently proved token conservation property of classification. -/
theorem tokens_stream_iff (filename text : String) (tokens : List token) :
    tokens_stream filename text = .ok tokens ↔
      ∃ raw classified, Lexer.tokenize filename text = .ok raw ∧
        Preparser.classifyDetailed raw = .ok classified ∧
        Preparser.Classified raw classified ∧
        Lexer.concatStringLiterals classified = .ok tokens := by
  unfold tokens_stream
  constructor
  · intro h
    cases hlex : Lexer.tokenize filename text with
    | error => simp [hlex, bind, Except.bind] at h
    | ok raw =>
      cases hc : Preparser.classifyDetailed raw with
      | error => simp [hlex, hc, bind, Except.bind] at h
      | ok classified =>
        refine ⟨raw, classified, rfl, hc, Preparser.classifyDetailed_sound hc, ?_⟩
        cases hm : Lexer.concatStringLiterals classified <;>
          simp [hlex, hc, hm, bind, Except.bind, pure, Except.pure] at h ⊢
        exact h
  · rintro ⟨raw, classified, hlex, hc, _, hm⟩
    simp [hlex, hc, hm, bind, Except.bind, pure, Except.pure]

/-- A parse tree for the actual classified and merged word with the
    indicated fuel policy. The final canonicalization also handles token
    producers without an explicit EOF. -/
def ParsedWith (fuel : List token → Nat) (filename text : String)
    (ast : List definition) : Prop :=
  ∃ raw classified tokens, Lexer.tokenize filename text = .ok raw ∧
    Preparser.classifyDetailed raw = .ok classified ∧
    Preparser.Classified raw classified ∧
    Lexer.concatStringLiterals classified = .ok tokens ∧
    Derives (fuel tokens) (inputWord tokens) ast

def ParsedSource := ParsedWith parser_log_fuel

private theorem bind_tokens_iff (filename text : String) (fuel : List token → Nat)
    (ast : List definition) :
    (tokens_stream filename text >>= fun tokens =>
      parse_tokens_with_source filename text tokens (fuel tokens)) = .ok ast ↔
    ParsedWith fuel filename text ast := by
  constructor
  · intro h
    cases ht : tokens_stream filename text with
    | error => simp [ht, bind, Except.bind] at h
    | ok tokens =>
      obtain ⟨raw, classified, hl, hc, hclass, hm⟩ := (tokens_stream_iff ..).mp ht
      refine ⟨raw, classified, tokens, hl, hc, hclass, hm, (parse_tokens_with_source_iff filename text ..).mp ?_⟩
      rw [ht] at h
      exact h
  · rintro ⟨raw, classified, tokens, hl, hc, hclass, hm, tree⟩
    rw [(tokens_stream_iff filename text tokens).mpr ⟨raw, classified, hl, hc, hclass, hm⟩]
    exact (parse_tokens_with_source_iff ..).mpr tree

theorem parse_string_with_fuel_iff (logFuel : Nat) (filename text : String)
    (ast : List definition) :
    parse_string_with_fuel logFuel filename text = .ok ast ↔
    ParsedWith (fun _ => logFuel) filename text ast :=
  bind_tokens_iff filename text (fun _ => logFuel) ast

theorem parse_string_iff (filename text : String) (ast : List definition) :
    parse_string filename text = .ok ast ↔ ParsedSource filename text ast :=
  bind_tokens_iff filename text parser_log_fuel ast

theorem parse_string_sound {filename text : String} {ast : List definition}
    (h : parse_string filename text = .ok ast) : ParsedSource filename text ast :=
  (parse_string_iff ..).mp h

/-- The source file check is a pure filter. It cannot change the text fed
    to the parser. The I/O reading the file is outside this statement. -/
theorem parse_preprocessed_text_iff (filename text : String) (ast : List definition) :
    parse_preprocessed_text filename text = .ok ast ↔
      PhaseChecked text ∧ ParsedSource filename text ast := by
  unfold parse_preprocessed_text
  constructor
  · intro h
    cases hcheck : check_preprocessed filename text with
    | error => simp [hcheck, bind, Except.bind] at h
    | ok checked =>
      obtain ⟨rfl, hphase⟩ := (check_preprocessed_iff ..).mp hcheck
      rw [hcheck] at h
      exact ⟨hphase, parse_string_sound h⟩
  · rintro ⟨hphase, hp⟩
    rw [(check_preprocessed_iff filename text text).mpr ⟨rfl, hphase⟩]
    exact (parse_string_iff ..).mpr hp

theorem parse_preprocessed_text_sound {filename text : String} {ast : List definition}
    (h : parse_preprocessed_text filename text = .ok ast) :
    PhaseChecked text ∧ ParsedSource filename text ast :=
  (parse_preprocessed_text_iff ..).mp h

/-- The two EOF facts needed to remove canonicalization are kept explicit
    so separate lexer proofs can be composed without modifying the driver. -/
theorem ParsedWith.exact {fuel : List token → Nat} {filename text : String}
    {ast : List definition} (h : ParsedWith fuel filename text ast)
    (lexEof : ∀ {raw : List PreToken}, Lexer.tokenize filename text = .ok raw →
      ∃ body, raw = body ++ [.tok (.EOF ())] ∧ ∀ t ∈ body, t ≠ .tok (.EOF ()))
    (mergeEof : ∀ {ts us : List token}, Lexer.concatStringLiterals ts = .ok us →
      Terminated ts → Terminated us) :
    ∃ raw classified tokens, Lexer.tokenize filename text = .ok raw ∧
      Preparser.classifyDetailed raw = .ok classified ∧
      Preparser.Classified raw classified ∧
      Lexer.concatStringLiterals classified = .ok tokens ∧
      Terminated tokens ∧ Derives (fuel tokens) tokens ast := by
  obtain ⟨raw, classified, tokens, hl, hc, hclass, hm, ht⟩ := h
  have he := mergeEof hm (hclass.terminated (lexEof hl))
  rw [inputWord_eq he] at ht
  exact ⟨raw, classified, tokens, hl, hc, hclass, hm, he, ht⟩

end LCC.Cparser.Parse
