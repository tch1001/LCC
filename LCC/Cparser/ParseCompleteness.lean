/-
  LCC — Lean C Compiler
  The real driver's automatic log fuel suffices for the generated grammar.
  This is relative to the word supplied by the preceding lexical stages.
-/
import LCC.Cparser.ParserSize
import LCC.Cparser.ParseProof

namespace LCC.Cparser.Parse

open Parser LCC.MenhirLib

theorem inputWord_length (tokens : List token) :
    (inputWord tokens).length ≤ tokens.length + 1 := by
  induction tokens with
  | nil => exact Nat.le_refl _
  | cons t ts ih =>
    rw [inputWord]
    split <;> simp only [List.length_cons, List.length_nil] <;> omega

theorem parser_log_fuel_bound (tokens : List token) :
    32 * (tokens.length + 1) ≤ 2 ^ parser_log_fuel tokens := by
  have h : tokens.length + 1 < 2 ^ ((tokens.length + 1).log2 + 1) := Nat.lt_log2_self
  rw [Nat.pow_succ] at h
  rw [parser_log_fuel, Nat.pow_add]
  change _ ≤ 1125899906842624 * 2 ^ (tokens.length + 1).log2
  omega

theorem parser_log_fuel_sufficient {tokens : List token}
    (tree : ParseTree grammar (.NT .translation_unit_file'nt) (inputWord tokens)) :
    pt_size tree ≤ 2 ^ parser_log_fuel tokens := by
  have hsize := translation_unit_file_size tree
  have hlen := inputWord_length tokens
  have hfuel := parser_log_fuel_bound tokens
  omega

/-- Grammar semantics with no fuel bound. -/
def Accepts (word : List token) (ast : List definition) : Prop :=
  ∃ tree : ParseTree grammar (.NT .translation_unit_file'nt) word, pt_sem tree = ast

theorem derives_auto_iff (tokens : List token) (ast : List definition) :
    Derives (parser_log_fuel tokens) (inputWord tokens) ast ↔ Accepts (inputWord tokens) ast := by
  constructor
  · rintro ⟨tree, hs, _⟩
    exact ⟨tree, hs⟩
  · rintro ⟨tree, hs⟩
    exact ⟨tree, hs, parser_log_fuel_sufficient tree⟩

theorem parse_tokens_auto_iff (filename : String) (tokens : List token) (ast : List definition) :
    parse_tokens filename tokens (parser_log_fuel tokens) = .ok ast ↔
      Accepts (inputWord tokens) ast := by
  rw [parse_tokens_iff, derives_auto_iff]

/-- A grammar word always succeeds with automatic fuel, regardless of
    source filenames or the choice of derivation for that word. -/
theorem parse_tokens_complete (filename : String) {tokens : List token}
    (tree : ParseTree grammar (.NT .translation_unit_file'nt) tokens) :
    parse_tokens filename tokens (parser_log_fuel tokens) = .ok (pt_sem tree) := by
  rw [parse_tokens_auto_iff, inputWord_eq (translation_unit_file_terminated tree)]
  exact ⟨tree, rfl⟩

theorem grammar_semantics_unique {tokens : List token}
    (first second : ParseTree grammar (.NT .translation_unit_file'nt) tokens) :
    pt_sem first = pt_sem second :=
  Except.ok.inj ((parse_tokens_complete "" first).symm.trans (parse_tokens_complete "" second))

theorem parse_string_grammar_iff (filename text : String) (ast : List definition) :
    parse_string filename text = .ok ast ↔
      ∃ tokens, tokens_stream filename text = .ok tokens ∧ Accepts (inputWord tokens) ast := by
  rw [parse_string_iff]
  constructor
  · rintro ⟨raw, classified, tokens, hl, hc, hclass, hm, hd⟩
    exact ⟨tokens, (tokens_stream_iff ..).mpr ⟨raw, classified, hl, hc, hclass, hm⟩,
      (derives_auto_iff ..).mp hd⟩
  · rintro ⟨tokens, ht, ha⟩
    obtain ⟨raw, classified, hl, hc, hclass, hm⟩ := (tokens_stream_iff ..).mp ht
    exact ⟨raw, classified, tokens, hl, hc, hclass, hm, (derives_auto_iff ..).mpr ha⟩

/-- Given successful production of a terminated stream, the default
    parser accepts exactly the whole grammar language. -/
theorem parse_string_exact_iff {filename text : String} {tokens : List token}
    (ht : tokens_stream filename text = .ok tokens) (he : Terminated tokens)
    (ast : List definition) :
    parse_string filename text = .ok ast ↔ Accepts tokens ast := by
  rw [parse_string_grammar_iff, ht]
  constructor
  · rintro ⟨word, heq, ha⟩
    cases Except.ok.inj heq
    rwa [inputWord_eq he] at ha
  · intro h
    exact ⟨tokens, rfl, by rwa [inputWord_eq he]⟩

/-- If source-aware parsing fails after a successful token stage, no
    parse tree for the visible word exists. This excludes fuel exhaustion
    as a cause of rejection of grammatical input. -/
theorem parse_string_rejects {filename text message : String} {tokens : List token}
    (ht : tokens_stream filename text = .ok tokens)
    (h : parse_string filename text = .error message)
    (tree : ParseTree grammar (.NT .translation_unit_file'nt) (inputWord tokens)) : False := by
  have hs := (parse_string_grammar_iff filename text (pt_sem tree)).mpr
    ⟨tokens, ht, tree, rfl⟩
  rw [h] at hs
  contradiction

/-- Manual fuel cannot add a successful parse missed by the default policy. -/
theorem parse_string_of_explicit_fuel {logFuel : Nat} {filename text : String}
    {ast : List definition} (h : parse_string_with_fuel logFuel filename text = .ok ast) :
    parse_string filename text = .ok ast := by
  obtain ⟨raw, classified, tokens, hl, hc, hclass, hm, tree, hs, _⟩ :=
    (parse_string_with_fuel_iff ..).mp h
  exact (parse_string_grammar_iff ..).mpr
    ⟨tokens, (tokens_stream_iff ..).mpr ⟨raw, classified, hl, hc, hclass, hm⟩, tree, hs⟩

end LCC.Cparser.Parse
