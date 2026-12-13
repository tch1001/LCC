/-
  LCC — Lean C Compiler
  Finite-token correctness and completeness of the executable LR wrappers.
-/
import LCC.Cparser.Parse
import LCC.Cparser.ParserWord

namespace LCC.Cparser.Parse

open LCC.Cparser.Parser LCC.MenhirLib

/-- The public token APIs also accept lists without an explicit EOF, or
    with a suffix after an early EOF. Only the prefix through the first EOF
    is visible to this grammar. -/
def inputWord : List token → List token
  | [] => [.EOF ()]
  | t :: ts => if t = .EOF () then [t] else t :: inputWord ts

theorem inputWord_terminated (tokens : List token) : Terminated (inputWord tokens) := by
  induction tokens with
  | nil => exact ⟨[], rfl, by simp⟩
  | cons t ts ih =>
    rw [inputWord]
    split
    · subst t
      exact ⟨[], rfl, by simp⟩
    · rename_i ht
      obtain ⟨body, heq, hb⟩ := ih
      exact ⟨t :: body, by simp [heq], by simp [ht]; exact hb⟩

private theorem inputWord_prefix (tokens : List token) :
    ∃ b, Interpreter.app_buf tokens eofBuffer = Interpreter.app_buf (inputWord tokens) b := by
  induction tokens with
  | nil =>
    refine ⟨eofBuffer, ?_⟩
    apply Interpreter.Buffer.ext
    funext i
    cases i with
    | zero => rfl
    | succ i =>
      change eofBuffer.buf (i + 1) = (Interpreter.Buffer.cons (G := grammar) (token.EOF ()) eofBuffer).buf (i + 1)
      simp only [Interpreter.Buffer.buf_cons_succ, eofBuffer, Interpreter.Buffer.buf_ofFn]
  | cons t ts ih =>
    rw [inputWord]
    split
    · exact ⟨Interpreter.app_buf ts eofBuffer, rfl⟩
    · obtain ⟨b, hb⟩ := ih
      exact ⟨b, congrArg (Interpreter.Buffer.cons (G := grammar) t) hb⟩

theorem inputWord_eq {tokens : List token} (h : Terminated tokens) :
    inputWord tokens = tokens := by
  obtain ⟨_, heq⟩ := inputWord_prefix tokens
  exact (h.unique (inputWord_terminated _) heq).1.symm

/-- A derivation in the generated grammar for exactly the given word,
    with its Cabs semantic value and the Menhir step bound. -/
def Derives (logFuel : Nat) (word : List token) (ast : List definition) : Prop :=
  ∃ tree : ParseTree grammar (.NT .translation_unit_file'nt) word,
    pt_sem tree = ast ∧ pt_size tree ≤ 2 ^ logFuel

theorem parse_tokens_iff (filename : String) (tokens : List token)
    (logFuel : Nat) (ast : List definition) :
    parse_tokens filename tokens logFuel = .ok ast ↔
      Derives logFuel (inputWord tokens) ast := by
  rw [parse_tokens_success_iff]
  obtain ⟨b, hprefix⟩ := inputWord_prefix tokens
  change (∃ rest, translation_unit_file logFuel (Interpreter.app_buf tokens eofBuffer) =
    .Parsed_pr ast rest) ↔ _
  rw [hprefix]
  let w : List grammar.token := inputWord tokens
  change (∃ rest, translation_unit_file logFuel (w ++ b) =
    .Parsed_pr ast rest) ↔ _
  constructor
  · rintro ⟨rest, parsed⟩
    have hs := translation_unit_file_correct logFuel (w ++ b)
    rw [parsed] at hs
    obtain ⟨word, tree, hw, hsem⟩ := hs
    obtain ⟨heq, _⟩ := (inputWord_terminated tokens).unique
      (translation_unit_file_terminated tree) hw
    subst word
    have hc := translation_unit_file_complete logFuel _ b tree
    rw [parsed] at hc
    exact ⟨tree, hsem, hc.2.2⟩
  · rintro ⟨tree, hsem, hbound⟩
    have hc := translation_unit_file_complete logFuel _ b tree
    cases h : translation_unit_file logFuel (w ++ b) with
    | Fail_pr_full _ _ => rw [h] at hc; exact False.elim hc
    | Timeout_pr => rw [h] at hc; exact False.elim (Nat.not_lt_of_ge hbound hc)
    | Parsed_pr value rest =>
      rw [h] at hc
      exact ⟨rest, by rw [hc.1, hsem]⟩

/-- In particular, a correctly terminated stream is parsed in full. -/
theorem parse_tokens_exact (filename : String) {tokens : List token}
    (ht : Terminated tokens) (logFuel : Nat) (ast : List definition) :
    parse_tokens filename tokens logFuel = .ok ast ↔ Derives logFuel tokens ast := by
  rw [parse_tokens_iff, inputWord_eq ht]

theorem parse_tokens_with_source_iff (filename text : String) (tokens : List token)
    (logFuel : Nat) (ast : List definition) :
    parse_tokens_with_source filename text tokens logFuel = .ok ast ↔
      Derives logFuel (inputWord tokens) ast := by
  rw [parse_tokens_with_source_success_iff, parse_tokens_iff]

/-- Raising the step budget cannot invalidate a successful parse. -/
theorem parse_tokens_mono {filename : String} {tokens : List token}
    {a b : Nat} {ast : List definition}
    (h : parse_tokens filename tokens a = .ok ast) (hle : a ≤ b) :
    parse_tokens filename tokens b = .ok ast := by
  rw [parse_tokens_iff] at h ⊢
  obtain ⟨tree, hs, hbound⟩ := h
  exact ⟨tree, hs, Nat.le_trans hbound (Nat.pow_le_pow_right (by decide) hle)⟩

end LCC.Cparser.Parse
