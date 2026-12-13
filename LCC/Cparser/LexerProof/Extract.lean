/- Source witnesses for arbitrary token occurrences, even when the same
   token and logical location occur more than once. -/
import LCC.Cparser.LexerProof.Stream

namespace LCC.Cparser.Lexer

theorem Next.emitted {cfg b l cs t b' l' rest}
    (h : Next cfg b l cs t b' l' rest) (ht : t ≠ eofToken) :
    ∃ skipped chars m pos, cs = skipped ++ (chars ++ rest) ∧
      Lexeme cfg m pos chars rest (some t) b' l' := by
  induction h with
  | eof => exact False.elim (ht rfl)
  | emit he => exact ⟨[], _, _, _, rfl, he⟩
  | @skip _ _ trivia _ _ _ _ _ _ _ _ _ ih =>
    obtain ⟨skipped, chars, m, pos, rfl, he⟩ := ih ht
    exact ⟨trivia ++ skipped, chars, m, pos, by simp, he⟩

/-- Splitting a stream at any ordinary token splits the original source
    into its prefix, the nonempty spelling and an independently lexed suffix
    in the correct mode and logical location. -/
theorem Stream.extract {cfg b l cs left t right}
    (h : Stream cfg b l cs (left ++ t :: right)) (ht : t ≠ eofToken) :
    ∃ before chars rest m pos b' l',
      cs = before ++ (chars ++ rest) ∧ left.length ≤ before.length ∧
      Lexeme cfg m pos chars rest (some t) b' l' ∧ Stream cfg b' l' rest right := by
  induction left generalizing b l cs with
  | nil =>
    cases h with
    | eof => exact False.elim (ht rfl)
    | cons _ hn hs =>
      obtain ⟨skipped, chars, m, pos, rfl, he⟩ := hn.emitted ht
      exact ⟨skipped, chars, _, m, pos, _, _, rfl, Nat.zero_le _, he, hs⟩
  | cons a pre ih =>
    rw [List.cons_append] at h
    generalize heq : pre ++ t :: right = tail at h
    cases h with
    | eof => simp at heq
    | cons ha hn hs =>
      rw [← heq] at hs
      obtain ⟨before, chars, rest, m, pos, b', l', hsplit, hlen, he, hs'⟩ := ih hs
      obtain ⟨skipped, prev, _, _, hp, hprev⟩ := hn.emitted ha
      have := List.length_pos_iff.mpr hprev.nonempty
      exact ⟨skipped ++ prev ++ before, chars, rest, m, pos, b', l',
        by simp [hp, hsplit], by simp; omega, he, hs'⟩

theorem tokenize_at {filename text left t right}
    (h : tokenize filename text = .ok (left ++ t :: right)) (ht : t ≠ eofToken) :
    ∃ before chars rest m pos b' l',
      text.toList = before ++ (chars ++ rest) ∧ left.length ≤ before.length ∧
      Lexeme {} m pos chars rest (some t) b' l' ∧ Stream {} b' l' rest right :=
  Stream.extract (tokenize_sound h) ht

theorem Lexeme.name {cfg b l chars rest name pos b' l'}
    (h : Lexeme cfg b l chars rest (some (.name name pos)) b' l') :
    chars = name.toList ∧ pos = l ∧ l' = l ∧ b' = false ∧
    Identifier chars rest ∧ (cfg.ignoreExtension → name ≠ "__extension__") ∧
    isReservedKeyword name = false ∧ lexicon name = none ∧ name ≠ "$" := by
  cases h with
  | hash _ hd => cases hd
  | word _ hi hw =>
    cases hw with
    | name he hr hk hn =>
      refine ⟨String.toList_ofList.symm, rfl, rfl, rfl, hi, he, hr, hk, ?_⟩
      intro heq
      have := congrArg String.toList heq
      rw [String.toList_ofList] at this
      exact hn this

theorem Lexeme.integer {cfg b l chars rest s pos b' l'}
    (h : Lexeme cfg b l chars rest (some (.tok (.CONSTANT (.CONST_INT s, pos)))) b' l') :
    chars = s.toList ∧ pos = l ∧ l' = l ∧ b' = false ∧ PPNumber chars rest ∧
      ∃ ds suffix, chars = ds ++ suffix ∧ IntDigits ds ∧ String.ofList suffix ∈ integerSuffixes := by
  cases h with
  | hash _ hd => cases hd
  | word _ _ hw =>
    generalize heq : PreToken.tok (.CONSTANT (.CONST_INT s, pos)) = z at hw
    cases hw with
    | name => cases heq
    | keyword hk =>
      have hsym := (Proof.keyword_info l hk).2
      rw [← PreToken.tok.inj heq] at hsym
      exact False.elim hsym
  | punct _ hp =>
    obtain ⟨_, _, hm, _, he, _⟩ := hp
    have hsym := (Proof.punct_info l hm).2.2
    rw [← he] at hsym
    exact False.elim hsym
  | number hp hn =>
    cases hn with
    | integer hd hs =>
      exact ⟨String.toList_ofList.symm, rfl, rfl, rfl, hp, _, _, rfl, hd, hs⟩

theorem tokenize_name {filename text left right name pos}
    (h : tokenize filename text = .ok (left ++ .name name pos :: right)) :
    ∃ before rest, text.toList = before ++ (name.toList ++ rest) ∧
      left.length ≤ before.length ∧ Identifier name.toList rest ∧
      name ≠ "__extension__" ∧ isReservedKeyword name = false ∧
      lexicon name = none ∧ name ≠ "$" ∧ Stream {} false pos rest right := by
  obtain ⟨before, chars, rest, _, _, _, _, he, hlen, hl, hs⟩ :=
    tokenize_at h (by intro ht; cases ht)
  obtain ⟨rfl, rfl, rfl, rfl, hi, hext, hr, hk, hn⟩ := hl.name
  exact ⟨before, rest, he, hlen, hi, hext rfl, hr, hk, hn, hs⟩

theorem tokenize_integer {filename text left right spelling pos}
    (h : tokenize filename text =
      .ok (left ++ .tok (.CONSTANT (.CONST_INT spelling, pos)) :: right)) :
    ∃ before rest ds suffix, text.toList = before ++ (spelling.toList ++ rest) ∧
      left.length ≤ before.length ∧ PPNumber spelling.toList rest ∧
      spelling.toList = ds ++ suffix ∧ IntDigits ds ∧ String.ofList suffix ∈ integerSuffixes ∧
      Stream {} false pos rest right := by
  obtain ⟨before, chars, rest, _, _, _, _, he, hlen, hl, hs⟩ :=
    tokenize_at h (by intro ht; cases ht)
  obtain ⟨rfl, rfl, rfl, rfl, hp, ds, suffix, hd, hi, hsu⟩ := hl.integer
  exact ⟨before, rest, ds, suffix, he, hlen, hp, hd, hi, hsu, hs⟩

end LCC.Cparser.Lexer
