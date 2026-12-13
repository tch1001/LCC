/- End-to-end successful lexing of a preprocessed source String. -/
import LCC.Cparser.LexerProof.Scan

namespace LCC.Cparser.Lexer

abbrev eofToken := PreToken.tok (.EOF ())

/-- A token follows zero or more nonempty skipped fragments. EOF can only
    occur when no characters remain. -/
inductive Next (cfg : Config) : Bool → loc → Text → PreToken → Bool → loc → Text → Prop
  | eof {b l} : Next cfg b l [] eofToken false l []
  | emit {b l chars rest t b' l'} : Lexeme cfg b l chars rest (some t) b' l' →
      Next cfg b l (chars ++ rest) t b' l' rest
  | skip {b l chars cs m pos t b' l' rest} :
      Lexeme cfg b l chars cs none m pos → Next cfg m pos cs t b' l' rest →
      Next cfg b l (chars ++ cs) t b' l' rest

/-- Complete decomposition of the input into tokens and trivia. -/
inductive Stream (cfg : Config) : Bool → loc → Text → List PreToken → Prop
  | eof {b l cs last} : Next cfg b l cs eofToken false last [] →
      Stream cfg b l cs [eofToken]
  | cons {b l cs t b' l' rest ts} : t ≠ eofToken → Next cfg b l cs t b' l' rest →
      Stream cfg b' l' rest ts → Stream cfg b l cs (t :: ts)

def Lexed (filename text : String) (ts : List PreToken) : Prop :=
  Stream {} true ⟨filename, 1⟩ text.toList ts

theorem Ordinary.ne_eof {t} (h : Ordinary t) : t ≠ eofToken := by
  intro he; subst t; exact h

theorem Next.end_or_consumes {cfg b l cs t b' l' rest} (h : Next cfg b l cs t b' l' rest) :
    (t = eofToken ∧ b' = false ∧ rest = []) ∨
    (Ordinary t ∧ ∃ chars : Text, chars ≠ [] ∧ cs = chars ++ rest) := by
  induction h with
  | eof => exact .inl ⟨rfl, rfl, rfl⟩
  | emit he => exact .inr ⟨he.ordinary, _, he.nonempty, rfl⟩
  | @skip _ _ chars _ _ _ _ _ _ _ he _ ih =>
    rcases ih with heof | ⟨ht, piece, hne, rfl⟩
    · exact .inl heof
    · exact .inr ⟨ht, chars ++ piece, by simp [hne], by simp⟩

theorem Stream.wellFormed {cfg b l cs ts} (h : Stream cfg b l cs ts) :
    ∃ body, ts = body ++ [eofToken] ∧ body.length ≤ cs.length ∧ ∀ t ∈ body, Ordinary t := by
  induction h with
  | eof => exact ⟨[], rfl, Nat.zero_le _, by simp⟩
  | @cons _ _ _ t _ _ _ _ ht hn _ ih =>
    obtain ⟨body, rfl, hlen, ha⟩ := ih
    rcases hn.end_or_consumes with ⟨he, _⟩ | ⟨ho, chars, hne, rfl⟩
    · exact False.elim (ht he)
    refine ⟨t :: body, rfl, ?_, by simp [ho]; exact ha⟩
    have := List.length_pos_iff.mpr hne
    simp; omega

namespace Proof

/-- The continuation after an implementation step. -/
def Continue (cfg : Config) (step : Step) (pos : loc) (t : PreToken)
    (b' : Bool) (l' : loc) (rest : Text) : Prop :=
  match step with
  | .emit a cs b => a = t ∧ b = b' ∧ pos = l' ∧ cs = rest
  | .skip cs b => Next cfg b pos cs t b' l' rest

theorem match_next {cfg b l cs step n pos t b' l' rest} (hm : Match cfg b l cs step n pos)
    (hc : Continue cfg step pos t b' l' rest) : Next cfg b l cs t b' l' rest := by
  cases hm with
  | eof => obtain ⟨rfl, rfl, rfl, rfl⟩ := hc; exact .eof
  | skip he _ h => subst cs; exact .skip h hc
  | emit he _ h =>
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hc
    subst cs; exact .emit h

theorem trim_sound {off input s s' trimmed n}
    (h : skipLineBeginWithLength off input s = .ok ((trimmed, n), s')) :
    Ready true trimmed ∧
    (∀ t b' l' rest, Next cfg true (currentLoc s') trimmed t b' l' rest →
      Next cfg true (currentLoc s) input t b' l' rest) ∧
    ∃ ws, input = ws ++ trimmed ∧ n = off + ws.length := by
  induction input generalizing off s with
  | nil =>
    rw [skipLineBeginWithLength] at h; cases h
    exact ⟨by simp [Ready], fun _ _ _ _ hn => hn, [], rfl, rfl⟩
  | cons c cs ih =>
    by_cases hn : c = '\n'
    · subst c
      rw [skipLineBeginWithLength, bind_newLine] at h
      obtain ⟨hr, he, ws, rfl, hw⟩ := ih h
      exact ⟨hr, fun t b' l' rest ht => .skip .newline (he t b' l' rest ht),
        '\n' :: ws, rfl, by simp; omega⟩
    · rw [skipLineBeginWithLength.eq_2 _ _ _ hn] at h
      split at h
      · rename_i hc
        obtain ⟨hr, he, ws, rfl, hw⟩ := ih h
        exact ⟨hr, fun t b' l' rest ht =>
          .skip (.space (ws := [c]) (by simp) (by simp [hc])) (he t b' l' rest ht),
          c :: ws, rfl, by simp; omega⟩
      · rename_i hc; cases h
        exact ⟨by simp [Ready, hc], fun _ _ _ _ ht => ht, [], rfl, rfl⟩

theorem linebegin_sound {cfg bound input s s' step t b' l' rest}
    (h : initialLinebeginWithFuel cfg bound input s = .ok (step, s'))
    (hc : Continue cfg step (currentLoc s') t b' l' rest) :
    Next cfg true (currentLoc s) input t b' l' rest := by
  unfold initialLinebeginWithFuel at h
  obtain ⟨cs, sm, hs, hh⟩ := bind_ok h
  unfold skipLineBegin at hs
  obtain ⟨⟨trimmed, n⟩, ht, he⟩ := map_ok hs
  change trimmed = cs at he; subst cs
  obtain ⟨hr, hext, _⟩ := trim_sound (cfg := cfg) ht
  apply hext
  split at hh
  · obtain ⟨⟨tok, after⟩, sh, hhash, hp⟩ := bind_ok hh
    unfold hash at hhash
    obtain ⟨⟨token, tail, w⟩, mid, hd, he⟩ := bind_ok hhash
    cases he
    obtain ⟨line, rfl, hw, hn, hdir⟩ := hash_sound hd
    cases tok with
    | none =>
      cases hp
      rw [show '#' :: (line ++ '\n' :: after) = ('#' :: line ++ ['\n']) ++ after by simp]
      exact .skip (.hash hn hdir) hc
    | some a =>
      cases hp
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hc
      rw [show '#' :: (line ++ '\n' :: after) = ('#' :: line ++ ['\n']) ++ after by simp]
      exact .emit (.hash hn hdir)
  · obtain ⟨⟨st, w⟩, hi, he⟩ := map_ok hh
    cases he
    exact match_next (initial_sound hr hi) hc

theorem next_sound {cfg bound fuel b input s s' t rest b'}
    (h : nextTokenWithBound cfg bound fuel b input s = .ok ((t, rest, b'), s')) :
    Next cfg b (currentLoc s) input t b' (currentLoc s') rest := by
  induction fuel generalizing b input s with
  | zero => rw [nextTokenWithBound] at h; cases h
  | succ fuel ih =>
    rw [nextTokenWithBound] at h
    split at h
    · subst b
      obtain ⟨step, sm, hstep, hh⟩ := bind_ok h
      apply linebegin_sound hstep
      cases step with
      | emit => cases hh; exact ⟨rfl, rfl, rfl, rfl⟩
      | skip => exact ih hh
    · rename_i hb
      obtain ⟨step, sm, hstep, hh⟩ := bind_ok h
      obtain ⟨⟨a, w⟩, hi, he⟩ := map_ok hstep
      change a = step at he; subst a
      apply match_next (initial_sound (b := b) (fun htrue => False.elim (hb htrue)) hi)
      cases step with
      | emit => cases hh; exact ⟨rfl, rfl, rfl, rfl⟩
      | skip => exact ih hh

theorem loop_sound {cfg bound fuel b input acc s s' out}
    (h : tokenizeLoopWithBound cfg bound fuel b input acc s = .ok (out, s')) :
    ∃ ts, out = acc.reverse ++ ts ∧ Stream cfg b (currentLoc s) input ts := by
  induction fuel generalizing b input s acc with
  | zero => rw [tokenizeLoopWithBound] at h; cases h
  | succ fuel ih =>
    rw [tokenizeLoopWithBound] at h
    obtain ⟨⟨t, rest, lb⟩, sm, ht, hh⟩ := bind_ok h
    have hn := next_sound ht
    dsimp only at hh
    split at hh
    · cases hh
      rcases hn.end_or_consumes with ⟨_, rfl, rfl⟩ | ⟨ho, _⟩
      · exact ⟨[eofToken], List.reverse_cons, .eof hn⟩
      · exact False.elim ho
    · rename_i hne
      obtain ⟨ts, he, hs⟩ := ih hh
      exact ⟨t :: ts, by simp [he], .cons hne hn hs⟩

end Proof

theorem run_sound {cfg filename text ts warnings}
    (h : run cfg filename text = .ok (ts, warnings)) :
    Stream cfg true ⟨filename, 1⟩ text.toList ts := by
  unfold run at h
  dsimp only [StateT.run] at h
  split at h
  · rename_i hloop; cases h
    obtain ⟨tokens, he, hs⟩ := Proof.loop_sound hloop
    exact he.symm ▸ hs
  · cases h

/-- Success on the public entry point implies a complete lexical derivation
    from the original text, including every skip and location change. -/
theorem tokenize_sound {filename text : String} {ts : List PreToken}
    (h : tokenize filename text = .ok ts) : Lexed filename text ts := by
  unfold tokenize at h
  split at h
  · rename_i hr; cases h; exact run_sound hr
  · split at h <;> cases h

theorem tokenize_eof {filename text : String} {ts : List PreToken}
    (h : tokenize filename text = .ok ts) :
    ∃ body, ts = body ++ [.tok (.EOF ())] ∧ ∀ t ∈ body, t ≠ .tok (.EOF ()) := by
  obtain ⟨body, he, _, ha⟩ := Stream.wellFormed (tokenize_sound h)
  exact ⟨body, he, fun t ht => (ha t ht).ne_eof⟩

end LCC.Cparser.Lexer
