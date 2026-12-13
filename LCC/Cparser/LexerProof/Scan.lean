/- Relational semantics of one lexical rule, including its spelling,
   logical state changes, line-beginning mode and consumed width. -/
import LCC.Cparser.LexerProof.Literal
import LCC.Cparser.LexerProof.Number
import LCC.Cparser.LexerProof.Trivia
import LCC.Cparser.LexerProof.Words

namespace LCC.Cparser.Lexer

/-- A punctuator cannot win over a comment or a dot followed by a digit. -/
def PunctStart (cs : Text) : Prop :=
  (∀ tail, cs ≠ '/' :: '*' :: tail) ∧ (∀ tail, cs ≠ '/' :: '/' :: tail) ∧
  (∀ d tail, cs = '.' :: d :: tail → d.isDigit = false)

/-- One nonempty lexical fragment. The indices are the initial line-beginning
    mode, location, spelling, following characters, optional token, next mode
    and next logical location. -/
inductive Lexeme (cfg : Config) :
    Bool → loc → Text → Text → Option PreToken → Bool → loc → Prop
  | newline {b l rest} : Lexeme cfg b l ['\n'] rest none true (nextLine l)
  | space {b l ws rest} : ws ≠ [] → (∀ c ∈ ws, isWs c) →
      Lexeme cfg b l ws rest none b l
  | block {b l body rest l'} : Block rest l body l' →
      Lexeme cfg b l ('/' :: '*' :: body) rest none false l'
  | line {b l body rest l'} : Line rest l body l' →
      Lexeme cfg b l ('/' :: '/' :: body) rest none true l'
  | hash {l line rest tok l'} : '\n' ∉ line → Directive l line tok l' →
      Lexeme cfg true l ('#' :: line ++ ['\n']) rest tok true l'
  | number {b l num rest c} : PPNumber num rest → Numeric num c →
      Lexeme cfg b l num rest (some (.tok (.CONSTANT (c, l)))) false l
  | char {b l opener body rest e xs} : Opening e false opener →
      Body cfg .EncU32 '\'' rest body xs →
      Lexeme cfg b l (opener ++ body) rest (some (.tok (.CONSTANT (.CONST_CHAR e xs, l)))) false l
  | string {b l opener body rest e xs} : Opening e true opener → Body cfg e '"' rest body xs →
      Lexeme cfg b l (opener ++ body) rest (some (.tok (.STRING_LITERAL ((e, xs), l)))) false l
  | punct {b l chars rest t} : PunctStart (chars ++ rest) → Punctuation l chars rest t →
      Lexeme cfg b l chars rest (some (.tok t)) false l
  | word {b l word rest tok} :
      (∀ e str opener tail, Opening e str opener → word ++ rest ≠ opener ++ tail) →
      Identifier word rest → Word cfg l word tok →
      Lexeme cfg b l word rest tok false l

theorem Lexeme.nonempty {cfg b l chars rest tok b' l'}
    (h : Lexeme cfg b l chars rest tok b' l') : chars ≠ [] := by
  cases h with
  | space hn _ => exact hn
  | number hp _ => cases hp <;> simp
  | char _ hb | string _ hb => cases hb <;> simp
  | punct _ hp =>
    obtain ⟨s, mk, hm, rfl, _, _⟩ := hp
    exact (Proof.punct_info l hm).1
  | word _ hi _ => obtain ⟨⟨c, tail, rfl, _⟩, _⟩ := hi; simp
  | _ => simp

theorem Lexeme.ordinary {cfg b l chars rest t b' l'}
    (h : Lexeme cfg b l chars rest (some t) b' l') : Ordinary t := by
  cases h with
  | hash _ hd => cases hd; exact True.intro
  | punct _ hp =>
    obtain ⟨s, mk, hm, _, rfl, _⟩ := hp
    exact (Proof.punct_info l hm).2.1
  | word _ _ hw =>
    cases hw with
    | name => exact True.intro
    | keyword hk => exact Proof.keyword_ordinary l hk
  | _ => exact True.intro

/-- Single-step scanner specification. The EOF rule is the unique
    zero-width match. -/
inductive Match (cfg : Config) (b : Bool) (l : loc) :
    Text → Step → Nat → loc → Prop
  | eof : Match cfg b l [] (.emit (.tok (.EOF ())) [] false) 0 l
  | skip {input cs rest b' n l'} : input = cs ++ rest → n = cs.length →
      Lexeme cfg b l cs rest none b' l' → Match cfg b l input (.skip rest b') n l'
  | emit {input cs rest b' n l' t} : input = cs ++ rest → n = cs.length →
      Lexeme cfg b l cs rest (some t) b' l' → Match cfg b l input (.emit t rest b') n l'

namespace Proof

theorem punct_start {c cs}
    (hb : ∀ tail, c = '/' → cs = '*' :: tail → False)
    (hl : ∀ tail, c = '/' → cs = '/' :: tail → False)
    (hn : ppNumber (c :: cs) = none) : PunctStart (c :: cs) := by
  refine ⟨fun tail he => ?_, fun tail he => ?_, ?_⟩
  · cases he; exact hb _ rfl rfl
  · cases he; exact hl _ rfl rfl
  · intro d tail he; cases he
    cases hd : d.isDigit with
    | false => rfl
    | true => simp [ppNumber, hd] at hn

/-- The initial scanner runs directly mid-line. At the beginning of a line
    the caller first removes whitespace and dispatches directives. -/
def Ready (b : Bool) (cs : Text) : Prop :=
  b = true → ∀ c tail, cs = c :: tail → isWs c = false

set_option maxHeartbeats 1000000 in
theorem initial_sound {cfg fuel input s s' step n b} (hr : Ready b input)
    (h : initialWithFuel cfg fuel input s = .ok ((step, n), s')) :
    Match cfg b (currentLoc s) input step n (currentLoc s') := by
  unfold initialWithFuel at h
  rw [bind_get] at h
  dsimp only at h
  split at h
  · cases h; exact .eof
  · cases h; exact .skip (cs := ['\n']) rfl rfl .newline
  · obtain ⟨⟨rest, k⟩, sm, hm, hh⟩ := bind_ok h
    cases hh
    obtain ⟨body, rfl, hn, hb⟩ := multiline_sound (withErrorStart_ok hm)
    exact .skip (cs := '/' :: '*' :: body) rfl (by simp; omega) (.block hb)
  · obtain ⟨⟨rest, k⟩, sm, hm, hh⟩ := bind_ok h
    cases hh
    obtain ⟨body, rfl, hn, hb⟩ := singleline_sound hm
    exact .skip (cs := '/' :: '/' :: body) rfl (by simp; omega) (.line hb)
  · rename_i c tail _ hblock hline
    split at h
    · rename_i hc
      have hb : b = false := by
        cases b with
        | false => rfl
        | true => have := hr rfl _ _ rfl; simp [hc] at this
      subst b
      rcases hw : tail.span isWs with ⟨ws, rest⟩
      rw [hw] at h; cases h
      obtain ⟨rfl, ha, _⟩ := span_sound hw
      exact .skip (cs := c :: ws) rfl rfl (.space (by simp) (by simp [hc]; exact ha))
    rcases hp : ppNumber (c :: tail) with _ | ⟨num, rest⟩
    case some =>
      rw [hp] at h
      obtain ⟨cst, sm, hn, hh⟩ := bind_ok h
      obtain ⟨rfl, hnum⟩ := number_sound hn
      cases hh
      obtain ⟨hs, hpp⟩ := ppNumber_sound hp
      exact .emit hs rfl (.number hpp hnum)
    rw [hp] at h
    rcases ho : literalPrefix (c :: tail) with _ | ⟨e, _ | _, after⟩
    case some.false =>
      rw [ho] at h
      obtain ⟨⟨xs, rest, k⟩, sm, hl, hh⟩ := bind_ok h
      cases hh
      obtain ⟨opener, he, hop, hw⟩ := opening_sound ho
      obtain ⟨hpos, body, chars, hs, hk, hxs, hb⟩ := literal_sound (withErrorStart_ok hl)
      simp only [List.reverse_nil, List.nil_append] at hxs
      rw [hpos]
      subst xs
      exact .emit (cs := opener ++ body) (by simp [he, hs]) (by simp [hw, hk]) (.char hop hb)
    case some.true =>
      rw [ho] at h
      obtain ⟨⟨xs, rest, k⟩, sm, hl, hh⟩ := bind_ok h
      cases hh
      obtain ⟨opener, he, hop, hw⟩ := opening_sound ho
      obtain ⟨hpos, body, chars, hs, hk, hxs, hb⟩ := literal_sound (withErrorStart_ok hl)
      simp only [List.reverse_nil, List.nil_append] at hxs
      rw [hpos]
      subst xs
      exact .emit (cs := opener ++ body) (by simp [he, hs]) (by simp [hw, hk]) (.string hop hb)
    rw [ho] at h
    rcases hpun : punctuatorWithLength (c :: tail) with _ | ⟨mk, rest, k⟩
    case some =>
      rw [hpun] at h; cases h
      obtain ⟨chars, hs, hw, hpunct⟩ := punctuation_sound (currentLoc s) hpun
      exact .emit hs hw (.punct (hs ▸ punct_start hblock hline hp) hpunct)
    rw [hpun] at h
    dsimp only at h
    split at h; case isFalse => cases h
    rename_i hc
    rcases hi : (c :: tail).span isIdentChar with ⟨id, rest⟩
    rw [hi] at h; dsimp only at h
    obtain ⟨hs, hid⟩ := span_identifier hc hi
    rw [hs] at ho
    have noOpening : ∀ e str opener suffix, Opening e str opener → id ++ rest ≠ opener ++ suffix := by
      intro e str opener suffix hop he
      rw [he, opening_complete hop] at ho
      cases ho
    split at h
    · rename_i he; cases h
      simp at he
      exact .skip hs rfl (.word noOpening hid (.extension he.1 he.2))
    · rename_i he
      obtain ⟨t, sm, ht, hh⟩ := bind_ok h
      cases hh
      obtain ⟨hl, hw⟩ := ident_sound he ht
      rw [hl]
      exact .emit hs rfl (.word noOpening hid hw)

end Proof
end LCC.Cparser.Lexer
