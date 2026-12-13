/- Maximal preprocessing numbers and the three numeric-constant grammars. -/
import LCC.Cparser.LexerProof.Common

namespace LCC.Cparser.Lexer

def IsPPChar (sign : Bool) (c : Char) : Prop :=
  c.isAlphanum ∨ c = '_' ∨ c = '.' ∨ (sign = true ∧ (c = '+' ∨ c = '-'))

/-- A maximal suffix of a pp-number. Signs need an immediately preceding
    exponent letter, even before integer/float disambiguation. -/
inductive PPTail : Bool → Text → Text → Prop
  | stop {sign rest} : (∀ c cs, rest = c :: cs → ¬ IsPPChar sign c) → PPTail sign [] rest
  | more {sign c cs rest} : IsPPChar sign c →
      PPTail (c == 'e' || c == 'E' || c == 'p' || c == 'P') cs rest →
      PPTail sign (c :: cs) rest

inductive PPNumber : Text → Text → Prop
  | digit {d cs rest} : d.isDigit → PPTail false cs rest → PPNumber (d :: cs) rest
  | point {d cs rest} : d.isDigit → PPTail false cs rest → PPNumber ('.' :: d :: cs) rest

def Digits (p : Char → Bool) (ds : Text) : Prop := ∀ d ∈ ds, p d = true

inductive IntDigits : Text → Prop
  | decimal {d ds} : isNonzeroDigit d → Digits isDigit ds → IntDigits (d :: ds)
  | octal {ds} : Digits isOctalDigit ds → IntDigits ('0' :: ds)
  | hex {x ds} : (x = 'x' ∨ x = 'X') → ds ≠ [] → Digits isHexDigit ds →
      IntDigits ('0' :: x :: ds)

inductive Exponent (lo hi : Char) : Text → Option String → Prop
  | none : Exponent lo hi [] none
  | exp {e sign ds} : (e = lo ∨ e = hi) → (sign = [] ∨ sign = ['+'] ∨ sign = ['-']) →
      ds ≠ [] → Digits isDigit ds →
      Exponent lo hi (e :: sign ++ ds) (some (String.ofList (sign ++ ds)))

inductive FloatSuffix : Text → Option String → Prop
  | none : FloatSuffix [] none
  | someChar {c} : (c = 'f' ∨ c = 'l' ∨ c = 'F' ∨ c = 'L') →
      FloatSuffix [c] (some (String.singleton c))

/-- A mantissa needs at least one digit on either side of an optional point. -/
inductive Mantissa (p : Char → Bool) : Text → Text → Text → Prop
  | digits {ds} : ds ≠ [] → Digits p ds → Mantissa p ds ds []
  | point {ds fs} : ¬ (ds = [] ∧ fs = []) → Digits p ds → Digits p fs →
      Mantissa p (ds ++ '.' :: fs) ds fs

/-- Classification and the exact spelling captured in each payload field.
    The integer suffix inventory and optional capture convention are shared
    with the scanner. -/
inductive Numeric : Text → constant → Prop
  | integer {body suffix} : IntDigits body → String.ofList suffix ∈ integerSuffixes →
      Numeric (body ++ suffix) (.CONST_INT (String.ofList (body ++ suffix)))
  | decimal {ds fs exp suffix ex su} :
      ¬ (ds = [] ∧ fs = []) → Digits isDigit ds → Digits isDigit fs →
      Exponent 'e' 'E' exp ex → FloatSuffix suffix su →
      Numeric (ds ++ '.' :: fs ++ exp ++ suffix)
        (.CONST_FLOAT ⟨false, optStr ds, optStr fs, ex, su⟩)
  | scientific {ds exp suffix ex su} :
      ds ≠ [] → Digits isDigit ds → Exponent 'e' 'E' exp (some ex) → FloatSuffix suffix su →
      Numeric (ds ++ exp ++ suffix)
        (.CONST_FLOAT ⟨false, some (String.ofList ds), none, some ex, su⟩)
  | hex {x mant ds fs exp suffix ex su} : (x = 'x' ∨ x = 'X') →
      Mantissa isHexDigit mant ds fs → Exponent 'p' 'P' exp (some ex) → FloatSuffix suffix su →
      Numeric ('0' :: x :: mant ++ exp ++ suffix)
        (.CONST_FLOAT ⟨true, optStr ds, optStr fs, some ex, su⟩)

namespace Proof

theorem ppTail_sound {cs acc sign num rest} (h : ppNumber.go acc sign cs = (num, rest)) :
    ∃ tail, cs = tail ++ rest ∧ num = acc.reverse ++ tail ∧ PPTail sign tail rest := by
  induction cs generalizing acc sign with
  | nil => rw [ppNumber.go] at h; cases h; exact ⟨[], rfl, by simp, .stop (by simp)⟩
  | cons c cs ih =>
    rw [ppNumber.go] at h
    split at h
    · rename_i hc
      obtain ⟨tail, rfl, hn, ht⟩ := ih h
      exact ⟨c :: tail, rfl, by simp [hn], .more (by simpa [IsPPChar, or_assoc, and_assoc] using hc) ht⟩
    · rename_i hc
      cases h
      refine ⟨[], rfl, by simp, .stop ?_⟩
      intro d ds he; cases he; simpa [IsPPChar, or_assoc, and_assoc] using hc

theorem ppNumber_sound {cs num rest} (h : ppNumber cs = some (num, rest)) :
    cs = num ++ rest ∧ PPNumber num rest := by
  unfold ppNumber at h
  split at h
  · split at h; case isFalse => cases h
    rename_i d r hd
    simp only at h
    rcases hg : ppNumber.go [] false r with ⟨bs, ys⟩; rw [hg] at h
    obtain ⟨tail, rfl, ht, hs⟩ := ppTail_sound hg
    simp at ht; subst_vars; cases h; exact ⟨rfl, .point hd hs⟩
  · split at h; case isFalse => cases h
    rename_i d r _ hd
    simp only at h
    rcases hg : ppNumber.go [] false r with ⟨bs, ys⟩; rw [hg] at h
    obtain ⟨tail, rfl, ht, hs⟩ := ppTail_sound hg
    simp at ht; subst_vars; cases h; exact ⟨rfl, .digit hd hs⟩
  · cases h

theorem intDigits_sound {cs suffix} (h : integerBody cs = some suffix) :
    ∃ body, cs = body ++ suffix ∧ IntDigits body := by
  unfold integerBody at h
  split at h
  · rename_i x rest
    split at h
    · rename_i hx
      rcases hs : rest.span isHexDigit with ⟨ds, tail⟩
      rw [hs] at h; dsimp only at h
      split at h; case isTrue => cases h
      rename_i hn; cases h
      obtain ⟨rfl, hd, _⟩ := span_sound hs
      exact ⟨_, rfl, .hex (by simpa using hx) (by simpa using hn) hd⟩
    · cases h
      exact ⟨'0' :: (x :: rest).takeWhile isOctalDigit,
        by simp, .octal (List.all_eq_true.mp List.all_takeWhile)⟩
  · cases h; exact ⟨['0'], rfl, .octal (by simp [Digits])⟩
  · split at h; case isFalse => cases h
    rename_i c rest _ _ hd; cases h
    exact ⟨c :: List.takeWhile isDigit rest, by simp, .decimal hd (List.all_eq_true.mp List.all_takeWhile)⟩
  · cases h

theorem integer_sound {cs} (h : isIntegerConstant cs) :
    Numeric cs (.CONST_INT (String.ofList cs)) := by
  unfold isIntegerConstant at h
  split at h; case h_2 => cases h
  rename_i hs
  obtain ⟨body, rfl, hd⟩ := intDigits_sound hs
  exact .integer hd (by simpa using h)

theorem exponent_sound {lo hi cs ex rest} (h : scanExponent lo hi cs = (ex, rest)) :
    ∃ exp, cs = exp ++ rest ∧ Exponent lo hi exp ex := by
  unfold scanExponent at h
  split at h
  · rename_i e tail
    split at h
    · rename_i he
      have hs : ∀ sign r, (match tail with
          | s :: r => if s == '+' || s == '-' then ([s], r) else ([], tail)
          | [] => ([], tail)) = (sign, r) →
          tail = sign ++ r ∧ (sign = [] ∨ sign = ['+'] ∨ sign = ['-']) := by
        intro sign r hr
        split at hr
        · split at hr
          · rename_i hc; cases hr; simp at hc; simp [hc]
          · cases hr; simp
        · cases hr; simp
      split at h; rename_i hsign
      split at h; rename_i hds
      split at h
      · cases h; exact ⟨[], rfl, .none⟩
      · rename_i hn
        cases h
        obtain ⟨hh, hsg⟩ := hs _ _ hsign
        obtain ⟨hr, hd, _⟩ := span_sound hds
        subst_vars
        exact ⟨e :: _ ++ _, by simp, .exp (by simpa using he) hsg (by simpa using hn) hd⟩
    · cases h; exact ⟨[], rfl, .none⟩
  · cases h; exact ⟨[], rfl, .none⟩

theorem suffix_sound {cs su} (h : scanFloatSuffix cs = (su, [])) : FloatSuffix cs su := by
  unfold scanFloatSuffix at h
  split at h
  · split at h; case isFalse => cases h
    rename_i hc; cases h
    exact .someChar (by simpa [or_assoc] using hc)
  · cases h; exact .none

theorem decimal_sound {cs fi} (h : decimalFloat cs = some fi) :
    Numeric cs (.CONST_FLOAT fi) := by
  unfold decimalFloat at h
  split at h; rename_i h1
  obtain ⟨rfl, hd, _⟩ := span_sound h1
  split at h
  · split at h; rename_i h2
    obtain ⟨rfl, hf, _⟩ := span_sound h2
    split at h; case isTrue => cases h
    rename_i hn
    split at h; rename_i hx
    split at h; rename_i hs
    split at h; case isFalse => cases h
    rename_i hz; cases h
    obtain rfl := List.isEmpty_iff.mp hz
    obtain ⟨exp, rfl, he⟩ := exponent_sound hx
    simpa [List.append_assoc] using
      Numeric.decimal (by simpa using hn) hd hf he (suffix_sound hs)
  · split at h; case isTrue => cases h
    rename_i hn
    split at h; case h_1 => cases h
    rename_i hx
    split at h; rename_i hs
    split at h; case isFalse => cases h
    rename_i hz; cases h
    obtain rfl := List.isEmpty_iff.mp hz
    obtain ⟨exp, rfl, he⟩ := exponent_sound hx
    simpa [List.append_assoc] using
      Numeric.scientific (by simpa using hn) hd he (suffix_sound hs)

theorem hex_sound {cs fi} (h : hexFloat cs = some fi) :
    Numeric cs (.CONST_FLOAT fi) := by
  unfold hexFloat at h
  split at h; case h_2 => cases h
  rename_i x r
  split at h; case isFalse => cases h
  rename_i hx
  split at h; rename_i ds r1 h1
  obtain ⟨rfl, hd, _⟩ := span_sound h1
  have hmant : ∀ fs r3 dot, (match r1 with
      | '.' :: r2 => let (f, r3) := r2.span isHexDigit; (f, r3, true)
      | _ => ([], r1, false)) = (fs, r3, dot) →
      ¬ ((dot && ds.isEmpty && fs.isEmpty) || (!dot && ds.isEmpty)) = true →
      ∃ m, ds ++ r1 = m ++ r3 ∧ Mantissa isHexDigit m ds fs := by
    intro fs r3 dot he hn
    split at he
    · split at he; rename_i hh
      cases he
      obtain ⟨rfl, hf, _⟩ := span_sound hh
      exact ⟨_, by simp, .point (by simpa using hn) hd hf⟩
    · cases he; exact ⟨_, rfl, .digits (by simpa using hn) hd⟩
  split at h
  rename_i fs r3 dot ha
  split at h; case isTrue => cases h
  rename_i hn
  obtain ⟨m, hm, hd'⟩ := hmant _ _ _ ha hn
  split at h; case h_1 => cases h
  rename_i he
  split at h; rename_i hs
  split at h; case isFalse => cases h
  rename_i hz; cases h
  obtain rfl := List.isEmpty_iff.mp hz
  obtain ⟨exp, rfl, hexp⟩ := exponent_sound he
  rw [hm]
  simpa [List.append_assoc] using
    Numeric.hex (x := x) (by simpa using hx) hd' hexp (suffix_sound hs)

theorem number_sound {cs s s' c} (h : numberConstant cs s = .ok (c, s')) :
    s' = s ∧ Numeric cs c := by
  unfold numberConstant at h
  split at h
  · rename_i hi; cases h; exact ⟨rfl, integer_sound hi⟩
  cases hd : decimalFloat cs with
  | some fi => rw [hd] at h; cases h; exact ⟨rfl, decimal_sound hd⟩
  | none =>
    rw [hd] at h
    cases hx : hexFloat cs with
    | some fi => rw [hx] at h; cases h; exact ⟨rfl, hex_sound hx⟩
    | none => rw [hx] at h; cases h

end Proof
end LCC.Cparser.Lexer
