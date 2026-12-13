/- Escapes, literal encoding, exact source consumption and spelling. -/
import LCC.Cparser.LexerProof.Common

namespace LCC.Cparser.Lexer

/-- Forward order of character codes inserted by one source character.
    Hexadecimal, octal and mnemonic escapes bypass re-encoding. -/
def units (cfg : Config) (e : encoding) : Chr → List char_code
  | .Esc x => [x]
  | .Chr x =>
    match e with
    | .EncNone | .EncUTF8 =>
      if x ≤ 0x7f then [x]
      else if x ≤ 0x7ff then [0xc0 ||| (x >>> 6), 0x80 ||| (x &&& 63)]
      else if x ≤ 0xffff then
        [0xe0 ||| (x >>> 12), 0x80 ||| ((x >>> 6) &&& 63), 0x80 ||| (x &&& 63)]
      else [0xf0 ||| (x >>> 18), 0x80 ||| ((x >>> 12) &&& 63),
            0x80 ||| ((x >>> 6) &&& 63), 0x80 ||| (x &&& 63)]
    | .EncU32 => [x]
    | .EncU16 | .EncWide =>
      if e = .EncWide ∧ cfg.wcharSize ≠ 2 then [x]
      else if x ≤ 0xffff then [x]
      else [0xd800 ||| ((x - 0x10000) >>> 10), 0xdc00 ||| ((x - 0x10000) &&& 1023)]

/-- Grammar of a single source character, indexed by the as-yet unconsumed
    suffix to enforce the greedy digit limits. -/
inductive Spelling : Text → Text → Chr → Prop
  | plain {c rest} : c ≠ '\\' ∨ rest = [] → Spelling [c] rest (.Chr c.toNat)
  | simple {c rest} : isSimpleEscape c → Spelling ['\\', c] rest (.Esc (convertEscape c))
  | octal {ds rest} : ds ≠ [] → ds.length ≤ 3 → (∀ d ∈ ds, isOctalDigit d) →
      (ds.length = 3 ∨ ∀ c tail, rest = c :: tail → isOctalDigit c = false) →
      Spelling ('\\' :: ds) rest (.Esc (natOfDigits 8 ds))
  | hex {ds rest} : ds ≠ [] → (∀ d ∈ ds, isHexDigit d) →
      (∀ c tail, rest = c :: tail → isHexDigit c = false) → natOfDigits 16 ds < 2^64 →
      Spelling ('\\' :: 'x' :: ds) rest (.Esc (natOfDigits 16 ds))
  | universal {u ds rest} :
      ((u = 'u' ∧ ds.length = 4) ∨ (u = 'U' ∧ ds.length = 8)) →
      (∀ d ∈ ds, isHexDigit d) → validUniversalCharacter (natOfDigits 16 ds) →
      Spelling ('\\' :: u :: ds) rest (.Chr (natOfDigits 16 ds))

/-- A literal body including the closing quote. -/
inductive Body (cfg : Config) (e : encoding) (q : Char) (rest : Text) :
    Text → List char_code → Prop
  | stop : Body cfg e q rest [q] []
  | char {c cs tail x xs} : c ≠ q → c ≠ '\n' →
      Spelling (c :: cs) (tail ++ rest) x → Body cfg e q rest tail xs →
      Body cfg e q rest (c :: cs ++ tail) (units cfg e x ++ xs)

/-- Admissible opening spellings, excluding UTF-8 character literals. -/
def Opening (e : encoding) (string : Bool) (opener : Text) : Prop :=
  (e = .EncUTF8 → string = true) ∧
    opener = (encodingToString e).toList ++ [if string then '"' else '\'']

namespace Proof

theorem addChar_sound (cfg : Config) (e : encoding) (x : Chr) (acc : List char_code) :
    (addChar cfg e x acc).reverse = acc.reverse ++ units cfg e x := by
  cases x <;> cases e <;> simp [addChar, units, addCharUtf8, addCharUtf16] <;>
    repeat' first | split | rfl

theorem checkUtf8_sound {min x s s' v}
    (h : checkUtf8 min x s = .ok (v, s')) :
    v = .Chr x ∧ currentLoc s' = currentLoc s := by
  unfold checkUtf8 at h
  split at h <;> simp only [bind_warning] at h <;>
    split at h <;> simp only [bind_warning, pure_apply] at h <;>
    cases h <;> exact ⟨rfl, rfl⟩

theorem character_sound {input x rest n s s'}
    (h : charWithLength input s = .ok ((x, rest, n), s')) :
    currentLoc s' = currentLoc s ∧
    ∃ c cs, input = c :: cs ++ rest ∧ n = cs.length + 1 ∧ Spelling (c :: cs) rest x := by
  unfold charWithLength at h
  split at h
  · rename_i tail
    rcases ht : takeUpTo 4 isHexDigit tail with ⟨ds, after⟩
    rw [ht] at h; dsimp only at h
    split at h; case isFalse => cases h
    rename_i hn
    split at h; case isFalse => cases h
    rename_i hv
    cases h
    obtain ⟨rfl, hd, _, _⟩ := takeUpTo_sound ht
    exact ⟨rfl, '\\', 'u' :: ds, rfl, by simp [hn], .universal (.inl ⟨rfl, hn⟩) hd hv⟩
  · rename_i tail
    rcases ht : takeUpTo 8 isHexDigit tail with ⟨ds, after⟩
    rw [ht] at h; dsimp only at h
    split at h; case isFalse => cases h
    rename_i hn
    split at h; case isFalse => cases h
    rename_i hv
    cases h
    obtain ⟨rfl, hd, _, _⟩ := takeUpTo_sound ht
    exact ⟨rfl, '\\', 'U' :: ds, rfl, by simp [hn], .universal (.inr ⟨rfl, hn⟩) hd hv⟩
  · rename_i tail
    rcases ht : tail.span isHexDigit with ⟨ds, after⟩
    rw [ht] at h; dsimp only at h
    split at h; case isTrue => cases h
    rename_i hn
    split at h; case isTrue => cases h
    rename_i hv
    cases h
    obtain ⟨rfl, hd, he⟩ := span_sound ht
    exact ⟨rfl, '\\', 'x' :: ds, rfl, rfl, .hex (by simpa using hn) hd he (by omega)⟩
  · split at h
    · rename_i hc
      rename_i c tail _ _ _
      rcases ht : takeUpTo 3 isOctalDigit (c :: tail) with ⟨ds, after⟩
      rw [ht] at h; cases h
      obtain ⟨hs, hd, hn, he⟩ := takeUpTo_sound ht
      have pos : ds ≠ [] := by
        intro hz; subst ds
        rcases he with he | he
        · cases he
        · have := he _ _ hs.symm
          simp [hc] at this
      exact ⟨rfl, '\\', ds, by rw [hs]; rfl, rfl, .octal pos hn hd he⟩
    · split at h; case isFalse => cases h
      rename_i hc; cases h
      exact ⟨rfl, '\\', [_], rfl, rfl, .simple hc⟩
  · rename_i c tail _ _ _ hf
    have hp : c ≠ '\\' ∨ tail = [] := by
      by_cases h₁ : c = '\\'
      · right; cases tail with
        | nil => rfl
        | cons => subst c; exact False.elim (hf _ _ rfl rfl)
      · exact .inl h₁
    split at h
    · cases h; exact ⟨rfl, c, [], rfl, rfl, .plain hp⟩
    · obtain ⟨v, sm, hc, hh⟩ := bind_ok h
      obtain ⟨rfl, hl⟩ := checkUtf8_sound hc
      cases hh; exact ⟨hl, c, [], rfl, rfl, .plain hp⟩
  · cases h

theorem literal_sound {cfg e q msg exhausted fuel input acc off chars rest n s s'}
    (h : literalWithLength cfg e q msg exhausted fuel input acc off s =
      .ok ((chars, rest, n), s')) :
    currentLoc s' = currentLoc s ∧
    ∃ spelling xs, input = spelling ++ rest ∧ n = off + spelling.length ∧
      chars = acc.reverse ++ xs ∧ Body cfg e q rest spelling xs := by
  induction fuel generalizing input acc off s with
  | zero => rw [literalWithLength] at h; cases h
  | succ fuel ih =>
    rw [literalWithLength.eq_def] at h
    dsimp only at h
    split at h
    · cases h
    · cases h
    · rename_i c tail hn
      split at h
      · rename_i he
        have := beq_iff_eq.mp he
        subst c; cases h
        exact ⟨rfl, [q], [], rfl, rfl, by simp, .stop⟩
      · rename_i he
        obtain ⟨⟨x, after, w⟩, sm, hc, hr⟩ := bind_ok h
        obtain ⟨hl, d, cs, hs, hw, hx⟩ := character_sound hc
        obtain ⟨hl', body, xs, rfl, hlen, hchars, hb⟩ := ih hr
        simp only [List.cons_append, List.cons.injEq] at hs
        obtain ⟨rfl, rfl⟩ := hs
        refine ⟨hl'.trans hl, c :: cs ++ body, units cfg e x ++ xs, by simp, ?_, ?_, ?_⟩
        · simp at hlen ⊢; omega
        · simp [hchars, addChar_sound]
        · exact .char (by simpa using he) hn hx hb

theorem opening_sound {input e str rest}
    (h : literalPrefix input = some (e, str, rest)) :
    ∃ opener, input = opener ++ rest ∧ Opening e str opener ∧
    opener.length = (if e == .EncNone then 1 else if str && e == .EncUTF8 then 3 else 2) := by
  unfold literalPrefix at h
  split at h <;> cases h <;>
    refine ⟨_, rfl, ⟨?_, rfl⟩, rfl⟩ <;> simp

theorem opening_complete {e str opener} (h : Opening e str opener) (rest : Text) :
    literalPrefix (opener ++ rest) = some (e, str, rest) := by
  obtain ⟨he, rfl⟩ := h
  cases e <;> cases str <;> first | rfl | exact False.elim (Bool.noConfusion (he rfl))

end Proof
end LCC.Cparser.Lexer
