/- Relate forward character payloads to standard Unicode encodings. -/
import LCC.Cparser.LexerProof.Bytes
import LCC.Cparser.LexerProof.Extract

namespace LCC.Cparser.Lexer
namespace Proof

theorem low6 (n : Nat) : n &&& 63 = n % 64 := Nat.and_two_pow_sub_one_eq_mod n 6

theorem continuation (n : Nat) : 128 ||| (n % 64) = 128 + (n % 64) :=
  (Nat.two_pow_add_eq_or_of_lt (i := 7) (b := n % 64) (by omega) 1).symm

theorem lead2 {n : Nat} (h : n < 32) : 192 ||| n = 192 + n :=
  (Nat.two_pow_add_eq_or_of_lt (i := 5) h 6).symm

theorem lead3 {n : Nat} (h : n < 16) : 224 ||| n = 224 + n :=
  (Nat.two_pow_add_eq_or_of_lt (i := 4) h 14).symm

theorem lead4 {n : Nat} (h : n < 8) : 240 ||| n = 240 + n :=
  (Nat.two_pow_add_eq_or_of_lt (i := 3) h 30).symm

/-- Lean's canonical UTF-8 encoder, including astral scalars, gives exactly
    the code units stored for an unescaped character or a UCN. -/
theorem units_utf8 (cfg : Config) (c : Char) :
    units cfg .EncUTF8 (.Chr c.toNat) = (String.utf8EncodeChar c).map UInt8.toNat := by
  have hv : c.toNat.isValidChar := c.valid
  unfold Nat.isValidChar at hv
  unfold String.utf8EncodeChar
  rw [show c.val.toNat = c.toNat by rfl]
  simp only [units, Nat.shiftRight_eq_div_pow, low6, continuation]
  split
  · simp only [List.map_cons, List.map_nil, UInt8.toNat_ofNat', Nat.reducePow, char_code, List.cons.injEq, and_true]
    omega
  split
  · rw [lead2 (by omega)]
    simp only [List.map_cons, List.map_nil, UInt8.toNat_ofNat', Nat.reducePow, char_code, List.cons.injEq, and_true]
    exact ⟨by omega, by omega⟩
  split
  · rw [lead3 (by omega)]
    simp only [List.map_cons, List.map_nil, UInt8.toNat_ofNat', Nat.reducePow, char_code, List.cons.injEq, and_true]
    exact ⟨by omega, by omega, by omega⟩
  · rw [lead4 (by omega)]
    simp only [List.map_cons, List.map_nil, UInt8.toNat_ofNat', Nat.reducePow, char_code, List.cons.injEq, and_true]
    exact ⟨by omega, by omega, by omega, by omega⟩

def utf16 (v : Nat) : List Nat :=
  if v < 65536 then [v]
  else [0xd800 + (v - 65536) / 1024, 0xdc00 + (v - 65536) % 1024]

theorem units_utf16 (cfg : Config) (c : Char) :
    units cfg .EncU16 (.Chr c.toNat) = utf16 c.toNat := by
  have hv : c.toNat.isValidChar := c.valid
  unfold Nat.isValidChar at hv
  simp [units, utf16, Nat.shiftRight_eq_div_pow]
  split
  · rw [if_pos (by omega)]
  · rw [if_neg (by omega)]
    simp only [List.cons.injEq, and_true]
    exact ⟨(Nat.two_pow_add_eq_or_of_lt (i := 10)
        (b := (c.toNat - 65536) / 1024) (by omega) 54).symm,
      by
        rw [show ∀ n : Nat, n &&& 1023 = n % 1024 from
          fun n => Nat.and_two_pow_sub_one_eq_mod n 10]
        exact (Nat.two_pow_add_eq_or_of_lt (i := 10)
          (b := (c.toNat - 65536) % 1024) (by omega) 55).symm⟩

theorem scalar_valid {chars rest v} (h : Spelling chars rest (.Chr v)) :
    v.isValidChar := by
  cases h with
  | plain => exact Char.valid _
  | universal _ _ hv =>
    simp [validUniversalCharacter] at hv
    unfold Nat.isValidChar
    omega

theorem octal_value {ds : Text} (h : ∀ c ∈ ds, isOctalDigit c)
    (hlen : ds.length ≤ 3) : natOfDigits 8 ds < 512 := by
  have hd : ∀ c ∈ ds, digitVal c < 8 := by
    intro c hc
    have ho := h c hc
    simp [isOctalDigit, Char.le_def, UInt32.le_iff_toNat_le] at ho
    unfold digitVal
    have : c.isDigit := by simp [Char.isDigit, UInt32.le_iff_toNat_le]; omega
    rw [if_pos this]
    rw [show '0'.toNat = 48 by rfl]; omega
  rcases ds with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, tail⟩⟩⟩⟩ <;>
    simp [natOfDigits] at hd hlen ⊢ <;> omega

theorem escape_bound {chars rest v} (h : Spelling chars rest (.Esc v)) : v < 2^64 := by
  cases h with
  | hex _ _ _ hv => exact hv
  | octal _ hn ho _ => have := octal_value ho hn; omega
  | @simple c _ _ =>
    have hv : c.toNat.isValidChar := c.valid
    unfold Nat.isValidChar at hv
    unfold convertEscape
    split <;> omega

end Proof
/-- Canonical code units for genuine Unicode scalars. Escape values are
    handled separately because C escapes can be larger than a code unit. -/
def encodedScalar (cfg : Config) (e : encoding) (c : Char) : List Nat :=
  match e with
  | .EncNone | .EncUTF8 => (String.utf8EncodeChar c).map UInt8.toNat
  | .EncU16 => Proof.utf16 c.toNat
  | .EncU32 => [c.toNat]
  | .EncWide => if cfg.wcharSize = 2 then Proof.utf16 c.toNat else [c.toNat]

inductive Encoded (cfg : Config) (e : encoding) : Chr → List Nat → Prop
  | scalar (c : Char) : Encoded cfg e (.Chr c.toNat) (encodedScalar cfg e c)
  | raw {v} : v < 2^64 → Encoded cfg e (.Esc v) [v]

theorem Spelling.units_encoded {chars rest x} (h : Spelling chars rest x) (cfg e) :
    Encoded cfg e x (units cfg e x) := by
  cases x with
  | Esc => exact .raw (Proof.escape_bound h)
  | Chr v =>
    have he := Proof.valid_toNat (Proof.scalar_valid h)
    have hu : ∀ c : Char, units cfg e (.Chr c.toNat) = encodedScalar cfg e c := by
      intro c
      cases e with
      | EncNone | EncUTF8 => exact Proof.units_utf8 cfg c
      | EncU16 => exact Proof.units_utf16 cfg c
      | EncU32 => rfl
      | EncWide =>
        by_cases hw : cfg.wcharSize = 2
        · simpa [units, encodedScalar, hw] using Proof.units_utf16 cfg c
        · simp [units, encodedScalar, hw]
    rw [← he, hu]
    exact .scalar _

theorem Encoded.bound {cfg e x ys} (h : Encoded cfg e x ys) : ∀ y ∈ ys, y < 2^64 := by
  cases h with
  | raw hv => simp [hv]
  | scalar c =>
    have hv : c.toNat.isValidChar := c.valid
    unfold Nat.isValidChar at hv
    have h16 : ∀ y ∈ Proof.utf16 c.toNat, y < 2^64 := by
      unfold Proof.utf16
      split <;> simp <;> omega
    have h32 : ∀ y ∈ [c.toNat], y < 2^64 := by simp; omega
    cases e with
    | EncNone | EncUTF8 =>
      intro y hy
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp hy
      have := b.toNat_lt
      omega
    | EncU16 => exact h16
    | EncU32 => exact h32
    | EncWide =>
      unfold encodedScalar
      dsimp only
      split <;> assumption

theorem Body.bound {cfg e q rest chars xs} (h : Body cfg e q rest chars xs) :
    ∀ x ∈ xs, x < 2^64 := by
  induction h with
  | stop => simp
  | char _ _ hs _ ih =>
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact (hs.units_encoded cfg e).bound _ hx
    · exact ih _ hx


/-- A source character constant can never have the string-only u8 prefix.
    Both string and character payloads fit in unsigned 64-bit words. -/
def LiteralPayload : PreToken → Prop
  | .tok (.CONSTANT (.CONST_CHAR e xs, _)) => e ≠ .EncUTF8 ∧ ∀ x ∈ xs, x < 2^64
  | .tok (.STRING_LITERAL ((_, xs), _)) => ∀ x ∈ xs, x < 2^64
  | _ => True

private theorem fixed_payload {t} (h : FixedSymbol t) : LiteralPayload (.tok t) := by
  cases t <;> first | exact True.intro | exact False.elim h

theorem Lexeme.payload {cfg b l chars rest t b' l'}
    (h : Lexeme cfg b l chars rest (some t) b' l') : LiteralPayload t := by
  cases h with
  | hash _ hd => cases hd; exact True.intro
  | number _ hn => cases hn <;> exact True.intro
  | char hop hb => exact ⟨fun he => Bool.noConfusion (hop.1 he), hb.bound⟩
  | string _ hb => exact hb.bound
  | word _ _ hw =>
    cases hw with
    | name => exact True.intro
    | keyword hk => exact fixed_payload (Proof.keyword_info _ hk).2
  | punct _ hp =>
    obtain ⟨_, _, hm, _, rfl, _⟩ := hp
    exact fixed_payload (Proof.punct_info _ hm).2.2

theorem tokenize_payload {filename text ts} (h : tokenize filename text = .ok ts) :
    ∀ t ∈ ts, LiteralPayload t := by
  intro t ht
  by_cases he : t = eofToken
  · subst t; exact True.intro
  obtain ⟨left, right, rfl⟩ := List.append_of_mem ht
  obtain ⟨_, _, _, _, _, _, _, _, _, hl, _⟩ := tokenize_at h he
  exact hl.payload

end LCC.Cparser.Lexer
