/- Identifier and keyword resolution. Longest punctuator matching. -/
import LCC.Cparser.LexerProof.Common

namespace LCC.Cparser.Lexer

open LCC.Cparser.Parser (token)

/-- The parser's three classified identifier tokens are reserved for the
    pre-parser. EOF is the final marker and cannot be a regular token. -/
def Ordinary : PreToken → Prop
  | .tok (.EOF _) | .tok (.VAR_NAME _) | .tok (.TYPEDEF_NAME _) | .tok (.OTHER_NAME _) => False
  | _ => True

def Identifier (word rest : Text) : Prop :=
  (∃ c cs, word = c :: cs ∧ isIdentNondigit c) ∧
  (∀ c ∈ word, isIdentChar c) ∧ (∀ c cs, rest = c :: cs → isIdentChar c = false)

inductive Word (cfg : Config) (l : loc) (word : Text) : Option PreToken → Prop
  | extension : cfg.ignoreExtension → String.ofList word = "__extension__" → Word cfg l word none
  | keyword {mk} : lexicon (String.ofList word) = some mk → Word cfg l word (some (.tok (mk l)))
  | name : (cfg.ignoreExtension → String.ofList word ≠ "__extension__") →
      isReservedKeyword (String.ofList word) = false → lexicon (String.ofList word) = none →
      word ≠ ['$'] → Word cfg l word (some (.name (String.ofList word) l))

/-- The selected punctuator is a table entry at least as long as every
    other entry matching the same input. -/
def Punctuation (l : loc) (chars rest : Text) (t : token) : Prop :=
  ∃ s mk, (s, mk) ∈ punctuators ∧ chars = s.toList ∧ t = mk l ∧
    ∀ name f, (name, f) ∈ punctuators → name.toList <+: chars ++ rest →
      name.toList.length ≤ chars.length

/-- Table entries cannot stand for any token carrying a lexical payload. -/
def FixedSymbol : token → Prop
  | .CONSTANT _ | .STRING_LITERAL _ | .PRAGMA _ => False
  | _ => True

namespace Proof

set_option maxHeartbeats 2000000 in
theorem keyword_info {id mk} (l : loc) (h : lexicon id = some mk) :
    Ordinary (.tok (mk l)) ∧ FixedSymbol (mk l) := by
  unfold lexicon at h
  split at h <;> cases h <;> exact ⟨True.intro, True.intro⟩

theorem keyword_ordinary {id mk} (l : loc) (h : lexicon id = some mk) :
    Ordinary (.tok (mk l)) := (keyword_info l h).1

theorem span_identifier {c tail word rest} (hc : isIdentNondigit c)
    (h : (c :: tail).span isIdentChar = (word, rest)) :
    c :: tail = word ++ rest ∧ Identifier word rest := by
  obtain ⟨he, ha, hs⟩ := span_sound h
  refine ⟨he, ?_, ha, hs⟩
  cases word with
  | nil =>
    have := hs _ _ he.symm
    simp [isIdentChar, hc] at this
  | cons d ds => cases he; exact ⟨_, _, rfl, hc⟩

theorem ident_sound {cfg : Config} {word s t s'}
    (he : ¬ (cfg.ignoreExtension && String.ofList word == "__extension__") = true)
    (h : identOrKeyword word s = .ok (t, s')) :
    currentLoc s' = currentLoc s ∧ Word cfg (currentLoc s) word (some t) := by
  unfold identOrKeyword at h
  rw [bind_get] at h
  dsimp only at h
  split at h; case isTrue => cases h
  rename_i hr
  cases hl : lexicon (String.ofList word) with
  | some mk => rw [hl] at h; cases h; exact ⟨rfl, .keyword hl⟩
  | none =>
    rw [hl] at h; dsimp only at h
    split at h; case isTrue => cases h
    rename_i hn
    split at h <;> cases h <;>
      exact ⟨rfl, .name (by simpa using he) (by simpa using hr) hl (by simpa using hn)⟩

abbrev Entry := String × (loc → token)
def width (a : Entry) := a.1.toList.length

set_option maxHeartbeats 2000000 in
theorem ordered : punctuators.Pairwise (fun a b => width b ≤ width a) := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem punct_info {s mk} (l : loc) (h : (s, mk) ∈ punctuators) :
    s.toList ≠ [] ∧ Ordinary (.tok (mk l)) ∧ FixedSymbol (mk l) := by
  simp only [punctuators, List.mem_cons, List.not_mem_nil, or_false] at h
  repeat' rcases h with h | h
  all_goals exact ⟨by decide, True.intro, True.intro⟩

theorem longest {ps cs mk rest n} (hs : List.Pairwise (fun a b => width b ≤ width a) ps)
    (h : punctuatorWithLength.go cs ps = some (mk, rest, n)) :
    ∃ s, (s, mk) ∈ ps ∧ cs = s.toList ++ rest ∧ n = s.toList.length ∧
      ∀ name f, (name, f) ∈ ps → name.toList <+: cs → name.toList.length ≤ n := by
  induction ps with
  | nil => rw [punctuatorWithLength.go] at h; cases h
  | cons a ps ih =>
    rcases a with ⟨s, f⟩
    obtain ⟨hd, hps⟩ := List.pairwise_cons.mp hs
    rw [punctuatorWithLength.go] at h
    split at h
    · rename_i hp
      obtain ⟨tail, rfl⟩ := List.isPrefixOf_iff_prefix.mp hp
      rw [List.drop_left] at h; cases h
      refine ⟨s, List.mem_cons_self, rfl, rfl, ?_⟩
      intro name g hm _
      rcases List.mem_cons.mp hm with he | he
      · cases he; exact Nat.le_refl _
      · exact hd _ he
    · rename_i hp
      obtain ⟨s', hm, he, hw, hmax⟩ := ih hps h
      refine ⟨s', List.mem_cons_of_mem _ hm, he, hw, ?_⟩
      intro name g hmem hpre
      rcases List.mem_cons.mp hmem with hh | hh
      · cases hh; exact False.elim (hp (List.isPrefixOf_iff_prefix.mpr hpre))
      · exact hmax _ _ hh hpre

theorem punctuation_sound {cs mk rest n} (l : loc)
    (h : punctuatorWithLength cs = some (mk, rest, n)) :
    ∃ chars, cs = chars ++ rest ∧ n = chars.length ∧ Punctuation l chars rest (mk l) := by
  obtain ⟨s, hm, rfl, rfl, hmax⟩ := longest ordered h
  exact ⟨_, rfl, rfl, s, mk, hm, rfl, rfl, hmax⟩

end Proof
end LCC.Cparser.Lexer
