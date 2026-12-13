import LCC.Cparser.Preprocess.PhysicalProof
import LCC.Cparser.Preprocess.Tokens

namespace LCC.Cparser.Preprocess

/-- Maximal path in the lexical automaton. Acceptance requires reaching
    an accepting state and exhausting the possible transitions. -/
inductive MaxPath : Body → Chars → Chars → Chars → Prop
  | eof : s.accept = true → MaxPath s [] [] []
  | stuck : s.accept = true → s.shift c = none →
      MaxPath s (c :: cs) [] (c :: cs)
  | step : s.shift c = some t → MaxPath t cs piece rest →
      MaxPath s (c :: cs) (c :: piece) rest

theorem MaxPath.decompose (h : MaxPath s input piece rest) : input = piece ++ rest := by
  induction h <;> simp_all

theorem consume_sound {s : Body} {acc input result rest : Chars}
    (h : consume s acc input = some (result, rest)) :
    ∃ piece, MaxPath s input piece rest ∧ result = acc.reverse ++ piece := by
  induction input generalizing s acc with
  | nil =>
    simp [consume] at h
    rcases h with ⟨ok, rfl, rfl⟩
    exact ⟨_, .eof ok, by simp⟩
  | cons c cs ih =>
    rw [consume] at h
    split at h
    · rename_i t shift
      obtain ⟨piece, path, eq⟩ := ih h
      exact ⟨_, .step shift path, by simpa using eq⟩
    · rename_i shift
      simp at h
      rcases h with ⟨ok, rfl, rfl⟩
      exact ⟨_, .stuck ok shift, by simp⟩

theorem MaxPath.consume_eq (path : MaxPath s input piece rest) (acc : Chars) :
    consume s acc input = some (acc.reverse ++ piece, rest) := by
  induction path generalizing acc with
  | eof ok => simp [consume, ok]
  | stuck ok stop => simp [consume, stop, ok]
  | step shift _ ih => simp [consume, shift, ih]

/-- Maximal munch among all punctuators, independent of search order. -/
def Longest (ps : Tokens) (input : Chars) (sym : String) (tail : Chars) : Prop :=
  sym ∈ ps ∧ input = sym.toList ++ tail ∧
  ∀ p ∈ ps, p.toList <+: input → p.toList.length ≤ sym.toList.length

def Ordered (ps : Tokens) : Prop :=
  ps.Pairwise fun p q => q.toList.length ≤ p.toList.length

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem ordered_punctuation : Ordered punctuation := by
  unfold Ordered
  decide +kernel

theorem punct_sound {ps : Tokens} (order : Ordered ps)
    (h : punct cs ps = some (sym, tail)) : Longest ps cs sym tail := by
  induction ps with
  | nil => simp [punct] at h
  | cons p ps ih =>
    obtain ⟨bounds, sorted⟩ := List.pairwise_cons.mp order
    rw [punct] at h
    split at h
    · rename_i pre
      have hp := List.isPrefixOf_iff_prefix.mp pre
      simp at h
      rcases h with ⟨rfl, rfl⟩
      refine ⟨by simp, ?_, ?_⟩
      · obtain ⟨t, rfl⟩ := hp
        simp
      · intro q hq _
        rcases List.mem_cons.mp hq with rfl | mem
        · exact Nat.le_refl _
        · exact bounds q mem
    · rename_i no
      obtain ⟨mem, eq, largest⟩ := ih sorted h
      refine ⟨List.mem_cons_of_mem _ mem, eq, ?_⟩
      intro q hq pre
      rcases List.mem_cons.mp hq with rfl | mem
      · exact False.elim (no (List.isPrefixOf_iff_prefix.mpr pre))
      · exact largest q mem pre

/-- Each token is a maximal recognition or a replacement for white
    space. The fixed, bounded lookahead table `opening` selects the class. -/
inductive One : Chars → String → Chars → Prop
  | space : opening c cs = .space → One (c :: cs) " " cs
  | newline : opening c cs = .newline → One (c :: cs) "\n" cs
  | comment : opening c cs = .comment s input → MaxPath s input piece tail →
      One (c :: cs) " " tail
  | token : opening c cs = .token s start input → MaxPath s input piece tail →
      (start ++ piece).all ascii = true → One (c :: cs) (String.ofList (start ++ piece)) tail
  | punct : opening c cs = .punct → Longest punctuation (c :: cs) sym tail →
      One (c :: cs) sym tail

inductive Scans : Chars → Tokens → Prop
  | nil : Scans [] []
  | cons : One input tok tail → Scans tail ts → Scans input (tok :: ts)

theorem scanOne_sound (h : scanOne c cs = some (tok, tail)) : One (c :: cs) tok tail := by
  unfold scanOne at h
  split at h
  · rename_i op; cases h; exact .space op
  · rename_i op; cases h; exact .newline op
  · rename_i s rest op
    obtain ⟨⟨_, _⟩, got, eq⟩ := Option.map_eq_some_iff.mp h
    cases eq
    obtain ⟨_, path, _⟩ := consume_sound got
    exact .comment op path
  · rename_i s start rest op
    obtain ⟨⟨chars, _⟩, got, eq⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨piece, path, spelling⟩ := consume_sound got
    simp only [List.reverse_reverse] at spelling
    subst chars
    split at eq
    · cases eq
      exact .token op path (by assumption)
    · contradiction
  · rename_i op
    exact .punct op (punct_sound ordered_punctuation h)

theorem scan_sound {fuel : Nat} {input : Chars} {acc result : Tokens}
    (h : scan fuel input acc = some result) :
    ∃ ts, Scans input ts ∧ result = acc.reverse ++ ts := by
  induction fuel generalizing input acc with
  | zero =>
    cases input with
    | nil => exact ⟨_, .nil, by simpa [scan] using (Option.some.inj h).symm⟩
    | cons => contradiction
  | succ fuel ih =>
    cases input with
    | nil => exact ⟨_, .nil, by simpa [scan] using (Option.some.inj h).symm⟩
    | cons c cs =>
      rw [scan] at h
      split at h
      · contradiction
      · rename_i tok tail one
        obtain ⟨_, path, eq⟩ := ih h
        exact ⟨_, .cons (scanOne_sound one) path, by simpa using eq⟩

def Tokenizes (source : String) (ts : Tokens) : Prop :=
  ∃ chars, Physical source chars ∧ Scans chars ts

theorem tokens_sound (h : tokens source = some ts) : Tokenizes source ts := by
  obtain ⟨cs, input, out⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨result, path, eq⟩ := scan_sound out
  exact ⟨cs, physical_iff.mp input, by simpa [eq] using path⟩

set_option maxRecDepth 4096 in
private theorem ascii_punctuation : ∀ p ∈ punctuation, p.toList.all ascii = true := by
  decide +kernel

theorem One.ascii_spelling (h : One input tok tail) : tok.toList.all ascii = true := by
  cases h with
  | space | newline | comment => rfl
  | token _ _ ok => simpa using ok
  | punct _ longest => exact ascii_punctuation _ longest.1

theorem Scans.ascii_spellings (h : Scans input ts) :
    ∀ t ∈ ts, t.toList.all ascii = true := by
  induction h with
  | nil => simp
  | cons head _ ih =>
    intro t mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact head.ascii_spelling
    · exact ih t mem

end LCC.Cparser.Preprocess
