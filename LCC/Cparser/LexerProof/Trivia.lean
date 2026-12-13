/- Comments, physical newlines, line markers and pragma spelling. -/
import LCC.Cparser.LexerProof.Common

namespace LCC.Cparser.Lexer

def nextLine (l : loc) : loc := ⟨l.filename, l.lineno + 1⟩

/-- Body of a block comment including its first closing delimiter. -/
inductive Block (rest : Text) : loc → Text → loc → Prop
  | close {l} : Block rest l ['*', '/'] l
  | newline {l cs l'} : Block rest (nextLine l) cs l' → Block rest l ('\n' :: cs) l'
  | char {l c cs l'} : c ≠ '\n' → (∀ tail, c = '*' → cs ++ rest ≠ '/' :: tail) →
      Block rest l cs l' → Block rest l (c :: cs) l'

/-- Line comments can end at EOF without consuming a newline. -/
inductive Line : Text → loc → Text → loc → Prop
  | eof {l} : Line [] l [] l
  | newline {rest l} : Line rest l ['\n'] (nextLine l)
  | char {rest l c cs l'} : c ≠ '\n' → Line rest l cs l' → Line rest l (c :: cs) l'

/-- A line marker carries a decimal line and a quoted filename. -/
def Marker (line ds file : Text) : Prop :=
  ∃ ws ws' flags, ws ≠ [] ∧ (∀ c ∈ ws, isWs c) ∧ ds ≠ [] ∧ (∀ c ∈ ds, isDigit c) ∧
    (∀ c ∈ ws', isWs c) ∧ (∀ c ∈ file, c ≠ '"') ∧
    line = ws ++ ds ++ ws' ++ '"' :: file ++ '"' :: flags

def Pragma (line contents : Text) : Prop :=
  ∃ ws sep, (∀ c ∈ ws, isWs c) ∧ sep ≠ [] ∧ (∀ c ∈ sep, isWs c) ∧
    (∀ c cs, contents = c :: cs → isWs c = false) ∧
    line = ws ++ "pragma".toList ++ sep ++ contents

/-- Directive effects after consuming the physical newline. The two
    recognizers are used as negative guards on lower-priority rules. -/
inductive Directive (l : loc) (line : Text) : Option PreToken → loc → Prop
  | marker {ds file} : Marker line ds file →
      Directive l line none ⟨String.ofList file,
        if natOfDigits 10 ds > ocamlMaxInt then l.lineno else natOfDigits 10 ds⟩
  | pragma {contents} : lineMarker line = none → Pragma line contents →
      Directive l line (some (.tok (.PRAGMA (String.ofList contents, l)))) (nextLine l)
  | other : lineMarker line = none → pragmaLine line = none → Directive l line none (nextLine l)

namespace Proof

theorem multiline_sound {off cs rest n s s'}
    (h : multilineCommentWithLength off cs s = .ok ((rest, n), s')) :
    ∃ body, cs = body ++ rest ∧ n = off + body.length ∧
      Block rest (currentLoc s) body (currentLoc s') := by
  induction cs generalizing off s with
  | nil => rw [multilineCommentWithLength] at h; cases h
  | cons c cs ih =>
    by_cases stop : ∃ tail, c = '*' ∧ cs = '/' :: tail
    · obtain ⟨tail, rfl, rfl⟩ := stop
      rw [multilineCommentWithLength] at h; cases h; exact ⟨['*', '/'], rfl, rfl, .close⟩
    have hterm : ∀ tail, c = '*' → cs ≠ '/' :: tail :=
      fun tail hc ht => stop ⟨tail, hc, ht⟩
    by_cases hn : c = '\n'
    · subst c; rw [multilineCommentWithLength, bind_newLine] at h
      obtain ⟨body, rfl, hn, hb⟩ := ih h
      exact ⟨'\n' :: body, rfl, by simp; omega, .newline hb⟩
    · rw [multilineCommentWithLength.eq_4 _ _ _ hterm hn] at h
      obtain ⟨body, rfl, hlen, hb⟩ := ih h
      exact ⟨c :: body, rfl, by simp; omega, .char hn hterm hb⟩

theorem singleline_sound {off cs rest n s s'}
    (h : singlelineCommentWithLength off cs s = .ok ((rest, n), s')) :
    ∃ body, cs = body ++ rest ∧ n = off + body.length ∧
      Line rest (currentLoc s) body (currentLoc s') := by
  induction cs generalizing off s with
  | nil => rw [singlelineCommentWithLength] at h; cases h; exact ⟨[], rfl, rfl, .eof⟩
  | cons c cs ih =>
    by_cases hn : c = '\n'
    · subst c; rw [singlelineCommentWithLength] at h; cases h; exact ⟨['\n'], rfl, rfl, .newline⟩
    · rw [singlelineCommentWithLength.eq_3 _ _ _ hn] at h
      obtain ⟨body, rfl, hlen, hb⟩ := ih h
      exact ⟨c :: body, rfl, by simp; omega, .char hn hb⟩

theorem lineMarker_sound {line ds file} (h : lineMarker line = some (ds, file)) :
    Marker line ds file := by
  unfold lineMarker at h
  split at h; rename_i ws l1 hw
  split at h; case isTrue => cases h
  rename_i hwne
  split at h; rename_i digits l2 hd
  split at h; case isTrue => cases h
  rename_i hdne
  split at h; case h_2 => cases h
  rename_i l4 hl4
  split at h; rename_i fh l5 hf
  split at h; case h_2 => cases h
  rename_i flags
  cases h
  obtain ⟨rfl, hws, _⟩ := span_sound hw
  obtain ⟨rfl, hds, _⟩ := span_sound hd
  obtain ⟨rfl, hfile, _⟩ := span_sound hf
  refine ⟨ws, l2.takeWhile isWs, flags, by simpa using hwne, hws,
    by simpa using hdne, hds, List.all_eq_true.mp List.all_takeWhile,
    by simpa using hfile, ?_⟩
  simp only [List.append_assoc, List.cons_append]
  rw [← hl4, List.takeWhile_append_dropWhile]

theorem pragma_sound {line contents} (h : pragmaLine line = some contents) :
    Pragma line contents := by
  unfold pragmaLine at h
  split at h; case h_2 => cases h
  rename_i l2 hl
  split at h; rename_i sep s hs
  split at h; case isTrue => cases h
  rename_i hn; cases h
  obtain ⟨rfl, ha, he⟩ := span_sound hs
  refine ⟨line.takeWhile isWs, sep, List.all_eq_true.mp List.all_takeWhile,
    by simpa using hn, ha, he, ?_⟩
  rw [List.append_assoc, List.append_assoc]
  exact (List.takeWhile_append_dropWhile (l := line) (p := isWs)).symm.trans
    (congrArg (fun z => line.takeWhile isWs ++ z) hl)

theorem hash_sound {cs t rest n s s'}
    (h : hashWithLength cs s = .ok ((t, rest, n), s')) :
    ∃ line, cs = line ++ '\n' :: rest ∧ n = line.length + 1 ∧ '\n' ∉ line ∧
      Directive (currentLoc s) line t (currentLoc s') := by
  unfold hashWithLength at h
  rcases hs : cs.span (· != '\n') with ⟨line, after⟩
  rw [hs] at h
  obtain ⟨rfl, ha, he⟩ := span_sound hs
  rcases after with _ | ⟨c, after⟩
  · cases h
  dsimp only at h
  have hc : c = '\n' := by simpa using he _ _ rfl
  subst c
  have hn : '\n' ∉ line := by intro hm; simpa using ha _ hm
  rcases hm : lineMarker line with _ | ⟨ds, file⟩
  · rw [hm] at h; dsimp only at h
    cases hp : pragmaLine line with
    | some contents =>
      rw [hp] at h; cases h; exact ⟨line, rfl, rfl, hn, .pragma hm (pragma_sound hp)⟩
    | none =>
      rw [hp] at h; cases h; exact ⟨line, rfl, rfl, hn, .other hm hp⟩
  · rw [hm] at h; dsimp only at h
    split at h
    · rename_i hv
      cases h
      refine ⟨line, rfl, rfl, hn, ?_⟩
      have := Directive.marker (l := currentLoc s) (lineMarker_sound hm)
      rw [if_pos hv] at this; exact this
    · rename_i hv
      cases h
      refine ⟨line, rfl, rfl, hn, ?_⟩
      have := Directive.marker (l := currentLoc s) (lineMarker_sound hm)
      rw [if_neg hv] at this; exact this

end Proof
end LCC.Cparser.Lexer
