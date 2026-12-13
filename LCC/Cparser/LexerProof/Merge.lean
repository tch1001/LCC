/-
  LCC — Lean C Compiler
  The pre-parser preserves adjacent strings. The final lexer pass combines
  maximal runs, retaining the first location and all character codes.
-/
import LCC.Cparser.Lexer

namespace LCC.Cparser.Lexer

open LCC.Cparser.Parser (token)

abbrev StringPiece := encoding × List char_code

/-- The source encoding can be implicit on either side. -/
inductive Compatible : encoding → encoding → encoding → Prop
  | left (e) : Compatible .EncNone e e
  | right (e) : Compatible e .EncNone e
  | same (e) : Compatible e e e

/-- Right-to-left resolution of encoding. A suffix with empty contents
    imposes no constraint on the next encoding to its left. -/
inductive Joined : List StringPiece → StringPiece → Prop
  | nil : Joined [] (.EncNone, [])
  | empty {ps e f xs} : Joined ps (f, []) → Joined ((e, xs) :: ps) (e, xs)
  | cons {ps e f g xs ys} : Joined ps (f, ys) → ys ≠ [] → Compatible e f g →
      Joined ((e, xs) :: ps) (g, xs ++ ys)

theorem Joined.contents {ps out} (h : Joined ps out) :
    out.2 = ps.flatMap Prod.snd := by
  induction h with
  | nil => rfl
  | empty _ ih | cons _ _ _ ih => simp [← ih]

private theorem compatible_of_ok {l e f g} (h : combineEncodings l e f = .ok g) :
    Compatible e f g := by
  unfold combineEncodings at h
  split at h
  · subst e; cases h; exact .left _
  split at h
  · subst f; cases h; exact .right _
  split at h
  · subst f; cases h; exact .same _
  cases h

theorem mergeRun_sound {l ps out} (h : mergeRun l ps = .ok out) : Joined ps out := by
  induction ps generalizing out with
  | nil => rw [mergeRun] at h; cases h; exact .nil
  | cons p ps ih =>
    rcases p with ⟨e, xs⟩
    by_cases hempty : ps = []
    · subst ps; rw [mergeRun] at h; cases h; exact .empty .nil
    rw [mergeRun.eq_3 _ _ _ _ hempty] at h
    cases hr : mergeRun l ps with
    | error _ => rw [hr] at h; cases h
    | ok y =>
      rcases y with ⟨f, ys⟩
      rw [hr] at h
      simp only [Bind.bind, Except.bind] at h
      split at h
      · rename_i hnil
        have hz := List.isEmpty_iff.mp hnil
        subst ys; cases h; exact .empty (ih hr)
      · rename_i hne
        cases hc : combineEncodings l e f with
        | error _ => rw [hc] at h; cases h
        | ok g =>
          rw [hc] at h; cases h
          exact .cons (ih hr) (by simpa using hne) (compatible_of_ok hc)

def NonString (t : token) : Prop :=
  ∀ e xs l, t ≠ .STRING_LITERAL ((e, xs), l)

/-- A nonempty string run in source order. -/
def StringRun (l : loc) (ps : List StringPiece) (source : List token) : Prop :=
  ∃ (p : StringPiece) (tail : List (StringPiece × loc)),
    ps = p :: tail.map Prod.fst ∧
    source = .STRING_LITERAL (p, l) :: tail.map token.STRING_LITERAL

def RunEnd (ts : List token) : Prop :=
  ∀ t rest, ts = t :: rest → NonString t

/-- A whole stream grouped into maximal adjacent literal runs. The other
    constructors preserve every non-string token in its original order. -/
inductive Merged : List token → List token → Prop
  | nil : Merged [] []
  | other {t ts us} : NonString t → Merged ts us → Merged (t :: ts) (t :: us)
  | run {l ps source out ts us} :
      StringRun l ps source → Joined ps out → RunEnd ts → Merged ts us →
      Merged (source ++ ts) (.STRING_LITERAL (out, l) :: us)

namespace MergeProof

abbrev Pending := Option (loc × List StringPiece)
def Holds : Pending → List token → Prop
  | none, source => source = []
  | some (l, ps), source => StringRun l ps.reverse source

theorem extend {source ps l pos p} (h : StringRun l ps source) :
    StringRun l (ps ++ [p]) (source ++ [.STRING_LITERAL (p, pos)]) := by
  rcases h with ⟨q, tail, rfl, rfl⟩
  exact ⟨q, tail ++ [(p, pos)], by simp, by simp⟩

theorem flush {p : Pending} {source ts us out}
    (hp : Holds p source) (ht : RunEnd ts) (hm : Merged ts us)
    (h : concatStringLiterals.flush p us = .ok out) : Merged (source ++ ts) out := by
  rcases p with _ | ⟨l, ps⟩
  · change source = [] at hp
    subst source; cases h; exact hm
  · rw [concatStringLiterals.flush] at h
    cases hr : mergeRun l ps.reverse with
    | error _ => rw [hr] at h; cases h
    | ok y =>
      rcases y with ⟨e, xs⟩
      rw [hr] at h; cases h
      exact .run hp (mergeRun_sound hr) ht hm

theorem go {p : Pending} {source ts out}
    (hp : Holds p source) (h : concatStringLiterals.go p ts = .ok out) :
    Merged (source ++ ts) out := by
  induction ts generalizing source p out with
  | nil => exact flush hp (by intro t rest he; cases he) .nil h
  | cons t ts ih =>
    by_cases ht : NonString t
    · rw [concatStringLiterals.go.eq_4 _ _ _ ht] at h
      cases hr : concatStringLiterals.go none ts with
      | error _ => rw [hr] at h; cases h
      | ok us =>
        rw [hr] at h
        apply flush hp _ (.other ht (ih (p := none) (source := []) rfl hr)) h
        intro a rest he; cases he; exact ht
    · unfold NonString at ht
      simp only [ne_eq, Classical.not_forall, Classical.not_not] at ht
      obtain ⟨e, xs, pos, rfl⟩ := ht
      rw [← List.singleton_append, ← List.append_assoc]
      rcases p with _ | ⟨l, ps⟩
      · change source = [] at hp
        subst source
        rw [concatStringLiterals.go.eq_2] at h
        exact ih (p := some (pos, [(e, xs)])) ⟨(e, xs), [], rfl, rfl⟩ h
      · rw [concatStringLiterals.go.eq_3] at h
        apply ih _ h
        simp only [Holds, List.reverse_cons]
        exact extend hp

end MergeProof

theorem concatStringLiterals_sound {ts us : List token}
    (h : concatStringLiterals ts = .ok us) : Merged ts us :=
  MergeProof.go (p := none) (source := []) (ts := ts) rfl h

namespace MergeProof

def Eof (ts : List token) : Prop :=
  ∃ body, ts = body ++ [.EOF ()] ∧ ∀ t ∈ body, t ≠ .EOF ()

theorem Eof.cons {t ts} (h : Eof ts) (ht : t ≠ .EOF ()) : Eof (t :: ts) := by
  obtain ⟨body, rfl, hall⟩ := h
  exact ⟨t :: body, rfl, by simp [ht]; exact hall⟩

theorem Eof.tail {t ts} (h : Eof (t :: ts)) (ht : t ≠ .EOF ()) : Eof ts := by
  obtain ⟨_ | ⟨a, body⟩, he, hall⟩ := h
  · cases he; exact False.elim (ht rfl)
  · cases he
    exact ⟨body, rfl, fun x hx => hall x (List.mem_cons_of_mem _ hx)⟩

theorem Eof.strip {ts : List token} (pieces : List (StringPiece × loc))
    (h : Eof (pieces.map token.STRING_LITERAL ++ ts)) : Eof ts := by
  induction pieces with
  | nil => exact h
  | cons p ps ih => exact ih (h.tail (by intro he; cases he))

end MergeProof

theorem Merged.nil_inv {ts us} (hm : Merged ts us) (h : ts = []) : us = [] := by
  cases hm with
  | nil => rfl
  | other => cases h
  | run hr _ _ _ => obtain ⟨p, tail, _, rfl⟩ := hr; cases h

open MergeProof in
theorem Merged.eof {ts us} (hm : Merged ts us) (h : Eof ts) : Eof us := by
  induction hm with
  | nil => exact h
  | @other t ts us ht hm ih =>
    by_cases he : t = .EOF ()
    · subst t
      obtain ⟨_ | ⟨a, body⟩, hh, hall⟩ := h
      · cases hh; rw [hm.nil_inv rfl]
        exact ⟨[], rfl, by simp⟩
      · cases hh; exact False.elim (hall _ List.mem_cons_self rfl)
    · exact (ih (h.tail he)).cons he
  | run hr _ _ _ ih =>
    obtain ⟨p, tail, _, rfl⟩ := hr
    exact (ih (Eof.strip tail (h.tail (by intro he; cases he)))).cons (by intro he; cases he)

theorem concatStringLiterals_eof {ts us : List token}
    (h : concatStringLiterals ts = .ok us)
    (heof : ∃ body, ts = body ++ [.EOF ()] ∧ ∀ t ∈ body, t ≠ .EOF ()) :
    ∃ body, us = body ++ [.EOF ()] ∧ ∀ t ∈ body, t ≠ .EOF () :=
  (concatStringLiterals_sound h).eof heof

end LCC.Cparser.Lexer
