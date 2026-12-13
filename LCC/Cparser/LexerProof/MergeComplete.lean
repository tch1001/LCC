/- Exact success characterization and idempotence of adjacent string merging. -/
import LCC.Cparser.LexerProof.Merge

namespace LCC.Cparser.Lexer
open LCC.Cparser.Parser (token)

namespace MergeProof

theorem compatible_complete {e f g} (h : Compatible e f g) (l : loc) :
    combineEncodings l e f = .ok g := by
  cases h with
  | left => rfl
  | right e | same e => by_cases he : e = .EncNone <;> simp [combineEncodings, he]

theorem merge_cons (l e xs tail) :
    mergeRun l ((e, xs) :: tail) = (do
      let (f, ys) ← mergeRun l tail
      if ys.isEmpty then pure (e, xs)
      else pure (← combineEncodings l e f, xs ++ ys)) := by
  cases tail with
  | nil => rfl
  | cons => rw [mergeRun.eq_3 _ _ _ _ (by simp)]

theorem gather_tail (l : loc) (ts : List token) (acc : List StringPiece)
    (tail : List (StringPiece × loc)) :
    concatStringLiterals.go (some (l, acc)) (tail.map token.STRING_LITERAL ++ ts) =
      concatStringLiterals.go (some (l, (tail.map Prod.fst).reverse ++ acc)) ts := by
  induction tail generalizing acc with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨⟨e, xs⟩, pos⟩
    simp only [List.map_cons, List.cons_append, concatStringLiterals.go.eq_3,
      List.reverse_cons, List.append_assoc, List.nil_append, ih]

theorem gather {l ps source} (h : StringRun l ps source) (ts : List token) :
    concatStringLiterals.go none (source ++ ts) =
      concatStringLiterals.go (some (l, ps.reverse)) ts := by
  obtain ⟨⟨e, xs⟩, tail, rfl, rfl⟩ := h
  rw [List.cons_append, concatStringLiterals.go.eq_2, gather_tail, List.reverse_cons]

theorem flush_boundary {ts us : List token} (he : RunEnd ts)
    (h : concatStringLiterals.go none ts = .ok us) (p : Pending) :
    concatStringLiterals.go p ts = concatStringLiterals.flush p us := by
  cases ts with
  | nil => cases h; rfl
  | cons t ts =>
    have ht := he _ _ rfl
    rw [concatStringLiterals.go.eq_4 _ _ _ ht] at h ⊢
    cases hr : concatStringLiterals.go none ts with
    | error _ => rw [hr] at h; cases h
    | ok xs => rw [hr] at h; cases h; rfl

end MergeProof

theorem mergeRun_complete {ps out} (h : Joined ps out) (l : loc) :
    mergeRun l ps = .ok out := by
  induction h with
  | nil => rfl
  | empty _ ih => rw [MergeProof.merge_cons, ih]; rfl
  | cons _ hne hc ih =>
    rw [MergeProof.merge_cons, ih]
    simp only [Bind.bind, Except.bind]
    rw [if_neg (by simpa using hne), MergeProof.compatible_complete hc]
    rfl

theorem mergeRun_iff {l ps out} : mergeRun l ps = .ok out ↔ Joined ps out :=
  ⟨mergeRun_sound, fun h => mergeRun_complete h l⟩

theorem concatStringLiterals_complete {ts us} (h : Merged ts us) :
    concatStringLiterals ts = .ok us := by
  unfold concatStringLiterals
  induction h with
  | nil => rfl
  | other ht _ ih => rw [concatStringLiterals.go.eq_4 _ _ _ ht, ih]; rfl
  | run hr hj he _ ih =>
    rw [MergeProof.gather hr, MergeProof.flush_boundary he ih, concatStringLiterals.flush,
      List.reverse_reverse, mergeRun_complete hj]
    rfl

theorem concatStringLiterals_iff {ts us} :
    concatStringLiterals ts = .ok us ↔ Merged ts us :=
  ⟨concatStringLiterals_sound, concatStringLiterals_complete⟩

theorem Merged.deterministic {ts us vs} (h : Merged ts us) (h' : Merged ts vs) : us = vs :=
  Except.ok.inj ((concatStringLiterals_complete h).symm.trans (concatStringLiterals_complete h'))

theorem Merged.run_end {ts us} (h : Merged ts us) (he : RunEnd ts) : RunEnd us := by
  cases h with
  | nil => intro t tail hh; cases hh
  | other ht _ => intro t tail hh; cases hh; exact ht
  | run hr _ _ _ =>
    obtain ⟨⟨e, xs⟩, tail, _, rfl⟩ := hr
    exact False.elim (he _ _ rfl e xs _ rfl)

theorem Merged.fixed {ts us} (h : Merged ts us) : Merged us us := by
  induction h with
  | nil => exact .nil
  | other ht _ ih => exact .other ht ih
  | @run l _ _ out _ _ _ _ he hm ih =>
    rcases out with ⟨e, xs⟩
    exact .run (source := [.STRING_LITERAL ((e, xs), l)])
      ⟨(e, xs), [], rfl, rfl⟩ (.empty .nil) (hm.run_end he) ih

theorem concatStringLiterals_idempotent {ts us} (h : concatStringLiterals ts = .ok us) :
    concatStringLiterals us = .ok us :=
  concatStringLiterals_complete (concatStringLiterals_sound h).fixed

end LCC.Cparser.Lexer
