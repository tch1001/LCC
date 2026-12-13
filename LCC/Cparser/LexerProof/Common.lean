/- Prefix specifications shared by the C lexical rules. -/
import LCC.Cparser.Lexer

namespace LCC.Cparser.Lexer

abbrev Text := List Char

/-- The prefix stops at the first character outside the class. -/
structure Span (p : Char → Bool) (input taken rest : Text) : Prop where
  split : input = taken ++ rest
  all : ∀ c ∈ taken, p c = true
  stop : ∀ c cs, rest = c :: cs → p c = false

namespace Proof

theorem span_loop (p : Char → Bool) (cs acc : Text) :
    List.span.loop p cs acc = (acc.reverse ++ cs.takeWhile p, cs.dropWhile p) := by
  induction cs generalizing acc with
  | nil => simp [List.span.loop]
  | cons c cs ih =>
    cases h : p c <;> simp [List.span.loop, h, ih]

theorem span_sound {p : Char → Bool} {cs taken rest : Text}
    (h : cs.span p = (taken, rest)) : Span p cs taken rest := by
  simp only [List.span, span_loop, List.reverse_nil, List.nil_append] at h
  cases h
  refine ⟨List.takeWhile_append_dropWhile.symm, List.all_eq_true.mp List.all_takeWhile, ?_⟩
  intro c tail he
  have hh := List.head?_dropWhile_not p cs
  rw [he] at hh
  exact hh

theorem span_complete {p : Char → Bool} {taken rest : Text}
    (ha : ∀ c ∈ taken, p c = true)
    (he : ∀ c cs, rest = c :: cs → p c = false) :
    (taken ++ rest).span p = (taken, rest) := by
  simp only [List.span, span_loop, List.reverse_nil, List.nil_append, Prod.mk.injEq]
  induction taken with
  | nil =>
    cases rest with
    | nil => simp
    | cons c cs => simp [he c cs rfl]
  | cons c cs ih =>
    obtain ⟨ht, hd⟩ := ih (fun d hm => ha d (List.mem_cons_of_mem _ hm))
    simp [ha c List.mem_cons_self, ht, hd]

theorem drop_complete {p : Char → Bool} {taken rest : Text}
    (ha : ∀ c ∈ taken, p c = true)
    (he : ∀ c cs, rest = c :: cs → p c = false) :
    (taken ++ rest).dropWhile p = rest := by
  have := span_complete ha he
  simp only [List.span, span_loop, Prod.mk.injEq] at this
  exact this.2

theorem takeUpTo_sound {n : Nat} {p : Char → Bool} {cs taken rest : Text}
    (h : takeUpTo n p cs = (taken, rest)) :
    cs = taken ++ rest ∧ (∀ c ∈ taken, p c = true) ∧ taken.length ≤ n ∧
      (taken.length = n ∨ ∀ c tail, rest = c :: tail → p c = false) := by
  induction n generalizing cs taken with
  | zero => simp [takeUpTo] at h; simp [h.1, h.2]
  | succ n ih =>
    cases cs with
    | nil => simp [takeUpTo] at h; simp [h.1, h.2]
    | cons c cs =>
      rw [takeUpTo] at h
      split at h
      · rename_i hc
        rcases ht : takeUpTo n p cs with ⟨xs, ys⟩
        rw [ht] at h
        cases h
        obtain ⟨rfl, ha, hn, hs⟩ := ih ht
        simp [hc, hn, hs]; exact ha
      · rename_i hc
        cases h; simp [hc]

theorem bind_ok {α β : Type} {f : M α} {g : α → M β} {s s' : St} {v : β}
    (h : (f >>= g) s = .ok (v, s')) :
    ∃ x sm, f s = .ok (x, sm) ∧ g x sm = .ok (v, s') := by
  change (Except.bind (f s) (fun p => g p.1 p.2)) = _ at h
  cases hf : f s with
  | error _ => rw [hf] at h; cases h
  | ok y => rcases y with ⟨x, sm⟩; rw [hf] at h; exact ⟨_, _, rfl, h⟩

theorem map_ok {α β : Type} {f : M α} {g : α → β} {s s' : St} {v : β}
    (h : (f.map g) s = .ok (v, s')) :
    ∃ x, f s = .ok (x, s') ∧ g x = v := by
  change (Except.bind (f s) (fun p => .ok (g p.1, p.2))) = _ at h
  cases hf : f s with
  | error _ => rw [hf] at h; cases h
  | ok y =>
    rcases y with ⟨x, sm⟩
    rw [hf] at h; cases h; exact ⟨_, rfl, rfl⟩

theorem withErrorStart_ok {α : Type} {cs : Text} {f : M α} {s s' : St} {v : α}
    (h : withErrorStart cs f s = .ok (v, s')) : f s = .ok (v, s') := by
  unfold withErrorStart at h
  split at h
  · rename_i he; exact he.trans h
  · split at h <;> cases h

theorem bind_get {α : Type} (f : St → M α) (s : St) :
    ((get : M St) >>= f) s = f s s := rfl

theorem bind_newLine {α : Type} (f : Unit → M α) (s : St) :
    (newLine >>= f) s = f () { s with lineno := s.lineno + 1 } := rfl

theorem bind_warning {α : Type} (kind msg : String) (f : Unit → M α) (s : St) :
    (warning kind msg >>= f) s =
      f () { s with warnings := ⟨currentLoc s, kind, msg⟩ :: s.warnings } := rfl

theorem pure_apply {α : Type} (a : α) (s : St) : (pure a : M α) s = .ok (a, s) := rfl

end Proof
end LCC.Cparser.Lexer
