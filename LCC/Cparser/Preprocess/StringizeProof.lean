import LCC.Cparser.Preprocess.Macros

namespace LCC.Cparser.Preprocess

/-- Retain precisely the first space in every nonempty run. -/
inductive Spaced : Bool → Tokens → Tokens → Prop
  | nil : Spaced gap [] []
  | start : Spaced true ts out → Spaced false (" " :: ts) (" " :: out)
  | skip : Spaced true ts out → Spaced true (" " :: ts) out
  | keep : t ≠ " " → Spaced false ts out → Spaced gap (t :: ts) (t :: out)

theorem spaced_squeeze (gap : Bool) (ts : Tokens) : Spaced gap ts (squeeze gap ts) := by
  induction ts generalizing gap with
  | nil => exact .nil
  | cons t ts ih =>
    by_cases ws : t = " "
    · subst t
      cases gap
      · exact .start (ih true)
      · exact .skip (ih true)
    · rw [squeeze, if_neg (by simpa using ws)]
      exact .keep ws (ih false)

theorem Spaced.complete (h : Spaced gap ts out) : squeeze gap ts = out := by
  induction h <;> simp_all [squeeze]

inductive Escaped : Chars → Chars → Prop
  | nil : Escaped [] []
  | quote : Escaped cs out → Escaped ('"' :: cs) ('\\' :: '"' :: out)
  | slash : Escaped cs out → Escaped ('\\' :: cs) ('\\' :: '\\' :: out)
  | copy : c ≠ '"' → c ≠ '\\' → Escaped cs out → Escaped (c :: cs) (c :: out)

theorem escaped_escape (cs : Chars) : Escaped cs (escape cs) := by
  induction cs with
  | nil => exact .nil
  | cons c cs ih =>
    by_cases quote : c = '"'
    · subst c; exact .quote ih
    by_cases slash : c = '\\'
    · subst c; exact .slash ih
    simpa [escape, quote, slash] using Escaped.copy quote slash ih

theorem Escaped.complete (h : Escaped cs out) : escape cs = out := by
  induction h <;> simp_all [escape]

def Stringizes (arg : Tokens) (s : String) : Prop :=
  ∃ spaced escaped, Spaced false (trimmed arg) spaced ∧
    Escaped (String.join spaced).toList escaped ∧ s = quoted (String.ofList escaped)

theorem stringize_iff : stringize arg = s ↔ Stringizes arg s := by
  constructor
  · rintro rfl
    exact ⟨_, _, spaced_squeeze _ _, escaped_escape _, rfl⟩
  · rintro ⟨_, _, space, esc, rfl⟩
    unfold stringize
    rw [space.complete, esc.complete]

end LCC.Cparser.Preprocess
