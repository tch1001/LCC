import LCC.Cparser.Preprocess.Unique

namespace LCC.Cparser.Preprocess

private theorem punct_exists {p : String} {ps : Tokens} (mem : p ∈ ps) (pre : p.toList <+: cs) :
    ∃ sym tail, punct cs ps = some (sym, tail) := by
  induction ps with
  | nil => contradiction
  | cons q ps ih =>
    rw [punct]
    split
    · exact ⟨_, _, rfl⟩
    · rename_i absent
      rcases List.mem_cons.mp mem with rfl | found
      · exact False.elim (absent (List.isPrefixOf_iff_prefix.mpr pre))
      · exact ih found

theorem Longest.complete (h : Longest punctuation cs sym tail) :
    punct cs punctuation = some (sym, tail) := by
  obtain ⟨_, _, found⟩ := punct_exists h.1 (show sym.toList <+: cs from ⟨_, h.2.1.symm⟩)
  obtain ⟨rfl, rfl⟩ := h.unique (punct_sound ordered_punctuation found)
  exact found

private theorem literal_shorter
    (h : literalStart cs = some (start, d, tail)) : tail.length < cs.length := by
  rw [literalStart.eq_def] at h
  split at h <;> grind

private def Advances (n : Nat) : Opening → Prop
  | .comment _ rest | .token _ _ rest => rest.length < n
  | _ => True

private theorem opening_progress (c : Char) (cs : Chars) :
    Advances (c :: cs).length (opening c cs) := by
  unfold opening
  split
  · trivial
  split
  · trivial
  split
  · simp [Advances]; omega
  split
  · simp [Advances]; omega
  split
  · rename_i _ _ _ h
    exact literal_shorter h
  split
  · simp [Advances]
  split
  · simp [Advances]
  trivial

set_option maxRecDepth 4096 in
private theorem nonempty_punctuation : ∀ p ∈ punctuation, p.toList ≠ [] := by
  decide +kernel

theorem One.progress (h : One input tok tail) : tail.length < input.length := by
  cases h with
  | space | newline => simp
  | @comment c cs _ _ _ _ op path | @token c cs _ _ _ _ _ op path _ =>
    have limit := opening_progress c cs
    rw [op] at limit
    simp only [Advances, path.decompose, List.length_append] at limit
    omega
  | punct _ longest =>
    have pos := List.length_pos_iff.mpr (nonempty_punctuation _ longest.1)
    rw [longest.2.1, List.length_append]
    omega

theorem One.complete (h : One (c :: cs) tok tail) : scanOne c cs = some (tok, tail) := by
  cases h with
  | space op | newline op => simp [scanOne, op]
  | comment op path => simp [scanOne, op, path.consume_eq]
  | token op path ok =>
    simp only [scanOne, op, path.consume_eq, List.reverse_reverse]
    simp only [Option.bind_some, ok, if_true]
  | punct op longest => simp [scanOne, op, longest.complete]

/-- At most one call per character suffices, since each recognition
    consumes a nonempty prefix. -/
theorem Scans.complete (h : Scans input ts) (fuel : Nat) (acc : Tokens)
    (bound : input.length ≤ fuel) : scan fuel input acc = some (acc.reverse ++ ts) := by
  induction h generalizing fuel acc with
  | nil => simp [scan]
  | @cons input tok tail ts head _ ih =>
    have shorter := head.progress
    cases input with
    | nil => cases head
    | cons c cs =>
      cases fuel with
      | zero => omega
      | succ fuel =>
        rw [scan, head.complete]
        simpa using ih fuel (tok :: acc) (by omega)

theorem Tokenizes.complete (h : Tokenizes source ts) : tokens source = some ts := by
  obtain ⟨cs, physical, scan⟩ := h
  exact Option.bind_eq_some_iff.mpr ⟨cs, physical_iff.mpr physical, by
    simpa using scan.complete cs.length [] (Nat.le_refl _)⟩

theorem Parses.complete (h : Parses input ds) : input.mapM line = some ds := by
  induction h with
  | nil => rfl
  | cons hd _ ih => simp [List.mapM_cons, hd, ih]

theorem Reads.complete (h : Reads source ds) : readSource source = some ds := by
  obtain ⟨ts, lexical, parse⟩ := h
  exact Option.bind_eq_some_iff.mpr ⟨ts, lexical.complete, parse.complete⟩

end LCC.Cparser.Preprocess
