/-
  Every text has at most one list of preprocessing tokens, and the scanner
  finds it.
-/
import LCC.Cparser.Preprocess.TokensProof

namespace LCC.Cparser.Preprocess

theorem MaxPath.unique (a : MaxPath s input piece tail) (b : MaxPath s input piece' tail') :
    piece = piece' ∧ tail = tail' := by
  simpa using (a.consume_eq []).symm.trans (b.consume_eq [])

theorem Longest.unique (a : Longest ps input sym tail) (b : Longest ps input sym' tail') :
    sym = sym' ∧ tail = tail' := by
  have size := Nat.le_antisymm (b.2.2 _ a.1 ⟨_, a.2.1.symm⟩) (a.2.2 _ b.1 ⟨_, b.2.1.symm⟩)
  have eq := a.2.1.symm.trans b.2.1
  have left := congrArg (List.take sym.toList.length) eq
  have right := congrArg (List.drop sym.toList.length) eq
  simp only [List.take_left] at left
  simp only [List.drop_left] at right
  rw [size, List.take_left] at left
  rw [size, List.drop_left] at right
  exact ⟨by simpa using congrArg String.ofList left, right⟩

theorem One.unique (a : One input tok tail) (b : One input tok' tail') :
    tok = tok' ∧ tail = tail' := by
  cases a <;> cases b <;> grind [→ MaxPath.unique, → Longest.unique]

theorem Scans.unique (a : Scans input ts) (b : Scans input ts') : ts = ts' := by
  induction a generalizing ts' with
  | nil =>
    cases b with
    | nil => rfl
    | cons head _ => cases head
  | cons head _ ih =>
    cases b with
    | nil => cases head
    | cons other rest =>
      obtain ⟨rfl, rfl⟩ := head.unique other
      rw [ih rest]

theorem Tokenizes.unique (a : Tokenizes source ts) (b : Tokenizes source ts') : ts = ts' := by
  obtain ⟨_, h, scan⟩ := a
  obtain ⟨_, h', scan'⟩ := b
  cases Option.some.inj ((physical_iff.mpr h).symm.trans (physical_iff.mpr h'))
  exact scan.unique scan'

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

end LCC.Cparser.Preprocess
