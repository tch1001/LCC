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

/-! ## The lines of the tokens -/

private def Sized (n : Nat) : Opening → Prop
  | .comment _ rest => rest.length + 2 = n
  | .token _ start rest => start.length + rest.length = n
  | _ => True

private theorem literal_size (h : literalStart cs = some (start, d, tail)) :
    start.length + tail.length = cs.length := by
  rw [literalStart.eq_def] at h
  split at h <;> grind

private theorem opening_size (c : Char) (cs : Chars) : Sized (c :: cs).length (opening c cs) := by
  unfold opening
  split
  · trivial
  split
  · trivial
  split
  · rename_i h; cases cs <;> simp_all [Sized]
  split
  · rename_i h; cases cs <;> simp_all [Sized]
  split
  · rename_i h; exact literal_size h
  split
  · simp [Sized]; omega
  split
  · simp [Sized]; omega
  trivial

theorem One.width_eq (h : One (c :: cs) tok tail) : width c cs = (c :: cs).length - tail.length := by
  have size := opening_size c cs
  cases h with
  | space op | newline op => simp [width, op]
  | comment op path =>
    rw [op] at size
    simp only [Sized, path.decompose, List.length_append] at size
    simp only [width, op, path.consume_eq, Option.elim, List.reverse_nil, List.nil_append]
    omega
  | token op path ok =>
    rw [op] at size
    simp only [Sized, path.decompose, List.length_append] at size
    simp only [width, op, path.consume_eq, Option.elim, List.reverse_reverse, List.length_append]
    omega
  | punct op longest =>
    simp only [width, op, longest.complete, Option.elim]
    rw [longest.2.1, List.length_append]
    omega

/-- Phase 3 with the number of the line in which each token starts. `ns` has
    the lines of the characters. -/
inductive ScansAt : Chars → List Nat → List (String × Nat) → Prop
  | nil : ScansAt [] ns []
  | cons : One input tok tail → ScansAt tail (ns.drop (input.length - tail.length)) ts →
      ScansAt input ns ((tok, ns.headD 0) :: ts)

/-- The tokens are those of `Scans`. -/
theorem ScansAt.scans (h : ScansAt input ns ts) : Scans input (ts.map (·.1)) := by
  induction h with
  | nil => exact .nil
  | cons one _ ih => exact .cons one ih

theorem scanAt_sound {fuel : Nat} {input : Chars} {ns : List Nat} {acc result : List (String × Nat)}
    (h : scanAt fuel input ns acc = some result) :
    ∃ ts, ScansAt input ns ts ∧ result = acc.reverse ++ ts := by
  induction fuel generalizing input ns acc with
  | zero =>
    cases input with
    | nil => exact ⟨_, .nil, by simpa [scanAt] using (Option.some.inj h).symm⟩
    | cons => contradiction
  | succ fuel ih =>
    cases input with
    | nil => exact ⟨_, .nil, by simpa [scanAt] using (Option.some.inj h).symm⟩
    | cons c cs =>
      rw [scanAt] at h
      split at h
      · contradiction
      · rename_i tok tail one
        have one := scanOne_sound one
        rw [one.width_eq] at h
        obtain ⟨_, path, eq⟩ := ih h
        exact ⟨_, .cons one path, by simpa using eq⟩

theorem ScansAt.complete (h : ScansAt input ns ts) (fuel : Nat) (acc : List (String × Nat))
    (bound : input.length ≤ fuel) : scanAt fuel input ns acc = some (acc.reverse ++ ts) := by
  induction h generalizing fuel acc with
  | nil => simp [scanAt]
  | @cons input tok tail ts ns head _ ih =>
    have shorter := head.progress
    cases input with
    | nil => cases head
    | cons c cs =>
      cases fuel with
      | zero => omega
      | succ fuel =>
        rw [scanAt, head.complete]
        simp only [head.width_eq]
        simpa using ih fuel ((tok, ns.headD 0) :: acc) (by omega)

/-- The tokens of a source and their lines. -/
def Numbered (source : String) (ts : List (String × Nat)) : Prop :=
  ∃ chars, Physical source chars ∧ ScansAt chars (numbers 1 (normalize source.toList)) ts

theorem Numbered.tokenizes (h : Numbered source ts) : Tokenizes source (ts.map (·.1)) := by
  obtain ⟨_, physical, scan⟩ := h
  exact ⟨_, physical, scan.scans⟩

theorem numbered_iff : numbered source = some ts ↔ Numbered source ts := by
  constructor
  · intro h
    obtain ⟨cs, input, out⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨result, path, eq⟩ := scanAt_sound out
    exact ⟨cs, physical_iff.mp input, by simpa [eq] using path⟩
  · rintro ⟨cs, physical, scan⟩
    exact Option.bind_eq_some_iff.mpr ⟨cs, physical_iff.mpr physical, by
      simpa using scan.complete cs.length [] (Nat.le_refl _)⟩

end LCC.Cparser.Preprocess
