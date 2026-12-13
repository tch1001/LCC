/-
  Determinism of the preprocessing relations. In particular the proved
  semantics cannot justify different outputs for the same inputs.
-/
import LCC.Cparser.PreprocessProof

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

theorem Parses.unique (a : Parses input ds) (b : Parses input ds') : ds = ds' := by
  induction a generalizing ds' <;> cases b <;> grind

theorem Reads.unique (a : Reads source ds) (b : Reads source ds') : ds = ds' := by
  obtain ⟨_, lexical, parse⟩ := a
  obtain ⟨_, lexical', parse'⟩ := b
  cases lexical.unique lexical'
  exact parse.unique parse'

theorem Arguments.unique (a : Arguments n cur done input args tail)
    (b : Arguments n cur done input args' tail') : args = args' ∧ tail = tail' := by
  induction a generalizing args' tail' <;>
    generalize hi : _ :: _ = ts at b <;>
    cases b <;> grind

theorem Substitutes.unique (a : Substitutes bindings input out)
    (b : Substitutes bindings input out') : out = out' := by
  induction a generalizing out' <;> cases b <;> grind

theorem Expands.unique (a : Expands defs off input out)
    (b : Expands defs off input out') : out = out' := by
  induction a using Expands.rec
    (motive_2 := fun off input out _ => ∀ {out'}, ExpandArgs defs off input out' → out = out')
    generalizing out'
  · cases b; rfl
  · cases b <;> grind
  · cases b <;> grind
  · cases b <;> grind [→ Arguments.unique, → Prepares.unique, → Substitutes.unique]
  · intro _ other; cases other; rfl
  · rename_i other; cases other <;> grind
  · rename_i other; cases other <;> grind

theorem Truth.unique (a : Truth defs test b) (b' : Truth defs test c) : b = c := by
  cases a <;> cases b' <;> grind [→ Resolves.unique, → Expands.unique, → Expression.Evaluates.unique]

theorem Chooses.unique {test : Condition} (a : Chooses defs enabled test b) (b' : Chooses defs enabled test c) :
    b = c := by
  cases a <;> cases b' <;> grind [→ Truth.unique]

theorem Step.unique (a : Step s d next act) (b : Step s d next' act') :
    next = next' ∧ act = act' := by
  cases a <;> cases b <;> grind [cases Skippable, → Chooses.unique, → Expands.unique]

theorem Processes.unique (a : Processes headers s ds final ts)
    (b : Processes headers s ds final' ts') : final = final' ∧ ts = ts' := by
  induction a generalizing final' ts' <;> cases b <;>
    grind [→ Step.unique, → Reads.unique]

theorem Preprocesses.unique (a : Preprocesses env source ts) (b : Preprocesses env source ts') :
    ts = ts' := by
  obtain ⟨_, _, _, read, result⟩ := a
  obtain ⟨_, _, _, read', result'⟩ := b
  cases read.unique read'
  exact (result.unique result').2

/-- Every declarative derivation for a fixed environment and source
    renders the same text, independent of all execution budgets. -/
theorem Translates.unique (a : Translates env source text) (b : Translates env source text') :
    text = text' := by
  obtain ⟨_, _, prep, rfl, _⟩ := a
  obtain ⟨_, _, prep', rfl, _⟩ := b
  rw [prep.unique prep']

theorem run_fuel_independent (a : run env source = some text)
    (b : run {env with fuel := n} source = some text') : text = text' :=
  (run_sound a).unique (run_sound (env := {env with fuel := n}) b)

end LCC.Cparser.Preprocess
