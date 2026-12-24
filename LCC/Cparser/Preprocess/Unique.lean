/-
  Determinism of the preprocessing relations. In particular the proved
  semantics cannot justify different outputs for the same inputs.
-/
import LCC.Cparser.PreprocessProof

namespace LCC.Cparser.Preprocess

theorem Parses.unique (a : Parses input ds) (b : Parses input ds') : ds = ds' := by
  induction a generalizing ds' <;> cases b <;> grind

theorem Reads.unique (a : Reads file source ds) (b : Reads file source ds') : ds = ds' := by
  obtain ⟨_, _, lexical, parse, rfl⟩ := a
  obtain ⟨_, _, lexical', parse', rfl⟩ := b
  cases Option.some.inj ((numbered_iff.mpr lexical).symm.trans (numbered_iff.mpr lexical'))
  rw [parse.unique parse']

theorem Arguments.unique (a : Arguments n cur done input args last tail)
    (b : Arguments n cur done input args' last' tail') : args = args' ∧ last = last' ∧ tail = tail' := by
  simpa using a.complete.symm.trans b.complete

theorem Expands.unique (a : Expands defs off input out)
    (b : Expands defs off input out') : out = out' := by
  obtain ⟨n, ha⟩ := a.complete
  obtain ⟨m, hb⟩ := b.complete
  exact Option.some.inj ((ha _ (Nat.le_max_left n m)).symm.trans (hb _ (Nat.le_max_right n m)))

theorem Truth.unique (a : Truth defs test b) (b' : Truth defs test c) : b = c := by
  cases a <;> cases b' <;> grind [→ Resolves.unique, → Expands.unique, → Expression.Evaluates.unique]

theorem Chooses.unique {test : Condition} (a : Chooses defs enabled test b) (b' : Chooses defs enabled test c) :
    b = c := by
  cases a <;> cases b' <;> grind [→ Truth.unique]

theorem Step.unique (a : Step s d next act) (b : Step s d next' act') :
    next = next' ∧ act = act' := by
  cases a <;> cases b <;> grind [cases Skippable, → Chooses.unique, → Rescans.unique]

theorem Processes.unique (a : Processes headers paths s ds final ts)
    (b : Processes headers paths s ds final' ts') : final = final' ∧ ts = ts' := by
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
