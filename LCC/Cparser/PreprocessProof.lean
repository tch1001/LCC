import LCC.Cparser.Preprocess
import LCC.Cparser.Preprocess.TokensProof
import LCC.Cparser.Preprocess.DirectivesProof

namespace LCC.Cparser.Preprocess

/-- One directive per logical line, in source order. `line` is the shared
    grammar of the restricted directive language. -/
inductive Parses : List Tokens → List Directive → Prop
  | nil : Parses [] []
  | cons : line ts = some d → Parses rest ds → Parses (ts :: rest) (d :: ds)

def Reads (source : String) (ds : List Directive) : Prop :=
  ∃ ts, Tokenizes source ts ∧ Parses (ts.splitOn "\n") ds

theorem parses_sound (h : input.mapM line = some ds) : Parses input ds := by
  induction input generalizing ds with
  | nil => simp at h; subst ds; exact .nil
  | cons t ts ih =>
    rw [List.mapM_cons] at h
    obtain ⟨d, parse, after⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rest, next, eq⟩ := Option.bind_eq_some_iff.mp after
    cases Option.some.inj eq
    exact .cons parse (ih next)

theorem readSource_sound (h : readSource source = some ds) : Reads source ds := by
  obtain ⟨ts, tokenize, parse⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨ts, tokens_sound tokenize, parses_sound parse⟩

/-- Big-step file semantics. Every included source needs its own complete
    derivation with an empty conditional stack on entry and exit. Macro
    changes within it are visible to the continuation. -/
inductive Processes (headers : Headers) : State → List Directive → Macros → Tokens → Prop
  | nil : Processes headers ⟨defs, []⟩ [] defs []
  | emit : Step s d s' (.emit ts) → Processes headers s' ds final rest →
      Processes headers s (d :: ds) final (ts ++ rest)
  | includeFile : Step s d s' (.includeFile name) → headers.lookup name = some source →
      Reads source included → Processes headers ⟨s'.defs, []⟩ included defs ts →
      Processes headers ⟨defs, s'.stack⟩ ds final rest →
      Processes headers s (d :: ds) final (ts ++ rest)

theorem process_sound {headers budget fuel s ds final ts}
    (h : process headers budget fuel s ds = some (final, ts)) :
    Processes headers s ds final ts := by
  induction fuel generalizing s ds final ts with
  | zero =>
    cases ds with
    | nil =>
      rcases s with ⟨defs, _ | _⟩
      · cases Option.some.inj h; exact .nil
      · contradiction
    | cons => contradiction
  | succ fuel ih =>
    cases ds with
    | nil =>
      rcases s with ⟨defs, _ | _⟩
      · cases Option.some.inj h; exact .nil
      · contradiction
    | cons d ds =>
      rw [process] at h
      obtain ⟨⟨s', act⟩, steph, after⟩ := Option.bind_eq_some_iff.mp h
      cases act with
      | emit tokens =>
        obtain ⟨⟨_, _⟩, tail, eq⟩ := Option.bind_eq_some_iff.mp after
        cases Option.some.inj eq
        exact .emit (step_sound steph) (ih tail)
      | includeFile name =>
        obtain ⟨_, lookup, after⟩ := Option.bind_eq_some_iff.mp after
        obtain ⟨_, read, after⟩ := Option.bind_eq_some_iff.mp after
        obtain ⟨⟨_, _⟩, included, after⟩ := Option.bind_eq_some_iff.mp after
        obtain ⟨⟨_, _⟩, rest, eq⟩ := Option.bind_eq_some_iff.mp after
        cases Option.some.inj eq
        exact .includeFile (step_sound steph) lookup (readSource_sound read)
          (ih included) (ih rest)

/-- The environment contributes only the specified source strings and
    initial macro table. Derivations make no reference to the fuel. -/
def Preprocesses (env : Env) (source : String) (ts : Tokens) : Prop :=
  ((∀ binding ∈ env.predefined, macroName binding.1 = true) ∧
   (∀ binding ∈ env.aliases, macroName binding.1 = true ∧ macroName binding.2 = true)) ∧
  ∃ ds final, Reads source ds ∧ Processes env.headers ⟨initialDefs env, []⟩ ds final ts

def Translates (env : Env) (source text : String) : Prop :=
  ∃ ts spelled, Preprocesses env source ts ∧ text = render ts ∧
    Tokenizes text spelled ∧ spellings spelled = ts

private theorem guard_eq_true {b : Bool} (h : (guard b : Option Unit) = some u) :
    b = true := by
  cases b <;> simp_all [guard]

theorem preprocess_sound (h : preprocess env source = some ts) :
    Preprocesses env source ts := by
  obtain ⟨_, valid, after⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, read, after⟩ := Option.bind_eq_some_iff.mp after
  obtain ⟨⟨_, _⟩, execution, eq⟩ := Option.bind_eq_some_iff.mp after
  cases Option.some.inj eq
  have ok := guard_eq_true valid
  simp only [Bool.and_eq_true, List.all_eq_true] at ok
  exact ⟨ok, _, _, readSource_sound read, process_sound execution⟩

/-- End-to-end soundness of the checked preprocessing path, for every
    environment and every successful source/output pair. -/
theorem run_sound (h : run env source = some text) : Translates env source text := by
  obtain ⟨ts, prep, after⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨out, scan, after⟩ := Option.bind_eq_some_iff.mp after
  obtain ⟨_, valid, eq⟩ := Option.bind_eq_some_iff.mp after
  cases Option.some.inj eq
  exact ⟨ts, out, preprocess_sound prep, rfl, tokens_sound scan, beq_iff_eq.mp (guard_eq_true valid)⟩

end LCC.Cparser.Preprocess
