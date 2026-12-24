import LCC.Cparser.Preprocess
import LCC.Cparser.Preprocess.ScanComplete
import LCC.Cparser.Preprocess.DirectivesProof

namespace LCC.Cparser.Preprocess

/-- One directive per logical line, in source order. `line` is the shared
    grammar of the restricted directive language. -/
inductive Parses : List Line → List Directive → Prop
  | nil : Parses [] []
  | cons : line ts = some d → Parses rest ds → Parses (ts :: rest) (d :: ds)

/-- The directives of a source, and the text between them. The tokens know
    the name of the source, if there is one, and their lines. -/
def Reads (file : Option String) (source : String) (ds : List Directive) : Prop :=
  ∃ ts ls, Numbered source ts ∧ Parses (split (placed file ts)) ls ∧ ds = merge ls

theorem parses_sound (h : input.mapM line = some ds) : Parses input ds := by
  induction input generalizing ds with
  | nil => simp at h; subst ds; exact .nil
  | cons t ts ih =>
    rw [List.mapM_cons] at h
    obtain ⟨d, parse, after⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rest, next, eq⟩ := Option.bind_eq_some_iff.mp after
    cases Option.some.inj eq
    exact .cons parse (ih next)

theorem readSource_sound (h : readSource file source = some ds) : Reads file source ds := by
  obtain ⟨ts, tokenize, parse⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨ls, each, rfl⟩ := Option.map_eq_some_iff.mp parse
  exact ⟨ts, ls, numbered_iff.mp tokenize, parses_sound each, rfl⟩

/-- Big-step file semantics. Every included source needs its own complete
    derivation with an empty conditional stack on entry and exit. Macro
    changes within it are visible to the continuation. -/
inductive Processes (headers paths : Headers) : State → List Directive → Macros → Tokens → Prop
  | nil : Processes headers paths ⟨defs, [], origin⟩ [] defs []
  | emit : Step s d s' (.emit ts) → Processes headers paths s' ds final rest →
      Processes headers paths s (d :: ds) final (ts ++ rest)
  | includeFile : Step s d s' (.includeFile name) → headers.lookup name = some source →
      Reads (paths.lookup name) source included → Processes headers paths ⟨s'.defs, [], none⟩ included defs ts →
      Processes headers paths ⟨defs, s'.stack, s'.origin⟩ ds final rest →
      Processes headers paths s (d :: ds) final (ts ++ rest)

theorem process_sound {headers paths budget fuel s ds final ts}
    (h : process headers paths budget fuel s ds = some (final, ts)) :
    Processes headers paths s ds final ts := by
  induction fuel generalizing s ds final ts with
  | zero =>
    cases ds with
    | nil =>
      rcases s with ⟨defs, _ | _, _⟩
      · cases Option.some.inj h; exact .nil
      · contradiction
    | cons => contradiction
  | succ fuel ih =>
    cases ds with
    | nil =>
      rcases s with ⟨defs, _ | _, _⟩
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
  ∃ ds final, Reads env.file source ds ∧ Processes env.headers env.paths ⟨initialDefs env, [], none⟩ ds final ts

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

private theorem render_ascii (ok : ∀ t ∈ ts, t.toList.all ascii = true) :
    (render ts).toList.all ascii = true := by
  have space : " ".toList.all ascii = true := rfl
  have lf : "\n".toList.all ascii = true := rfl
  unfold render
  rw [String.toList_append, List.all_append, lf, Bool.and_true]
  induction ts with
  | nil => rfl
  | cons t rest ih =>
    have head := ok t (by simp)
    have tail := ih (fun u hu => ok u (List.mem_cons_of_mem _ hu))
    cases rest with
    | nil => simpa only [String.intercalate_singleton]
    | cons =>
      rw [String.intercalate_cons_cons]
      simp only [String.toList_append, List.all_append, head, space, tail, Bool.and_true]

/-- Unicode in comments can never leak into canonical frontend text. -/
theorem Translates.ascii_output (h : Translates env source text) :
    text.toList.all ascii = true := by
  obtain ⟨_, _, _, rfl, ⟨_, _, path⟩, rfl⟩ := h
  apply render_ascii
  intro t member
  exact path.ascii_spellings t (List.mem_filter.mp member).1

end LCC.Cparser.Preprocess
