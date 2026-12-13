import LCC.Cparser.Preprocess.DefinedProof
import LCC.Cparser.Preprocess.ExpressionProof

namespace LCC.Cparser.Preprocess

inductive Truth (defs : Macros) : Test → Bool → Prop
  | defined : Truth defs (.defined name) (defs.lookup name).isSome
  | allDefined : (b = true ↔ ∀ term ∈ terms, holds defs term = true) →
      Truth defs (.allDefined terms) b
  | anyDefined : (b = true ↔ ∃ term ∈ terms, holds defs term = true) →
      Truth defs (.anyDefined terms) b
  | expression : Resolves defs ts resolved →
      Expands defs [] resolved out → Expression.Evaluates (compact out) n →
      Truth defs (.expression ts) (n != 0)

inductive Chooses (defs : Macros) : Bool → Condition → Bool → Prop
  | inactive : Chooses defs false test false
  | test : Truth defs test b → Chooses defs true (neg, test) (neg != b)

theorem choose_sound (h : choose fuel defs enabled test = some b) :
    Chooses defs enabled test b := by
  rcases test with ⟨neg, test⟩
  cases enabled with
  | false => simp [choose] at h; subst b; exact .inactive
  | true =>
    obtain ⟨value, ok, eq⟩ := Option.map_eq_some_iff.mp h
    subst b
    apply Chooses.test
    cases test with
    | defined name => cases Option.some.inj ok; exact .defined
    | allDefined terms => cases Option.some.inj ok; exact .allDefined List.all_eq_true
    | anyDefined terms => cases Option.some.inj ok; exact .anyDefined List.any_eq_true
    | expression ts =>
      obtain ⟨_, resolve, after⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨_, expansion, after⟩ := Option.bind_eq_some_iff.mp after
      obtain ⟨_, evaluated, eq⟩ := Option.bind_eq_some_iff.mp after
      cases Option.some.inj eq
      exact .expression (resolveDefined_sound resolve) (expand_sound expansion) (Expression.eval_sound evaluated)

inductive Skippable : Directive → Prop
  | text : Skippable (.text ts)
  | define : Skippable (.define name value)
  | undef : Skippable (.undef name)
  | includeFile : Skippable (.includeFile name)
  | error : Skippable .error

/-- Local operational semantics. Entering and leaving included sources
    is handled by the file semantics. No rule accepts an active #error,
    a stray branch, a second #else or an existing macro's redefinition. -/
inductive Step : State → Directive → State → Action → Prop
  | skip : active s.stack = false → Skippable d → Step s d s (.emit [])
  | text : active s.stack = true → Expands s.defs [] ts out →
      Step s (.text ts) s (.emit (compact out))
  | define : active st = true → defs.lookup name = none →
      Step ⟨defs, st⟩ (.define name value) ⟨(name, value) :: defs, st⟩ (.emit [])
  | undef : active st = true →
      Step ⟨defs, st⟩ (.undef name) ⟨defs.filter (·.1 != name), st⟩ (.emit [])
  | includeFile : active s.stack = true →
      Step s (.includeFile name) s (.includeFile name)
  | start : Chooses defs (active st) test b →
      Step ⟨defs, st⟩ (.start test) ⟨defs, ⟨b, b, false⟩ :: st⟩ (.emit [])
  | elif : Chooses defs (active st && !taken) test b →
      Step ⟨defs, ⟨prev, taken, false⟩ :: st⟩ (.elif test)
        ⟨defs, ⟨b, taken || b, false⟩ :: st⟩ (.emit [])
  | otherwise : Step ⟨defs, ⟨prev, taken, false⟩ :: st⟩ .otherwise
      ⟨defs, ⟨!taken, true, true⟩ :: st⟩ (.emit [])
  | finish : Step ⟨defs, frame :: st⟩ .finish ⟨defs, st⟩ (.emit [])

theorem step_sound (h : step fuel s d = some (s', act)) : Step s d s' act := by
  rcases s with ⟨defs, stack⟩
  cases d with
  | start test =>
    rw [step] at h
    obtain ⟨_, choice, eq⟩ := Option.bind_eq_some_iff.mp h
    cases Option.some.inj eq
    exact .start (choose_sound choice)
  | elif test =>
    rcases stack with _ | ⟨⟨prev, taken, _ | _⟩, st⟩
    · contradiction
    · rw [step] at h
      obtain ⟨_, choice, eq⟩ := Option.bind_eq_some_iff.mp h
      cases Option.some.inj eq
      exact .elif (choose_sound choice)
    · contradiction
  | otherwise =>
    rcases stack with _ | ⟨⟨prev, taken, _ | _⟩, st⟩
    · contradiction
    · cases Option.some.inj h; exact .otherwise
    · contradiction
  | finish =>
    cases stack with
    | nil => contradiction
    | cons => cases Option.some.inj h; exact .finish
  | text ts =>
    cases a : active stack <;> simp [step, a] at h
    · obtain ⟨rfl, rfl⟩ := h; exact .skip a .text
    · obtain ⟨_, result, eq⟩ := Option.bind_eq_some_iff.mp h
      cases Option.some.inj eq
      exact .text a (expand_sound result)
  | define name value =>
    cases a : active stack <;> simp [step, a, guard] at h
    · obtain ⟨rfl, rfl⟩ := h; exact .skip a .define
    · cases defn : defs.lookup name with
      | none =>
        simp [defn] at h
        obtain ⟨rfl, rfl⟩ := h
        exact .define a defn
      | some => simp [defn] at h; contradiction
  | undef name =>
    cases a : active stack <;> simp [step, a] at h <;> obtain ⟨rfl, rfl⟩ := h
    · exact .skip a .undef
    · exact .undef a
  | includeFile name =>
    cases a : active stack <;> simp [step, a] at h <;> obtain ⟨rfl, rfl⟩ := h
    · exact .skip a .includeFile
    · exact .includeFile a
  | error =>
    cases a : active stack <;> simp [step, a] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .skip a .error

end LCC.Cparser.Preprocess
