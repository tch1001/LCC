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
      Truth defs (.expression ts) (n.value != 0)

inductive Chooses (defs : Macros) : Bool → Condition → Bool → Prop
  | inactive : Chooses defs false test false
  | test : Truth defs test b → Chooses defs true (neg, test) (neg != b)

theorem parts_flatten (depth : Nat) (ls : List Marked) : (parts depth ls).flatten = joined ls := by
  induction ls generalizing depth with
  | nil => rfl
  | cons l ls ih =>
    have := ih (nesting depth l)
    simp only [parts, joined]
    split
    · rename_i h; rw [h] at this; simp [← this]
    · rename_i h; rw [h] at this
      split <;> simp [← this]

theorem opens_sound {ps : List Marked} (h : opens ps = false) : Uncalled ps.flatten := by
  intro off rest e
  induction ps with
  | nil => contradiction
  | cons p ps ih =>
    have split (q : Marked) : Marked.trimLeft (p ++ q) =
        if Marked.trimLeft p = [] then Marked.trimLeft q else Marked.trimLeft p ++ q := by
      unfold Marked.trimLeft
      rw [List.dropWhile_append]
      simp only [List.isEmpty_iff]
    rw [List.flatten_cons, split] at e
    rw [opens] at h
    split at h
    · rename_i hp
      rw [if_pos hp] at e
      exact ih h e
    · rename_i t ts hp
      rw [hp, if_neg nofun] at e
      cases e
      contradiction

theorem expandParts_sound {ps : List Marked} {out : Marked} (h : expandParts fuel defs ps = some out) :
    Rescans defs ps.flatten out := by
  induction ps generalizing out with
  | nil => cases h; exact .nil
  | cons p ps ih =>
    rw [expandParts] at h
    split at h
    · contradiction
    · rename_i no
      obtain ⟨v, first, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨w, rest, rfl⟩ := Option.map_eq_some_iff.mp h
      have := ((rescan_sound defs fuel).1 _ _ first).append (ih rest) (opens_sound (by simpa using no))
      simpa using this

theorem expandLines_sound (h : expandLines fuel defs ls = some out) :
    ∃ v, Rescans defs (joined ls) v ∧ pending defs v = false ∧ out = spell v := by
  obtain ⟨v, some, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · contradiction
  rename_i done
  cases h
  refine ⟨v, ?_, by simpa using done, rfl⟩
  rcases Option.or_eq_some_iff.mp some with h | ⟨_, h⟩
  · rw [← parts_flatten 0]; exact expandParts_sound h
  · exact (rescan_sound defs fuel).1 _ _ h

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
  | text : Skippable (.text ls)
  | null : Skippable .null
  | define : Skippable (.define name value)
  | undef : Skippable (.undef name)
  | includeFile : Skippable (.includeFile name)
  | line : Skippable (.line last n file)
  | error : Skippable .error

/-- Local operational semantics. Entering and leaving included sources
    is handled by the file semantics. No rule accepts an active #error,
    a stray branch, a second #else or another definition of an existing macro. -/
inductive Step : State → Directive → State → Action → Prop
  | skip : active s.stack = false → Skippable d → Step s d s (.emit [])
  | text : active s.stack = true → Rescans s.defs (joined (shifted s.origin ls)) out → pending s.defs out = false →
      Step s (.text ls) s (.emit (compact (spell out)))
  | null : active s.stack = true → Step s .null s (.emit [])
  | define : active st = true → defs.lookup name = none →
      Step ⟨defs, st, o⟩ (.define name value) ⟨(name, value) :: defs, st, o⟩ (.emit [])
  | again : active s.stack = true → s.defs.lookup name = some old → old.same value = true →
      Step s (.define name value) s (.emit [])
  | undef : active st = true →
      Step ⟨defs, st, o⟩ (.undef name) ⟨defs.filter (·.1 != name), st, o⟩ (.emit [])
  | includeFile : active s.stack = true →
      Step s (.includeFile name) s (.includeFile name)
  | line : active s.stack = true →
      Step s (.line last n file) ⟨s.defs, s.stack, some ⟨last, n, file.or (s.origin.bind (·.file))⟩⟩ (.emit [])
  | start : Chooses defs (active st) test b →
      Step ⟨defs, st, o⟩ (.start test) ⟨defs, ⟨b, b, false⟩ :: st, o⟩ (.emit [])
  | elif : Chooses defs (active st && !taken) test b →
      Step ⟨defs, ⟨prev, taken, false⟩ :: st, o⟩ (.elif test)
        ⟨defs, ⟨b, taken || b, false⟩ :: st, o⟩ (.emit [])
  | otherwise : Step ⟨defs, ⟨prev, taken, false⟩ :: st, o⟩ .otherwise
      ⟨defs, ⟨!taken, true, true⟩ :: st, o⟩ (.emit [])
  | finish : Step ⟨defs, frame :: st, o⟩ .finish ⟨defs, st, o⟩ (.emit [])

theorem step_sound (h : step fuel s d = some (s', act)) : Step s d s' act := by
  rcases s with ⟨defs, stack, origin⟩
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
  | text ls =>
    cases a : active stack <;> simp [step, a] at h
    · obtain ⟨rfl, rfl⟩ := h; exact .skip a .text
    · obtain ⟨_, result, eq⟩ := Option.bind_eq_some_iff.mp h
      cases Option.some.inj eq
      obtain ⟨_, expansion, done, rfl⟩ := expandLines_sound result
      exact .text a expansion done
  | null =>
    cases a : active stack <;> simp [step, a] at h <;> obtain ⟨rfl, rfl⟩ := h
    · exact .skip a .null
    · exact .null a
  | define name value =>
    cases a : active stack <;> simp [step, a, guard] at h
    · obtain ⟨rfl, rfl⟩ := h; exact .skip a .define
    · cases defn : defs.lookup name with
      | none =>
        simp [defn] at h
        obtain ⟨rfl, rfl⟩ := h
        exact .define a defn
      | some old =>
        cases same : old.same value <;> simp [defn, same] at h
        · contradiction
        · obtain ⟨rfl, rfl⟩ := h
          exact .again a defn same
  | undef name =>
    cases a : active stack <;> simp [step, a] at h <;> obtain ⟨rfl, rfl⟩ := h
    · exact .skip a .undef
    · exact .undef a
  | includeFile name =>
    cases a : active stack <;> simp [step, a] at h <;> obtain ⟨rfl, rfl⟩ := h
    · exact .skip a .includeFile
    · exact .includeFile a
  | line last n file =>
    cases a : active stack <;> simp [step, a] at h <;> obtain ⟨rfl, rfl⟩ := h
    · exact .skip a .line
    · exact .line a
  | error =>
    cases a : active stack <;> simp [step, a] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .skip a .error

end LCC.Cparser.Preprocess
