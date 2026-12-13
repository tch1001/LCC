import LCC.Cparser.Preprocess.StringizeProof

namespace LCC.Cparser.Preprocess

/-- The argument reader as a left-to-right derivation with forward lists. -/
inductive Arguments : Nat → Tokens → Args → Tokens → Args → Tokens → Prop
  | finish : Arguments 0 cur done (")" :: ts) (done ++ [cur]) ts
  | push : Arguments (n + 1) (cur ++ ["("]) done ts args tail →
      Arguments n cur done ("(" :: ts) args tail
  | pop : Arguments n (cur ++ [")"]) done ts args tail →
      Arguments (n + 1) cur done (")" :: ts) args tail
  | separator : Arguments 0 [] (done ++ [cur]) ts args tail →
      Arguments 0 cur done ("," :: ts) args tail
  | other : t ≠ "(" → t ≠ ")" → (t = "," → n ≠ 0) →
      Arguments n (cur ++ [t]) done ts args tail →
      Arguments n cur done (t :: ts) args tail

theorem arguments_sound {depth cur done input args tail}
    (h : arguments depth cur done input = some (args, tail)) :
    Arguments depth cur.reverse done.reverse input args tail := by
  induction input generalizing depth cur done with
  | nil => contradiction
  | cons t ts ih =>
    rw [arguments.eq_def] at h
    simp only [beq_iff_eq, Bool.and_eq_true] at h
    split at h
    · subst t
      apply Arguments.push
      simpa using ih h
    · split at h
      · subst t
        split at h
        · cases h
          simpa using (Arguments.finish (cur := cur.reverse) (done := done.reverse) (ts := tail))
        · apply Arguments.pop
          simpa using ih h
      · split at h
        · rename_i pair
          rcases pair with ⟨rfl, rfl⟩
          apply Arguments.separator
          simpa using ih h
        · apply Arguments.other (by assumption) (by assumption) (by grind)
          simpa using ih h

/-- A simultaneous substitution traverses the original replacement list.
    A parameter inserts its entire value; otherwise a token is copied. -/
inductive Substitutes (bindings : List (String × Tokens)) : Tokens → Tokens → Prop
  | nil : Substitutes bindings [] []
  | keep : bindings.lookup t = none → Substitutes bindings ts out →
      Substitutes bindings (t :: ts) (t :: out)
  | replace : bindings.lookup t = some value → Substitutes bindings ts out →
      Substitutes bindings (t :: ts) (value ++ out)

theorem substitute_sound (params : Tokens) (values : Args) (body : Tokens) :
    Substitutes (params.zip values) body (substitute params values body) := by
  unfold substitute
  induction body with
  | nil => exact .nil
  | cons t ts ih =>
    cases h : (params.zip values).lookup t with
    | none => simpa [h] using Substitutes.keep h ih
    | some value => simpa [h] using Substitutes.replace h ih

/-- The raw operators bypass argument prescan. A pasted token must form
    a single identifier, which may itself name another macro. -/
inductive Prepares (params body : Tokens) : Args → Args → Tokens → Prop
  | ordinary : form params body = .ordinary → Prepares params body args args body
  | quote : form params body = .quote → Stringizes arg s →
      Prepares params body [arg] [] [s]
  | paste : form params body = .paste → atom x = true → atom y = true →
      identifier (x ++ y) = true → Prepares params body [[x], [y]] [] [x ++ y]

theorem prepare_sound (h : prepare params body args = some (pending, template)) :
    Prepares params body args pending template := by
  unfold prepare at h
  split at h
  · rename_i valid; cases h; exact .ordinary valid
  · rename_i valid; cases h; exact .quote valid (stringize_iff.mp rfl)
  · rename_i _ _ _ _ valid
    split at h
    · rename_i allowed
      cases h
      simp only [Bool.and_eq_true] at allowed
      exact .paste valid allowed.1.1 allowed.1.2 allowed.2
    · contradiction
  · contradiction

theorem Prepares.complete (h : Prepares params body args pending template) :
    prepare params body args = some (pending, template) := by
  cases h <;> simp_all [prepare, ← stringize_iff]

theorem Prepares.unique (a : Prepares params body args pending template)
    (b : Prepares params body args pending' template') :
    pending = pending' ∧ template = template' := by
  simpa using a.complete.symm.trans b.complete

mutual
  /-- Macro expansion with no reference to a fuel or execution order.
      A macro is disabled only while rescanning its replacement, after
      prescan of all arguments. -/
  inductive Expands (defs : Macros) : Tokens → Tokens → Tokens → Prop
    | nil : Expands defs off [] []
    | copy : ordinaryToken t = true → t ∉ off → defs.lookup t = none →
        Expands defs off ts rest →
        Expands defs off (t :: ts) (t :: rest)
    | object : ordinaryToken t = true → t ∉ off → defs.lookup t = some (.object body) →
        Expands defs (t :: off) body repl → Expands defs off ts rest →
        Expands defs off (t :: ts) (repl ++ rest)
    | call : ordinaryToken t = true → t ∉ off →
        defs.lookup t = some (.function params body) →
        trimLeft afterName = "(" :: ts → Arguments 0 [] [] ts raw tail →
        (actuals params raw).length = params.length →
        Prepares params body (actuals params raw) pending template →
        ExpandArgs defs off pending values →
        Substitutes (params.zip values) template substituted →
        Expands defs (t :: off) substituted repl → Expands defs off tail rest →
        Expands defs off (t :: afterName) (repl ++ rest)

  inductive ExpandArgs (defs : Macros) : Tokens → Args → Args → Prop
    | nil : ExpandArgs defs off [] []
    | cons : forwarded defs off arg = false → Expands defs off arg v →
        ExpandArgs defs off args vs → ExpandArgs defs off (arg :: args) (v :: vs)
    | forward : forwarded defs off arg = true → ExpandArgs defs off args vs →
        ExpandArgs defs off (arg :: args) (arg :: vs)
end

private theorem guard_sound {b : Bool} (h : (guard b : Option Unit) = some u) : b = true := by
  cases b <;> simp_all [guard]

theorem expansion_sound (defs : Macros) (fuel : Nat) :
    (∀ off ts out, expand defs off fuel ts = some out → Expands defs off ts out) ∧
    (∀ off args vs, expandArgs defs off fuel args = some vs → ExpandArgs defs off args vs) := by
  induction fuel with
  | zero =>
    constructor
    · intro off ts out h
      cases ts with
      | nil => simp [expand] at h; subst out; exact .nil
      | cons => simp [expand] at h
    · intro off args vs h
      cases args with
      | nil => simp [expandArgs] at h; subst vs; exact .nil
      | cons => simp [expandArgs] at h
  | succ fuel ih =>
    constructor
    · intro off ts out h
      cases ts with
      | nil => simp [expand] at h; subst out; exact .nil
      | cons t ts =>
        rw [expand] at h
        obtain ⟨_, guardOk, body⟩ := Option.bind_eq_some_iff.mp h
        have ok := guard_sound guardOk
        simp at ok
        split at body
        · rename_i missing
          obtain ⟨_, step, eq⟩ := Option.bind_eq_some_iff.mp body
          cases Option.some.inj eq
          exact .copy ok.1 ok.2 missing (ih.1 _ _ _ step)
        · rename_i value found
          obtain ⟨_, repl, after⟩ := Option.bind_eq_some_iff.mp body
          obtain ⟨_, rest, eq⟩ := Option.bind_eq_some_iff.mp after
          cases Option.some.inj eq
          exact .object ok.1 ok.2 found (ih.1 _ _ _ repl) (ih.1 _ _ _ rest)
        · rename_i params value found
          split at body
          · rename_i openParen
            obtain ⟨⟨raw, tail⟩, parse, after⟩ := Option.bind_eq_some_iff.mp body
            obtain ⟨_, valid, after⟩ := Option.bind_eq_some_iff.mp after
            obtain ⟨⟨_, _⟩, prepared, after⟩ := Option.bind_eq_some_iff.mp after
            obtain ⟨_, args, after⟩ := Option.bind_eq_some_iff.mp after
            obtain ⟨_, repl, after⟩ := Option.bind_eq_some_iff.mp after
            obtain ⟨_, rest, eq⟩ := Option.bind_eq_some_iff.mp after
            cases Option.some.inj eq
            exact .call ok.1 ok.2 found openParen (arguments_sound parse)
              (beq_iff_eq.mp (guard_sound valid)) (prepare_sound prepared)
              (ih.2 _ _ _ args) (substitute_sound ..)
              (ih.1 _ _ _ repl) (ih.1 _ _ _ rest)
          · contradiction
    · intro off args vs h
      cases args with
      | nil => simp [expandArgs] at h; subst vs; exact .nil
      | cons arg args =>
        rw [expandArgs] at h
        obtain ⟨_, val, after⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨_, rest, eq⟩ := Option.bind_eq_some_iff.mp after
        cases Option.some.inj eq
        split at val
        · rename_i pass
          cases Option.some.inj val
          exact .forward pass (ih.2 _ _ _ rest)
        · rename_i ordinary
          exact .cons (by simpa using ordinary) (ih.1 _ _ _ val) (ih.2 _ _ _ rest)

theorem expand_sound (h : expand defs off fuel ts = some out) : Expands defs off ts out :=
  (expansion_sound defs fuel).1 _ _ _ h

/-- No recognized macro survives in accepted output, even across the
    boundary between a replacement and the remainder of the input. -/
theorem Expands.normal (h : Expands defs off ts out) :
    ∀ t ∈ out, ordinaryToken t = true ∧ defs.lookup t = none := by
  induction h using Expands.rec (motive_2 := fun _ _ _ _ => True) <;>
    grind

end LCC.Cparser.Preprocess
