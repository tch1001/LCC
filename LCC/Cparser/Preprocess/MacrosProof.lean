import LCC.Cparser.Preprocess.StringizeProof
import LCC.Cparser.Preprocess.ScanComplete

namespace LCC.Cparser.Preprocess

/-- The argument reader as a left-to-right derivation with forward lists. -/
inductive Arguments : Nat → Marked → Args → Marked → Args → Marks → Marked → Prop
  | finish : Arguments 0 cur done ((")", off) :: ts) (done ++ [cur]) off ts
  | push : Arguments (n + 1) (cur ++ [("(", off)]) done ts args last tail →
      Arguments n cur done (("(", off) :: ts) args last tail
  | pop : Arguments n (cur ++ [(")", off)]) done ts args last tail →
      Arguments (n + 1) cur done ((")", off) :: ts) args last tail
  | separator : Arguments 0 [] (done ++ [cur]) ts args last tail →
      Arguments 0 cur done ((",", off) :: ts) args last tail
  | other : t ≠ "(" → t ≠ ")" → (t = "," → n ≠ 0) →
      Arguments n (cur ++ [(t, off)]) done ts args last tail →
      Arguments n cur done ((t, off) :: ts) args last tail

theorem arguments_sound {depth cur done input args last tail}
    (h : arguments depth cur done input = some (args, last, tail)) :
    Arguments depth cur.reverse done.reverse input args last tail := by
  induction input generalizing depth cur done with
  | nil => contradiction
  | cons t ts ih =>
    obtain ⟨t, off⟩ := t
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
          simpa using (Arguments.finish (cur := cur.reverse) (done := done.reverse) (off := last) (ts := tail))
        · apply Arguments.pop
          simpa using ih h
      · split at h
        · rename_i pair
          rcases pair with ⟨rfl, rfl⟩
          apply Arguments.separator
          simpa using ih h
        · apply Arguments.other (by assumption) (by assumption) (by grind)
          simpa using ih h

theorem Arguments.complete (h : Arguments n cur done input args last tail) :
    arguments n cur.reverse done.reverse input = some (args, last, tail) := by
  induction h with
  | finish => rw [arguments.eq_def]; simp
  | push _ ih => rw [arguments.eq_def]; simpa using ih
  | pop _ ih => rw [arguments.eq_def]; simpa using ih
  | separator _ ih => rw [arguments.eq_def]; simpa using ih
  | other notOpen notClose comma _ ih =>
    rw [arguments.eq_def]
    simpa [notOpen, notClose, show ¬(_ = "," ∧ _ = 0) from fun h => comma h.1 h.2] using ih

/-- The text after a call does not matter for its arguments. -/
theorem Arguments.append (h : Arguments n cur done input args last tail) (more : Marked) :
    Arguments n cur done (input ++ more) args last (tail ++ more) := by
  induction h with
  | finish => exact .finish
  | push _ ih => exact .push ih
  | pop _ ih => exact .pop ih
  | separator _ ih => exact .separator ih
  | other a b c _ ih => exact .other a b c ih

/-! ## Replacement -/

/-- What an operand of `##` stands for. The argument is not expanded. -/
inductive Raw (args : Bindings) : Operand → Marked → Prop
  | token : Raw args (.token t) [(t, .none)]
  | formal : args.lookup x = some v → Raw args (.formal x) v
  | quote : args.lookup x = some v → Stringizes (spell v) s → Raw args (.quote x) [(s, .none)]

theorem raw_iff {args : Bindings} {o : Operand} : o.raw args = some v ↔ Raw args o v := by
  constructor
  · intro h
    cases o with
    | token => cases h; exact .token
    | formal => exact .formal h
    | quote =>
      obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp h
      exact .quote ha (stringize_iff.mp rfl)
  · intro h
    cases h with
    | token => rfl
    | formal h => exact h
    | quote h hs => simp [Operand.raw, h, stringize_iff.mpr hs]

/-- `##` joins the last token of a list with the first of another, and the
    result must be one token. An empty operand changes nothing. -/
inductive Joins : Marked → Marked → Marked → Prop
  | left : Joins [] r r
  | right : Joins l [] l
  | paste : Tokenizes (a ++ b ++ "\n") [a ++ b, "\n"] →
      Joins (l ++ [(a, off)]) ((b, off') :: r) (l ++ (a ++ b, off.meet off') :: r)

theorem single_iff : single t = true ↔ Tokenizes (t ++ "\n") [t, "\n"] := by
  unfold single
  rw [beq_iff_eq]
  exact ⟨tokens_sound, Tokenizes.complete⟩

theorem join_sound {l r v : Marked} (h : join l r = some v) : Joins l r v := by
  induction l generalizing v with
  | nil => cases r <;> (cases h; exact .left)
  | cons x l ih =>
    cases l with
    | nil =>
      cases r with
      | nil => cases h; exact .right
      | cons y r =>
        obtain ⟨a, off⟩ := x
        obtain ⟨b, off'⟩ := y
        simp only [join] at h
        split at h
        · rename_i ok
          cases h
          exact .paste (l := []) (single_iff.mp ok)
        · contradiction
    | cons y l =>
      rw [join] at h
      obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp h
      generalize hl : y :: l = l' at ih hw
      cases ih hw with
      | left => contradiction
      | right => exact .right
      | paste ok => exact .paste (l := x :: _) ok

theorem Joins.complete {l r v : Marked} (h : Joins l r v) : join l r = some v := by
  cases h with
  | left => cases r <;> rfl
  | right =>
    induction l with
    | nil => rfl
    | cons x l ih =>
      cases l with
      | nil => rfl
      | cons y l => rw [join, ih]; rfl
  | @paste a b l off off' r ok =>
    induction l with
    | nil => simp [join, single_iff.mpr ok]
    | cons x l ih =>
      cases l with
      | nil => simp [join, single_iff.mpr ok]
      | cons y l =>
        simp only [List.cons_append] at ih ⊢
        rw [join, ih]
        rfl

/-- The operands of `##` are joined from left to right. -/
inductive JoinsAll (args : Bindings) : Marked → List Operand → Marked → Prop
  | nil : JoinsAll args l [] l
  | cons : Raw args o r → Joins l r m → JoinsAll args m os v → JoinsAll args l (o :: os) v

theorem joinAll_iff {args : Bindings} {os : List Operand} {l v : Marked} :
    joinAll args l os = some v ↔ JoinsAll args l os v := by
  constructor
  · intro h
    induction os generalizing l with
    | nil => cases h; exact .nil
    | cons o os ih =>
      obtain ⟨r, hr, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨m, hm, h⟩ := Option.bind_eq_some_iff.mp h
      exact .cons (raw_iff.mp hr) (join_sound hm) (ih h)
  · intro h
    induction h with
    | nil => rfl
    | cons hr hm _ ih => rw [joinAll, raw_iff.mpr hr]; simp [hm.complete, ih]

/-- A simultaneous substitution. A parameter that is no operand of `#` or
    `##` stands for its expanded argument. -/
inductive Replaces (args values : Bindings) : List Piece → Marked → Prop
  | nil : Replaces args values [] []
  | space : Replaces args values ps out → Replaces args values (.space :: ps) ((" ", .none) :: out)
  | value : values.lookup x = some v → Replaces args values ps out →
      Replaces args values (.chain (.formal x) [] :: ps) (v ++ out)
  | chain : (∀ x, o = .formal x → os ≠ []) → Raw args o l → JoinsAll args l os v →
      Replaces args values ps out → Replaces args values (.chain o os :: ps) (v ++ out)

theorem replace_iff {args values : Bindings} {ps : List Piece} {out : Marked} :
    replace args values ps = some out ↔ Replaces args values ps out := by
  constructor
  · intro h
    induction ps generalizing out with
    | nil => cases h; exact .nil
    | cons p ps ih =>
      rw [replace.eq_def] at h
      split at h
      · contradiction
      · rename_i e
        cases e
        obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp h
        exact .space (ih hw)
      · rename_i e
        cases e
        obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp h
        exact .value hv (ih hw)
      · rename_i o os _ no e
        cases e
        obtain ⟨l, hl, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp h
        exact .chain (fun x hx ho => no x hx ho) (raw_iff.mp hl) (joinAll_iff.mp hv) (ih hw)
  · intro h
    induction h with
    | nil => rfl
    | space _ ih => simp [replace, ih]
    | value hv _ ih => simp [replace, hv, ih]
    | @chain o os l v ps out no hl hv _ ih =>
      rw [replace.eq_def]
      split
      · contradiction
      · rename_i e; cases e
      · rename_i e; cases e; exact absurd rfl (no _ rfl)
      · rename_i e; cases e
        rw [raw_iff.mpr hl]
        simp [joinAll_iff.mpr hv, ih]

/-! ## Expansion -/

/-- No call: the next token is no parenthesis. -/
def Uncalled (ts : Marked) : Prop := ∀ off rest, Marked.trimLeft ts ≠ ("(", off) :: rest

mutual
  /-- Macro expansion with no reference to a fuel or execution order. The
      replacement is expanded along with the text after the call. Its tokens
      carry the name of the macro, which is then not replaced again. The
      arguments are expanded before, each as if it were the whole text. -/
  inductive Rescans (defs : Macros) : Marked → Marked → Prop
    | nil : Rescans defs [] []
    | place : off.here t = some s → ordinaryToken s = true → defs.lookup s = none → Rescans defs ts rest →
        Rescans defs ((t, off) :: ts) ((s, off) :: rest)
    | copy : ordinaryToken t = true → defs.lookup t = none → Rescans defs ts rest →
        Rescans defs ((t, off) :: ts) ((t, off) :: rest)
    | inside : ordinaryToken t = true → defs.lookup t = some m → t ∈ off.sure → Rescans defs ts rest →
        Rescans defs ((t, off) :: ts) ((t, off) :: rest)
    | uncalled : ordinaryToken t = true → t ∉ off.sure → defs.lookup t = some (.function params body) →
        Uncalled ts → Rescans defs ts rest →
        Rescans defs ((t, off) :: ts) ((t, off) :: rest)
    | object : ordinaryToken t = true → t ∉ off.sure → t ∉ off.maybe →
        defs.lookup t = some (.object body) →
        pieces [] body = some ps → Replaces [] [] ps new →
        Rescans defs (Marked.add (off.enter t) new ++ ts) out →
        Rescans defs ((t, off) :: ts) out
    | call : ordinaryToken t = true → t ∉ off.sure → t ∉ off.maybe →
        defs.lookup t = some (.function params body) →
        Marked.trimLeft afterName = ("(", off') :: ts → Arguments 0 [] [] ts raw last tail →
        (actuals params raw).length = params.length → pieces params body = some ps →
        Prescans defs (plain ps) (params.zip (actuals params raw)) values →
        Replaces (params.zip (actuals params raw)) values ps new →
        Rescans defs (Marked.add ((off.meet last).enter t) new ++ tail) out →
        Rescans defs ((t, off) :: afterName) out

  /-- The expanded arguments of the parameters in `used`. -/
  inductive Prescans (defs : Macros) : Tokens → Bindings → Bindings → Prop
    | nil : Prescans defs used [] []
    | cons : x ∈ used → Rescans defs arg v →
        Prescans defs used args vs → Prescans defs used ((x, arg) :: args) ((x, v) :: vs)
    | skip : x ∉ used → Prescans defs used args vs → Prescans defs used ((x, arg) :: args) vs
end

/-- The expansion of a text that has no name of a macro in the end. The text
    is in no replacement except of the macros in `off`. -/
def Expands (defs : Macros) (off ts out : Tokens) : Prop :=
  ∃ v, Rescans defs (mark off ts) v ∧ (∀ t ∈ v, defs.lookup t.1 = none) ∧ out = spell v

private theorem guard_sound {b : Bool} (h : (guard b : Option Unit) = some u) : b = true := by
  cases b <;> simp_all [guard]

theorem Marks.here_ordinary {off : Marks} (h : ordinaryToken t = true) : off.here t = .none := by
  unfold here
  cases off.place with
  | none => rfl
  | some p =>
    have line : t ≠ "__LINE__" := by rintro rfl; contradiction
    have file : t ≠ "__FILE__" := by rintro rfl; contradiction
    simp [line, file]

theorem rescan_sound (defs : Macros) (fuel : Nat) :
    (∀ ts out, rescan defs fuel ts = some out → Rescans defs ts out) ∧
    (∀ used args vs, prescan defs fuel used args = some vs → Prescans defs used args vs) := by
  induction fuel with
  | zero =>
    constructor
    · intro ts out h
      cases ts with
      | nil => simp [rescan] at h; subst out; exact .nil
      | cons => simp [rescan] at h
    · intro used args vs h
      cases args with
      | nil => simp [prescan] at h; subst vs; exact .nil
      | cons => simp [prescan] at h
  | succ fuel ih =>
    constructor
    · intro ts out h
      cases ts with
      | nil => simp [rescan] at h; subst out; exact .nil
      | cons t ts =>
        obtain ⟨t, off⟩ := t
        rw [rescan] at h
        split at h
        · rename_i s here
          obtain ⟨_, ok, h⟩ := Option.bind_eq_some_iff.mp h
          obtain ⟨_, step, eq⟩ := Option.bind_eq_some_iff.mp h
          cases Option.some.inj eq
          have ok := guard_sound ok
          simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at ok
          exact .place here ok.1 ok.2 (ih.1 _ _ step)
        obtain ⟨_, ok, body⟩ := Option.bind_eq_some_iff.mp h
        have ok := guard_sound ok
        split at body
        · rename_i missing
          obtain ⟨_, step, eq⟩ := Option.bind_eq_some_iff.mp body
          cases Option.some.inj eq
          exact .copy ok missing (ih.1 _ _ step)
        · rename_i m found
          split at body
          · rename_i sure
            obtain ⟨_, step, eq⟩ := Option.bind_eq_some_iff.mp body
            cases Option.some.inj eq
            exact .inside ok found (by simpa using sure) (ih.1 _ _ step)
          rename_i sure
          have sure : t ∉ off.sure := by simpa using sure
          split at body
          · obtain ⟨_, fresh, body⟩ := Option.bind_eq_some_iff.mp body
            have fresh := guard_sound fresh
            obtain ⟨_, grammar, body⟩ := Option.bind_eq_some_iff.mp body
            obtain ⟨_, new, body⟩ := Option.bind_eq_some_iff.mp body
            exact .object ok sure (by simpa using fresh) found grammar (replace_iff.mp new) (ih.1 _ _ body)
          · split at body
            · rename_i openParen
              obtain ⟨_, fresh, body⟩ := Option.bind_eq_some_iff.mp body
              have fresh := guard_sound fresh
              obtain ⟨⟨raw, last, tail⟩, parse, after⟩ := Option.bind_eq_some_iff.mp body
              obtain ⟨_, valid, after⟩ := Option.bind_eq_some_iff.mp after
              obtain ⟨_, grammar, after⟩ := Option.bind_eq_some_iff.mp after
              obtain ⟨_, args, after⟩ := Option.bind_eq_some_iff.mp after
              obtain ⟨_, new, after⟩ := Option.bind_eq_some_iff.mp after
              exact .call ok sure (by simpa using fresh) found openParen (arguments_sound parse)
                (beq_iff_eq.mp (guard_sound valid)) grammar (ih.2 _ _ _ args) (replace_iff.mp new)
                (ih.1 _ _ after)
            · rename_i no
              obtain ⟨_, step, eq⟩ := Option.bind_eq_some_iff.mp body
              cases Option.some.inj eq
              exact .uncalled ok sure found (fun _ _ => no _ _) (ih.1 _ _ step)
    · intro used args vs h
      cases args with
      | nil => simp [prescan] at h; subst vs; exact .nil
      | cons arg args =>
        obtain ⟨x, arg⟩ := arg
        rw [prescan] at h
        split at h
        · rename_i use
          have use : x ∈ used := by simpa using use
          obtain ⟨_, val, after⟩ := Option.bind_eq_some_iff.mp h
          obtain ⟨_, rest, eq⟩ := Option.bind_eq_some_iff.mp after
          cases Option.some.inj eq
          exact .cons use (ih.1 _ _ val) (ih.2 _ _ _ rest)
        · rename_i use
          exact .skip (by simpa using use) (ih.2 _ _ _ h)

theorem expand_sound (h : expand defs off fuel ts = some out) : Expands defs off ts out := by
  obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · rename_i none
    cases h
    exact ⟨v, (rescan_sound defs fuel).1 _ _ hv, by simpa using none, rfl⟩
  · contradiction

theorem Rescans.ordinary (h : Rescans defs ts out) : ∀ t ∈ out, ordinaryToken t.1 = true := by
  induction h using Rescans.rec (motive_2 := fun _ _ _ _ => True) <;> grind

/-- The name of a macro that is left is in a replacement of the macro, or the
    macro is function-like and the token was not followed by a parenthesis. -/
theorem Rescans.normal (h : Rescans defs ts out) :
    ∀ t ∈ out, defs.lookup t.1 = none ∨ t.1 ∈ t.2.sure ∨
      ∃ params body, defs.lookup t.1 = some (.function params body) := by
  induction h using Rescans.rec (motive_2 := fun _ _ _ _ => True) <;> grind

/-- No recognized macro survives in accepted output, even across the
    boundary between a replacement and the remainder of the input. -/
theorem Expands.normal (h : Expands defs off ts out) :
    ∀ t ∈ out, ordinaryToken t = true ∧ defs.lookup t = none := by
  obtain ⟨v, hv, none, rfl⟩ := h
  intro t ht
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
  exact ⟨hv.ordinary u hu, none u hu⟩

theorem trimLeft_append {ts more : Marked} {off : Marks} {rest : Marked}
    (h : Marked.trimLeft ts = ("(", off) :: rest) :
    Marked.trimLeft (ts ++ more) = ("(", off) :: rest ++ more := by
  induction ts with
  | nil => contradiction
  | cons t ts ih =>
    unfold Marked.trimLeft at h ih ⊢
    rw [List.cons_append, List.dropWhile_cons]
    rw [List.dropWhile_cons] at h
    split at h
    · rename_i hs; rw [if_pos hs]; exact ih h
    · rename_i hs; rw [if_neg hs, ← h]; rfl

theorem Uncalled.append {ts more : Marked} (h : Uncalled ts) (h' : Uncalled more) : Uncalled (ts ++ more) := by
  induction ts with
  | nil => exact h'
  | cons t ts ih =>
    intro off rest
    have h := h off
    unfold Uncalled at ih
    unfold Marked.trimLeft at h ih ⊢
    rw [List.cons_append, List.dropWhile_cons]
    rw [List.dropWhile_cons] at h
    split at h
    · rename_i hs
      rw [if_pos hs]
      refine ih (fun off' rest' => ?_) off rest
      intro e
      exact absurd e (by
        have := ‹Uncalled (t :: ts)› off' rest'
        unfold Marked.trimLeft at this
        rwa [List.dropWhile_cons, if_pos hs] at this)
    · rename_i hs
      rw [if_neg hs]
      intro e
      cases e
      exact h ts rfl

/-- Two texts that have an expansion have it also one after the other,
    unless the second begins with a parenthesis. -/
theorem Rescans.append (h : Rescans defs a x) (h' : Rescans defs b y) (hb : Uncalled b) :
    Rescans defs (a ++ b) (x ++ y) := by
  induction h using Rescans.rec (motive_2 := fun _ _ _ _ => True) with
  | nil => exact h'
  | place here ok missing _ ih => exact .place here ok missing ih
  | copy ok missing _ ih => exact .copy ok missing ih
  | inside ok found sure _ ih => exact .inside ok found sure ih
  | uncalled ok sure found no _ ih => exact .uncalled ok sure found (no.append hb) ih
  | object ok sure fresh found grammar new _ ih =>
    exact .object ok sure fresh found grammar new (by simpa using ih)
  | call ok sure fresh found openParen parse arity grammar args new _ _ ih =>
    exact .call ok sure fresh found (trimLeft_append openParen) (parse.append b) arity grammar args new
      (by simpa using ih)
  | _ => intros; trivial

end LCC.Cparser.Preprocess
