import LCC.Cparser.Preprocess.Directives

namespace LCC.Cparser.Preprocess

/-- The operand in either defined form is looked up without expanding it.
    Remaining tokens are reserved for ordinary macro expansion. -/
inductive Resolves (defs : Macros) : Tokens → Tokens → Prop
  | nil : Resolves defs [] []
  | keep : t ≠ "defined" → Resolves defs ts out →
      Resolves defs (t :: ts) (t :: out)
  | bare : macroName name = true → Resolves defs ts out →
      Resolves defs ("defined" :: name :: ts) (definedValue defs name :: out)
  | paren : macroName name = true → Resolves defs ts out →
      Resolves defs ("defined" :: "(" :: name :: ")" :: ts) (definedValue defs name :: out)

theorem Resolves.complete (h : Resolves defs input out) : resolveDefined defs input = some out := by
  induction h with
  | nil => rfl
  | keep other _ ih => rw [resolveDefined.eq_def]; simp [other, ih]
  | @bare name ts _ valid _ ih =>
    have diff : name ≠ "(" := by intro he; subst name; contradiction
    rw [resolveDefined.eq_def]
    simp only [bne_self_eq_false, Bool.false_eq_true, if_false]
    split
    · grind
    · simp; grind
    · contradiction
  | paren valid _ ih => rw [resolveDefined.eq_def]; simp [valid, ih]

theorem resolveDefined_sound (h : resolveDefined defs input = some out) : Resolves defs input out := by
  induction input using resolveDefined.induct generalizing out with
  | case1 => cases h; exact .nil
  | case2 t ts ne ih =>
    rw [resolveDefined.eq_def] at h
    simp only [ne, if_true] at h
    obtain ⟨_, next, rfl⟩ := Option.map_eq_some_iff.mp h
    exact .keep (by simpa using ne) (ih next)
  | case3 t eq name ts valid ih =>
    have : t = "defined" := by simpa using eq
    subst t
    rw [resolveDefined.eq_def] at h
    simp only [bne_self_eq_false, Bool.false_eq_true, if_false, valid, if_true] at h
    obtain ⟨_, next, rfl⟩ := Option.map_eq_some_iff.mp h
    exact .paren valid (ih next)
  | case4 => grind [resolveDefined]
  | case5 t eq name ts notParen valid ih =>
    have : t = "defined" := by simpa using eq
    subst t
    rw [resolveDefined] at h
    · simp only [bne_self_eq_false, Bool.false_eq_true, if_false, valid, if_true] at h
      obtain ⟨_, next, rfl⟩ := Option.map_eq_some_iff.mp h
      exact .bare valid (ih next)
    · exact notParen
  | case6 => grind [resolveDefined]
  | case7 => grind [resolveDefined]

theorem Resolves.unique (a : Resolves defs input out) (b : Resolves defs input out') :
    out = out' := Option.some.inj (a.complete.symm.trans b.complete)

end LCC.Cparser.Preprocess
