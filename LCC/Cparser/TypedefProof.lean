/-
  LCC — Lean C Compiler
  Global provenance of typedef-name uses, including saved and restored
  parameter contexts, deferred retagging and shadowing.
-/
import LCC.Cparser.PreparserProof

namespace LCC.Cparser.Preparser

open Parser

/-- A builtin or a preceding typedef keyword and same-spelled declarator.
    Positions refer to the original raw word, before literal merging. -/
def TypeOrigin (source : List PreToken) (position : Nat) (id : String) : Prop :=
  id = "__builtin_va_list" ∨ ∃ kw decl kl dl,
    kw < decl ∧ decl < position ∧
    (source.map original)[kw]? = some (.tok (.TYPEDEF kl)) ∧
    (source.map original)[decl]? = some (.name id dl)

variable {source input : List PreToken} {out : List token} {ctx : Ctx}

theorem TypeOrigin.mono {i j : Nat} {id : String}
    (h : TypeOrigin source i id) (hle : i ≤ j) : TypeOrigin source j id := by
  rcases h with hb | ⟨kw, decl, kl, dl, before, lt, hw, hn⟩
  · exact .inl hb
  · exact .inr ⟨kw, decl, kl, dl, before, Nat.lt_of_lt_of_le lt hle, hw, hn⟩

private theorem Resolution.source_get (h : Resolution source input out ctx)
    {i : Nat} {t : token} (ht : out[i]? = some t) :
    (source.map original)[i]? = some (eraseClass t) := by
  have hi : i < out.length := (List.getElem?_eq_some_iff.mp ht).choose
  rw [← h.conserved, List.getElem?_append_left (by simpa using hi), List.getElem?_map, ht]
  rfl

/-- The active set cannot acquire an arbitrary identifier. Restoration
    can reuse earlier contexts but cannot import names from a later one. -/
theorem Resolution.context_origin (h : Resolution source input out ctx)
    {id : String} (hid : id ∈ ctx) : TypeOrigin source out.length id := by
  induction h with
  | initial => exact .inl ((initCtx_spec _).mp hid)
  | lookup _ ih => exact ih hid
  | emit _ ih => exact (ih hid).mono (by simp)
  | override _ _ _ ih => simpa only [List.length_modify] using ih hid
  | @bindType rest out ctx kw i x l kl prev before word name ih =>
    rcases Std.HashSet.mem_insert.mp hid with he | he
    · have : x = id := eq_of_beq he
      subst x
      have hi : i < out.length := (List.getElem?_eq_some_iff.mp name).choose
      exact .inr ⟨kw, i, kl, l, before, hi, prev.source_get word, prev.source_get name⟩
    · exact ih he
  | shadow _ _ ih => exact ih (Std.HashSet.mem_erase.mp hid).2
  | restore _ _ before _ ih => exact (ih hid).mono before

/-- A direct caller of the general preparser API may pass an already
    classified token. On a lexer word this first disjunct is impossible. -/
def TypeUse (source : List PreToken) (i : Nat) (id : String) (l : loc) : Prop :=
  source[i]? = some (.tok (.TYPEDEF_NAME (id, l))) ∨ TypeOrigin source i id

private theorem Resolution.pending (h : Resolution source input out ctx)
    {i : Nat} {id : String} {l : loc} (hname : input[i]? = some (.tok (.TYPEDEF_NAME (id, l)))) :
    TypeUse source (out.length + i) id l := by
  induction h generalizing i with
  | initial => exact .inl (by simpa using hname)
  | @lookup rest out ctx x xl prev ih =>
    cases i with
    | zero =>
      by_cases ht : x ∈ ctx
      · simp only [if_pos ht, mkName, List.getElem?_cons_zero, Option.some.injEq,
          PreToken.tok.injEq, token.TYPEDEF_NAME.injEq, Prod.mk.injEq] at hname
        cases hname.1
        exact .inr (prev.context_origin ht)
      · simp [ht, mkName] at hname
    | succ i => exact ih hname
  | emit prev ih =>
    have h' := ih (i := i + 1) hname
    simpa only [List.length_append, List.length_cons, List.length_nil, Nat.add_assoc,
      Nat.add_comm 1 i] using h'
  | override _ _ _ ih => simpa only [List.length_modify] using ih hname
  | bindType _ _ _ _ ih | shadow _ _ ih | restore _ _ _ ih _ => exact ih hname

private theorem retag_not_type (k : Override) (t : token) (id : String) (l : loc) :
    retag k.kind t ≠ .TYPEDEF_NAME (id, l) := by
  cases t <;> first | (intro h; cases h) | (cases k <;> intro h <;> cases h)

private theorem appended_name {ts : List token} {t : token} {i : Nat} {id : String} {l : loc}
    (ht : (ts ++ [t])[i]? = some (.TYPEDEF_NAME (id, l))) :
    ts[i]? = some (.TYPEDEF_NAME (id, l)) ∨
      (i = ts.length ∧ t = .TYPEDEF_NAME (id, l)) := by
  by_cases hi : i < ts.length
  · rw [List.getElem?_append_left hi] at ht
    exact .inl ht
  · have hlen := (List.getElem?_eq_some_iff.mp ht).choose
    simp only [List.length_append, List.length_cons, List.length_nil] at hlen
    have : i = ts.length := by omega
    subst i
    exact .inr ⟨rfl, by simpa using ht⟩

/-- All emitted typedef-name tokens have a basis in the original prefix,
    not just in the final (possibly shadowed) context. -/
theorem Resolution.type_use (h : Resolution source input out ctx)
    {i : Nat} {id : String} {l : loc} (hname : out[i]? = some (.TYPEDEF_NAME (id, l))) :
    TypeUse source i id l := by
  induction h with
  | initial => simp at hname
  | lookup _ ih => exact ih hname
  | emit prev ih =>
    rcases appended_name hname with h | ⟨rfl, rfl⟩
    · exact ih h
    · exact prev.pending (i := 0) rfl
  | @override rest out ctx prev j k ih =>
    by_cases he : j = i
    · subst j
      rw [List.getElem?_modify_eq] at hname
      obtain ⟨t, _, ht⟩ := Option.map_eq_some_iff.mp hname
      exact False.elim (retag_not_type k t id l ht)
    · rw [List.getElem?_modify_ne _ _ he] at hname
      exact ih hname
  | bindType _ _ _ _ ih | shadow _ _ ih | restore _ _ _ ih _ => exact ih hname

theorem classifyDetailed_type_use {raw : List PreToken} {ts : List token}
    (h : classifyDetailed raw = .ok ts) {i : Nat} {id : String} {l : loc}
    (hname : ts[i]? = some (.TYPEDEF_NAME (id, l))) : TypeUse raw i id l := by
  obtain ⟨out, _, hr, rfl⟩ := classifyDetailed_resolution h
  unfold finishOutput at hname
  split at hname
  · exact hr.type_use hname
  · rw [Array.toList_push] at hname
    rcases appended_name hname with h | ⟨_, h⟩
    · exact hr.type_use h
    · contradiction

/-- On ordinary raw lexer input, each nonbuiltin typedef-name use requires
    a prior typedef keyword followed by a name with identical spelling. -/
theorem classifyDetailed_type_origin {raw : List PreToken} {ts : List token}
    (h : classifyDetailed raw = .ok ts)
    (fresh : ∀ id l, PreToken.tok (.TYPEDEF_NAME (id, l)) ∉ raw)
    {i : Nat} {id : String} {l : loc}
    (hname : ts[i]? = some (.TYPEDEF_NAME (id, l))) : TypeOrigin raw i id := by
  rcases classifyDetailed_type_use h hname with hp | ho
  · exact False.elim (fresh id l (List.mem_of_getElem? hp))
  · exact ho

/-- The raw word of a lexer has no preclassified tokens. Under this
    condition, name classes disappear from the conclusion itself. -/
theorem classifyDetailed_type_declared {raw : List PreToken} {ts : List token}
    (h : classifyDetailed raw = .ok ts)
    (fresh : ∀ t ∈ raw, original t = t)
    {i : Nat} {id : String} {l : loc}
    (hname : ts[i]? = some (.TYPEDEF_NAME (id, l))) :
    id = "__builtin_va_list" ∨ ∃ kw decl kl dl, kw < decl ∧ decl < i ∧
      raw[kw]? = some (.tok (.TYPEDEF kl)) ∧ raw[decl]? = some (.name id dl) := by
  have hf : ∀ id l, PreToken.tok (.TYPEDEF_NAME (id, l)) ∉ raw := by
    intro x lx hx
    have := fresh _ hx
    contradiction
  have he : raw.map original = raw := by
    simpa using (List.map_inj_left (l := raw) (f := original) (g := fun x => x)).mpr fresh
  have ho := classifyDetailed_type_origin h hf hname
  unfold TypeOrigin at ho
  rw [he] at ho
  exact ho

end LCC.Cparser.Preparser
