/-
  LCC — Lean C Compiler
  Consequences of the indexed preparser state for its public entry points.
-/
import LCC.Cparser.Preparser
import LCC.Cparser.ParserWord

namespace LCC.Cparser.Preparser

open Parser

/-- Abstract token specification. Only the three identifier tags may
    differ. The public API also supplies an EOF for unterminated inputs. -/
def Classified (raw : List PreToken) (ts : List token) : Prop :=
  ts.map eraseClass =
    if raw.getLast? = some (.tok (.EOF ())) then raw.map original
    else raw.map original ++ [.tok (.EOF ())]

theorem eraseClass_eq_eof (t : token) :
    eraseClass t = .tok (.EOF ()) ↔ t = .EOF () := by
  cases t <;> simp [eraseClass]

theorem original_eq_eof (t : PreToken) :
    original t = .tok (.EOF ()) ↔ t = .tok (.EOF ()) := by
  cases t with
  | name => simp [original]
  | tok t => simp only [original, eraseClass_eq_eof, PreToken.tok.injEq]

private theorem last_eof_iff {α : Type} (f : α → PreToken) (xs : List α) (eof : α)
    (hf : ∀ x, f x = .tok (.EOF ()) ↔ x = eof) :
    (xs.map f).getLast? = some (.tok (.EOF ())) ↔ xs.getLast? = some eof := by
  rw [List.getLast?_map]
  cases xs.getLast? <;> simp [hf]

private theorem finish_classified {raw : List PreToken} {out : Array token}
    (h : out.toList.map eraseClass = raw.map original) :
    Classified raw (finishOutput out) := by
  have heof : out.back? = some (.EOF ()) ↔ raw.getLast? = some (.tok (.EOF ())) := by
    rw [← last_eof_iff original raw _ original_eq_eof, ← h, last_eof_iff eraseClass
      out.toList _ eraseClass_eq_eof]
    rw [← List.back?_toArray out.toList, Array.toArray_toList]
  unfold Classified finishOutput
  by_cases he : out.back? = some (.EOF ())
  · rw [if_pos he, if_pos (heof.mp he)]
    exact h
  · rw [if_neg he, if_neg (mt heof.mpr he)]
    simp [h, eraseClass]

/-- The structured public exception always points to the original input. -/
theorem classifyDetailed_failure {raw : List PreToken} {e : ParseError}
    (h : classifyDetailed raw = .error e) : AtCursor raw e := by
  unfold classifyDetailed at h
  dsimp only at h
  split at h
  · rename_i s _
    split at h
    · contradiction
    · cases h
      exact (s.failure _).property
  · rename_i err _
    cases h
    exact err.property

namespace AtCursor

variable {raw : List PreToken} {e : ParseError}

theorem bounds (h : AtCursor raw e) : e.tokenIndex ≤ raw.length := by
  obtain ⟨before, after, he, hi, _⟩ := h
  have hl := congrArg List.length he
  simp only [List.length_append, List.length_map] at hl
  omega

theorem current (h : AtCursor raw e) :
    e.invalid.map original = raw[e.tokenIndex]?.map original := by
  obtain ⟨before, after, he, hi, _, hinv, _⟩ := h
  rw [← List.getElem?_map, ← he, hi, List.getElem?_append_right (Nat.le_refl _),
    Nat.sub_self, hinv, List.head?_eq_getElem?]

theorem implicit_end (h : AtCursor raw e) :
    e.invalid = none ↔ e.tokenIndex = raw.length := by
  have hb := h.bounds
  rw [← Option.map_eq_none_iff (f := original), h.current, Option.map_eq_none_iff,
    List.getElem?_eq_none_iff]
  omega

theorem previous (h : AtCursor raw e) : e.previous.map eraseClass =
    if e.tokenIndex = 0 then none else raw[e.tokenIndex - 1]?.map original := by
  obtain ⟨before, after, he, hi, hp, _⟩ := h
  rw [hp, hi]
  split
  · rename_i hnil
    exact List.getLast?_eq_none_iff.mpr (List.length_eq_zero_iff.mp hnil)
  · rw [← List.getElem?_map, ← he, List.getElem?_append_left (by omega),
      List.getLast?_eq_getElem?]

private theorem original_location (t : PreToken) : (preInfo (original t)).2 = (preInfo t).2 := by
  cases t with
  | name => rfl
  | tok t => cases t <;> rfl

theorem location (h : AtCursor raw e) :
    e.loc = (raw[e.tokenIndex]?.map fun t => (preInfo t).2).getD default := by
  have hx := congrArg (Option.map fun t => (preInfo t).2) h.current
  simp only [Option.map_map, Function.comp_def, original_location] at hx
  obtain ⟨_, _, _, _, _, _, he⟩ := h
  rw [he, hx]

end AtCursor

/-- Every successful run admits a derivation in the name-resolution rules. -/
theorem classifyDetailed_resolution {raw : List PreToken} {ts : List token}
    (h : classifyDetailed raw = .ok ts) :
    ∃ out : Array token, ∃ ctx, Resolution raw [] out.toList ctx ∧ ts = finishOutput out := by
  unfold classifyDetailed at h
  dsimp only at h
  split at h
  · rename_i s _
    split at h
    · rename_i hinput
      exact ⟨s.out, s.ctx, hinput ▸ s.resolved, (Except.ok.inj h).symm⟩
    · contradiction
  · contradiction

/-- With an explicit EOF, the public result is precisely the word of
    a complete resolution derivation. No synthetic token is needed. -/
theorem classifyDetailed_resolved {raw : List PreToken} {ts : List token}
    (h : classifyDetailed raw = .ok ts) (he : raw.getLast? = some (.tok (.EOF ()))) :
    ∃ ctx, Resolution raw [] ts ctx := by
  obtain ⟨out, ctx, hr, rfl⟩ := classifyDetailed_resolution h
  have hc : out.toList.map eraseClass = raw.map original := by
    simpa using hr.conserved
  have hlast := (last_eof_iff eraseClass out.toList _ eraseClass_eq_eof).mp
    (hc.symm ▸ (last_eof_iff original raw _ original_eq_eof).mpr he)
  rw [← List.back?_toArray out.toList, Array.toArray_toList] at hlast
  rw [finishOutput, if_pos hlast]
  exact ⟨ctx, hr⟩

/-- Every successful run of the recursive grammar consumes the supplied
    stream in order, preserving every payload and each source position. -/
theorem classifyDetailed_sound {raw : List PreToken} {ts : List token}
    (h : classifyDetailed raw = .ok ts) : Classified raw ts := by
  obtain ⟨out, _, hr, rfl⟩ := classifyDetailed_resolution h
  apply finish_classified
  simpa only [List.map_nil, List.append_nil] using hr.conserved

theorem classify_sound {raw : List PreToken} {ts : List token}
    (h : classify raw = .ok ts) : Classified raw ts := by
  unfold classify at h
  split at h
  · cases Except.ok.inj h
    exact classifyDetailed_sound (by assumption)
  · contradiction

theorem Classified.exact {raw : List PreToken} {ts : List token}
    (h : Classified raw ts) (he : raw.getLast? = some (.tok (.EOF ()))) :
    ts.map eraseClass = raw.map original := by
  simpa only [Classified, he, if_true] using h

/-- An input with exactly one final EOF remains so after classification. -/
theorem Classified.terminated {raw : List PreToken} {ts : List token}
    (h : Classified raw ts)
    (he : ∃ body, raw = body ++ [.tok (.EOF ())] ∧ ∀ t ∈ body, t ≠ .tok (.EOF ())) :
    Terminated ts := by
  obtain ⟨body, rfl, hbody⟩ := he
  have hm := h.exact (List.getLast?_eq_some_iff.mpr ⟨body, rfl⟩)
  have hlast := (last_eof_iff eraseClass ts _ eraseClass_eq_eof).mp (by
    rw [hm, List.map_append]
    exact List.getLast?_eq_some_iff.mpr ⟨_, rfl⟩)
  obtain ⟨out, rfl⟩ := List.getLast?_eq_some_iff.mp hlast
  rw [List.map_append, List.map_append] at hm
  have hout : out.map eraseClass = body.map original := List.append_cancel_right hm
  refine ⟨out, rfl, ?_⟩
  rintro t ht rfl
  have hmem := List.mem_map_of_mem (f := eraseClass) ht
  rw [hout] at hmem
  obtain ⟨t, ht, he⟩ := List.mem_map.mp hmem
  exact hbody t ht ((original_eq_eof t).mp he)

theorem classifyDetailed_eof {raw : List PreToken} {ts : List token}
    (h : classifyDetailed raw = .ok ts)
    (he : ∃ body, raw = body ++ [.tok (.EOF ())] ∧ ∀ t ∈ body, t ≠ .tok (.EOF ())) :
    Terminated ts :=
  (classifyDetailed_sound h).terminated he

/-- The token at a raw identifier's position must be one of the three
    possible classes with that precise name and source location. -/
theorem Classified.identifier {raw : List PreToken} {ts : List token}
    (h : Classified raw ts) (he : raw.getLast? = some (.tok (.EOF ())))
    {i : Nat} {id : String} {l : loc} (hi : raw[i]? = some (.name id l)) :
    ∃ k, ts[i]? = some (mkName k id l) := by
  have hi' := congrArg (fun xs => xs[i]?) (h.exact he)
  simp only [List.getElem?_map, hi, Option.map_some, original] at hi'
  cases t : ts[i]? with
  | none => rw [t] at hi'; contradiction
  | some tok =>
    rw [t, Option.map_some] at hi'
    have htok : eraseClass tok = .name id l := Option.some.inj hi'
    cases tok <;> first
      | contradiction
      | (cases htok; exact ⟨.varId, rfl⟩)
      | (cases htok; exact ⟨.typedefId, rfl⟩)
      | (cases htok; exact ⟨.otherId, rfl⟩)

/-! ## The identifier rules of the recursive grammar -/

variable {source : List PreToken}

/-- Observe a successful preparser action without the diagnostic cache. -/
def outcome {α : Type} (a : M source α) (s : St source) :=
  (a.run s).toOption.map fun (r, st) => (r, st.input, st.out, st.ctx)

theorem peekC_name (s : St source) (id : String) (l : loc) (tail : List PreToken)
    (h : s.input = .name id l :: tail) :
    outcome peekC s = some (if s.ctx.contains id then TK.TYPEDEF_NAME else TK.VAR_NAME,
      .tok (if s.ctx.contains id then token.TYPEDEF_NAME (id, l) else .VAR_NAME (id, l)) :: tail,
      s.out, s.ctx) := by
  cases s with
  | mk input out ctx prev hc hl =>
    cases h
    dsimp only [outcome]
    let k := if ctx.contains id then IdKind.typedefId else IdKind.varId
    change some ((tokInfo (mkName k id l)).1, .tok (mkName k id l) :: tail, out, ctx) = _
    dsimp only [k]
    cases hmem : ctx.contains id <;> rfl

private theorem classify_head_eq {s : St source} {id : String} {l : loc} {rest : List PreToken}
    (h : s.input = .name id l :: rest) {b : Bool} (hm : s.ctx.contains id = b) :
    s.classifyHead h = { s with
      input := .tok (mkName (if b then .typedefId else .varId) id l) :: rest
      resolved := by subst b; exact .lookup (h ▸ s.resolved) } := by
  subst b
  rfl

theorem general_name (s : St source) (id : String) (l : loc) (tail : List PreToken)
    (h : s.input = .name id l :: tail) :
    outcome generalIdentifier s = some (⟨id, l, s.out.size⟩, tail,
      s.out.push (if s.ctx.contains id then token.TYPEDEF_NAME (id, l) else .VAR_NAME (id, l)),
      s.ctx) := by
  cases s with
  | mk input out ctx prev hc hl =>
    cases h
    dsimp only [outcome, generalIdentifier, peekC, StateT.run, bind, StateT.bind, get, getThe,
      MonadStateOf.get, StateT.get, set, StateT.set, pure, StateT.pure,
      Except.bind, Except.pure]
    generalize hmem : ctx.contains id = b
    rw [classify_head_eq
      (s := ⟨.name id l :: tail, out, ctx, prev, hc, hl⟩) (id := id) (l := l) (rest := tail) rfl hmem]
    cases b <;> rfl

private theorem modify_push (ts : Array token) (t : token) (f : token → token) :
    (ts.push t).modify ts.size f = ts.push (f t) := by
  apply Array.toList_inj.mp
  simp only [Array.toList_modify, Array.toList_push, ← Array.length_toList]
  generalize ts.toList = xs
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (List.cons x) ih

/-- The declarator and enumerator rule (.varId) and the distinct tag,
    member and label namespace (.otherId) override any typedef lookup. -/
theorem identifierAs_name (s : St source) (id : String) (l : loc) (tail : List PreToken)
    (h : s.input = .name id l :: tail) (k : Override) :
    outcome (identifierAs k) s = some (⟨id, l, s.out.size⟩, tail,
      s.out.push (mkName k.kind id l), s.ctx) := by
  cases s with
  | mk input out ctx prev hc hl =>
    cases h
    dsimp only [outcome, identifierAs, generalIdentifier, peekC, StateT.run, bind, StateT.bind,
      get, getThe, MonadStateOf.get, StateT.get, set, StateT.set, pure, StateT.pure,
      Except.bind, Except.pure]
    generalize hmem : ctx.contains id = b
    rw [classify_head_eq
      (s := ⟨.name id l :: tail, out, ctx, prev, hc, hl⟩) (id := id) (l := l) (rest := tail) rfl hmem]
    cases b
    · change some (_, _, (out.push (.VAR_NAME (id, l))).modify out.size (retag k.kind), _) = _
      rw [modify_push]
      rfl
    · change some (_, _, (out.push (.TYPEDEF_NAME (id, l))).modify out.size (retag k.kind), _) = _
      rw [modify_push]
      rfl

/-- The typed-name and ordinary-name grammar actions discriminate by the
    current context. Exactly one succeeds on a new identifier. -/
theorem name_tests (s : St source) (id : String) (l : loc) (tail : List PreToken)
    (h : s.input = .name id l :: tail) :
    (typedefName.run s).isOk = s.ctx.contains id ∧
    (varName.run s).isOk = !(s.ctx.contains id) := by
  cases s with
  | mk input out ctx prev hc hl =>
    cases h
    dsimp only [varName, typedefName, peekC, StateT.run, bind, StateT.bind, get, getThe,
      MonadStateOf.get, StateT.get, set, StateT.set, pure, StateT.pure,
      Except.bind, Except.pure]
    generalize hmem : ctx.contains id = b
    rw [classify_head_eq
      (s := ⟨.name id l :: tail, out, ctx, prev, hc, hl⟩) (id := id) (l := l) (rest := tail) rfl hmem]
    cases b <;> exact ⟨rfl, rfl⟩

theorem initCtx_spec (id : String) : id ∈ initCtx ↔ id = "__builtin_va_list" := by
  simp [initCtx, builtinTypedefs]
  exact eq_comm

theorem declareTypename_spec (s : St source) (keyword : Nat) (r : IdRef)
    (x : String) (l : loc) (hk : s.out[keyword]? = some (.TYPEDEF l))
    (hi : keyword < r.idx) (hr : s.out[r.idx]? = some (.VAR_NAME (r.id, r.loc))) :
    ∃ s', (declareTypename keyword r).run s = .ok ((), s') ∧
      (x ∈ s'.ctx ↔ x = r.id ∨ x ∈ s.ctx) ∧ s'.out = s.out ∧ s'.input = s.input := by
  refine ⟨{ s with
    ctx := s.ctx.insert r.id
    resolved := .bindType s.resolved hi (by simpa using hk) (by simpa using hr) }, ?_, ?_, rfl, rfl⟩
  · dsimp only [declareTypename, StateT.run, bind, StateT.bind, get, getThe,
      MonadStateOf.get, StateT.get, pure, StateT.pure, Except.bind, Except.pure]
    have hword : isTypedefKeyword s.out[keyword]? = true := by rw [hk]; rfl
    rw [dif_pos (And.intro hword (And.intro hi hr))]
    rfl
  · change x ∈ s.ctx.insert r.id ↔ _
    simp only [Std.HashSet.mem_insert, beq_iff_eq, eq_comm (a := r.id)]

theorem declareVarname_spec (s : St source) (id x : String) :
    ∃ s', (declareVarname id).run s = .ok ((), s') ∧
      (x ∈ s'.ctx ↔ x ≠ id ∧ x ∈ s.ctx) ∧ s'.out = s.out ∧ s'.input = s.input := by
  refine ⟨{ s with ctx := s.ctx.erase id, resolved := s.resolved.shadow id }, rfl, ?_, rfl, rfl⟩
  change x ∈ s.ctx.erase id ↔ _
  simp only [Std.HashSet.mem_erase, Bool.eq_false_iff, ne_eq, beq_iff_eq, eq_comm (a := id)]

/-- Saving before an arbitrary successful nested parse and restoring after
    it leaves all nested output in place and reinstates the outer scope. -/
theorem restore_scope {α : Type} (a : M source α) (s s' : St source) (x : α)
    (h : a.run s = .ok (x, s')) (hle : s.out.size ≤ s'.out.size) :
    (do
      let saved ← saveCtx
      let result ← a
      restoreCtx saved
      pure result : M source α).run s = .ok (x, { s' with
        ctx := s.ctx
        resolved := .restore s'.resolved s.resolved (by simpa using hle) }) := by
  change a s = _ at h
  dsimp only [saveCtx, StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get,
    StateT.get, pure, StateT.pure, Except.bind, Except.pure]
  rw [h]
  dsimp only [restoreCtx, bind, StateT.bind, get, getThe, MonadStateOf.get,
    StateT.get, pure, StateT.pure, Except.bind, Except.pure]
  rw [dif_pos hle]
  rfl

end LCC.Cparser.Preparser
