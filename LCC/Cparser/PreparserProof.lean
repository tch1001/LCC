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

/-- Every successful run of the recursive grammar consumes the supplied
    stream in order, preserving every payload and each source position. -/
theorem classifyDetailed_sound {raw : List PreToken} {ts : List token}
    (h : classifyDetailed raw = .ok ts) : Classified raw ts := by
  unfold classifyDetailed at h
  dsimp only at h
  split at h
  · rename_i s _
    split at h
    · rename_i hinput
      cases Except.ok.inj h
      apply finish_classified
      simpa only [hinput, List.map_nil, List.append_nil] using s.conserved
    · contradiction
  · contradiction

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
  | mk input out ctx prev hc =>
    cases h
    dsimp only [outcome]
    let k := if ctx.contains id then IdKind.typedefId else IdKind.varId
    change some ((tokInfo (mkName k id l)).1, .tok (mkName k id l) :: tail, out, ctx) = _
    dsimp only [k]
    cases hmem : ctx.contains id <;> rfl

theorem general_name (s : St source) (id : String) (l : loc) (tail : List PreToken)
    (h : s.input = .name id l :: tail) :
    outcome generalIdentifier s = some (⟨id, l, s.out.size⟩, tail,
      s.out.push (if s.ctx.contains id then token.TYPEDEF_NAME (id, l) else .VAR_NAME (id, l)),
      s.ctx) := by
  cases s with
  | mk input out ctx prev hc =>
    cases h
    dsimp only [outcome, generalIdentifier, peekC, StateT.run, bind, StateT.bind, get, getThe,
      MonadStateOf.get, StateT.get, set, StateT.set, pure, StateT.pure,
      Except.bind, Except.pure]
    cases hmem : ctx.contains id <;> rfl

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
    (h : s.input = .name id l :: tail) (k : IdKind) :
    outcome (identifierAs k) s = some (⟨id, l, s.out.size⟩, tail,
      s.out.push (mkName k id l), s.ctx) := by
  cases s with
  | mk input out ctx prev hc =>
    cases h
    dsimp only [outcome, identifierAs, generalIdentifier, peekC, StateT.run, bind, StateT.bind,
      get, getThe, MonadStateOf.get, StateT.get, set, StateT.set, pure, StateT.pure,
      Except.bind, Except.pure]
    cases hmem : ctx.contains id
    · change some (_, _, (out.push (.VAR_NAME (id, l))).modify out.size (retag k), _) = _
      rw [modify_push]
      rfl
    · change some (_, _, (out.push (.TYPEDEF_NAME (id, l))).modify out.size (retag k), _) = _
      rw [modify_push]
      rfl

/-- The typed-name and ordinary-name grammar actions discriminate by the
    current context. Exactly one succeeds on a new identifier. -/
theorem name_tests (s : St source) (id : String) (l : loc) (tail : List PreToken)
    (h : s.input = .name id l :: tail) :
    (typedefName.run s).isOk = s.ctx.contains id ∧
    (varName.run s).isOk = !(s.ctx.contains id) := by
  cases s with
  | mk input out ctx prev hc =>
    cases h
    dsimp only [varName, typedefName, peekC, StateT.run, bind, StateT.bind, get, getThe,
      MonadStateOf.get, StateT.get, set, StateT.set, pure, StateT.pure,
      Except.bind, Except.pure]
    cases hmem : ctx.contains id <;> exact ⟨rfl, rfl⟩

theorem initCtx_spec (id : String) : id ∈ initCtx ↔ id = "__builtin_va_list" := by
  simp [initCtx, builtinTypedefs]
  exact eq_comm

theorem declareTypename_spec (s : St source) (id x : String) :
    ∃ s', (declareTypename id).run s = .ok ((), s') ∧
      (x ∈ s'.ctx ↔ x = id ∨ x ∈ s.ctx) ∧ s'.out = s.out ∧ s'.input = s.input := by
  refine ⟨{ s with ctx := s.ctx.insert id }, rfl, ?_, rfl, rfl⟩
  change x ∈ s.ctx.insert id ↔ _
  simp only [Std.HashSet.mem_insert, beq_iff_eq, eq_comm (a := id)]

theorem declareVarname_spec (s : St source) (id x : String) :
    ∃ s', (declareVarname id).run s = .ok ((), s') ∧
      (x ∈ s'.ctx ↔ x ≠ id ∧ x ∈ s.ctx) ∧ s'.out = s.out ∧ s'.input = s.input := by
  refine ⟨{ s with ctx := s.ctx.erase id }, rfl, ?_, rfl, rfl⟩
  change x ∈ s.ctx.erase id ↔ _
  simp only [Std.HashSet.mem_erase, Bool.eq_false_iff, ne_eq, beq_iff_eq, eq_comm (a := id)]

/-- Saving before an arbitrary successful nested parse and restoring after
    it leaves all nested output in place and reinstates the outer scope. -/
theorem restore_scope {α : Type} (a : M source α) (s s' : St source) (x : α)
    (h : a.run s = .ok (x, s')) :
    (do
      let saved ← saveCtx
      let result ← a
      restoreCtx saved
      pure result : M source α).run s = .ok (x, { s' with ctx := s.ctx }) := by
  change a s = _ at h
  dsimp only [saveCtx, StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get,
    StateT.get, pure, StateT.pure, Except.bind, Except.pure]
  rw [h]
  rfl

end LCC.Cparser.Preparser
