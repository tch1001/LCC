/-
  The local-frame hypotheses for closed int main are established by
  converting the declarations, allocating and running the body.
-/
import LCC.Cfrontend.C2CLocalNames

namespace LCC.Cfrontend.C2CProof.Direct
open Cparser Ctypes Csyntax

/-- Source-only requirements. All variable references resolve to the
    declared locals for any choice of the compiler's interned names. -/
structure LocalBody (ids : List C.ident) (s : C.stmt) : Prop where
  names : (ids.map C.ident.name).Nodup
  stamps : (ids.map C.ident.stamp).Nodup
  body : ∀ Γ : Scope, Γ.map Prod.fst = ids → ScopedStmt Γ s

private def finishLocal (stamp : Nat) (loc : C.location)
    (vars : List (Ident × Ctypes.type)) (u : statement) :
    C2C.C2CM (Ident × C2C.globdef) := do
  let id ← C2C.intern_string "main"
  C2C.DebugCallbacks.atom_global ⟨"main", stamp⟩ id
  let sections := (← get).sections
  C2C.add_decl_atom id
    { a_storage := .Storage_default
      a_defined := true
      a_alignment := none
      a_size := none
      a_sections := (Sections.for_function sections id []).getD []
      a_access := .Access_default
      a_inline := .No_specifier
      a_literal := .No_literal
      a_loc := loc }
  pure (id, .Gfun (.Internal ⟨type_int32s, cc_default, [], vars, u⟩))

private theorem prepareLocal (env : Env.t) (stamp : Nat) (loc : C.location)
    (ids : List C.ident) (s : C.stmt) (st : C2C.State) (d : Diagnostics.DiagState) :
    C2C.convertFundef loc env (localMain stamp ids s) st d =
      (do
        let vars ← convertLocals env ids
        let u ← C2C.convertStmt env s
        finishLocal stamp loc vars u) { st with currentFunction := "main" } d := by
  unfold C2C.convertFundef
  dsimp only [localMain, main]
  have hcomp : Cutil.is_composite_type env intTy = false := rfl
  have hcheck : C2C.checkFunctionType env intTy (some []) = pure () := by
    simp [C2C.checkFunctionType, C2C.checkResultType, hcomp]
    rfl
  rw [hcheck]
  rfl

private theorem finishLocal_eq (stamp : Nat) (loc : C.location)
    (Γ : Scope) (u : statement) (st : C2C.State) (d : Diagnostics.DiagState) :
    ∃ id st', finishLocal stamp loc (variables Γ) u st d =
        .ok (((id, .Gfun (.Internal (localEntry Γ u))), st'), d) ∧
      Atoms.lookup st'.atoms "main" = some id ∧ st'.flags = st.flags ∧
      st'.stringTable = st.stringTable ∧ st'.wstringTable = st.wstringTable := by
  cases hg : st.flags.option_g <;>
    simp only [finishLocal, C2C.intern_string, C2C.DebugCallbacks.atom_global, C2C.runDebugCallback,
      C2C.add_decl_atom, bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure,
      StateT.set, set, StateT.get, get, getThe, MonadStateOf.get, hg] <;>
    exact ⟨_, _, rfl, intern_lookup _ _, rfl, rfl, rfl⟩

variable {ids : List C.ident} {s : C.stmt} {stamp : Nat} {loc : C.location} {r : Int32}

/-- The body proof supplies the exact conversion action and an arbitrary
    property of its result. This separates frame setup and installation
    of main from the method used to verify its body. -/
structure ConvertsBody (ids : List C.ident) (s : C.stmt)
    (Q : Scope → statement → C.location → Prop) : Prop where
  names : (ids.map C.ident.name).Nodup
  stamps : (ids.map C.ident.stamp).Nodup
  body : ∀ Γ : Scope, Γ.map Prod.fst = ids → ∃ u last, Q Γ u last ∧
    ∀ env st d, Named Γ st →
      C2C.convertStmt env s st d = .ok ((u, { st with currentLocation := last }), d)

theorem LocalBody.converts (h : LocalBody ids s) :
    ConvertsBody ids s (fun Γ => LocalStmt Γ s) := by
  refine ⟨h.names, h.stamps, ?_⟩
  intro Γ he
  obtain ⟨u, last, hb⟩ := (h.body Γ he).correct
  exact ⟨_, _, hb, hb.convert⟩

theorem ConvertsBody.convert {Q} (h : ConvertsBody ids s Q)
     (stamp : Nat) (loc : C.location)
    (env : Env.t) (st : C2C.State) (d : Diagnostics.DiagState) (hr : Regular st.atoms) :
    ∃ Γ u last id st', C2C.convertFundef loc env (localMain stamp ids s) st d =
        .ok (((id, .Gfun (.Internal (localEntry Γ u))), st'), d) ∧
      Γ.map Prod.fst = ids ∧ Distinct Γ ∧ (Γ.map Prod.snd).Nodup ∧ Q Γ u last ∧
      Atoms.lookup st'.atoms "main" = some id ∧ st'.flags = st.flags ∧
      st'.stringTable = st.stringTable ∧ st'.wstringTable = st.wstringTable := by
  let st₀ := { st with currentFunction := "main" }
  obtain ⟨Γ, st₁, hc, he, hn, hr', hf, hs, hw, _⟩ := convertLocals_correct env ids st₀ d hr
  obtain ⟨hd, hu⟩ := hn.distinct hr' (by rw [he]; exact h.stamps) (by rw [he]; exact h.names)
  obtain ⟨u, last, hb, hconv⟩ := h.body Γ he
  obtain ⟨id, st', hx, hl, hf', hs', hw'⟩ := finishLocal_eq stamp loc Γ u
    { st₁ with currentLocation := last } d
  refine ⟨Γ, u, last, id, st', ?_, he, hd, hu, hb, hl, hf'.trans hf, hs'.trans hs, hw'.trans hw⟩
  rw [prepareLocal, bind_ok hc, bind_ok (hconv env st₁ d hn)]
  exact hx

theorem LocalBody.convert (h : LocalBody ids s) (stamp : Nat) (loc : C.location)
    (env : Env.t) (st : C2C.State) (d : Diagnostics.DiagState) (hr : Regular st.atoms) :
    ∃ Γ u last id st', C2C.convertFundef loc env (localMain stamp ids s) st d =
        .ok (((id, .Gfun (.Internal (localEntry Γ u))), st'), d) ∧
      Γ.map Prod.fst = ids ∧ Distinct Γ ∧ (Γ.map Prod.snd).Nodup ∧ LocalStmt Γ s u last ∧
      Atoms.lookup st'.atoms "main" = some id ∧ st'.flags = st.flags ∧
      st'.stringTable = st.stringTable ∧ st'.wstringTable = st.wstringTable :=
  h.converts.convert stamp loc env st d hr

/-- Direct creation and Csem execution of the entire entry function.
    No assumed target memory, frame relation or successful conversion. -/
theorem convertLocalMain_correct [ExternalCalls] (h : LocalBody ids s)
    (hv : CSemantics.evalProgram (localUnit stamp loc ids s) = some r)
    (env : Env.t) (st : C2C.State) (d : Diagnostics.DiagState) (hr : Regular st.atoms) :
    ∃ id f st', C2C.convertFundef loc env (localMain stamp ids s) st d =
        .ok (((id, .Gfun (.Internal f)), st'), d) ∧
      Atoms.lookup st'.atoms "main" = some id ∧
      ∀ ge m, Exits ge r (.Callstate (.Internal f) [] .Kstop m) := by
  obtain ⟨Γ, u, _, id, st', hc, _, hd, hn, hb, hl, _⟩ := h.convert stamp loc env st d hr
  exact ⟨id, _, st', hc, hl, hb.entry_exits hv hd hn⟩

end LCC.Cfrontend.C2CProof.Direct
