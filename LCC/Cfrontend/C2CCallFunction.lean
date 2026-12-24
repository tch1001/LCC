/-
  Conversion of one function of the unit. Its own name gets the atom which
  the calls in its body use, whether or not the body calls it.
-/
import LCC.Cfrontend.C2CCallCheck

namespace LCC.Cfrontend.C2CProof.Calls
open Cparser Cparser.CSemantics Ctypes Csyntax Cop Csem Direct C2C.Proof
open Cparser.CSemantics.Calls hiding intTy

/-! ## Parameters -/

private def convertParam (env : Env.t) (fname : C.ident) (p : C.ident × C.typ) :
    C2C.C2CM (Ident × Ctypes.type) := do
  let id' ← C2C.intern_string p.1.name
  C2C.DebugCallbacks.atom_parameter fname p.1 id'
  return (id', ← C2C.convertTyp env p.2)

/-- What one pass over parameters or locals provides. -/
structure Interned (ids : List C.ident) (Γ : Scope) (st st' : C2C.State) : Prop where
  ids : Γ.map Prod.fst = ids
  named : Named Γ st'
  regular : Regular st'.atoms
  step : Step st st'

private theorem convert_param (env : Env.t) (fname : C.ident) (id : C.ident) (st : C2C.State)
    (d : Diagnostics.DiagState) :
    ∃ st', convertParam env fname (id, intTy) st d =
        .ok ((((Atoms.intern_string st.atoms id.name).1, type_int32s), st'), d) ∧
      st'.atoms = (Atoms.intern_string st.atoms id.name).2 ∧ Step st st' := by
  have ht : C2C.convertTyp env intTy = pure type_int32s := rfl
  unfold convertParam
  rw [ht]
  cases hg : st.flags.option_g <;>
    simp only [C2C.intern_string, C2C.DebugCallbacks.atom_parameter, C2C.runDebugCallback,
      bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure,
      StateT.set, set, StateT.get, get, getThe, MonadStateOf.get, hg] <;>
    exact ⟨_, rfl, rfl, rfl, rfl, rfl, fun _ _ h => intern_preserve h _⟩

theorem convertParams_correct (env : Env.t) (fname : C.ident) (ps : List (C.ident × C.typ))
    (h : ∀ p ∈ ps, p.2 = intTy) (st : C2C.State) (d : Diagnostics.DiagState)
    (hr : Regular st.atoms) :
    ∃ Γ st', ps.mapM (convertParam env fname) st d = .ok ((variables Γ, st'), d) ∧
      Interned (ps.map Prod.fst) Γ st st' := by
  induction ps generalizing st with
  | nil => exact ⟨[], st, rfl, rfl, nofun, hr, .refl st⟩
  | cons p ps ih =>
    obtain ⟨id, t⟩ := p
    obtain rfl : t = intTy := h _ (.head _)
    obtain ⟨st₀, hc, hat, hs⟩ := convert_param env fname id st d
    obtain ⟨Γ, st', tail, hi⟩ := ih (fun p hp => h p (.tail _ hp)) st₀
      (by rw [hat]; exact hr.intern id.name)
    refine ⟨(id, (Atoms.intern_string st.atoms id.name).1) :: Γ, st', ?_, by simp [hi.ids], ?_,
      hi.regular, hs.trans hi.step⟩
    · rw [List.mapM_cons, bind_ok hc, bind_ok tail]
      rfl
    · intro id' j hj
      rcases List.mem_cons.mp hj with hh | hh
      · cases hh
        exact hi.step.keep _ _ (by rw [hat]; exact intern_lookup _ _)
      · exact hi.named _ _ hh

theorem slots_ids {ds : List C.decl} (h : ds.all slotOk) :
    ds = (ds.map C.decl.id).map localDecl := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    rw [List.map_cons, List.map_cons, ← ih h.2]
    congr 1
    obtain ⟨h, _⟩ := h
    simp only [slotOk, Bool.and_eq_true] at h
    obtain ⟨hn, hd⟩ := h
    unfold declOk at hd
    split at hd
    · rfl
    · contradiction
    · contradiction

/-! ## The function -/

/-- The C2C code after the body. -/
private def finishFunction (loc : C.location) (f : C.fundef)
    (params vars : List (Ident × Ctypes.type)) (u : Csyntax.statement) :
    C2C.C2CM (Ident × C2C.globdef) := do
  let id ← C2C.intern_string f.fd_name.name
  C2C.DebugCallbacks.atom_global f.fd_name id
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
  pure (id, .Gfun (.Internal ⟨type_int32s, cc_default, params, vars, u⟩))

private theorem finishFunction_eq (loc : C.location) (f : C.fundef) (Γp Γl : Scope)
    (u : Csyntax.statement) (st : C2C.State) (d : Diagnostics.DiagState) :
    ∃ st', finishFunction loc f (variables Γp) (variables Γl) u st d =
        .ok ((((Atoms.intern_string st.atoms f.fd_name.name).1,
          .Gfun (.Internal (intFunction Γp Γl u))), st'), d) ∧
      st'.atoms = (Atoms.intern_string st.atoms f.fd_name.name).2 ∧ Step st st' := by
  cases hg : st.flags.option_g <;>
    simp only [finishFunction, C2C.intern_string, C2C.DebugCallbacks.atom_global,
      C2C.runDebugCallback, C2C.add_decl_atom, bind, StateT.bind, Except.bind, pure, StateT.pure,
      Except.pure, StateT.set, set, StateT.get, get, getThe, MonadStateOf.get, hg] <;>
    exact ⟨_, rfl, rfl, rfl, rfl, rfl, fun _ _ h => intern_preserve h _⟩

theorem header_eq {f : C.fundef} (h : header f) :
    f = ⟨.Storage_default, false, f.fd_name, [], intTy, f.fd_params, false, f.fd_locals, f.fd_body⟩ := by
  unfold header at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩ := h
  obtain ⟨sto, inl, name, att, ret, ps, va, ls, s⟩ := f
  dsimp only at h₁ h₂ h₃ h₄ h₅ ⊢
  have e₁ : sto = .Storage_default := by cases sto <;> first | rfl | contradiction
  have e₂ : inl = false := by cases inl <;> first | rfl | contradiction
  have e₃ : att = [] := List.isEmpty_iff.mp h₃
  have e₄ : va = false := by cases va <;> first | rfl | contradiction
  have e₅ : ret = intTy := by
    split at h₅
    · rfl
    · contradiction
  subst e₁ e₂ e₃ e₄ e₅
  rfl

private theorem prepareFunction (env : Env.t) (loc : C.location) (f : C.fundef)
    (h : header f) (hp : ∀ p ∈ f.fd_params, p.2 = intTy) (hl : f.fd_locals.all slotOk)
    (st : C2C.State) (d : Diagnostics.DiagState) :
    C2C.convertFundef loc env f st d =
      (do
        let params ← f.fd_params.mapM (convertParam env f.fd_name)
        let vars ← convertLocals env (f.fd_locals.map C.decl.id)
        let u ← C2C.convertStmt env f.fd_body
        finishFunction loc f params vars u) { st with currentFunction := f.fd_name.name } d := by
  unfold C2C.convertFundef convertLocals
  rw [← slots_ids hl]
  generalize hf : f = g at *
  rw [header_eq h]
  dsimp only
  rw [check_params env _ hp]
  rfl

/-- The converted function with everything its execution needs. Callable
    functions have atoms outside the frame, so no local hides them. -/
def Converted (S : Sigs) (Φ : Scope) (f : C.fundef) (g : function) : Prop :=
  ∃ Γp Γl u, g = intFunction Γp Γl u ∧ f.fd_params.map Prod.fst = Γp.map Prod.fst ∧
    f.fd_locals = (Γl.map Prod.fst).map localDecl ∧ Distinct (Γp ++ Γl) ∧
    ((Γp ++ Γl).map Prod.snd).Nodup ∧
    CallStmt (Γp ++ Γl) Φ (callable S (frameIds f)) f.fd_body u ∧
    ∀ id n i, (id, n) ∈ callable S (frameIds f) → (id, i) ∈ Φ → i ∉ (Γp ++ Γl).map Prod.snd

theorem Named.keep {Γ : Scope} {st st' : C2C.State} (h : Named Γ st) (hs : Step st st') :
    Named Γ st' := fun id i hi => hs.keep _ _ (h id i hi)

variable {S : Sigs} {Φ : Scope} {f : C.fundef}

theorem function_convert (h : functionOk S f)
    (hS : ∀ id n, (id, n) ∈ S → id = f.fd_name ∨ ∃ i, (id, i) ∈ Φ)
    (loc : C.location) (env : Env.t) (st : C2C.State) (d : Diagnostics.DiagState)
    (hr : Regular st.atoms) (hΦ : Named Φ st) :
    ∃ i g st', C2C.convertFundef loc env f st d = .ok (((i, .Gfun (.Internal g)), st'), d) ∧
      Converted S ((f.fd_name, i) :: Φ) f g ∧ Named ((f.fd_name, i) :: Φ) st' ∧
      Regular st'.atoms ∧ Step st st' := by
  simp only [functionOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hh, hps⟩, hls⟩, hnames⟩, hstamps⟩, hbody⟩ := h
  have hp : ∀ p ∈ f.fd_params, p.2 = intTy := by
    rintro ⟨jd, t⟩ hp
    have := List.all_eq_true.mp hps _ hp
    unfold intParam at this
    split at this
    · rename_i he; cases he; rfl
    · contradiction
  let st₀ := { st with currentFunction := f.fd_name.name }
  obtain ⟨Γp, st₁, hc₁, hi₁⟩ := convertParams_correct env f.fd_name f.fd_params hp st₀ d hr
  obtain ⟨Γl, st₂, hc₂, hids, hn₂, hr₂, hf₂, hs₂, hw₂, hk₂⟩ :=
    convertLocals_correct env (f.fd_locals.map C.decl.id) st₁ d hi₁.regular
  have hs₁₂ : Step st₁ st₂ := ⟨hf₂, hs₂, hw₂, hk₂⟩
  have hs₀₂ : Step st st₂ := by
    have := hi₁.step.trans hs₁₂
    exact ⟨this.flags, this.strings, this.wstrings, this.keep⟩
  have hΓ : (Γp ++ Γl).map Prod.fst = frameIds f := by
    rw [List.map_append, hi₁.ids, hids]
    rfl
  have hn : Named (Γp ++ Γl) st₂ := by
    intro id i hi
    rcases List.mem_append.mp hi with hi | hi
    · exact hs₁₂.keep _ _ (hi₁.named id i hi)
    · exact hn₂ id i hi
  obtain ⟨hd, hu⟩ := hn.distinct hr₂ (by rw [hΓ]; exact hstamps) (by rw [hΓ]; exact hnames)
  -- the atom of the function itself is fixed now
  let i := (Atoms.intern_string st₂.atoms f.fd_name.name).1
  have ready : Ready (Γp ++ Γl) ((f.fd_name, i) :: Φ) st₂ := by
    have hΦ₂ := Named.keep hΦ hs₀₂
    refine ⟨hr₂, hn, ?_, ?_⟩
    · intro id j hj
      rcases List.mem_cons.mp hj with hj | hj
      · cases hj; rfl
      · rw [intern_known (hΦ₂ id j hj)]
    · intro id j jd k hj hk hl hl'
      have own : ∀ x ix, (x, ix) ∈ (f.fd_name, i) :: Φ → Atoms.lookup st₂.atoms x.name = none →
          x = f.fd_name := by
        intro x ix hx hn
        rcases List.mem_cons.mp hx with hx | hx
        · cases hx; rfl
        · rw [hΦ₂ x ix hx] at hn; contradiction
      rw [own id j hj hl, own jd k hk hl']
  have hcov : Covers (callable S (frameIds f)) ((f.fd_name, i) :: Φ) := by
    intro id n hm
    simp only [callable, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hm
    refine ⟨hm.2.1, ?_⟩
    rcases hS id n hm.1 with rfl | ⟨j, hj⟩
    · exact ⟨i, .head _⟩
    · exact ⟨j, .tail _ hj⟩
  have hid : ∀ id ∈ frameIds f, ∃ i, (id, i) ∈ Γp ++ Γl := by
    intro id hm
    rw [← hΓ] at hm
    obtain ⟨⟨id', j⟩, hj, rfl⟩ := List.mem_map.mp hm
    exact ⟨j, hj⟩
  obtain ⟨u, hu'⟩ := bodyOk_sound hid hcov hbody
  obtain ⟨st₃, hc₃, hready, hs₃⟩ := hu'.convert env st₂ d ready
  obtain ⟨st₄, hc₄, hat, hs₄⟩ := finishFunction_eq loc f Γp Γl u st₃ d
  have hi : (Atoms.intern_string st₃.atoms f.fd_name.name).1 = i :=
    hready.funs _ _ (.head _)
  have hs : Step st st₄ := (hs₀₂.trans hs₃).trans hs₄
  have hn₄ : Named ((f.fd_name, i) :: Φ) st₄ := by
    intro id j hj
    rcases List.mem_cons.mp hj with hj | hj
    · cases hj
      rw [hat, intern_lookup, hi]
    · exact hs.keep _ _ (hΦ id j hj)
  have hr₄ : Regular st₄.atoms := by rw [hat]; exact hready.regular.intern _
  refine ⟨i, intFunction Γp Γl u, st₄, ?_, ⟨Γp, Γl, u, rfl, hi₁.ids.symm, ?_, hd, hu, hu', ?_⟩,
    hn₄, hr₄, hs⟩
  · rw [prepareFunction env loc f hh hp hls, bind_ok hc₁, bind_ok hc₂, bind_ok hc₃, hc₄, hi]
  · rw [hids]
    exact slots_ids hls
  · intro id n j hm hj hin
    obtain ⟨⟨x, j'⟩, hx, he⟩ := List.mem_map.mp hin
    obtain rfl : j' = j := he
    have hx' := hs₄.keep _ _ (hs₃.keep _ _ (hn x j' hx))
    have hname := hr₄.unique _ _ _ hx' (hn₄ id j' hj)
    simp only [callable, List.mem_filter, Bool.and_eq_true, List.all_eq_true] at hm
    have hxm : x ∈ frameIds f := by
      rw [← hΓ]
      exact List.mem_map.mpr ⟨_, hx, rfl⟩
    have := hm.2.2 x hxm
    simp [hname] at this

end LCC.Cfrontend.C2CProof.Calls
