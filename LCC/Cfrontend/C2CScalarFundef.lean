/-
  Conversion of the declarations of a unit: functions, and prototypes that
  no definition replaces. Each converts to a fixed image under the names F.
-/
import LCC.Cfrontend.C2CScalarFunction

namespace LCC.Cfrontend.C2CProof.Scalars
open Cparser Csem Ctypes Csyntax Direct C2C.Proof
open Cparser.CSemantics.Scalars hiding Args
open Cparser.CSemantics.Calls (functions)

variable {α β : Type}

/-- A step that changes only parts of the state nobody reads here. -/
theorem Conv.silent {c : C2C.C2CM Unit} (h : ∀ st d, ∃ st', c st d = .ok (((), st'), d) ∧
    st'.atoms = st.atoms ∧ st'.flags = st.flags ∧ st'.stringTable = st.stringTable ∧
    st'.wstringTable = st.wstringTable) : Conv c fun _ => () := fun st d hr => by
  obtain ⟨st', he, ha, hf, hs, hw⟩ := h st d
  exact ⟨st', by rw [ha]; exact hr, ⟨hf, hs, hw, fun n i hi => by rw [ha]; exact hi⟩,
    fun _ _ => he⟩

theorem Conv.debug (f : Debug.DebugInformation.Implem → Debug.DebugInformation.M Unit) :
    Conv (C2C.runDebugCallback f) fun _ => () := .silent fun st d => by
  let st' := { st with debugState := (f st.debugImplementation st.debugState).2 }
  refine ⟨if st.flags.option_g then st' else st, ?_, ?_, ?_, ?_, ?_⟩
  · change (if st.flags.option_g then (set st' : C2C.C2CM Unit) else Pure.pure ()) st d = _
    split <;> rfl
  all_goals split <;> rfl

theorem Conv.three {γ δ : Type} {a : C2C.C2CM α} {b : C2C.C2CM β} {c : C2C.C2CM γ} {ga : Names → α}
    {gb : Names → β} {gc : Names → γ} {k : α → β → γ → C2C.C2CM δ} {h : α → β → γ → Names → δ}
    (ha : Conv a ga) (hb : Conv b gb) (hc : Conv c gc) (hk : ∀ x y z, Conv (k x y z) (h x y z)) :
    Conv (do let x ← a; let y ← b; let z ← c; k x y z) fun F => h (ga F) (gb F) (gc F) F :=
  ha.bind (h := fun x F => h x (gb F) (gc F) F) fun _ =>
    hb.bind (h := fun y F => h _ y (gc F) F) fun _ => hc.bind (h := fun z F => h _ _ z F) fun _ =>
      hk _ _ _

theorem Conv.mapM {f : α → C2C.C2CM β} {g : α → Names → β} {l : List α}
    (h : ∀ x ∈ l, Conv (f x) (g x)) : Conv (l.mapM f) fun F => l.map (g · F) := by
  induction l with
  | nil => exact .pure _
  | cons x l ih =>
    rw [List.mapM_cons]
    exact (h x (.head _)).bind (h := fun y F => y :: l.map (g · F)) fun G =>
      (ih fun y hy => h y (.tail _ hy)).map fun ys => g x G :: ys

/-! ## Functions -/

private def convertParam (env : Env.t) (fname : C.ident) (p : C.ident × C.typ) :
    C2C.C2CM (Ident × Ctypes.type) := do
  let id' ← C2C.intern_string p.1.name
  C2C.DebugCallbacks.atom_parameter fname p.1 id'
  return (id', ← C2C.convertTyp env p.2)

private def convertLocal (env : Env.t) (p : C.ident × C.typ) :
    C2C.C2CM (Ident × Ctypes.type) := do
  let id' ← C2C.intern_string p.1.name
  C2C.DebugCallbacks.atom_local_variable p.1 id'
  return (id', ← C2C.convertTyp env p.2)

private theorem param_conv (env : Env.t) (fname : C.ident) {p : C.ident × C.typ}
    (h : ∃ k, p.2 = .TInt k []) : Conv (convertParam env fname p) fun F => (F p.1.name, cty p.2) := by
  obtain ⟨id, t⟩ := p
  obtain ⟨k, rfl⟩ : ∃ k, t = .TInt k [] := h
  refine (Conv.intern id.name).bind (h := fun i _ => (i, kindType k)) fun G => ?_
  refine (Conv.debug _).bind (h := fun _ _ => (G id.name, kindType k)) fun _ => ?_
  dsimp only
  rw [convertTyp_int]
  exact .pure _

private theorem local_conv (env : Env.t) {p : C.ident × C.typ}
    (h : ∃ k, p.2 = .TInt k []) : Conv (convertLocal env p) fun F => (F p.1.name, cty p.2) := by
  obtain ⟨id, t⟩ := p
  obtain ⟨k, rfl⟩ : ∃ k, t = .TInt k [] := h
  refine (Conv.intern id.name).bind (h := fun i _ => (i, kindType k)) fun G => ?_
  refine (Conv.debug _).bind (h := fun _ _ => (G id.name, kindType k)) fun _ => ?_
  dsimp only
  rw [convertTyp_int]
  exact .pure _

private abbrev gfun (ret : Ctypes.type) (params vars : List (Ident × Ctypes.type))
    (u : statement) : C2C.globdef := .Gfun (.Internal ⟨ret, cc_default, params, vars, u⟩)

/-- The C2C code after the body. -/
private def finishFunction (loc : C.location) (f : C.fundef) (ret : Ctypes.type)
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
  pure (id, .Gfun (.Internal ⟨ret, cc_default, params, vars, u⟩))

private theorem finish_conv (loc : C.location) (f : C.fundef) (ret : Ctypes.type)
    (params vars : List (Ident × Ctypes.type)) (u : Csyntax.statement) :
    Conv (finishFunction loc f ret params vars u) fun F =>
      (F f.fd_name.name, .Gfun (.Internal ⟨ret, cc_default, params, vars, u⟩)) := by
  refine (Conv.intern f.fd_name.name).bind
    (h := fun i _ => (i, gfun ret params vars u)) fun G => ?_
  refine (Conv.debug _).bind
    (h := fun _ _ => (G f.fd_name.name, gfun ret params vars u))
    fun _ => ?_
  intro st d hr
  let info (c : C2C.State) : C2C.AtomInfo :=
    { a_storage := .Storage_default
      a_defined := true
      a_alignment := none
      a_size := none
      a_sections := (Sections.for_function c.sections (G f.fd_name.name) []).getD []
      a_access := .Access_default
      a_inline := .No_specifier
      a_literal := .No_literal
      a_loc := loc }
  exact ⟨{ st with decl_atom := PTree.set (G f.fd_name.name) (info st) st.decl_atom }, hr,
    ⟨rfl, rfl, rfl, fun _ _ h => h⟩, fun _ _ => rfl⟩

theorem header_eq {f : C.fundef} (h : header f) : ∃ k,
    f = ⟨.Storage_default, false, f.fd_name, [], .TInt k [], f.fd_params, false, f.fd_locals,
      f.fd_body⟩ := by
  unfold header at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩ := h
  obtain ⟨T, hT⟩ := Option.isSome_iff_exists.mp h₅
  obtain ⟨k, hk, _⟩ := kind_of_ctype hT
  obtain ⟨sto, inl, name, att, ret, ps, va, ls, s⟩ := f
  dsimp only at h₁ h₂ h₃ h₄ hk ⊢
  have e₁ : sto = .Storage_default := by cases sto <;> first | rfl | contradiction
  have e₂ : inl = false := by cases inl <;> first | rfl | contradiction
  have e₃ : att = [] := List.isEmpty_iff.mp h₃
  have e₄ : va = false := by cases va <;> first | rfl | contradiction
  subst e₁ e₂ e₃ e₄ hk
  exact ⟨k, rfl⟩

theorem slots_int {ps : List (C.ident × C.typ)} {vars : Vars} (h : slots ps = some vars) :
    ∀ p ∈ ps, ∃ k, p.2 = .TInt k [] := by
  induction ps generalizing vars with
  | nil => nofun
  | cons p ps ih =>
    obtain ⟨k, vars', hk, hs, rfl⟩ := slots_cons h
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact ⟨k, kind_inv hk⟩
    · exact ih hs q hq

theorem locals_eq {env : Env.t} {ds : List C.decl} (h : ds.all slotOk) :
    (ds.mapM fun d => do
      if d.sto == .Storage_extern || d.sto == .Storage_static then
        C2C.unsupported "'static' or 'extern' local variable"
      if d.init.isSome then
        C2C.unsupported "initialized local variable"
      let id' ← C2C.intern_string d.id.name
      C2C.DebugCallbacks.atom_local_variable d.id id'
      return (id', ← C2C.convertTyp env d.ty)) =
      (ds.map fun d => (d.id, d.ty)).mapM (convertLocal env) := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    rw [List.mapM_cons, List.map_cons, List.mapM_cons, ih h.2]
    obtain ⟨sto, id, ty, ini⟩ := d
    obtain ⟨⟨hs, hi⟩, _⟩ : (sto == .Storage_auto ∧ ini.isNone) ∧ _ := by
      simpa only [slotOk, Bool.and_eq_true, C.decl.sto, C.decl.init] using h
    obtain rfl : sto = .Storage_auto := by cases sto <;> first | rfl | contradiction
    obtain rfl : ini = none := by cases ini <;> first | rfl | contradiction
    rfl

/-- The whole function converts to its image, for all atom tables. -/
theorem convert_fundef {Γ : Sigs} (hΓ : Ordinary Γ) {f : C.fundef} (hf : funOk Γ f)
    (hn : normal f.fd_body) (loc : C.location) (env : Env.t) :
    Conv (C2C.convertFundef loc env f) fun F =>
      (F f.fd_name.name, .Gfun (.Internal (trFun F f))) := by
  obtain ⟨xs, ys, hx, _, _, hy, hbody⟩ := funOk_slots hf
  have hps := slots_int hx
  have hls := slots_int hy
  simp only [funOk, Bool.and_eq_true] at hf
  obtain ⟨⟨⟨⟨⟨⟨hh, hslots⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hf
  obtain ⟨k, he⟩ := header_eq hh
  have hret : f.fd_ret = .TInt k [] := by rw [he]
  have main : Conv (do
      let params ← f.fd_params.mapM (convertParam env f.fd_name)
      let vars ← (f.fd_locals.map fun d => (d.id, d.ty)).mapM (convertLocal env)
      let u ← C2C.convertStmt env f.fd_body
      finishFunction loc f (kindType k) params vars u) fun F =>
        (F f.fd_name.name, .Gfun (.Internal (trFun F f))) := by
    have hp := Conv.mapM fun p hp => param_conv env f.fd_name (hps p hp)
    have hl := Conv.mapM fun p hp => local_conv env (hls p hp)
    have hb := convert_stmt hΓ f.fd_body hbody hn env
    have h := hp.three hl hb fun ps vs u => finish_conv loc f (kindType k) ps vs u
    refine cast (congrArg _ ?_) h
    funext F
    simp [trFun, hret, cty_int]
  intro st d hr
  obtain ⟨st', hr', hs, hc⟩ := main { st with currentFunction := f.fd_name.name } d hr
  refine ⟨st', hr', ⟨hs.flags, hs.strings, hs.wstrings, hs.keep⟩, fun F hF => ?_⟩
  rw [← hc F hF]
  unfold C2C.convertFundef
  rw [locals_eq hslots]
  generalize f = g at *
  rw [he]
  dsimp only
  rw [funTy_check env k _ hps, convertTyp_int]
  rfl

end LCC.Cfrontend.C2CProof.Scalars
