/-
  Atoms while a function body is converted. C2C interns the name of a
  function after its body, so the first recursive call inside the body
  adds the name to the table. Every other name in a body is known. The
  invariant below allows exactly this one addition, and fixes in advance
  the atom which each function name will have.
-/
import LCC.Cfrontend.C2CLocalNames
import LCC.Cfrontend.C2CPrototype
import Batteries.Tactic.OpenPrivate

namespace LCC.Cfrontend.C2CProof.Calls
open Cparser Ctypes Csyntax Direct C2C.Proof

/-- Locals `Γ` are known. A function in `Φ` has or will get its atom, and
    at most one name in `Φ` is not in the table yet. -/
structure Ready (Γ Φ : Scope) (st : C2C.State) : Prop where
  regular : Regular st.atoms
  locals : Named Γ st
  funs : ∀ id i, (id, i) ∈ Φ → (Atoms.intern_string st.atoms id.name).1 = i
  pending : ∀ id i jd j, (id, i) ∈ Φ → (jd, j) ∈ Φ → Atoms.lookup st.atoms id.name = none →
    Atoms.lookup st.atoms jd.name = none → id.name = jd.name

/-- What converting a part of a body leaves alone. -/
structure Step (st st' : C2C.State) : Prop where
  flags : st'.flags = st.flags
  strings : st'.stringTable = st.stringTable
  wstrings : st'.wstringTable = st.wstringTable
  keep : ∀ name i, Atoms.lookup st.atoms name = some i → Atoms.lookup st'.atoms name = some i

variable {Γ Φ : Scope} {st st' st'' : C2C.State}

theorem Step.refl (st : C2C.State) : Step st st := ⟨rfl, rfl, rfl, fun _ _ h => h⟩

theorem Step.trans (h : Step st st') (h' : Step st' st'') : Step st st'' :=
  ⟨h'.flags.trans h.flags, h'.strings.trans h.strings, h'.wstrings.trans h.wstrings,
    fun n i hi => h'.keep n i (h.keep n i hi)⟩

theorem Ready.atLoc (h : Ready Γ Φ st) (loc : C.location) :
    Ready Γ Φ { st with currentLocation := loc } := ⟨h.regular, h.locals, h.funs, h.pending⟩

theorem intern_known {t : Atoms.Table} {s : String} {i : Ident} (h : Atoms.lookup t s = some i) :
    Atoms.intern_string t s = (i, t) := by
  unfold Atoms.lookup at h
  simp [Atoms.intern_string, h]

theorem Ready.intern {id : C.ident} {i : Ident} (h : Ready Γ Φ st) (hi : (id, i) ∈ Φ) :
    Ready Γ Φ { st with atoms := (Atoms.intern_string st.atoms id.name).2 } := by
  cases hl : Atoms.lookup st.atoms id.name with
  | some j => rw [intern_known hl]; exact h
  | none =>
    have hk : Atoms.lookup (Atoms.intern_string st.atoms id.name).2 id.name = some i := by
      rw [intern_lookup, h.funs id i hi]
    refine ⟨h.regular.intern _, fun a b hab => intern_preserve (h.locals a b hab) _, ?_, ?_⟩
    · intro jd j hj
      cases hlj : Atoms.lookup st.atoms jd.name with
      | some k =>
        rw [← h.funs jd j hj, intern_known hlj, intern_known (intern_preserve hlj _)]
      | none =>
        have he := h.pending id i jd j hi hj hl hlj
        rw [← he, intern_known hk, ← h.funs id i hi, ← h.funs jd j hj, he]
    · intro jd j kd k hj hk' hlj hlk
      have old : ∀ x ix, (x, ix) ∈ Φ →
          Atoms.lookup (Atoms.intern_string st.atoms id.name).2 x.name = none → False := by
        intro x ix hx hn
        cases hlx : Atoms.lookup st.atoms x.name with
        | some k => rw [intern_preserve hlx] at hn; contradiction
        | none =>
          rw [← h.pending id i x ix hi hx hl hlx, hk] at hn
          contradiction
      exact (old jd j hj hlj).elim

/-- A conversion whose result does not depend on the state. -/
def Conv {α : Type} (Γ Φ : Scope) (c : C2C.C2CM α) (x : α) : Prop :=
  ∀ st d, Ready Γ Φ st → ∃ st', c st d = .ok ((x, st'), d) ∧ Ready Γ Φ st' ∧ Step st st'

variable {α β : Type} {c : C2C.C2CM α} {x : α} {k : α → C2C.C2CM β} {y : β}

theorem Conv.pure (x : α) : Conv Γ Φ (Pure.pure x) x :=
  fun st _ h => ⟨st, rfl, h, .refl st⟩

theorem Conv.bind (h : Conv Γ Φ c x) (h' : Conv Γ Φ (k x) y) : Conv Γ Φ (c >>= k) y := by
  intro st d hr
  obtain ⟨st₁, he₁, hr₁, hs₁⟩ := h st d hr
  obtain ⟨st₂, he₂, hr₂, hs₂⟩ := h' st₁ d hr₁
  exact ⟨st₂, by rw [bind_ok he₁, he₂], hr₂, hs₁.trans hs₂⟩

theorem Conv.neutral (h : ∀ st d, Ready Γ Φ st → c st d = .ok ((x, st), d)) : Conv Γ Φ c x :=
  fun st d hr => ⟨st, h st d hr, hr, .refl st⟩

theorem Conv.function {id : C.ident} {i : Ident} (hi : (id, i) ∈ Φ) :
    Conv Γ Φ (C2C.intern_string id.name) i := by
  intro st d hr
  refine ⟨_, ?_, hr.intern hi, rfl, rfl, rfl, fun _ _ h => intern_preserve h _⟩
  change Except.ok (((Atoms.intern_string st.atoms id.name).1, _), d) = _
  rw [hr.funs id i hi]
  rfl

/-- `convertStmt` records the source location before anything else. -/
theorem Conv.at (loc : C.location) (h : Conv Γ Φ c x) (st : C2C.State)
    (d : Diagnostics.DiagState) (hr : Ready Γ Φ st) :
    ∃ st', c { st with currentLocation := loc } d = .ok ((x, st'), d) ∧ Ready Γ Φ st' ∧
      Step st st' := by
  obtain ⟨st', he, hr', hs⟩ := h _ d (hr.atLoc loc)
  exact ⟨st', he, hr', hs.flags, hs.strings, hs.wstrings, hs.keep⟩

/-! ## The type of a function -/

/-- The type of a function of n ints. -/
def funType (n : Nat) : Ctypes.type := .Tfunction (List.replicate n type_int32s) type_int32s cc_default

theorem params_convert (env : Env.t) (ps : List (C.ident × C.typ)) (h : ∀ p ∈ ps, p.2 = intTy)
    (n : Nat) (hn : paramNodes ps ≤ n) :
    paramWorker n env ps = pure (List.replicate ps.length type_int32s) := by
  induction ps generalizing n with
  | nil =>
    cases n with
    | zero => contradiction
    | succ n => rfl
  | cons p ps ih =>
    obtain ⟨id, t⟩ := p
    obtain rfl : t = intTy := h _ (.head _)
    have he : paramNodes ((id, intTy) :: ps) = typeNodes intTy + paramNodes ps + 1 := rfl
    have h1 : typeNodes intTy = 1 := rfl
    obtain _ | _ | n := n
    · omega
    · omega
    change (do return (← typeWorker (n+1) env intTy none) :: (← paramWorker (n+1) env ps)
      : C2C.C2CM _) = _
    rw [ih (fun p hp => h p (.tail _ hp)) (n+1) (by omega)]
    rfl

theorem check_params (env : Env.t) (ps : List (C.ident × C.typ)) (h : ∀ p ∈ ps, p.2 = intTy) :
    C2C.checkFunctionType env intTy (some ps) = pure () := by
  have hr : C2C.checkResultType env intTy = pure () := by
    simp [C2C.checkResultType, simple_noncomposite env (t := intTy) rfl]
    rfl
  have ha : C2C.checkArgumentType env intTy = pure () := by
    simp [C2C.checkArgumentType, simple_noncomposite env (t := intTy) rfl]
    rfl
  unfold C2C.checkFunctionType
  rw [hr]
  change ps.forM (fun x => C2C.checkArgumentType env x.2) = _
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change (C2C.checkArgumentType env p.2 >>= fun _ =>
      ps.forM (fun y => C2C.checkArgumentType env y.2)) = _
    rw [h p (.head _), ha, ih (fun p hp => h p (.tail _ hp))]
    rfl

theorem funType_convert (env : Env.t) (ps : List (C.ident × C.typ)) (h : ∀ p ∈ ps, p.2 = intTy) :
    C2C.convertTyp env (.TFun intTy (some ps) false []) = pure (funType ps.length) := by
  obtain ⟨n, hn, he⟩ := convertTyp_eq env (.TFun intTy (some ps) false [])
  have he' : typeNodes (.TFun intTy (some ps) false []) = typeNodes intTy + paramNodes ps + 1 := rfl
  have h1 : typeNodes intTy = 1 := rfl
  obtain _ | _ | n := n
  · omega
  · omega
  rw [he]
  change (do
    C2C.checkFunctionType env intTy (some ps)
    let ys ← paramWorker (n+1) env ps
    let y ← typeWorker (n+1) env intTy none
    pure (Ctypes.type.Tfunction ys y (C2C.convertCallconv intTy (some ps) false []))
    : C2C.C2CM _) = _
  rw [check_params env ps h, params_convert env ps h (n+1) (by omega)]
  rfl

end LCC.Cfrontend.C2CProof.Calls
