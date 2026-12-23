/-
  C2C on units of integer functions as a pure translation of trees. The
  translation takes the atom of each name as a function F. The converter
  assigns atoms while it runs, so it is related to the translation for
  every F that extends its final table. Names need not be known, and may
  be used before the definition of what they stand for.
-/
import LCC.Cparser.ScalarShape
import LCC.Cfrontend.C2CCallConvert

namespace LCC.Cfrontend.C2CProof.Scalars
open Cparser Cparser.CSemantics Ctypes Csyntax Cop Direct C2C.Proof
open Cparser.CSemantics.Scalars
open Calls (Step special intern_known)
open private convertCallFuel convertCallDefaultFuel convertExprListFuel expListNodes
  convertLvalueFuel from LCC.Cfrontend.C2C

/-! ## The translation -/

abbrev Names := String → Ident

/-- The converted type of an integer object. -/
def cty (t : C.typ) : Ctypes.type := (ctype t).getD .Tvoid

def funTy (r : C.typ) (ps : List (C.ident × C.typ)) : Ctypes.type :=
  .Tfunction (ps.map fun p => cty p.2) (cty r) cc_default

def one : expr := .Eval (.Vint I32.one) type_int32s

def stepOp : incr_or_decr → binary_operation
  | .Incr => .Oadd
  | .Decr => .Osub

def trL (F : Names) : C.exp → expr
  | .mk (.EVar id) ty => .Evar (F id.name) (cty ty)
  | _ => C2C.ezero

mutual
def trE (F : Names) : C.exp → expr
  | .mk (.EConst (.CInt n k _)) _ => .Eval (literal k n) (kindType k)
  | .mk (.EVar id) ty => .Evalof (.Evar (F id.name) (cty ty)) (cty ty)
  | .mk (.EUnop op e) ty =>
      match Scalars.unary op with
      | .value u => .Eunop u (trE F e) (cty ty)
      | .same => trE F e
      | .step d true => .Eassignop (stepOp d) (trL F e) one (incrdecr_type (cty e.etyp)) (cty e.etyp)
      | .step d false => .Epostincr d (trL F e) (cty e.etyp)
      | .none => C2C.ezero
  | .mk (.EBinop op a b tyop) ty =>
      match Scalars.binary op with
      | .value o => .Ebinop o (trE F a) (trE F b) (cty ty)
      | .comma => .Ecomma (trE F a) (trE F b) (cty ty)
      | .both => .Eseqand (trE F a) (trE F b) type_int32s
      | .either => .Eseqor (trE F a) (trE F b) type_int32s
      | .assign => .Eassign (trL F a) (trE F b) (cty a.etyp)
      | .update o => .Eassignop o (trL F a) (trE F b) (cty tyop) (cty a.etyp)
      | .none => C2C.ezero
  | .mk (.EConditional a b c) ty => .Econdition (trE F a) (trE F b) (trE F c) (cty ty)
  | .mk (.ECast u e) _ => .Ecast (trE F e) (cty u)
  | .mk (.ECall (.mk (.EVar id) (.TFun r (some ps) false [])) args) _ =>
      .Ecall (.Evalof (.Evar (F id.name) (funTy r ps)) (funTy r ps)) (trA F args) (cty r)
  | _ => C2C.ezero

def trA (F : Names) : List C.exp → exprlist
  | [] => .Enil
  | a :: as => .Econs (trE F a) (trA F as)
end

/-! ## Atoms -/

/-- `F` agrees with every atom in the table. -/
def Extends (F : Names) (t : Atoms.Table) : Prop :=
  ∀ s i, Atoms.lookup t s = some i → F s = i

theorem Extends.exists (t : Atoms.Table) : ∃ F, Extends F t :=
  ⟨fun s => (Atoms.lookup t s).getD .xH, fun s i h => by simp [h]⟩

theorem Extends.step {F : Names} {st st' : C2C.State} (h : Extends F st'.atoms)
    (hs : Step st st') : Extends F st.atoms := fun s i hi => h s i (hs.keep s i hi)

/-- The conversion `c` computes `g F` for all later atom tables F. -/
def Conv {α : Type} (c : C2C.C2CM α) (g : Names → α) : Prop :=
  ∀ st d, Regular st.atoms → ∃ st', Regular st'.atoms ∧ Step st st' ∧
    ∀ F, Extends F st'.atoms → c st d = .ok ((g F, st'), d)

variable {α β γ δ : Type}

theorem Conv.pure (x : α) : Conv (Pure.pure x) fun _ => x :=
  fun st _ h => ⟨st, h, .refl st, fun _ _ => rfl⟩

theorem Conv.bind {c : C2C.C2CM α} {g : Names → α} {k : α → C2C.C2CM β} {h : α → Names → β}
    (hc : Conv c g) (hk : ∀ G, Conv (k (g G)) (h (g G))) :
    Conv (c >>= k) fun F => h (g F) F := by
  intro st d hr
  obtain ⟨st₁, hr₁, hs₁, he₁⟩ := hc st d hr
  obtain ⟨F₀, hF₀⟩ := Extends.exists st₁.atoms
  obtain ⟨st₂, hr₂, hs₂, he₂⟩ := hk F₀ st₁ d hr₁
  refine ⟨st₂, hr₂, hs₁.trans hs₂, fun F hF => ?_⟩
  have h₀ := he₁ F₀ hF₀
  have h₁ := he₁ F (hF.step hs₂)
  have same : g F = g F₀ := by
    have := h₁.symm.trans h₀
    injection this with this
    exact congrArg (fun x => x.1.1) this
  show (c >>= k) st d = .ok ((h (g F) F, st₂), d)
  rw [bind_ok h₀, he₂ F hF, same]

theorem Conv.map {c : C2C.C2CM α} {g : Names → α} (hc : Conv c g) (f : α → β) :
    Conv (c >>= fun x => Pure.pure (f x)) fun F => f (g F) :=
  hc.bind (h := fun x _ => f x) fun _ => .pure _

theorem Conv.neutral {c : C2C.C2CM α} {x : α} (h : ∀ st d, c st d = .ok ((x, st), d)) :
    Conv c fun _ => x := fun st d hr => ⟨st, hr, .refl st, fun _ _ => h st d⟩

theorem Conv.intern (s : String) : Conv (C2C.intern_string s) fun F => F s := by
  intro st d hr
  refine ⟨{ st with atoms := (Atoms.intern_string st.atoms s).2 }, hr.intern s,
    ⟨rfl, rfl, rfl, fun _ _ h => intern_preserve h _⟩, fun F hF => ?_⟩
  show C2C.intern_string s st d = .ok ((F s, _), d)
  rw [hF s _ (intern_lookup _ _)]
  rfl

/-- `convertStmt` records the source location before anything else. -/
theorem Conv.at {c : C2C.C2CM α} {g : Names → α} (hc : Conv c g) (loc : C.location) :
    Conv (C2C.updateLoc loc >>= fun _ => c) g := by
  intro st d hr
  obtain ⟨st', hr', hs, he⟩ := hc { st with currentLocation := loc } d hr
  exact ⟨st', hr', ⟨hs.flags, hs.strings, hs.wstrings, hs.keep⟩, he⟩

theorem ewrap_ok {x : Res expr} {y : expr} (h : x = .ok y) : C2C.ewrap x = Pure.pure y := by
  rw [h]; rfl

/-- One, two or three conversions followed by a retyping step. -/
theorem Conv.wrap₁ {a : C2C.C2CM α} {ga : Names → α} {f : α → Res expr} {h : α → expr}
    (ha : Conv a ga) (hf : ∀ G, f (ga G) = .ok (h (ga G))) :
    Conv (do let x ← a; C2C.ewrap (f x)) fun F => h (ga F) :=
  ha.bind (h := fun x _ => h x) fun G => by rw [ewrap_ok (hf G)]; exact .pure _

theorem Conv.wrap₂ {a : C2C.C2CM α} {b : C2C.C2CM β} {ga : Names → α} {gb : Names → β}
    {f : α → β → Res expr} {h : α → β → expr} (ha : Conv a ga) (hb : Conv b gb)
    (hf : ∀ G H, f (ga G) (gb H) = .ok (h (ga G) (gb H))) :
    Conv (do let x ← a; let y ← b; C2C.ewrap (f x y)) fun F => h (ga F) (gb F) :=
  ha.bind (h := fun x F => h x (gb F)) fun G => hb.wrap₁ (h := h (ga G)) (hf G)

theorem Conv.wrap₃ {a : C2C.C2CM α} {b : C2C.C2CM β} {c : C2C.C2CM γ} {ga : Names → α}
    {gb : Names → β} {gc : Names → γ} {f : α → β → γ → Res expr} {h : α → β → γ → expr}
    (ha : Conv a ga) (hb : Conv b gb) (hc : Conv c gc)
    (hf : ∀ G H K, f (ga G) (gb H) (gc K) = .ok (h (ga G) (gb H) (gc K))) :
    Conv (do let x ← a; let y ← b; let z ← c; C2C.ewrap (f x y z))
      fun F => h (ga F) (gb F) (gc F) :=
  ha.bind (h := fun x F => h x (gb F) (gc F)) fun G =>
    hb.wrap₂ (h := h (ga G)) hc (hf G)

/-! ## Types -/

theorem kind_inv {t : C.typ} {k : C.ikind} (h : kind t = some k) : t = .TInt k [] := by
  unfold kind at h
  split at h <;> first | contradiction | (cases h; rfl)

theorem kind_of_ctype {t : C.typ} {T : Ctypes.type} (h : ctype t = some T) :
    ∃ k, t = .TInt k [] ∧ T = kindType k := by
  unfold ctype at h
  split at h <;> first | contradiction | (cases h; exact ⟨_, rfl, rfl⟩)

theorem cty_int (k : C.ikind) : cty (.TInt k []) = kindType k := rfl

theorem hasType_inv {ty : C.typ} {x : Res Ctypes.type} (h : hasType ty x) :
    ∃ k, ty = .TInt k [] ∧ x = .ok (kindType k) := by
  unfold hasType at h
  split at h <;> try contradiction
  rename_i u t hu
  obtain ⟨k, rfl, rfl⟩ := kind_of_ctype hu
  exact ⟨k, rfl, by rw [eq_of_beq h]⟩

theorem operand_int (k : C.ikind) : operand (.TInt k []) = .ok (kindType k) := rfl

theorem operand_inv {ty : C.typ} {T : Ctypes.type} (h : operand ty = .ok T) :
    ∃ k, ty = .TInt k [] ∧ T = kindType k := by
  unfold operand at h
  split at h <;> try contradiction
  rename_i t ht
  cases h
  exact kind_of_ctype ht

theorem convertTyp_int (env : Env.t) (k : C.ikind) :
    C2C.convertTyp env (.TInt k []) = Pure.pure (kindType k) := by
  obtain ⟨n, hn, he⟩ := convertTyp_eq env (.TInt k [])
  have h1 : typeNodes (.TInt k []) = 1 := rfl
  obtain _ | n := n
  · omega
  rw [he]
  cases k <;> rfl

theorem paramTypes_convert (env : Env.t) (ps : List (C.ident × C.typ))
    (h : ∀ p ∈ ps, ∃ k, p.2 = .TInt k []) (n : Nat) (hn : paramNodes ps ≤ n) :
    paramWorker n env ps = Pure.pure (ps.map fun p => cty p.2) := by
  induction ps generalizing n with
  | nil =>
    cases n with
    | zero => contradiction
    | succ n => rfl
  | cons p ps ih =>
    obtain ⟨id, t⟩ := p
    obtain ⟨k, rfl⟩ : ∃ k, t = .TInt k [] := h _ (.head _)
    have he : paramNodes ((id, .TInt k []) :: ps) = typeNodes (.TInt k []) + paramNodes ps + 1 := rfl
    have h1 : typeNodes (.TInt k []) = 1 := rfl
    obtain _ | _ | n := n
    · omega
    · omega
    change (do return (← typeWorker (n+1) env (.TInt k []) none) :: (← paramWorker (n+1) env ps)
      : C2C.C2CM _) = _
    rw [ih (fun p hp => h p (.tail _ hp)) (n+1) (by omega)]
    cases k <;> rfl

theorem funTy_check (env : Env.t) (r : C.ikind) (ps : List (C.ident × C.typ))
    (h : ∀ p ∈ ps, ∃ k, p.2 = .TInt k []) :
    C2C.checkFunctionType env (.TInt r []) (some ps) = Pure.pure () := by
  have hr : C2C.checkResultType env (.TInt r []) = Pure.pure () := by
    simp [C2C.checkResultType, simple_noncomposite env (t := .TInt r []) rfl]
    rfl
  have ha : ∀ k, C2C.checkArgumentType env (.TInt k []) = Pure.pure () := by
    intro k
    simp [C2C.checkArgumentType, simple_noncomposite env (t := .TInt k []) rfl]
    rfl
  unfold C2C.checkFunctionType
  rw [hr]
  change ps.forM (fun p => C2C.checkArgumentType env p.2) = _
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change (C2C.checkArgumentType env p.2 >>= fun _ =>
      ps.forM (fun q => C2C.checkArgumentType env q.2)) = _
    obtain ⟨k, hk⟩ := h p (.head _)
    rw [hk, ha, ih fun q hq => h q (.tail _ hq)]
    rfl

theorem funTy_convert (env : Env.t) (r : C.ikind) (ps : List (C.ident × C.typ))
    (h : ∀ p ∈ ps, ∃ k, p.2 = .TInt k []) :
    C2C.convertTyp env (.TFun (.TInt r []) (some ps) false []) =
      Pure.pure (funTy (.TInt r []) ps) := by
  obtain ⟨n, hn, he⟩ := convertTyp_eq env (.TFun (.TInt r []) (some ps) false [])
  have he' : typeNodes (.TFun (.TInt r []) (some ps) false []) =
    typeNodes (.TInt r []) + paramNodes ps + 1 := rfl
  have h1 : typeNodes (.TInt r []) = 1 := rfl
  obtain _ | _ | n := n
  · omega
  · omega
  rw [he]
  change (do
    C2C.checkFunctionType env (.TInt r []) (some ps)
    let ys ← paramWorker (n+1) env ps
    let y ← typeWorker (n+1) env (.TInt r []) none
    Pure.pure (Ctypes.type.Tfunction ys y (C2C.convertCallconv (.TInt r []) (some ps) false []))
    : C2C.C2CM _) = _
  rw [funTy_check env r ps h, paramTypes_convert env ps h (n+1) (by omega)]
  cases r <;> rfl

end LCC.Cfrontend.C2CProof.Scalars
