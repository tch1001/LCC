/-
  A defined evaluation of the typed semantics gives a derivation of Den
  for the converted expression. The typed evaluator goes from left to
  right and checks that unsequenced operands do not conflict. The rules
  of Den have no order. The step between the two is Den.cong: an operand
  has the same value from all cells that agree on what it touches.
-/
import LCC.Cparser.ScalarTyping
import LCC.Cfrontend.C2CScalarConvert
import LCC.Cfrontend.C2CScalarExpr

namespace LCC.Cfrontend.C2CProof.Scalars
open Cparser Csem Ctypes Csyntax Cop
open Cparser.CSemantics.Scalars hiding Args

/-! ## Operators do not depend on the memory -/

theorem cty_of {t : C.typ} {u : Ctypes.type} (h : ctype t = some u) : cty t = u := by
  unfold cty; rw [h]; rfl

theorem convert_any {v w : Val} {t u : C.typ} (h : Has v t) (hc : convert v t u = some w) :
    ∀ m, sem_cast v (cty t) (cty u) m = some w := by
  obtain ⟨t', ht, hn⟩ := h
  simp only [convert, ht, bind, Option.bind_eq_some_iff] at hc
  obtain ⟨_, he, u', hu, hc⟩ := hc
  cases he
  obtain ⟨w', _, hw⟩ := cast_num hn (ctype_int hu)
  rw [hw] at hc
  cases hc
  rw [cty_of ht, cty_of hu]
  exact hw

theorem truth_any {v : Val} {t : C.typ} {b : Bool} (h : Has v t) (hc : truth v t = some b) :
    ∀ m, bool_val v (cty t) m = some b := by
  obtain ⟨t', ht, hn⟩ := h
  simp only [truth, ht, bind, Option.bind_eq_some_iff] at hc
  obtain ⟨_, he, hc⟩ := hc
  cases he
  obtain ⟨c, hb⟩ := truth_num hn
  rw [hb] at hc
  cases hc
  rw [cty_of ht]
  exact hb

theorem unop_any {op : unary_operation} {v w : Val} {t : C.typ} (ho : op ≠ .Oabsfloat)
    (h : Has v t) (hc : unop op v t = some w) :
    ∀ m, sem_unary_operation op v (cty t) m = some w := by
  obtain ⟨t', ht, hn⟩ := h
  simp only [unop, ht, bind, Option.bind_eq_some_iff] at hc
  obtain ⟨_, he, hc⟩ := hc
  cases he
  obtain ⟨r, hr, _⟩ := unary_sound op ho hn
  rw [hr] at hc
  cases hc
  rw [cty_of ht]
  exact hr

theorem binop_any {op : binary_operation} {v w r : Val} {t u : C.typ} (h : Has v t) (k : Has w u)
    (hc : binop op v t w u = some r) :
    ∀ ce m, sem_binary_operation ce op v (cty t) w (cty u) m = some r := by
  obtain ⟨t', ht, hn⟩ := h
  obtain ⟨u', hu, hm⟩ := k
  simp only [binop, ht, hu, bind, Option.bind_eq_some_iff] at hc
  obtain ⟨_, he, _, he', hc⟩ := hc
  cases he
  cases he'
  rw [cty_of ht, cty_of hu]
  exact fun ce m => ((binary_sound op hn hm).stable ..).trans hc

theorem stepped_any {d : incr_or_decr} {v w : Val} {t : C.typ} (h : Has v t)
    (hc : stepped d v t = some w) :
    ∃ u, (∀ ce m, sem_binary_operation ce (stepOp d) v (cty t) (.Vint I32.one) type_int32s m =
        some u) ∧
      ∀ m, sem_cast u (incrdecr_type (cty t)) (cty t) m = some w := by
  obtain ⟨t', ht, hn⟩ := h
  simp only [stepped, ht, bind, Option.bind_eq_some_iff] at hc
  obtain ⟨_, he, r, hr, hc⟩ := hc
  cases he
  rw [cty_of ht]
  have hone : Num (.Vint I32.one) type_int32s := .word
  have hr : sem_binary_operation (PTree.empty _) (stepOp d) v t' (.Vint I32.one) type_int32s
      Mem.empty = some r := by cases d <;> exact hr
  have hty : Num r (incrdecr_type t') := by
    refine (binary_sound (stepOp d) hn hone).typed _ _ r _ hr ?_
    cases d <;> cases hn.type with
    | int sz sg a => cases sz <;> cases sg <;> rfl
    | long sg a => cases sg <;> rfl
  obtain ⟨w', _, hw⟩ := cast_num hty hn.type
  rw [hw] at hc
  cases hc
  exact ⟨r, fun ce m => ((binary_sound (stepOp d) hn hone).stable ..).trans hr, hw⟩

/-- A truth value as the operand of a logical operator. -/
theorem truth_cast {v : Val} {t : C.typ} {b : Bool} (h : Has v t) (hc : truth v t = some b) :
    ∀ m, sem_cast v (cty t) type_bool m = some (Val.of_bool b) := by
  have hb := truth_any h hc Mem.empty
  obtain ⟨t', ht, hn⟩ := h
  rw [cty_of ht] at hb ⊢
  intro m
  cases hn with
  | @int n sz sg a =>
    have hb : some (!(I32.eq n I32.zero)) = some b := by cases sz <;> exact hb
    cases hb
    change some (Val.Vint (if I32.eq n I32.zero then I32.zero else I32.one)) = _
    cases I32.eq n I32.zero <;> rfl
  | @long n sg a =>
    have hb : some (!(I64.eq n I64.zero)) = some b := hb
    cases hb
    change some (Val.Vint (if I64.eq n I64.zero then I32.zero else I32.one)) = _
    cases I64.eq n I64.zero <;> rfl

/-! ## Variables and cells -/

/-- Each variable in scope is found by its name, on the frame or as a
    symbol, and has a block of its own. -/
structure Layout (F : Names) (ids : Vars) (loc : Nat → Block) (ge : genv) (e : env)
    (L : Block → Option Ctypes.type) : Prop where
  found : ∀ p ∈ ids, PTree.get (F p.1.name) e = some (loc p.1.stamp, kindType p.2) ∨
    PTree.get (F p.1.name) e = none ∧
      Genv.find_symbol ge.genv_genv (F p.1.name) = some (loc p.1.stamp)
  type : ∀ p ∈ ids, L (loc p.1.stamp) = some (kindType p.2)
  inj : ∀ p ∈ ids, ∀ q ∈ ids, loc p.1.stamp = loc q.1.stamp → p.1.stamp = q.1.stamp

/-- The cells have the values that the store knows. -/
def Holds (ids : Vars) (loc : Nat → Block) (ρ : Store) (σ : Cells) : Prop :=
  ∀ p ∈ ids, ∀ v, ρ p.1.stamp = some v → σ (loc p.1.stamp) = some v

/-- The blocks belong to the listed variables. -/
def Within (ids : Vars) (loc : Nat → Block) (is : List Nat) (X : List Block) : Prop :=
  ∀ b ∈ X, ∃ p ∈ ids, p.1.stamp ∈ is ∧ b = loc p.1.stamp

/-- Calls that leave the cells of the caller alone. -/
def quiet (Q : fundef → List Val → Val → Prop) : Results :=
  fun fd vs σ v σ' X W => σ' = σ ∧ X = [] ∧ W = [] ∧ Q fd vs v

theorem quiet_local (Q : fundef → List Val → Val → Prop) : Local (quiet Q) := by
  constructor
  · rintro _ _ _ _ _ _ _ ⟨rfl, rfl, rfl, h⟩; exact List.Subset.refl _
  · rintro _ _ _ _ _ _ _ ⟨rfl, rfl, rfl, h⟩ _ _; rfl
  · rintro _ _ _ _ _ _ _ ⟨rfl, rfl, rfl, h⟩ τ _
    exact ⟨merge_nil _ _, rfl, rfl, h⟩

/-- The run-time side of a call: the name leads to a function of the
    right type, for which the results of the oracle are possible. -/
def Linked (F : Names) (Γ : Sigs) (φ : Oracle) (ge : genv) (e : env)
    (Q : fundef → List Val → Val → Prop) : Prop :=
  ∀ id k ks, Γ.lookup id = some (k, ks) → PTree.get (F id.name) e = none ∧
    ∃ b fd, Genv.find_symbol ge.genv_genv (F id.name) = some b ∧
      Genv.find_funct_ptr ge.genv_genv b = some fd ∧
      type_of_fundef fd = .Tfunction (ks.map kindType) (kindType k) cc_default ∧
      ∀ vs v, CSemantics.Scalars.Args vs ks → φ id.stamp vs = some v → Q fd vs v

variable {F : Names} {Γ : Sigs} {ids : Vars} {loc : Nat → Block} {φ : Oracle} {ge : genv}
  {e : env} {L : Block → Option Ctypes.type} {Q : fundef → List Val → Val → Prop} {R : Results}

theorem Within.nil {is : List Nat} : Within ids loc is [] := nofun

theorem Within.mono {is js : List Nat} {X : List Block} (h : Within ids loc is X)
    (hs : ∀ i ∈ is, i ∈ js) : Within ids loc js X := fun b hb => by
  obtain ⟨p, hp, hi, he⟩ := h b hb
  exact ⟨p, hp, hs _ hi, he⟩

theorem Within.append {is js : List Nat} {X Y : List Block} (h : Within ids loc is X)
    (h' : Within ids loc js Y) : Within ids loc (is ++ js) (X ++ Y) := fun b hb => by
  rcases List.mem_append.mp hb with hb | hb
  · exact h.mono (by simp +contextual) b hb
  · exact h'.mono (by simp +contextual) b hb

/-- Variables without a conflict have cells without a conflict. -/
theorem apart_blocks (hl : Layout F ids loc ge e L) {a b : List Nat} {c d : List Nat}
    {X W Y V : List Block} (h₁ : c.all fun i => !b.contains i) (h₂ : d.all fun i => !a.contains i)
    (hX : Within ids loc a X) (hW : Within ids loc c W) (hY : Within ids loc b Y)
    (hV : Within ids loc d V) : Apart X W Y V := by
  have key : ∀ {c b : List Nat} {W Y : List Block}, c.all (fun i => !b.contains i) →
      Within ids loc c W → Within ids loc b Y → ∀ x ∈ W, x ∉ Y := by
    intro c b W Y h hW hY x hx hy
    obtain ⟨p, hp, hi, rfl⟩ := hW x hx
    obtain ⟨q, hq, hj, he⟩ := hY _ hy
    rw [hl.inj p hp q hq he] at hi
    have := List.all_eq_true.mp h _ hi
    simp [hj] at this
  exact ⟨key h₁ hW hY, key h₂ hV hX⟩

/-- The second operand gives the same from the initial cells. -/
theorem reorder (hR : Local R) {σ σ₁ σ₂ : Cells} {a b : expr} {v w : Val} {X W Y V : List Block}
    (ha : Den ge e L R σ .RV a v σ₁ X W) (hb : Den ge e L R σ₁ .RV b w σ₂ Y V)
    (h : Apart X W Y V) :
    Den ge e L R σ .RV b w (merge V σ₂ σ) Y V ∧ merge W σ₁ (merge V σ₂ σ) = σ₂ := by
  have h₁ := ha.frame hR
  have h₂ := hb.frame hR
  have h₃ := hb.sub hR
  have h₄ := h.1
  refine ⟨hb.cong hR σ fun c hc => (h₁ c fun hm => h₄ c hm hc).symm, ?_⟩
  funext c
  grind [merge]

theorem reorder_args (hR : Local R) {σ σ₁ σ₂ : Cells} {a : expr} {bs : exprlist} {v : Val}
    {ts : List Ctypes.type} {ws : List Val} {X W Y V : List Block}
    (ha : Den ge e L R σ .RV a v σ₁ X W) (hb : DenArgs ge e L R σ₁ bs ts ws σ₂ Y V)
    (h : Apart X W Y V) :
    DenArgs ge e L R σ bs ts ws (merge V σ₂ σ) Y V ∧ merge W σ₁ (merge V σ₂ σ) = σ₂ := by
  have h₁ := ha.frame hR
  have h₂ := hb.frame hR
  have h₃ := hb.sub hR
  have h₄ := h.1
  refine ⟨hb.cong hR σ fun c hc => (h₁ c fun hm => h₄ c hm hc).symm, ?_⟩
  funext c
  grind [merge]

theorem Holds.set {ρ : Store} {σ : Cells} (hl : Layout F ids loc ge e L) (h : Holds ids loc ρ σ)
    {p : C.ident × C.ikind} (hp : p ∈ ids) (v : Val) :
    Holds ids loc (ρ.set p.1.stamp v) (σ.set (loc p.1.stamp) v) := by
  intro q hq w hw
  simp only [Store.set] at hw
  simp only [Cells.set]
  split at hw
  · rename_i he
    rw [he, if_pos rfl]
    exact hw
  · rename_i he
    rw [if_neg fun hb => he (hl.inj q hq p hp hb)]
    exact h q hq w hw

/-- A variable as a location. -/
theorem Layout.place (hl : Layout F ids loc ge e L) {id : C.ident} {k : C.ikind}
    (h : (id, k) ∈ ids) (σ : Cells) :
    Den ge e L R σ .LV (.Evar (F id.name) (kindType k)) (.Vptr (loc id.stamp) POfs.zero) σ [] [] := by
  rcases hl.found _ h with h | ⟨h, h'⟩
  · exact .slot h
  · exact .symbol h h'

theorem operand_ok {t : C.typ} {u : C.typ} (h : hasType t (operand u)) : cty t = cty u := by
  obtain ⟨k, rfl, he⟩ := hasType_inv h
  obtain ⟨j, rfl, hj⟩ := operand_inv he
  exact hj

theorem place_inv {a : C.exp} {i : Nat} (h : place a = some i) :
    ∃ id t, a = .mk (.EVar id) t ∧ id.stamp = i := by
  unfold place at h
  split at h
  · cases h; exact ⟨_, _, rfl, rfl⟩
  · contradiction

/-- What is known of a place in the fragment. -/
theorem place_slot {a : C.exp} {i : Nat} (hp : place a = some i) (h : expOk Γ ids a) :
    ∃ id k, a = .mk (.EVar id) (.TInt k []) ∧ id.stamp = i ∧ (id, k) ∈ ids := by
  obtain ⟨id, t, rfl, rfl⟩ := place_inv hp
  simp only [expOk, Option.any_eq_true] at h
  obtain ⟨k, hk, hm⟩ := h
  obtain rfl := kind_inv hk
  exact ⟨id, k, rfl, rfl, List.contains_iff_mem.mp hm⟩

/-! ## Evaluation -/

/-- What a static run-time setting provides. -/
structure Setting (F : Names) (Γ : Sigs) (ids : Vars) (loc : Nat → Block) (φ : Oracle)
    (ge : genv) (e : env) (L : Block → Option Ctypes.type)
    (Q : fundef → List Val → Val → Prop) : Prop where
  ordinary : Ordinary Γ
  layout : Layout F ids loc ge e L
  distinct : Distinct ids
  called : WellCalled Γ φ
  linked : Linked F Γ φ ge e Q

/-- An expression reaches v and the store ρ' from the cells σ. -/
def Reaches (F : Names) (ids : Vars) (loc : Nat → Block) (ge : genv) (e : env)
    (L : Block → Option Ctypes.type) (Q : fundef → List Val → Val → Prop) (σ : Cells) (a : C.exp)
    (v : Val) (ρ' : Store) : Prop :=
  ∃ σ' X W, Den ge e L (quiet Q) σ .RV (trE F a) v σ' X W ∧ Holds ids loc ρ' σ' ∧
    Within ids loc (vars a) X ∧ Within ids loc (writes a) W

def ReachesArgs (F : Names) (ids : Vars) (loc : Nat → Block) (ge : genv) (e : env)
    (L : Block → Option Ctypes.type) (Q : fundef → List Val → Val → Prop) (σ : Cells)
    (as : List C.exp) (ts : List C.typ) (vs : List Val) (ρ' : Store) : Prop :=
  ∃ σ' X W, DenArgs ge e L (quiet Q) σ (trA F as) (ts.map cty) vs σ' X W ∧ Holds ids loc ρ' σ' ∧
    Within ids loc (varsList as) X ∧ Within ids loc (writesList as) W

/-- The induction hypothesis for one expression. -/
abbrev Runs (F : Names) (ids : Vars) (loc : Nat → Block) (φ : Oracle) (ge : genv) (e : env)
    (L : Block → Option Ctypes.type) (Q : fundef → List Val → Val → Prop) (a : C.exp) : Prop :=
  ∀ ρ σ v ρ', Typed ids ρ → Holds ids loc ρ σ → evalExp φ ρ a = some (v, ρ') →
    Reaches F ids loc ge e L Q σ a v ρ'

section
variable {a b c : C.exp} {ty tyop : C.typ} (S : Setting F Γ ids loc φ ge e L Q)
include S

theorem Setting.expr (h : expOk Γ ids a) : Expr a := (Expr.ofCheck S.ordinary).1 a h

theorem Setting.typed (h : expOk Γ ids a) {ρ ρ' : Store} {v : Val} (ht : Typed ids ρ)
    (he : evalExp φ ρ a = some (v, ρ')) : Has v a.etyp ∧ Typed ids ρ' :=
  evalExp_typed S.called S.distinct h ht he

theorem run_unary {op : C.unary_operator} (h : expOk Γ ids (.mk (.EUnop op a) ty))
    (iha : Runs F ids loc φ ge e L Q a) : Runs F ids loc φ ge e L Q (.mk (.EUnop op a) ty) := by
  intro ρ σ v ρ' ht hs he
  have htree := fun (h : expOk Γ ids a) => (S.expr h).ty F
  cases hu : unary op with
  | value u =>
    simp only [expOk, hu, Bool.and_eq_true] at h
    simp only [evalExp, hu, bind, Option.bind_eq_some_iff, pure, Option.some.injEq,
      Prod.mk.injEq] at he
    obtain ⟨⟨w, ρ₁⟩, hw, x, hx, rfl, rfl⟩ := he
    obtain ⟨σ', X, W, hd, hh, hX, hW⟩ := iha _ _ _ _ ht hs hw
    refine ⟨σ', X, W, ?_, hh, by simpa only [vars] using hX, by simpa only [writes, hu] using hW⟩
    simp only [trE, hu]
    refine .unop hd ?_
    rw [htree h.1]
    exact unop_any (unary_ne hu) (S.typed h.1 ht hw).1 hx
  | same =>
    simp only [expOk, hu, Bool.and_eq_true] at h
    simp only [evalExp, hu] at he
    obtain ⟨σ', X, W, hd, hh, hX, hW⟩ := iha _ _ _ _ ht hs he
    refine ⟨σ', X, W, ?_, hh, by simpa only [vars] using hX, by simpa only [writes, hu] using hW⟩
    simpa only [trE, hu] using hd
  | step d first =>
    simp only [expOk, hu, Bool.and_eq_true] at h
    simp only [evalExp, hu, bind, Option.bind_eq_some_iff, pure, Option.some.injEq,
      Prod.mk.injEq] at he
    obtain ⟨i, hi, old, hold, new, hnew, rfl, rfl⟩ := he
    obtain ⟨id, k, rfl, rfl, hm⟩ := place_slot hi h.1
    have hl := S.layout.type _ hm
    have hv := hs _ hm old hold
    have hhas : Has old (.TInt k []) := (has_kind rfl).mpr (ht _ hm old hold)
    obtain ⟨u, hu₁, hu₂⟩ := stepped_any hhas hnew
    have hh := hs.set S.layout hm new
    have within : Within ids loc [id.stamp] [loc id.stamp] := by
      intro b hb
      obtain rfl := List.mem_singleton.mp hb
      exact ⟨_, hm, .head _, rfl⟩
    refine ⟨_, [loc id.stamp], [loc id.stamp], ?_, hh, by simpa only [vars] using within, ?_⟩
    · simp only [trE, hu]
      cases first with
      | false =>
        exact .step (S.layout.place hm σ) rfl hl hv (fun m => by cases d <;> exact hu₁ _ m) hu₂
      | true =>
        exact .update (S.layout.place hm σ) rfl hl (.value _ _ _) hv (hu₁ _) hu₂
    · simp only [writes, hu, place]
      exact within
  | none => simp [expOk, hu] at h

theorem run_binary {op : C.binary_operator} (h : expOk Γ ids (.mk (.EBinop op a b tyop) ty))
    (iha : Runs F ids loc φ ge e L Q a) (ihb : Runs F ids loc φ ge e L Q b) :
    Runs F ids loc φ ge e L Q (.mk (.EBinop op a b tyop) ty) := by
  intro ρ σ v ρ' ht hs he
  have tya := fun (h : expOk Γ ids a) => (S.expr h).ty F
  have tyb := fun (h : expOk Γ ids b) => (S.expr h).ty F
  have hq := quiet_local Q
  cases hu : binary op with
  | value o =>
    simp only [expOk, hu, Bool.and_eq_true] at h
    simp only [evalExp, hu, bind, Option.bind_eq_some_iff, pure, Option.some.injEq,
      Prod.mk.injEq, guard] at he
    obtain ⟨_, hap, ⟨x, ρ₁⟩, hx, ⟨y, ρ₂⟩, hy, r, hr, rfl, rfl⟩ := he
    have ta := S.typed h.1.1 ht hx
    have tb := S.typed h.1.2 ta.2 hy
    obtain ⟨σ₁, X, W, hd, hh, hX, hW⟩ := iha _ _ _ _ ht hs hx
    obtain ⟨σ₂, Y, V, hd', hh', hY, hV⟩ := ihb _ _ _ _ ta.2 hh hy
    have hap : apart a b = true := by
      revert hap
      cases apart a b <;> simp [failure]
    simp only [apart, Bool.and_eq_true] at hap
    have hc := apart_blocks S.layout hap.1 hap.2 hX hW hY hV
    obtain ⟨hb, hm⟩ := reorder hq hd hd' hc
    refine ⟨σ₂, X ++ Y, W ++ V, ?_, hh', by simpa only [vars] using hX.append hY,
      by simpa only [writes, hu] using hW.append hV⟩
    simp only [trE, hu]
    have := Den.binop (ty := cty ty) (op := o) (u := r) hd hb hc
      (by rw [tya h.1.1, tyb h.1.2]; exact binop_any ta.1 tb.1 hr _)
    rwa [hm] at this
  | comma =>
    simp only [expOk, hu, Bool.and_eq_true] at h
    simp only [evalExp, hu, bind, Option.bind_eq_some_iff] at he
    obtain ⟨⟨x, ρ₁⟩, hx, hy⟩ := he
    have ta := S.typed h.1.1 ht hx
    obtain ⟨σ₁, X, W, hd, hh, hX, hW⟩ := iha _ _ _ _ ht hs hx
    obtain ⟨σ₂, Y, V, hd', hh', hY, hV⟩ := ihb _ _ _ _ ta.2 hh hy
    refine ⟨σ₂, X ++ Y, W ++ V, ?_, hh', by simpa only [vars] using hX.append hY,
      by simpa only [writes, hu] using hW.append hV⟩
    simp only [trE, hu]
    exact .comma hd ((tyb h.1.2).trans (operand_ok h.2).symm) hd'
  | both =>
    simp only [expOk, hu, Bool.and_eq_true] at h
    simp only [evalExp, hu, bind, Option.bind_eq_some_iff] at he
    obtain ⟨⟨x, ρ₁⟩, hx, t, htr, he⟩ := he
    have ta := S.typed h.1.1 ht hx
    obtain ⟨σ₁, X, W, hd, hh, hX, hW⟩ := iha _ _ _ _ ht hs hx
    have hb := truth_any ta.1 htr
    cases t with
    | true =>
      simp only [if_true, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at he
      obtain ⟨⟨y, ρ₂⟩, hy, t, htr', rfl, rfl⟩ := he
      have tb := S.typed h.1.2 ta.2 hy
      obtain ⟨σ₂, Y, V, hd', hh', hY, hV⟩ := ihb _ _ _ _ ta.2 hh hy
      refine ⟨σ₂, X ++ Y, W ++ V, ?_, hh', by simpa only [vars] using hX.append hY,
        by simpa only [writes, hu] using hW.append hV⟩
      simp only [trE, hu]
      exact .andTrue hd (by rw [tya h.1.1]; exact hb) hd'
        (by rw [tyb h.1.2]; exact truth_cast tb.1 htr')
    | false =>
      cases he
      refine ⟨σ₁, X, W, ?_, hh, hX.mono fun i hi => ?_, hW.mono fun i hi => ?_⟩
      · simp only [trE, hu]
        exact .andFalse hd (by rw [tya h.1.1]; exact hb)
      · simp only [vars]; exact List.mem_append_left _ hi
      · simp only [writes, hu]; exact List.mem_append_left _ hi
  | either =>
    simp only [expOk, hu, Bool.and_eq_true] at h
    simp only [evalExp, hu, bind, Option.bind_eq_some_iff] at he
    obtain ⟨⟨x, ρ₁⟩, hx, t, htr, he⟩ := he
    have ta := S.typed h.1.1 ht hx
    obtain ⟨σ₁, X, W, hd, hh, hX, hW⟩ := iha _ _ _ _ ht hs hx
    have hb := truth_any ta.1 htr
    cases t with
    | false =>
      simp only [Bool.false_eq_true, if_false, Option.bind_eq_some_iff, pure, Option.some.injEq,
        Prod.mk.injEq] at he
      obtain ⟨⟨y, ρ₂⟩, hy, t, htr', rfl, rfl⟩ := he
      have tb := S.typed h.1.2 ta.2 hy
      obtain ⟨σ₂, Y, V, hd', hh', hY, hV⟩ := ihb _ _ _ _ ta.2 hh hy
      refine ⟨σ₂, X ++ Y, W ++ V, ?_, hh', by simpa only [vars] using hX.append hY,
        by simpa only [writes, hu] using hW.append hV⟩
      simp only [trE, hu]
      exact .orFalse hd (by rw [tya h.1.1]; exact hb) hd'
        (by rw [tyb h.1.2]; exact truth_cast tb.1 htr')
    | true =>
      cases he
      refine ⟨σ₁, X, W, ?_, hh, hX.mono fun i hi => ?_, hW.mono fun i hi => ?_⟩
      · simp only [trE, hu]
        exact .orTrue hd (by rw [tya h.1.1]; exact hb)
      · simp only [vars]; exact List.mem_append_left _ hi
      · simp only [writes, hu]; exact List.mem_append_left _ hi
  | assign =>
    simp only [expOk, hu, Bool.and_eq_true] at h
    simp only [evalExp, hu, bind, Option.bind_eq_some_iff, pure, Option.some.injEq,
      Prod.mk.injEq] at he
    obtain ⟨i, hi, _, _, ⟨x, ρ₁⟩, hx, w, hw, rfl, rfl⟩ := he
    obtain ⟨id, k, rfl, rfl, hm⟩ := place_slot hi h.1.1
    have tb := S.typed h.1.2 ht hx
    obtain ⟨σ₁, X, W, hd, hh, hX, hW⟩ := ihb _ _ _ _ ht hs hx
    refine ⟨_, loc id.stamp :: X, loc id.stamp :: W, ?_, hh.set S.layout hm w, ?_, ?_⟩
    · simp only [trE, hu, trL]
      exact .assign (S.layout.place hm σ) rfl (S.layout.type _ hm) hd
        (by rw [tyb h.1.2]; exact convert_any tb.1 hw)
    · simp only [vars]
      exact Within.append (X := [loc id.stamp]) (fun b hb => ⟨_, hm, .head _, List.mem_singleton.mp hb⟩) hX
    · simp only [writes, hu, place]
      exact Within.append (X := [loc id.stamp])
        (fun b hb => ⟨_, hm, by simp, List.mem_singleton.mp hb⟩) hW
  | update o =>
    simp only [expOk, hu, Bool.and_eq_true] at h
    simp only [evalExp, hu, bind, Option.bind_eq_some_iff, pure, Option.some.injEq,
      Prod.mk.injEq] at he
    obtain ⟨i, hi, _, _, ⟨x, ρ₁⟩, hx, old, hold, r, hr, w, hw, rfl, rfl⟩ := he
    obtain ⟨id, k, rfl, rfl, hm⟩ := place_slot hi h.1.1
    have tb := S.typed h.1.2 ht hx
    obtain ⟨σ₁, X, W, hd, hh, hX, hW⟩ := ihb _ _ _ _ ht hs hx
    have hhas : Has old (.TInt k []) := (has_kind rfl).mpr (tb.2 _ hm old hold)
    refine ⟨_, loc id.stamp :: X, loc id.stamp :: W, ?_, hh.set S.layout hm w, ?_, ?_⟩
    · simp only [trE, hu, trL]
      exact .update (S.layout.place hm σ) rfl (S.layout.type _ hm) hd (hh _ hm old hold)
        (by rw [tyb h.1.2]; exact binop_any hhas tb.1 hr _)
        (convert_any (binop_has hhas tb.1 h.2.2 _ hr) hw)
    · simp only [vars]
      exact Within.append (X := [loc id.stamp]) (fun b hb => ⟨_, hm, .head _, List.mem_singleton.mp hb⟩) hX
    · simp only [writes, hu, place]
      exact Within.append (X := [loc id.stamp])
        (fun b hb => ⟨_, hm, by simp, List.mem_singleton.mp hb⟩) hW
  | none => simp [expOk, hu] at h

theorem run_cond (h : expOk Γ ids (.mk (.EConditional a b c) ty))
    (iha : Runs F ids loc φ ge e L Q a) (ihb : Runs F ids loc φ ge e L Q b)
    (ihc : Runs F ids loc φ ge e L Q c) :
    Runs F ids loc φ ge e L Q (.mk (.EConditional a b c) ty) := by
  intro ρ σ v ρ' ht hs he
  simp only [expOk, Bool.and_eq_true] at h
  obtain ⟨⟨⟨ha, hb⟩, hc⟩, hty⟩ := h
  simp only [evalExp, bind, Option.bind_eq_some_iff] at he
  obtain ⟨⟨x, ρ₁⟩, hx, t, htr, he⟩ := he
  have ta := S.typed ha ht hx
  obtain ⟨σ₁, X, W, hd, hh, hX, hW⟩ := iha _ _ _ _ ht hs hx
  have hv := truth_any ta.1 htr
  rw [← (S.expr ha).ty F] at hv
  cases t with
  | true =>
    simp only [if_true, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨⟨y, ρ₂⟩, hy, w, hw, rfl, rfl⟩ := he
    have tb := S.typed hb ta.2 hy
    obtain ⟨σ₂, Y, V, hd', hh', hY, hV⟩ := ihb _ _ _ _ ta.2 hh hy
    refine ⟨σ₂, X ++ Y, W ++ V, ?_, hh', (hX.append hY).mono ?_, (hW.append hV).mono ?_⟩
    · simp only [trE]
      refine .cond (flag := true) hd hv hd' ?_
      rw [if_pos rfl, (S.expr hb).ty F]
      exact convert_any tb.1 hw
    · simp only [vars]; exact fun i hi => List.mem_append_left _ hi
    · simp only [writes]; exact fun i hi => List.mem_append_left _ hi
  | false =>
    simp only [Bool.false_eq_true, if_false, Option.bind_eq_some_iff, pure, Option.some.injEq,
      Prod.mk.injEq] at he
    obtain ⟨⟨y, ρ₂⟩, hy, w, hw, rfl, rfl⟩ := he
    have tc := S.typed hc ta.2 hy
    obtain ⟨σ₂, Y, V, hd', hh', hY, hV⟩ := ihc _ _ _ _ ta.2 hh hy
    refine ⟨σ₂, X ++ Y, W ++ V, ?_, hh', (hX.append hY).mono ?_, (hW.append hV).mono ?_⟩
    · simp only [trE]
      refine .cond (flag := false) hd hv hd' ?_
      rw [if_neg (by simp), (S.expr hc).ty F]
      exact convert_any tc.1 hw
    · simp only [vars]; intro i hi; simp only [List.mem_append] at hi ⊢; grind
    · simp only [writes]; intro i hi; simp only [List.mem_append] at hi ⊢; grind

theorem run_cast {u : C.typ} (h : expOk Γ ids (.mk (.ECast u a) ty))
    (iha : Runs F ids loc φ ge e L Q a) : Runs F ids loc φ ge e L Q (.mk (.ECast u a) ty) := by
  intro ρ σ v ρ' ht hs he
  simp only [expOk, Bool.and_eq_true] at h
  simp only [evalExp, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at he
  obtain ⟨⟨x, ρ₁⟩, hx, w, hw, rfl, rfl⟩ := he
  have ta := S.typed h.1 ht hx
  obtain ⟨σ', X, W, hd, hh, hX, hW⟩ := iha _ _ _ _ ht hs hx
  refine ⟨σ', X, W, ?_, hh, by simpa only [vars] using hX, by simpa only [writes] using hW⟩
  simp only [trE]
  refine .cast hd ?_
  rw [(S.expr h.1).ty F]
  exact convert_any ta.1 hw

end

/-- The induction hypothesis for arguments. -/
abbrev RunsArgs (F : Names) (ids : Vars) (loc : Nat → Block) (φ : Oracle) (ge : genv) (e : env)
    (L : Block → Option Ctypes.type) (Q : fundef → List Val → Val → Prop) (as : List C.exp) :
    Prop :=
  ∀ ts ρ σ vs ρ', Typed ids ρ → Holds ids loc ρ σ → evalArgs φ ρ as ts = some (vs, ρ') →
    ReachesArgs F ids loc ge e L Q σ as ts vs ρ'

theorem apart_all {a : C.exp} {as : List C.exp} (h : as.all (apart a)) :
    ((writes a).all fun i => !(varsList as).contains i) ∧
      (writesList as).all fun i => !(vars a).contains i := by
  induction as with
  | nil => simp [varsList, writesList]
  | cons b as ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨h₁, h₂⟩ := ih h.2
    simp only [apart, Bool.and_eq_true] at h
    simp only [varsList, writesList, List.all_append, Bool.and_eq_true]
    refine ⟨List.all_eq_true.mpr fun i hi => ?_, h.1.2, h₂⟩
    have := List.all_eq_true.mp h.1.1 i hi
    have := List.all_eq_true.mp h₁ i hi
    simp_all

section
variable (S : Setting F Γ ids loc φ ge e L Q)
include S

theorem run_args {a : C.exp} {as : List C.exp} (h : argsOk Γ ids (a :: as))
    (hap : apartAll (a :: as)) (iha : Runs F ids loc φ ge e L Q a)
    (ih : RunsArgs F ids loc φ ge e L Q as) : RunsArgs F ids loc φ ge e L Q (a :: as) := by
  intro ts ρ σ vs ρ' ht hs he
  cases ts with
  | nil => simp [evalArgs] at he
  | cons t ts =>
    simp only [argsOk, Bool.and_eq_true] at h
    simp only [apartAll, Bool.and_eq_true] at hap
    simp only [evalArgs, bind, Option.bind_eq_some_iff, pure, Option.some.injEq,
      Prod.mk.injEq] at he
    obtain ⟨⟨x, ρ₁⟩, hx, w, hw, ⟨ws, ρ₂⟩, hws, rfl, rfl⟩ := he
    have ta := S.typed h.1 ht hx
    obtain ⟨σ₁, X, W, hd, hh, hX, hW⟩ := iha _ _ _ _ ht hs hx
    obtain ⟨σ₂, Y, V, hd', hh', hY, hV⟩ := ih _ _ _ _ _ ta.2 hh hws
    obtain ⟨h₁, h₂⟩ := apart_all hap.1
    have hc := apart_blocks S.layout h₁ h₂ hX hW hY hV
    obtain ⟨hb, hm⟩ := reorder_args (quiet_local Q) hd hd' hc
    refine ⟨σ₂, X ++ Y, W ++ V, ?_, hh', by simpa only [varsList] using hX.append hY,
      by simpa only [writesList] using hW.append hV⟩
    simp only [trA, List.map_cons]
    have := DenArgs.cons (t := cty t) (w := w) hd
      (by rw [(S.expr h.1).ty F]; exact convert_any ta.1 hw) hb hc
    rwa [hm] at this

theorem run_call {id : C.ident} {r ty : C.typ} {ps : List (C.ident × C.typ)} {as : List C.exp}
    (h : expOk Γ ids (.mk (.ECall (.mk (.EVar id) (.TFun r (some ps) false [])) as) ty))
    (ih : apartAll as → RunsArgs F ids loc φ ge e L Q as) :
    Runs F ids loc φ ge e L Q (.mk (.ECall (.mk (.EVar id) (.TFun r (some ps) false [])) as) ty) := by
  intro ρ σ v ρ' ht hs he
  simp only [expOk, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hargs, hlen⟩, hty⟩, h⟩ := h
  simp only [evalExp, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at he
  obtain ⟨_, hap, ⟨vs, ρ₁⟩, hvs, w, hw, rfl, rfl⟩ := he
  have hap : apartAll as = true := by
    revert hap
    cases apartAll as <;> simp [guard, failure]
  obtain ⟨σ₁, X, W, hd, hh, hX, hW⟩ := ih hap _ _ _ _ _ ht hs hvs
  split at h
  · rename_i k ks hk hks
    have ta := (expressions_typed S.called S.distinct).2 ρ as _ hargs ht _ hvs
    have hvs := kinds_args hks ta.1.2 (by simpa using ta.1.1)
    obtain rfl := kind_inv hk
    obtain ⟨hnone, b, fd, hb, hfd, hft, hQ⟩ := S.linked id k ks (eq_of_beq h)
    refine ⟨σ₁, X ++ [], W ++ [], ?_, hh, by simpa only [vars, List.append_nil] using hX,
      by simpa only [writes, List.append_nil] using hW⟩
    simp only [trE]
    have hks := (kinds_inv hks).2
    refine .call (vf := .Vptr b POfs.zero) (.ref (.symbol hnone hb) rfl rfl) rfl ?_ ?_ ?_
      ⟨rfl, rfl, rfl, hQ vs w hvs hw⟩
    · rw [Genv.find_funct_find_funct_ptr]; exact hfd
    · rw [hft, hks]; rfl
    · rw [List.map_map] at hd
      exact hd
  · contradiction

mutual
/-- Every defined expression has a derivation of Den. -/
theorem runs_exp : ∀ a, expOk Γ ids a → Runs F ids loc φ ge e L Q a
  | .mk (.EConst (.CInt n k _)) ty, _ => by
      intro ρ σ v ρ' ht hs he
      simp only [evalExp, Option.some.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨σ, [], [], by simp only [trE]; exact .value _ _ _, hs, .nil, .nil⟩
  | .mk (.EVar id) ty, h => by
      intro ρ σ v ρ' ht hs he
      simp only [expOk, Option.any_eq_true] at h
      obtain ⟨k, hk, hm⟩ := h
      obtain rfl := kind_inv hk
      have hm := List.contains_iff_mem.mp hm
      simp only [evalExp, bind, Option.bind_eq_some_iff, pure, Option.some.injEq,
        Prod.mk.injEq] at he
      obtain ⟨w, hw, rfl, rfl⟩ := he
      refine ⟨σ, [loc id.stamp], [], ?_, hs, ?_, .nil⟩
      · simp only [trE]
        exact .load (S.layout.place hm σ) rfl (S.layout.type _ hm) (hs _ hm w hw)
      · simp only [vars]
        exact fun b hb => ⟨_, hm, .head _, List.mem_singleton.mp hb⟩
  | .mk (.EUnop op a) ty, h =>
      run_unary S h (runs_exp a (by simp only [expOk, Bool.and_eq_true] at h; exact h.1))
  | .mk (.EBinop op a b tyop) ty, h =>
      run_binary S h (runs_exp a (by simp only [expOk, Bool.and_eq_true] at h; exact h.1.1))
        (runs_exp b (by simp only [expOk, Bool.and_eq_true] at h; exact h.1.2))
  | .mk (.EConditional a b c) ty, h =>
      run_cond S h (runs_exp a (by simp only [expOk, Bool.and_eq_true] at h; exact h.1.1.1))
        (runs_exp b (by simp only [expOk, Bool.and_eq_true] at h; exact h.1.1.2))
        (runs_exp c (by simp only [expOk, Bool.and_eq_true] at h; exact h.1.2))
  | .mk (.ECast u a) ty, h =>
      run_cast S h (runs_exp a (by simp only [expOk, Bool.and_eq_true] at h; exact h.1))
  | .mk (.ECall f as) ty, h => by
      have ih := fun h => runs_args as h
      by_cases hf : ∃ id r ps, f = .mk (.EVar id) (.TFun r (some ps) false [])
      · obtain ⟨id, r, ps, rfl⟩ := hf
        exact run_call S h (ih (by simp only [expOk, Bool.and_eq_true] at h; exact h.1.1.1))
      · rw [expOk] at h
        · contradiction
        all_goals
          intros
          simp_all
  | .mk (.EConst (.CFloat ..)) _, h | .mk (.EConst (.CStr _)) _, h
  | .mk (.EConst (.CWStr ..)) _, h | .mk (.EConst (.CEnum ..)) _, h
  | .mk (.ESizeof _) _, h | .mk (.EAlignof _) _, h | .mk (.ECompound ..) _, h => by
      simp [expOk] at h

theorem runs_args : ∀ as, argsOk Γ ids as → apartAll as → RunsArgs F ids loc φ ge e L Q as
  | [], _, _ => by
      intro ts ρ σ vs ρ' ht hs he
      cases ts with
      | nil =>
        simp only [evalArgs, Option.some.injEq, Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        exact ⟨σ, [], [], by simp only [trA]; exact .nil _, hs, .nil, .nil⟩
      | cons => simp [evalArgs] at he
  | a :: as, h, hap =>
      run_args S h hap (runs_exp a (by simp only [argsOk, Bool.and_eq_true] at h; exact h.1))
        (runs_args as (by simp only [argsOk, Bool.and_eq_true] at h; exact h.2)
          (by simp only [apartAll, Bool.and_eq_true] at hap; exact hap.2))
end

end

end LCC.Cfrontend.C2CProof.Scalars
