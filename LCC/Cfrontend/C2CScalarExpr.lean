/-
  Expressions with side effects and calls, under every evaluation order
  of Csem. The contents of scalar objects are cells indexed by block.

  Den σ K a v σ' X W says that a, evaluated in the cells σ, has the value
  v and leaves the cells σ'. It touches only the cells X and modifies
  only those in W. Operands whose order C leaves open are both described
  from the same cells σ, and neither may modify a cell of the other. So
  the rules mention no order. This is the form in which the statement
  survives a reduction anywhere in the expression (Den.context).
-/
import LCC.Cfrontend.C2CCallExpr
import LCC.Cfrontend.SimplLocalsproof

namespace LCC.Cfrontend.C2CProof.Scalars
open Csem Ctypes Csyntax Cop
open Calls (Redex)

abbrev Cells := Block → Option Val

def Cells.set (σ : Cells) (b : Block) (v : Val) : Cells := fun c => if c = b then some v else σ c

/-- The cells after two independent evaluations, the first of which
    modifies W and gives σ. -/
def merge (W : List Block) (σ τ : Cells) : Cells := fun b => if b ∈ W then σ b else τ b

/-- Neither side modifies a cell that the other one touches. -/
def Apart (X W Y V : List Block) : Prop := (∀ b ∈ W, b ∉ Y) ∧ ∀ b ∈ V, b ∉ X

/-- Results of a function for cast arguments, with its effect on cells. -/
abbrev Results := fundef → List Val → Cells → Val → Cells → List Block → List Block → Prop

/-- The effect of a call depends only on the cells it touches. -/
structure Local (R : Results) : Prop where
  sub : ∀ {fd vs σ v σ' X W}, R fd vs σ v σ' X W → W ⊆ X
  frame : ∀ {fd vs σ v σ' X W}, R fd vs σ v σ' X W → ∀ b, b ∉ W → σ' b = σ b
  cong : ∀ {fd vs σ v σ' X W}, R fd vs σ v σ' X W → ∀ τ : Cells, (∀ b ∈ X, τ b = σ b) →
    R fd vs τ v (merge W σ' τ) X W

mutual
/-- `L` gives the types of the cells. Operations have to be defined
    independently of the memory, which is true of integers. -/
inductive Den (ge : genv) (e : env) (L : Block → Option Ctypes.type) (R : Results) :
    Cells → kind → expr → Val → Cells → List Block → List Block → Prop where
  | value (σ v ty) : Den ge e L R σ .RV (.Eval v ty) v σ [] []
  | loc (σ b ty) : Den ge e L R σ .LV (.Eloc b POfs.zero .Full ty) (.Vptr b POfs.zero) σ [] []
  | slot {σ id ty b} : PTree.get id e = some (b, ty) →
      Den ge e L R σ .LV (.Evar id ty) (.Vptr b POfs.zero) σ [] []
  | symbol {σ id ty b} : PTree.get id e = none → Genv.find_symbol ge.genv_genv id = some b →
      Den ge e L R σ .LV (.Evar id ty) (.Vptr b POfs.zero) σ [] []
  | load {σ l ty b v} : Den ge e L R σ .LV l (.Vptr b POfs.zero) σ [] [] → typeof l = ty →
      L b = some ty → σ b = some v → Den ge e L R σ .RV (.Evalof l ty) v σ [b] []
  | ref {σ l ty b} : Den ge e L R σ .LV l (.Vptr b POfs.zero) σ [] [] → typeof l = ty →
      access_mode ty = .By_reference → Den ge e L R σ .RV (.Evalof l ty) (.Vptr b POfs.zero) σ [] []
  | unop {σ op a ty v w σ' X W} : Den ge e L R σ .RV a v σ' X W →
      (∀ m, sem_unary_operation op v (typeof a) m = some w) →
      Den ge e L R σ .RV (.Eunop op a ty) w σ' X W
  | binop {σ op a b ty v w u σ₁ σ₂ X W Y V} : Den ge e L R σ .RV a v σ₁ X W →
      Den ge e L R σ .RV b w σ₂ Y V → Apart X W Y V →
      (∀ m, sem_binary_operation ge op v (typeof a) w (typeof b) m = some u) →
      Den ge e L R σ .RV (.Ebinop op a b ty) u (merge W σ₁ σ₂) (X ++ Y) (W ++ V)
  | cast {σ a ty v w σ' X W} : Den ge e L R σ .RV a v σ' X W →
      (∀ m, sem_cast v (typeof a) ty m = some w) → Den ge e L R σ .RV (.Ecast a ty) w σ' X W
  | paren {σ a ty ty' v w σ' X W} : Den ge e L R σ .RV a v σ' X W →
      (∀ m, sem_cast v (typeof a) ty m = some w) → Den ge e L R σ .RV (.Eparen a ty ty') w σ' X W
  | andTrue {σ a b ty v w u σ₁ σ₂ X W Y V} : Den ge e L R σ .RV a v σ₁ X W →
      (∀ m, bool_val v (typeof a) m = some true) → Den ge e L R σ₁ .RV b w σ₂ Y V →
      (∀ m, sem_cast w (typeof b) type_bool m = some u) →
      Den ge e L R σ .RV (.Eseqand a b ty) u σ₂ (X ++ Y) (W ++ V)
  | andFalse {σ a b ty v σ₁ X W} : Den ge e L R σ .RV a v σ₁ X W →
      (∀ m, bool_val v (typeof a) m = some false) →
      Den ge e L R σ .RV (.Eseqand a b ty) (.Vint I32.zero) σ₁ X W
  | orTrue {σ a b ty v σ₁ X W} : Den ge e L R σ .RV a v σ₁ X W →
      (∀ m, bool_val v (typeof a) m = some true) →
      Den ge e L R σ .RV (.Eseqor a b ty) (.Vint I32.one) σ₁ X W
  | orFalse {σ a b ty v w u σ₁ σ₂ X W Y V} : Den ge e L R σ .RV a v σ₁ X W →
      (∀ m, bool_val v (typeof a) m = some false) → Den ge e L R σ₁ .RV b w σ₂ Y V →
      (∀ m, sem_cast w (typeof b) type_bool m = some u) →
      Den ge e L R σ .RV (.Eseqor a b ty) u σ₂ (X ++ Y) (W ++ V)
  | cond {σ a b c ty v flag w u σ₁ σ₂ X W Y V} : Den ge e L R σ .RV a v σ₁ X W →
      (∀ m, bool_val v (typeof a) m = some flag) →
      Den ge e L R σ₁ .RV (if flag then b else c) w σ₂ Y V →
      (∀ m, sem_cast w (typeof (if flag then b else c)) ty m = some u) →
      Den ge e L R σ .RV (.Econdition a b c ty) u σ₂ (X ++ Y) (W ++ V)
  | comma {σ a b ty v w σ₁ σ₂ X W Y V} : Den ge e L R σ .RV a v σ₁ X W → typeof b = ty →
      Den ge e L R σ₁ .RV b w σ₂ Y V → Den ge e L R σ .RV (.Ecomma a b ty) w σ₂ (X ++ Y) (W ++ V)
  | assign {σ l a ty b v w σ₁ X W} : Den ge e L R σ .LV l (.Vptr b POfs.zero) σ [] [] →
      typeof l = ty → L b = some ty → Den ge e L R σ .RV a v σ₁ X W →
      (∀ m, sem_cast v (typeof a) ty m = some w) →
      Den ge e L R σ .RV (.Eassign l a ty) w (σ₁.set b w) (b :: X) (b :: W)
  | update {σ op l a res ty b old v u w σ₁ X W} :
      Den ge e L R σ .LV l (.Vptr b POfs.zero) σ [] [] → typeof l = ty → L b = some ty →
      Den ge e L R σ .RV a v σ₁ X W → σ₁ b = some old →
      (∀ m, sem_binary_operation ge op old ty v (typeof a) m = some u) →
      (∀ m, sem_cast u res ty m = some w) →
      Den ge e L R σ .RV (.Eassignop op l a res ty) w (σ₁.set b w) (b :: X) (b :: W)
  | step {σ d l ty b old u w} : Den ge e L R σ .LV l (.Vptr b POfs.zero) σ [] [] →
      typeof l = ty → L b = some ty → σ b = some old →
      (∀ m, sem_binary_operation ge (match d with | .Incr => .Oadd | .Decr => .Osub)
        old ty (.Vint I32.one) type_int32s m = some u) →
      (∀ m, sem_cast u (incrdecr_type ty) ty m = some w) →
      Den ge e L R σ .RV (.Epostincr d l ty) old (σ.set b w) [b] [b]
  | call {σ a args ty vf fd targs tres cc vs v σ₁ σ₂ X W Y V} :
      Den ge e L R σ .RV a vf σ [] [] → classify_fun (typeof a) = .fun_case_f targs tres cc →
      Genv.find_funct ge.genv_genv vf = some fd → type_of_fundef fd = .Tfunction targs tres cc →
      DenArgs ge e L R σ args targs vs σ₁ X W → R fd vs σ₁ v σ₂ Y V →
      Den ge e L R σ .RV (.Ecall a args ty) v σ₂ (X ++ Y) (W ++ V)

/-- Arguments after conversion to the parameter types. -/
inductive DenArgs (ge : genv) (e : env) (L : Block → Option Ctypes.type) (R : Results) :
    Cells → exprlist → List Ctypes.type → List Val → Cells → List Block → List Block → Prop where
  | nil (σ) : DenArgs ge e L R σ .Enil [] [] σ [] []
  | cons {σ a el t ts v w vs σ₁ σ₂ X W Y V} : Den ge e L R σ .RV a v σ₁ X W →
      (∀ m, sem_cast v (typeof a) t m = some w) → DenArgs ge e L R σ el ts vs σ₂ Y V →
      Apart X W Y V →
      DenArgs ge e L R σ (.Econs a el) (t :: ts) (w :: vs) (merge W σ₁ σ₂) (X ++ Y) (W ++ V)
end

variable {ge : genv} {e : env} {L : Block → Option Ctypes.type} {R : Results}
  {σ σ' τ : Cells} {X W : List Block}

/-! ## Reads and writes -/

mutual
theorem Den.sub (hR : Local R) {σ σ' K a v X W} (h : Den ge e L R σ K a v σ' X W) : W ⊆ X := by
  match h with
  | .value .. | .loc .. | .slot .. | .symbol .. | .ref .. => exact List.Subset.refl _
  | .load .. => exact List.nil_subset _
  | .unop ha _ | .cast ha _ | .paren ha _ | .andFalse ha _ | .orTrue ha _ => exact ha.sub hR
  | .binop ha hb _ _ | .andTrue ha _ hb _ | .orFalse ha _ hb _ | .cond ha _ hb _
  | .comma ha _ hb =>
    have h₁ := ha.sub hR
    have h₂ := hb.sub hR
    grind
  | .assign _ _ _ ha _ | .update _ _ _ ha _ _ _ =>
    have h₁ := ha.sub hR
    grind
  | .step .. => exact List.Subset.refl _
  | .call _ _ _ _ hs hr =>
    have h₁ := hs.sub hR
    have h₂ := hR.sub hr
    grind

theorem DenArgs.sub (hR : Local R) {σ σ' el ts vs X W} (h : DenArgs ge e L R σ el ts vs σ' X W) :
    W ⊆ X := by
  match h with
  | .nil _ => exact List.Subset.refl _
  | .cons ha _ hs _ =>
    have h₁ := ha.sub hR
    have h₂ := hs.sub hR
    grind
end

mutual
/-- Cells outside W keep their contents. -/
theorem Den.frame (hR : Local R) {σ σ' K a v X W} (h : Den ge e L R σ K a v σ' X W) :
    ∀ b, b ∉ W → σ' b = σ b := by
  match h with
  | .value .. | .loc .. | .slot .. | .symbol .. | .ref .. | .load .. => exact fun _ _ => rfl
  | .unop ha _ | .cast ha _ | .paren ha _ | .andFalse ha _ | .orTrue ha _ => exact ha.frame hR
  | .binop ha hb _ _ =>
    have h₁ := ha.frame hR
    have h₂ := hb.frame hR
    intro b hb
    grind [merge]
  | .andTrue ha _ hb _ | .orFalse ha _ hb _ | .cond ha _ hb _ | .comma ha _ hb =>
    have h₁ := ha.frame hR
    have h₂ := hb.frame hR
    intro b hb
    grind
  | .assign _ _ _ ha _ | .update _ _ _ ha _ _ _ =>
    have h₁ := ha.frame hR
    intro b hb
    grind [Cells.set]
  | .step .. =>
    intro b hb
    grind [Cells.set]
  | .call _ _ _ _ hs hr =>
    have h₁ := hs.frame hR
    have h₂ := hR.frame hr
    intro b hb
    grind

theorem DenArgs.frame (hR : Local R) {σ σ' el ts vs X W} (h : DenArgs ge e L R σ el ts vs σ' X W) :
    ∀ b, b ∉ W → σ' b = σ b := by
  match h with
  | .nil _ => exact fun _ _ => rfl
  | .cons ha _ hs _ =>
    have h₁ := ha.frame hR
    have h₂ := hs.frame hR
    intro b hb
    grind [merge]
end

theorem merge_nil (σ τ : Cells) : merge [] σ τ = τ := by
  funext b
  simp [merge]

/-- A location is found without looking at cells. -/
theorem Den.place {l : expr} {b : Block} (h : Den ge e L R σ .LV l (.Vptr b POfs.zero) σ [] [])
    (τ : Cells) : Den ge e L R τ .LV l (.Vptr b POfs.zero) τ [] [] := by
  cases h with
  | loc => exact .loc _ _ _
  | slot h => exact .slot h
  | symbol h h' => exact .symbol h h'

theorem Den.lv {l : expr} {v : Val} (h : Den ge e L R σ .LV l v σ' X W) :
    ∃ b, v = .Vptr b POfs.zero ∧ σ' = σ ∧ X = [] ∧ W = [] := by
  cases h <;> exact ⟨_, rfl, rfl, rfl, rfl⟩

/-- One evaluation after the other, from other contents of irrelevant cells. -/
private theorem seq {σ σ₁ σ₂ τ : Cells} {X W Y V : List Block}
    {P : Cells → Cells → Prop} {Q : Cells → Cells → Prop}
    (ha : ∀ τ : Cells, (∀ b ∈ X, τ b = σ b) → P τ (merge W σ₁ τ))
    (hb : ∀ τ : Cells, (∀ b ∈ Y, τ b = σ₁ b) → Q τ (merge V σ₂ τ))
    (hf₁ : ∀ b, b ∉ W → σ₁ b = σ b) (hf₂ : ∀ b, b ∉ V → σ₂ b = σ₁ b)
    (ht : ∀ c ∈ X ++ Y, τ c = σ c) :
    P τ (merge W σ₁ τ) ∧ Q (merge W σ₁ τ) (merge (W ++ V) σ₂ τ) := by
  have h₂ := hb (merge W σ₁ τ) (fun b hb => by
    have := ht b (by simp [hb]); grind [merge])
  have he : merge (W ++ V) σ₂ τ = merge V σ₂ (merge W σ₁ τ) := by
    funext c; grind [merge]
  rw [he]
  exact ⟨ha τ (fun b hb => ht b (by simp [hb])), h₂⟩

mutual
/-- Only the cells X matter. -/
theorem Den.cong (hR : Local R) {σ σ' K a v X W} (h : Den ge e L R σ K a v σ' X W) :
    ∀ τ : Cells, (∀ b ∈ X, τ b = σ b) → Den ge e L R τ K a v (merge W σ' τ) X W := by
  intro τ ht
  match h with
  | .value .. => rw [merge_nil]; exact .value _ _ _
  | .loc .. => rw [merge_nil]; exact .loc _ _ _
  | .slot h => rw [merge_nil]; exact .slot h
  | .symbol h h' => rw [merge_nil]; exact .symbol h h'
  | .load hl hty hL hv =>
    rw [merge_nil]
    exact .load (hl.place _) hty hL (by rw [ht _ (.head _)]; exact hv)
  | .ref hl hty hm => rw [merge_nil]; exact .ref (hl.place _) hty hm
  | .unop ha hs => exact .unop (ha.cong hR τ ht) hs
  | .cast ha hs => exact .cast (ha.cong hR τ ht) hs
  | .paren ha hs => exact .paren (ha.cong hR τ ht) hs
  | .andFalse ha hs => exact .andFalse (ha.cong hR τ ht) hs
  | .orTrue ha hs => exact .orTrue (ha.cong hR τ ht) hs
  | .binop (σ₁ := σ₁) (σ₂ := σ₂) (W := W₁) (V := W₂) ha hb hap hs =>
    have h₁ := ha.cong hR τ (fun b hb => ht b (by simp [hb]))
    have h₂ := hb.cong hR τ (fun b hb => ht b (by simp [hb]))
    have he : merge (W₁ ++ W₂) (merge W₁ σ₁ σ₂) τ =
        merge W₁ (merge W₁ σ₁ τ) (merge W₂ σ₂ τ) := by
      funext b; grind [merge]
    rw [he]
    exact .binop h₁ h₂ hap hs
  | .andTrue ha hv hb hs =>
    obtain ⟨h₁, h₂⟩ := seq (P := fun σ τ => Den ge e L R σ .RV _ _ τ _ _)
      (Q := fun σ τ => Den ge e L R σ .RV _ _ τ _ _)
      (ha.cong hR) (hb.cong hR) (ha.frame hR) (hb.frame hR) ht
    exact .andTrue h₁ hv h₂ hs
  | .orFalse ha hv hb hs =>
    obtain ⟨h₁, h₂⟩ := seq (P := fun σ τ => Den ge e L R σ .RV _ _ τ _ _)
      (Q := fun σ τ => Den ge e L R σ .RV _ _ τ _ _)
      (ha.cong hR) (hb.cong hR) (ha.frame hR) (hb.frame hR) ht
    exact .orFalse h₁ hv h₂ hs
  | .cond ha hv hb hs =>
    obtain ⟨h₁, h₂⟩ := seq (P := fun σ τ => Den ge e L R σ .RV _ _ τ _ _)
      (Q := fun σ τ => Den ge e L R σ .RV _ _ τ _ _)
      (ha.cong hR) (hb.cong hR) (ha.frame hR) (hb.frame hR) ht
    exact .cond h₁ hv h₂ hs
  | .comma ha hv hb =>
    obtain ⟨h₁, h₂⟩ := seq (P := fun σ τ => Den ge e L R σ .RV _ _ τ _ _)
      (Q := fun σ τ => Den ge e L R σ .RV _ _ τ _ _)
      (ha.cong hR) (hb.cong hR) (ha.frame hR) (hb.frame hR) ht
    exact .comma h₁ hv h₂
  | .assign (b := b) (w := w) (σ₁ := σ₁) (W := W₁) hl hty hL ha hs =>
    have h₁ := ha.cong hR τ (fun b hb => ht b (by simp [hb]))
    have he : merge (b :: W₁) (σ₁.set b w) τ = (merge W₁ σ₁ τ).set b w := by
      funext c; grind [merge, Cells.set]
    rw [he]
    exact .assign (hl.place _) hty hL h₁ hs
  | .update (b := b) (old := old) (w := w) (σ₁ := σ₁) (W := W₁) hl hty hL ha hold hs hs' =>
    have h₁ := ha.cong hR τ (fun b hb => ht b (by simp [hb]))
    have hf := ha.frame hR
    have he : merge (b :: W₁) (σ₁.set b w) τ = (merge W₁ σ₁ τ).set b w := by
      funext c; grind [merge, Cells.set]
    rw [he]
    refine .update (hl.place _) hty hL h₁ ?_ hs hs'
    have := ht b (.head _)
    grind [merge]
  | .step (b := b) (w := w) hl hty hL hold hs hs' =>
    have he : merge [b] (σ.set b w) τ = τ.set b w := by
      funext c; grind [merge, Cells.set]
    rw [he]
    exact .step (hl.place _) hty hL (by rw [ht _ (.head _)]; exact hold) hs hs'
  | .call (σ₁ := σ₁) (X := X₁) (W := W₁) (V := V₁) ha hc hf hfd hs hr =>
    have h₁ := hs.cong hR τ (fun b hb => ht b (by simp [hb]))
    have hfr := hs.frame hR
    have hfr' := hR.frame hr
    have h₂ := hR.cong hr (merge W₁ σ₁ τ) (fun b hb => by
      have := ht b (by simp [hb]); grind [merge])
    have he : merge (W₁ ++ V₁) σ' τ = merge V₁ σ' (merge W₁ σ₁ τ) := by
      funext c; grind [merge]
    rw [he]
    refine .call ?_ hc hf hfd h₁ h₂
    have := ha.cong hR τ nofun
    rwa [merge_nil] at this

theorem DenArgs.cong (hR : Local R) {σ σ' el ts vs X W} (h : DenArgs ge e L R σ el ts vs σ' X W) :
    ∀ τ : Cells, (∀ b ∈ X, τ b = σ b) → DenArgs ge e L R τ el ts vs (merge W σ' τ) X W := by
  intro τ ht
  match h with
  | .nil _ => rw [merge_nil]; exact .nil _
  | .cons (σ₁ := σ₁) (σ₂ := σ₂) (W := W₁) (V := W₂) ha hc hs hap =>
    have h₁ := ha.cong hR τ (fun b hb => ht b (by simp [hb]))
    have h₂ := hs.cong hR τ (fun b hb => ht b (by simp [hb]))
    have he : merge (W₁ ++ W₂) (merge W₁ σ₁ σ₂) τ =
        merge W₁ (merge W₁ σ₁ τ) (merge W₂ σ₂ τ) := by
      funext b; grind [merge]
    rw [he]
    exact .cons h₁ hc h₂ hap
end

/-! ## Reduction inside an expression -/

mutual
/-- Reductions left to perform in this activation, not counting the
    bodies of the called functions. -/
def rank : expr → Nat
  | .Eval .. | .Eloc .. => 0
  | .Evalof a _ | .Eunop _ a _ | .Ecast a _ | .Eparen a _ _ => rank a + 1
  | .Ebinop _ a b _ | .Ecomma a b _ | .Eassign a b _ => rank a + rank b + 1
  | .Eseqand a b _ | .Eseqor a b _ => rank a + rank b + 2
  | .Eassignop _ a b _ _ => rank a + rank b + 3
  | .Epostincr _ a _ => rank a + 4
  | .Econdition a b c _ => rank a + rank b + rank c + 2
  | .Ecall a el _ => rank a + rankArgs el + 1
  | _ => 1

def rankArgs : exprlist → Nat
  | .Enil => 0
  | .Econs a el => rank a + rankArgs el
end

/-- `z` may replace `a`: it has the same value and the same final cells,
    from cells σ₁ that differ from σ at most where a may write. -/
structure Rest (ge : genv) (e : env) (L : Block → Option Ctypes.type) (R : Results)
    (K : kind) (a z : expr) (y : Val) (σ σ₁ τ : Cells) (Y V Y₁ V₁ : List Block) : Prop where
  same : ∀ b, b ∉ V → σ₁ b = σ b
  reads : Y₁ ⊆ Y
  writes : V₁ ⊆ V
  den : Den ge e L R σ₁ K z y τ Y₁ V₁
  type : typeof z = typeof a
  less : rank z < rank a

theorem Rest.widen {K a z y Y V Y₁ V₁ V'} (h : Rest ge e L R K a z y σ σ' τ Y V Y₁ V₁)
    (hv : V ⊆ V') : ∀ b, b ∉ V' → σ' b = σ b := fun b hb => h.same b fun hm => hb (hv hm)

theorem Apart.mono {X W Y V X' W' Y' V' : List Block} (h : Apart X W Y V) (hx : X' ⊆ X)
    (hw : W' ⊆ W) (hy : Y' ⊆ Y) (hv : V' ⊆ V) : Apart X' W' Y' V' :=
  ⟨fun b hb hm => h.1 b (hw hb) (hy hm), fun b hb hm => h.2 b (hv hb) (hx hm)⟩

theorem merge_twice (W : List Block) (σ σ₁ τ : Cells) :
    merge W (merge W σ σ₁) τ = merge W σ τ := by
  funext c
  grind [merge]

/-- After a step in the first operand, the combined effect is still the
    one of the original operands. -/
theorem merge_left (hR : Local R) {σ σ₁ σa σb : Cells} {K a z v X W Y V X₁ W₁}
    (ha : Den ge e L R σ K a v σa X W) (hb : ∀ b, b ∉ V → σb b = σ b)
    (hap : Apart X W Y V) (r : Rest ge e L R K a z v σ σ₁ σa X W X₁ W₁) :
    merge W₁ σa (merge V σb σ₁) = merge W σa σb := by
  have h₁ := r.den.frame hR
  have h₃ := r.same
  have h₄ := r.writes
  have h₆ := hap.2
  have h₇ := ha.sub hR
  funext c
  grind [merge]

theorem Apart.symm {X W Y V : List Block} (h : Apart X W Y V) : Apart Y V X W := ⟨h.2, h.1⟩

theorem Rest.nil {K a z y Y₁ V₁} (h : Rest ge e L R K a z y σ σ' τ [] [] Y₁ V₁) :
    σ' = σ ∧ Y₁ = [] ∧ V₁ = [] :=
  ⟨funext fun b => h.same b (by simp), List.eq_nil_of_subset_nil h.reads,
    List.eq_nil_of_subset_nil h.writes⟩

private theorem Rest.append {K a z y Y V Y₁ V₁} (h : Rest ge e L R K a z y σ σ' τ Y V Y₁ V₁)
    (Y' V' : List Block) : (∀ b, b ∉ V ++ V' → σ' b = σ b) ∧ Y₁ ++ Y' ⊆ Y ++ Y' ∧
      V₁ ++ V' ⊆ V ++ V' := by
  have h₁ := h.same
  have h₂ := h.reads
  have h₃ := h.writes
  refine ⟨fun b hb => h₁ b (by simp_all), ?_, ?_⟩ <;> grind

private theorem Rest.prepend {K a z y Y V Y₁ V₁} (h : Rest ge e L R K a z y σ σ' τ Y V Y₁ V₁)
    (Y' V' : List Block) : (∀ b, b ∉ V' ++ V → σ' b = σ b) ∧ Y' ++ Y₁ ⊆ Y' ++ Y ∧
      V' ++ V₁ ⊆ V' ++ V := by
  have h₁ := h.same
  have h₂ := h.reads
  have h₃ := h.writes
  refine ⟨fun b hb => h₁ b (by simp_all), ?_, ?_⟩ <;> grind

/-- Any subexpression in an evaluation position has a value and an effect.
    After a step that respects them, so has the whole expression. -/
theorem Den.context (hR : Local R) {K K' : kind} {C : expr → expr} (hc : context K K' C)
    (a : expr) : ∀ σ x σ' X W, Den ge e L R σ K' (C a) x σ' X W →
    ∃ y τ Y V, V ⊆ W ∧ Den ge e L R σ K a y τ Y V ∧
      ∀ z σ₁ Y₁ V₁, Rest ge e L R K a z y σ σ₁ τ Y V Y₁ V₁ →
        ∃ X₁ W₁, Rest ge e L R K' (C a) (C z) x σ σ₁ σ' X W X₁ W₁ := by
  induction hc using context.rec (motive_2 := fun C _ => ∀ σ ts vs σ' X W,
    DenArgs ge e L R σ (C a) ts vs σ' X W →
    ∃ y τ Y V, V ⊆ W ∧ Den ge e L R σ K a y τ Y V ∧
      ∀ z σ₁ Y₁ V₁, Rest ge e L R K a z y σ σ₁ τ Y V Y₁ V₁ →
        ∃ X₁ W₁, (∀ b, b ∉ W → σ₁ b = σ b) ∧ X₁ ⊆ X ∧ W₁ ⊆ W ∧
          DenArgs ge e L R σ₁ (C z) ts vs σ' X₁ W₁ ∧ rankArgs (C z) < rankArgs (C a))
  case ctx_top =>
    intro σ x σ' X W h
    exact ⟨x, σ', X, W, List.Subset.refl _, h, fun _ _ _ _ r => ⟨_, _, r⟩⟩
  case ctx_list_head ih σ ts vs σ' X W h =>
    cases h with
    | cons ha hcast hs hap =>
      obtain ⟨y, τ, Y, V, hV, hy, rep⟩ := ih _ _ _ _ _ ha
      refine ⟨y, τ, Y, V, List.subset_append_of_subset_left _ hV, hy, fun z σ₁ Y₁ V₁ r => ?_⟩
      obtain ⟨X₁, W₁, q⟩ := rep z σ₁ Y₁ V₁ r
      obtain ⟨h₁, h₂, h₃⟩ := q.append _ _
      refine ⟨_, _, h₁, h₂, h₃, ?_, by have := q.less; simp only [rankArgs]; omega⟩
      have hs' := hs.cong hR σ₁ fun c hc => q.same c fun hm => hap.1 c hm hc
      rw [← merge_left hR ha (hs.frame hR) hap q]
      exact .cons q.den (by rw [q.type]; exact hcast) hs'
        (hap.mono q.reads q.writes (List.Subset.refl _) (List.Subset.refl _))
  case ctx_list_tail ih σ ts vs σ' X W h =>
    cases h with
    | cons ha hcast hs hap =>
      obtain ⟨y, τ, Y, V, hV, hy, rep⟩ := ih _ _ _ _ _ _ hs
      refine ⟨y, τ, Y, V, List.subset_append_of_subset_right _ hV, hy, fun z σ₁ Y₁ V₁ r => ?_⟩
      obtain ⟨X₁, W₁, h₁, h₂, h₃, h₄, h₅⟩ := rep z σ₁ Y₁ V₁ r
      have ha' := ha.cong hR σ₁ fun c hc => h₁ c fun hm => hap.2 c hm hc
      have hm := DenArgs.cons ha' hcast h₄
        (hap.mono (List.Subset.refl _) (List.Subset.refl _) h₂ h₃)
      rw [merge_twice] at hm
      exact ⟨_, _, fun b hb => h₁ b (by simp_all), by grind, by grind, hm,
        by simp only [rankArgs]; omega⟩
  all_goals intro σ x σ' X W h
  case ctx_unop ih =>
    cases h with
    | unop ha hs =>
      obtain ⟨y, τ, Y, V, hV, hy, rep⟩ := ih _ _ _ _ _ ha
      refine ⟨y, τ, Y, V, hV, hy, fun z σ₁ Y₁ V₁ r => ?_⟩
      obtain ⟨X₁, W₁, q⟩ := rep z σ₁ Y₁ V₁ r
      exact ⟨X₁, W₁, q.same, q.reads, q.writes, .unop q.den (by rw [q.type]; exact hs), rfl, by have := q.less; simp only [rank]; omega⟩
  case ctx_cast ih =>
    cases h with
    | cast ha hs =>
      obtain ⟨y, τ, Y, V, hV, hy, rep⟩ := ih _ _ _ _ _ ha
      refine ⟨y, τ, Y, V, hV, hy, fun z σ₁ Y₁ V₁ r => ?_⟩
      obtain ⟨X₁, W₁, q⟩ := rep z σ₁ Y₁ V₁ r
      exact ⟨X₁, W₁, q.same, q.reads, q.writes, .cast q.den (by rw [q.type]; exact hs), rfl, by have := q.less; simp only [rank]; omega⟩
  case ctx_paren ih =>
    cases h with
    | paren ha hs =>
      obtain ⟨y, τ, Y, V, hV, hy, rep⟩ := ih _ _ _ _ _ ha
      refine ⟨y, τ, Y, V, hV, hy, fun z σ₁ Y₁ V₁ r => ?_⟩
      obtain ⟨X₁, W₁, q⟩ := rep z σ₁ Y₁ V₁ r
      exact ⟨X₁, W₁, q.same, q.reads, q.writes, .paren q.den (by rw [q.type]; exact hs), rfl, by have := q.less; simp only [rank]; omega⟩
  case ctx_seqand ih =>
    cases h with
    | andTrue ha hs hb hs' =>
      obtain ⟨y, τ, Y, V, hV, hy, rep⟩ := ih _ _ _ _ _ ha
      refine ⟨y, τ, Y, V, List.subset_append_of_subset_left _ hV, hy, fun z σ₁ Y₁ V₁ r => ?_⟩
      obtain ⟨X₁, W₁, q⟩ := rep z σ₁ Y₁ V₁ r
      obtain ⟨h₁, h₂, h₃⟩ := q.append _ _
      exact ⟨_, _, h₁, h₂, h₃, .andTrue q.den (by rw [q.type]; exact hs) hb hs', rfl, by have := q.less; simp only [rank]; omega⟩
    | andFalse ha hs =>
      obtain ⟨y, τ, Y, V, hV, hy, rep⟩ := ih _ _ _ _ _ ha
      refine ⟨y, τ, Y, V, hV, hy, fun z σ₁ Y₁ V₁ r => ?_⟩
      obtain ⟨X₁, W₁, q⟩ := rep z σ₁ Y₁ V₁ r
      exact ⟨X₁, W₁, q.same, q.reads, q.writes, .andFalse q.den (by rw [q.type]; exact hs), rfl, by have := q.less; simp only [rank]; omega⟩
  case ctx_seqor ih =>
    cases h with
    | orFalse ha hs hb hs' =>
      obtain ⟨y, τ, Y, V, hV, hy, rep⟩ := ih _ _ _ _ _ ha
      refine ⟨y, τ, Y, V, List.subset_append_of_subset_left _ hV, hy, fun z σ₁ Y₁ V₁ r => ?_⟩
      obtain ⟨X₁, W₁, q⟩ := rep z σ₁ Y₁ V₁ r
      obtain ⟨h₁, h₂, h₃⟩ := q.append _ _
      exact ⟨_, _, h₁, h₂, h₃, .orFalse q.den (by rw [q.type]; exact hs) hb hs', rfl, by have := q.less; simp only [rank]; omega⟩
    | orTrue ha hs =>
      obtain ⟨y, τ, Y, V, hV, hy, rep⟩ := ih _ _ _ _ _ ha
      refine ⟨y, τ, Y, V, hV, hy, fun z σ₁ Y₁ V₁ r => ?_⟩
      obtain ⟨X₁, W₁, q⟩ := rep z σ₁ Y₁ V₁ r
      exact ⟨X₁, W₁, q.same, q.reads, q.writes, .orTrue q.den (by rw [q.type]; exact hs), rfl, by have := q.less; simp only [rank]; omega⟩
  case ctx_condition ih =>
    cases h with
    | cond ha hs hb hs' =>
      obtain ⟨y, τ, Y, V, hV, hy, rep⟩ := ih _ _ _ _ _ ha
      refine ⟨y, τ, Y, V, List.subset_append_of_subset_left _ hV, hy, fun z σ₁ Y₁ V₁ r => ?_⟩
      obtain ⟨X₁, W₁, q⟩ := rep z σ₁ Y₁ V₁ r
      obtain ⟨h₁, h₂, h₃⟩ := q.append _ _
      exact ⟨_, _, h₁, h₂, h₃, .cond q.den (by rw [q.type]; exact hs) hb hs', rfl, by have := q.less; simp only [rank]; omega⟩
  case ctx_comma ih =>
    cases h with
    | comma ha hty hb =>
      obtain ⟨y, τ, Y, V, hV, hy, rep⟩ := ih _ _ _ _ _ ha
      refine ⟨y, τ, Y, V, List.subset_append_of_subset_left _ hV, hy, fun z σ₁ Y₁ V₁ r => ?_⟩
      obtain ⟨X₁, W₁, q⟩ := rep z σ₁ Y₁ V₁ r
      obtain ⟨h₁, h₂, h₃⟩ := q.append _ _
      exact ⟨_, _, h₁, h₂, h₃, .comma q.den hty hb, rfl, by have := q.less; simp only [rank]; omega⟩
  case ctx_binop_left ih =>
    cases h with
    | binop ha hb hap hs =>
      obtain ⟨y, τ, Y, V, hV, hy, rep⟩ := ih _ _ _ _ _ ha
      refine ⟨y, τ, Y, V, List.subset_append_of_subset_left _ hV, hy, fun z σ₁ Y₁ V₁ r => ?_⟩
      obtain ⟨X₁, W₁, q⟩ := rep z σ₁ Y₁ V₁ r
      obtain ⟨h₁, h₂, h₃⟩ := q.append _ _
      refine ⟨_, _, h₁, h₂, h₃, ?_, rfl, by have := q.less; simp only [rank]; omega⟩
      have hb' := hb.cong hR σ₁ fun c hc => q.same c fun hm => hap.1 c hm hc
      rw [← merge_left hR ha (hb.frame hR) hap q]
      exact .binop q.den hb' (hap.mono q.reads q.writes (List.Subset.refl _) (List.Subset.refl _))
        (by rw [q.type]; exact hs)
  case ctx_binop_right ih =>
    cases h with
    | binop ha hb hap hs =>
      obtain ⟨y, τ, Y, V, hV, hy, rep⟩ := ih _ _ _ _ _ hb
      refine ⟨y, τ, Y, V, List.subset_append_of_subset_right _ hV, hy, fun z σ₁ Y₁ V₁ r => ?_⟩
      obtain ⟨X₁, W₁, q⟩ := rep z σ₁ Y₁ V₁ r
      obtain ⟨h₁, h₂, h₃⟩ := q.prepend _ _
      refine ⟨_, _, h₁, h₂, h₃, ?_, rfl, by have := q.less; simp only [rank]; omega⟩
      have ha' := ha.cong hR σ₁ fun c hc => q.same c fun hm => hap.2 c hm hc
      have hn := Den.binop (op := ‹_›) (ty := ‹_›) ha' q.den
        (hap.mono (List.Subset.refl _) (List.Subset.refl _) q.reads q.writes)
        (by rw [q.type]; exact hs)
      rwa [merge_twice] at hn
  case ctx_rvalof ih =>
    cases h with
    | load hl hty hL hv =>
      obtain ⟨y, τ, Y, V, hV, hy, rep⟩ := ih _ _ _ _ _ hl
      refine ⟨y, τ, Y, V, hV, hy, fun z σ₁ Y₁ V₁ r => ?_⟩
      obtain ⟨X₁, W₁, q⟩ := rep z σ₁ Y₁ V₁ r
      obtain ⟨rfl, rfl, rfl⟩ := q.nil
      exact ⟨_, _, q.same, List.Subset.refl _, List.Subset.refl _,
        .load q.den (q.type.trans hty) hL hv, rfl, by have := q.less; simp only [rank]; omega⟩
    | ref hl hty hm =>
      obtain ⟨y, τ, Y, V, hV, hy, rep⟩ := ih _ _ _ _ _ hl
      refine ⟨y, τ, Y, V, hV, hy, fun z σ₁ Y₁ V₁ r => ?_⟩
      obtain ⟨X₁, W₁, q⟩ := rep z σ₁ Y₁ V₁ r
      obtain ⟨rfl, rfl, rfl⟩ := q.nil
      exact ⟨_, _, q.same, List.Subset.refl _, List.Subset.refl _,
        .ref q.den (q.type.trans hty) hm, rfl, by have := q.less; simp only [rank]; omega⟩
  case ctx_assign_left ih =>
    cases h with
    | assign hl hty hL ha hs =>
      obtain ⟨y, τ, Y, V, hV, hy, rep⟩ := ih _ _ _ _ _ hl
      refine ⟨y, τ, Y, V, by grind, hy, fun z σ₁ Y₁ V₁ r => ?_⟩
      obtain ⟨X₁, W₁, q⟩ := rep z σ₁ Y₁ V₁ r
      obtain ⟨rfl, rfl, rfl⟩ := q.nil
      exact ⟨_, _, fun _ _ => rfl, List.Subset.refl _, List.Subset.refl _,
        .assign q.den (q.type.trans hty) hL ha hs, rfl,
        by have := q.less; simp only [rank]; omega⟩
  case ctx_assign_right ih =>
    cases h with
    | assign hl hty hL ha hs =>
      obtain ⟨y, τ, Y, V, hV, hy, rep⟩ := ih _ _ _ _ _ ha
      refine ⟨y, τ, Y, V, by grind, hy, fun z σ₁ Y₁ V₁ r => ?_⟩
      obtain ⟨X₁, W₁, q⟩ := rep z σ₁ Y₁ V₁ r
      exact ⟨_, _, fun b hb => q.same b (by simp_all), List.cons_subset_cons _ q.reads,
        List.cons_subset_cons _ q.writes,
        .assign (hl.place _) hty hL q.den (by rw [q.type]; exact hs), rfl,
        by have := q.less; simp only [rank]; omega⟩
  case ctx_assignop_left ih =>
    cases h with
    | update hl hty hL ha hold hs hs' =>
      obtain ⟨y, τ, Y, V, hV, hy, rep⟩ := ih _ _ _ _ _ hl
      refine ⟨y, τ, Y, V, by grind, hy, fun z σ₁ Y₁ V₁ r => ?_⟩
      obtain ⟨X₁, W₁, q⟩ := rep z σ₁ Y₁ V₁ r
      obtain ⟨rfl, rfl, rfl⟩ := q.nil
      exact ⟨_, _, fun _ _ => rfl, List.Subset.refl _, List.Subset.refl _,
        .update q.den (q.type.trans hty) hL ha hold hs hs', rfl,
        by have := q.less; simp only [rank]; omega⟩
  case ctx_assignop_right ih =>
    cases h with
    | update hl hty hL ha hold hs hs' =>
      obtain ⟨y, τ, Y, V, hV, hy, rep⟩ := ih _ _ _ _ _ ha
      refine ⟨y, τ, Y, V, by grind, hy, fun z σ₁ Y₁ V₁ r => ?_⟩
      obtain ⟨X₁, W₁, q⟩ := rep z σ₁ Y₁ V₁ r
      exact ⟨_, _, fun b hb => q.same b (by simp_all), List.cons_subset_cons _ q.reads,
        List.cons_subset_cons _ q.writes,
        .update (hl.place _) hty hL q.den hold (by rw [q.type]; exact hs) hs', rfl,
        by have := q.less; simp only [rank]; omega⟩
  case ctx_postincr ih =>
    cases h with
    | step hl hty hL hold hs hs' =>
      obtain ⟨y, τ, Y, V, hV, hy, rep⟩ := ih _ _ _ _ _ hl
      refine ⟨y, τ, Y, V, by grind, hy, fun z σ₁ Y₁ V₁ r => ?_⟩
      obtain ⟨X₁, W₁, q⟩ := rep z σ₁ Y₁ V₁ r
      obtain ⟨rfl, rfl, rfl⟩ := q.nil
      exact ⟨_, _, fun _ _ => rfl, List.Subset.refl _, List.Subset.refl _,
        .step q.den (q.type.trans hty) hL hold hs hs', rfl,
        by have := q.less; simp only [rank]; omega⟩
  case ctx_call_left ih =>
    cases h with
    | call ha hc hf hfd hs hr =>
      obtain ⟨y, τ, Y, V, hV, hy, rep⟩ := ih _ _ _ _ _ ha
      refine ⟨y, τ, Y, V, by grind, hy, fun z σ₁ Y₁ V₁ r => ?_⟩
      obtain ⟨X₁, W₁, q⟩ := rep z σ₁ Y₁ V₁ r
      obtain ⟨rfl, rfl, rfl⟩ := q.nil
      exact ⟨_, _, fun _ _ => rfl, List.Subset.refl _, List.Subset.refl _,
        .call q.den (by rw [q.type]; exact hc) hf hfd hs hr, rfl,
        by have := q.less; simp only [rank]; omega⟩
  case ctx_call_right ih =>
    cases h with
    | call ha hc hf hfd hs hr =>
      obtain ⟨y, τ, Y, V, hV, hy, rep⟩ := ih _ _ _ _ _ _ hs
      refine ⟨y, τ, Y, V, by grind, hy, fun z σ₁ Y₁ V₁ r => ?_⟩
      obtain ⟨X₁, W₁, h₁, h₂, h₃, h₄, h₅⟩ := rep z σ₁ Y₁ V₁ r
      have ha' := ha.cong hR σ₁ nofun
      rw [merge_nil] at ha'
      exact ⟨_, _, fun b hb => h₁ b (by simp_all), by grind, by grind,
        .call ha' hc hf hfd h₄ hr, rfl, by simp only [rank]; omega⟩
  all_goals cases h

end LCC.Cfrontend.C2CProof.Scalars
