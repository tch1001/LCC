/-
  Expressions with side effects on arbitrary objects, pointers and calls,
  under every evaluation order of Csem.

  Den S j σ K a v σ' X W says that a, evaluated in the cells σ, denotes v
  and leaves the cells σ'. It touches only bytes in X and modifies only
  those in W. Operands whose order C leaves open are both described from
  the same cells, and neither may modify a byte of the other. So the rules
  mention no order, and a reduction anywhere in the expression respects
  them (Den.context). A further index is the list of events that the calls
  of a emit. At most one of two such operands may emit events.

  Blocks have different numbers in different orders, since calls allocate.
  The rules use the numbers of the typed semantics, and `j` maps those that
  exist already to the numbers of the running program, which occur in the
  expression a. The blocks that a pending call will create count as bytes
  that it writes.

  An operator can ask if a pointer is valid, so its value depends on the
  permissions of a block, which `free` in another operand takes away. The
  footprint L has the headers of the blocks that it asks for.
-/
import LCC.Cfrontend.C2CObjectCells

namespace LCC.Cfrontend.C2CProof.Objects
open Csem Ctypes Csyntax Cop

open Cparser.CSemantics.Objects (margin)
open Mem (Renaming)

/-- In the memory `m`, whose blocks have the numbers given by `j`, pointers to
    the blocks in `L` are valid if they are so in the cells. -/
structure Knows (j : Val.Meminj) (σ : Cells) (L : Foot) (m : Mem) : Prop where
  ren : Renaming j
  perm : ∀ {b b' o k p}, L b (-margin) → j b = some (b', 0) →
    Mem.perm_order' ((σ b (-margin)).all o k) p → Mem.perm m b' o k p

/-- A conversion of `v` gives `w` in all memories that these cells allow. -/
def Casts (σ : Cells) (L : Foot) (v : Val) (s t : Ctypes.type) (w : Val) : Prop :=
  ∀ {j m v'}, Knows j σ L m → Val.inject j v v' → ∃ w', sem_cast v' s t m = some w' ∧ Val.inject j w w'

def Truth (σ : Cells) (L : Foot) (v : Val) (t : Ctypes.type) (c : Bool) : Prop :=
  ∀ {j m v'}, Knows j σ L m → Val.inject j v v' → bool_val v' t m = some c

def Unary (σ : Cells) (L : Foot) (op : unary_operation) (v : Val) (t : Ctypes.type) (w : Val) : Prop :=
  ∀ {j m v'}, Knows j σ L m → Val.inject j v v' →
    ∃ w', sem_unary_operation op v' t m = some w' ∧ Val.inject j w w'

def Binary (σ : Cells) (L : Foot) (ce : composite_env) (op : binary_operation) (v : Val) (s : Ctypes.type)
    (w : Val) (t : Ctypes.type) (u : Val) : Prop :=
  ∀ {j m v' w'}, Knows j σ L m → Val.inject j v v' → Val.inject j w w' →
    ∃ u', sem_binary_operation ce op v' s w' t m = some u' ∧ Val.inject j u u'

section
variable {σ τ : Cells} {L : Foot} (ht : ∀ b o, L b o → τ b o = σ b o)
include ht

theorem Knows.cong {j : Val.Meminj} {m : Mem} (h : Knows j τ L m) : Knows j σ L m :=
  ⟨h.ren, fun hL hj hp => h.perm hL hj (by rwa [ht _ _ hL])⟩

theorem Casts.cong {v w : Val} {s t : Ctypes.type} (h : Casts σ L v s t w) : Casts τ L v s t w :=
  fun k hv => h (k.cong ht) hv

theorem Truth.cong {v : Val} {t : Ctypes.type} {c : Bool} (h : Truth σ L v t c) : Truth τ L v t c :=
  fun k hv => h (k.cong ht) hv

theorem Unary.cong {op : unary_operation} {v w : Val} {t : Ctypes.type} (h : Unary σ L op v t w) :
    Unary τ L op v t w := fun k hv => h (k.cong ht) hv

theorem Binary.cong {ce : composite_env} {op : binary_operation} {v w u : Val} {s t : Ctypes.type}
    (h : Binary σ L ce op v s w t u) : Binary τ L ce op v s w t u := fun k hv hw => h (k.cong ht) hv hw

end

/-- The effect of a call depends only on the bytes it touches. -/
structure Local (S : Site) : Prop where
  mark : S.mark < 0
  sub : ∀ {b t vs σ v σ' X W T}, S.call b t vs σ v σ' X W T → ∀ c i, W c i → X c i
  frame : ∀ {b t vs σ v σ' X W T}, S.call b t vs σ v σ' X W T → ∀ c i, ¬ W c i → σ' c i = σ c i
  cong : ∀ {b t vs σ v σ' X W T}, S.call b t vs σ v σ' X W T → ∀ τ : Cells,
    (∀ c i, X c i → τ c i = σ c i) → S.call b t vs τ v (merge W σ' τ) X W T

/-- Two evaluations, one after the other, create different blocks. -/
def Split (S : Site) (W V : Foot) : Prop := ∀ b, W b S.mark → ¬ V b S.mark

/-- An expression in a value position, or in a place position with the
    bit-field that it denotes at its address. -/
inductive Mode where
  | RV
  | LV (f : bitfield)

@[reducible] def Mode.kind : Mode → kind
  | .RV => .RV
  | .LV _ => .LV

mutual
inductive Den (S : Site) (j : Val.Meminj) :
    Cells → Mode → expr → Val → Cells → Foot → Foot → Trace → Prop where
  | value {σ v v' ty} : Val.inject j v v' → Den S j σ .RV (.Eval v' ty) v σ no no []
  | loc {σ b b' o f ty} : j b = some (b', 0) →
      Den S j σ (.LV f) (.Eloc b' o f ty) (.Vptr b o) σ no no []
  | name {σ id ty b} : S.find id ty b →
      Den S j σ (.LV .Full) (.Evar id ty) (.Vptr b POfs.zero) σ no no []
  | deref {σ a ty b o σ' X W T} : Den S j σ .RV a (.Vptr b o) σ' X W T →
      Den S j σ (.LV .Full) (.Ederef a ty) (.Vptr b o) σ' X W T
  | struct {σ a f ty b o σ' X W id at' co d g T} : Den S j σ .RV a (.Vptr b o) σ' X W T →
      typeof a = .Tstruct id at' → PTree.get id S.env = some co →
      field_offset S.env f co.co_members = .ok (d, g) →
      Den S j σ (.LV g) (.Efield a f ty) (.Vptr b (POfs.add o (POfs.repr d))) σ' X W T
  | union {σ a f ty b o σ' X W id at' co d g T} : Den S j σ .RV a (.Vptr b o) σ' X W T →
      typeof a = .Tunion id at' → PTree.get id S.env = some co →
      union_field_offset S.env f co.co_members = .ok (d, g) →
      Den S j σ (.LV g) (.Efield a f ty) (.Vptr b (POfs.add o (POfs.repr d))) σ' X W T
  | fetch {σ l ty b o f v σ' X W Y T} : Den S j σ (.LV f) l (.Vptr b o) σ' X W T → typeof l = ty →
      Fetch ty σ' b o f v Y → Den S j σ .RV (.Evalof l ty) v σ' (join X Y) W T
  | addrof {σ l ty b o σ' X W T} : Den S j σ (.LV .Full) l (.Vptr b o) σ' X W T →
      Den S j σ .RV (.Eaddrof l ty) (.Vptr b o) σ' X W T
  | sizeof {σ t ty} : Den S j σ .RV (.Esizeof t ty) (Vptrofs (POfs.repr (sizeof S.env t))) σ no no []
  | alignof {σ t ty} : Den S j σ .RV (.Ealignof t ty) (Vptrofs (POfs.repr (alignof S.env t))) σ no no []
  | unop {σ op a ty v w σ' X W T L} : Den S j σ .RV a v σ' X W T → Unary σ' L op v (typeof a) w →
      Den S j σ .RV (.Eunop op a ty) w σ' (join X L) W T
  | binop {σ op a b ty v w u σ₁ σ₂ X W Y V T U L} : Den S j σ .RV a v σ₁ X W T →
      Den S j σ .RV b w σ₂ Y V U → Apart X W Y V T U →
      Binary (merge W σ₁ σ₂) L S.env op v (typeof a) w (typeof b) u →
      Den S j σ .RV (.Ebinop op a b ty) u (merge W σ₁ σ₂) (join (join X Y) L) (join W V) (T ++ U)
  | cast {σ a ty v w σ' X W T L} : Den S j σ .RV a v σ' X W T → Casts σ' L v (typeof a) ty w →
      Den S j σ .RV (.Ecast a ty) w σ' (join X L) W T
  | paren {σ a ty ty' v w σ' X W T L} : Den S j σ .RV a v σ' X W T → Casts σ' L v (typeof a) ty w →
      Den S j σ .RV (.Eparen a ty ty') w σ' (join X L) W T
  | andTrue {σ a b ty v w u σ₁ σ₂ X W Y V T U L} : Den S j σ .RV a v σ₁ X W T →
      Truth σ₁ L v (typeof a) true → Den S j σ₁ .RV b w σ₂ Y V U → Split S W V →
      Casts σ₂ L w (typeof b) type_bool u →
      Den S j σ .RV (.Eseqand a b ty) u σ₂ (join (join X Y) L) (join W V) (T ++ U)
  | andFalse {σ a b ty v σ₁ X W T L} : Den S j σ .RV a v σ₁ X W T → Truth σ₁ L v (typeof a) false →
      Den S j σ .RV (.Eseqand a b ty) (.Vint I32.zero) σ₁ (join X L) W T
  | orTrue {σ a b ty v σ₁ X W T L} : Den S j σ .RV a v σ₁ X W T → Truth σ₁ L v (typeof a) true →
      Den S j σ .RV (.Eseqor a b ty) (.Vint I32.one) σ₁ (join X L) W T
  | orFalse {σ a b ty v w u σ₁ σ₂ X W Y V T U L} : Den S j σ .RV a v σ₁ X W T →
      Truth σ₁ L v (typeof a) false → Den S j σ₁ .RV b w σ₂ Y V U → Split S W V →
      Casts σ₂ L w (typeof b) type_bool u →
      Den S j σ .RV (.Eseqor a b ty) u σ₂ (join (join X Y) L) (join W V) (T ++ U)
  | cond {σ a b c ty v flag w u σ₁ σ₂ X W Y V T U L} : Den S j σ .RV a v σ₁ X W T →
      Truth σ₁ L v (typeof a) flag →
      Den S j σ₁ .RV (if flag then b else c) w σ₂ Y V U → Split S W V →
      Casts σ₂ L w (typeof (if flag then b else c)) ty u →
      Den S j σ .RV (.Econdition a b c ty) u σ₂ (join (join X Y) L) (join W V) (T ++ U)
  | comma {σ a b ty v w σ₁ σ₂ X W Y V T U} : Den S j σ .RV a v σ₁ X W T → typeof b = ty →
      Den S j σ₁ .RV b w σ₂ Y V U → Split S W V →
      Den S j σ .RV (.Ecomma a b ty) w σ₂ (join X Y) (join W V) (T ++ U)
  | assign {σ l a ty b o f v w w' σ₁ σ₂ σ₃ X W Y V Z U T T₂ L} : Den S j σ (.LV f) l (.Vptr b o) σ₁ X W T →
      typeof l = ty → Den S j σ .RV a v σ₂ Y V T₂ → Apart X W Y V T T₂ →
      Casts (merge W σ₁ σ₂) L v (typeof a) ty w →
      Store S.env ty (merge W σ₁ σ₂) b o f w w' σ₃ Z U →
      Den S j σ .RV (.Eassign l a ty) w' σ₃ (join (join (join X Y) Z) L) (join (join W V) U) (T ++ T₂)
  | update {σ op l a res ty b o f v old u w w' σ₁ σ₂ σ₃ X W Y V R Z U T T₂ L} :
      Den S j σ (.LV f) l (.Vptr b o) σ₁ X W T → typeof l = ty → Den S j σ .RV a v σ₂ Y V T₂ →
      Apart X W Y V T T₂ → Fetch ty (merge W σ₁ σ₂) b o f old R →
      Binary (merge W σ₁ σ₂) L S.env op old ty v (typeof a) u →
      Casts (merge W σ₁ σ₂) L u res ty w →
      Store S.env ty (merge W σ₁ σ₂) b o f w w' σ₃ Z U →
      Den S j σ .RV (.Eassignop op l a res ty) w' σ₃ (join (join (join X Y) (join R Z)) L)
        (join (join W V) U) (T ++ T₂)
  | step {σ d l ty b o f old u w w' σ₁ σ₂ X W R Z U T L} : Den S j σ (.LV f) l (.Vptr b o) σ₁ X W T →
      typeof l = ty → Fetch ty σ₁ b o f old R →
      Binary σ₁ L S.env (match d with | .Incr => .Oadd | .Decr => .Osub)
        old ty (.Vint I32.one) type_int32s u →
      Casts σ₁ L u (incrdecr_type ty) ty w →
      Store S.env ty σ₁ b o f w w' σ₂ Z U →
      Den S j σ .RV (.Epostincr d l ty) old σ₂ (join (join X (join R Z)) L) (join W U) T
  | call {σ a args ty b targs tres cc vs v σ₁ σ₂ σ₃ X W Y V Z U T T₂ T₃} :
      Den S j σ .RV a (.Vptr b POfs.zero) σ₁ X W T →
      classify_fun (typeof a) = .fun_case_f targs tres cc →
      DenArgs S j σ args targs vs σ₂ Y V T₂ → Apart X W Y V T T₂ →
      S.call b (.Tfunction targs tres cc) vs (merge W σ₁ σ₂) v σ₃ Z U T₃ → Split S (join W V) U →
      Den S j σ .RV (.Ecall a args ty) v σ₃ (join (join X Y) Z) (join (join W V) U)
        (T ++ T₂ ++ T₃)

/-- Arguments after conversion to the parameter types. -/
inductive DenArgs (S : Site) (j : Val.Meminj) :
    Cells → exprlist → List Ctypes.type → List Val → Cells → Foot → Foot → Trace → Prop where
  | nil {σ} : DenArgs S j σ .Enil [] [] σ no no []
  | cons {σ a el t ts v w vs σ₁ σ₂ X W Y V T U L} : Den S j σ .RV a v σ₁ X W T →
      Casts (merge W σ₁ σ₂) L v (typeof a) t w → DenArgs S j σ el ts vs σ₂ Y V U →
      Apart X W Y V T U →
      DenArgs S j σ (.Econs a el) (t :: ts) (w :: vs) (merge W σ₁ σ₂) (join (join X Y) L) (join W V) (T ++ U)
end

variable {S : Site} {j j₁ : Val.Meminj} {σ σ' σ₁ τ : Cells} {X W Y V X₁ W₁ Y₁ V₁ Q : Foot}

/-! ## Reads and writes -/

theorem merge_no (σ τ : Cells) : merge no σ τ = τ := by
  funext b o; simp [merge]

mutual
/-- What is written is touched, and nothing else changes. -/
theorem Den.facts (hS : Local S) {σ σ' K a v X W T} (h : Den S j σ K a v σ' X W T) :
    (∀ b o, W b o → X b o) ∧ ∀ b o, ¬ W b o → σ' b o = σ b o := by
  match h with
  | .value _ | .loc _ | .name _ | .sizeof | .alignof =>
    exact ⟨fun _ _ h => h, fun _ _ _ => rfl⟩
  | .deref ha | .struct ha _ _ _ | .union ha _ _ _ | .addrof ha => exact ha.facts hS
  | .fetch ha _ _ | .unop ha _ | .cast ha _ | .paren ha _ | .andFalse ha _ | .orTrue ha _ =>
    have h₁ := ha.facts hS
    exact ⟨fun b o h => .inl (h₁.1 b o h), h₁.2⟩
  | .binop ha hb _ _ =>
    have h₁ := ha.facts hS
    have h₂ := hb.facts hS
    exact ⟨by grind, by intro b o; grind [merge]⟩
  | .andTrue ha _ hb _ _ | .orFalse ha _ hb _ _ | .cond ha _ hb _ _ | .comma ha _ hb _ =>
    have h₁ := ha.facts hS
    have h₂ := hb.facts hS
    exact ⟨by grind, by grind⟩
  | .assign ha _ hb _ _ hs | .update ha _ hb _ _ _ _ hs =>
    have h₁ := ha.facts hS
    have h₂ := hb.facts hS
    have h₃ := hs.sub
    have h₄ := hs.frame
    exact ⟨by grind, by intro b o; grind [merge]⟩
  | .step ha _ _ _ _ hs =>
    have h₁ := ha.facts hS
    have h₃ := hs.sub
    have h₄ := hs.frame
    exact ⟨by grind, by grind⟩
  | .call ha _ hs _ hr _ =>
    have h₁ := ha.facts hS
    have h₂ := hs.facts hS
    have h₃ := hS.sub hr
    have h₄ := hS.frame hr
    exact ⟨by grind, by intro b o; grind [merge]⟩

theorem DenArgs.facts (hS : Local S) {σ σ' el ts vs X W T} (h : DenArgs S j σ el ts vs σ' X W T) :
    (∀ b o, W b o → X b o) ∧ ∀ b o, ¬ W b o → σ' b o = σ b o := by
  match h with
  | .nil => exact ⟨fun _ _ h => h, fun _ _ _ => rfl⟩
  | .cons ha _ hs _ =>
    have h₁ := ha.facts hS
    have h₂ := hs.facts hS
    exact ⟨by grind, by intro b o; grind [merge]⟩
end

mutual
/-- More blocks exist. -/
theorem Den.mono (hj : inject_incr j j₁) {σ σ' K a v X W T} (h : Den S j σ K a v σ' X W T) :
    Den S j₁ σ K a v σ' X W T := by
  match h with
  | .value h => exact .value (val_inject_incr _ _ _ _ hj h)
  | .loc h => exact .loc (hj _ _ _ h)
  | .name h => exact .name h
  | .sizeof => exact .sizeof
  | .alignof => exact .alignof
  | .deref ha => exact .deref (ha.mono hj)
  | .struct ha h₁ h₂ h₃ => exact .struct (ha.mono hj) h₁ h₂ h₃
  | .union ha h₁ h₂ h₃ => exact .union (ha.mono hj) h₁ h₂ h₃
  | .addrof ha => exact .addrof (ha.mono hj)
  | .unop ha h₁ => exact .unop (ha.mono hj) h₁
  | .cast ha h₁ => exact .cast (ha.mono hj) h₁
  | .paren ha h₁ => exact .paren (ha.mono hj) h₁
  | .andFalse ha h₁ => exact .andFalse (ha.mono hj) h₁
  | .orTrue ha h₁ => exact .orTrue (ha.mono hj) h₁
  | .fetch ha h₁ h₂ => exact .fetch (ha.mono hj) h₁ h₂
  | .binop ha hb h₁ h₂ => exact .binop (ha.mono hj) (hb.mono hj) h₁ h₂
  | .andTrue ha h₁ hb h₂ h₃ => exact .andTrue (ha.mono hj) h₁ (hb.mono hj) h₂ h₃
  | .orFalse ha h₁ hb h₂ h₃ => exact .orFalse (ha.mono hj) h₁ (hb.mono hj) h₂ h₃
  | .cond ha h₁ hb h₂ h₃ => exact .cond (ha.mono hj) h₁ (hb.mono hj) h₂ h₃
  | .comma ha h₁ hb h₂ => exact .comma (ha.mono hj) h₁ (hb.mono hj) h₂
  | .assign ha h₁ hb h₂ h₃ h₄ => exact .assign (ha.mono hj) h₁ (hb.mono hj) h₂ h₃ h₄
  | .update ha h₁ hb h₂ h₃ h₄ h₅ h₆ =>
    exact .update (ha.mono hj) h₁ (hb.mono hj) h₂ h₃ h₄ h₅ h₆
  | .step ha h₁ h₂ h₃ h₄ h₅ => exact .step (ha.mono hj) h₁ h₂ h₃ h₄ h₅
  | .call ha h₁ hs h₂ h₃ h₄ => exact .call (ha.mono hj) h₁ (hs.mono hj) h₂ h₃ h₄

theorem DenArgs.mono (hj : inject_incr j j₁) {σ σ' el ts vs X W T}
    (h : DenArgs S j σ el ts vs σ' X W T) : DenArgs S j₁ σ el ts vs σ' X W T := by
  match h with
  | .nil => exact .nil
  | .cons ha h₁ hs h₂ => exact .cons (ha.mono hj) h₁ (hs.mono hj) h₂
end

/-! ## Change of irrelevant cells -/

/-- A description that holds in all cells that agree on what it touches. -/
def Moves (P : Cells → Cells → Prop) (σ σ' : Cells) (X W : Foot) : Prop :=
  ∀ τ : Cells, (∀ b o, X b o → τ b o = σ b o) → P τ (merge W σ' τ)

theorem merge_congr {σ' ρ : Cells} (h : ∀ b o, W b o → ρ b o = σ' b o) (τ : Cells) :
    merge W ρ τ = merge W σ' τ := by
  funext b o; grind [merge]

/-- One evaluation after the other. -/
private theorem seq {σ σ₁ σ₂ τ : Cells} {P Q : Cells → Cells → Prop}
    (ha : Moves P σ σ₁ X W) (hb : Moves Q σ₁ σ₂ Y V)
    (hf₁ : ∀ b o, ¬ W b o → σ₁ b o = σ b o) (hf₂ : ∀ b o, ¬ V b o → σ₂ b o = σ₁ b o)
    (ht : ∀ b o, join X Y b o → τ b o = σ b o) :
    P τ (merge W σ₁ τ) ∧ Q (merge W σ₁ τ) (merge (join W V) σ₂ τ) := by
  have h₂ := hb (merge W σ₁ τ) (fun b o hb => by
    have := ht b o (.inr hb); grind [merge])
  have he : merge (join W V) σ₂ τ = merge V σ₂ (merge W σ₁ τ) := by
    funext b o; grind [merge]
  rw [he]
  exact ⟨ha τ (fun b o hb => ht b o (.inl hb)), h₂⟩

/-- Two evaluations from the same cells. -/
private theorem both {σ σ₁ σ₂ τ : Cells} {P Q : Cells → Cells → Prop}
    (ha : Moves P σ σ₁ X W) (hb : Moves Q σ σ₂ Y V) (ht : ∀ b o, join X Y b o → τ b o = σ b o) :
    P τ (merge W σ₁ τ) ∧ Q τ (merge V σ₂ τ) ∧
      merge (join W V) (merge W σ₁ σ₂) τ = merge W (merge W σ₁ τ) (merge V σ₂ τ) :=
  ⟨ha τ fun b o h => ht b o (.inl h), hb τ fun b o h => ht b o (.inr h), by
    funext b o; grind [merge]⟩

/-- The cells after a computation that wrote `W`, if it started elsewhere. -/
theorem merge_like {σ σ' τ : Cells} {L : Foot} (hf : ∀ b o, ¬ W b o → σ' b o = σ b o)
    (ht : ∀ b o, L b o → τ b o = σ b o) : ∀ b o, L b o → merge W σ' τ b o = σ' b o := by
  intro b o h; have := hf b o; have := ht b o h; grind [merge]

theorem merge_join {σ' ρ : Cells} (h : ∀ b o, ¬ W b o → σ' b o = ρ b o) (V : Foot) (τ : Cells) :
    merge W σ' (merge V ρ τ) = merge (join V W) σ' τ := by
  funext b o; grind [merge]

mutual
/-- Only the bytes X matter. -/
theorem Den.cong (hS : Local S) {σ σ' K a v X W T} (h : Den S j σ K a v σ' X W T) :
    Moves (fun σ σ' => Den S j σ K a v σ' X W T) σ σ' X W := by
  intro τ ht
  match h with
  | .value h => rw [merge_no]; exact .value h
  | .loc h => rw [merge_no]; exact .loc h
  | .name h => rw [merge_no]; exact .name h
  | .sizeof => rw [merge_no]; exact .sizeof
  | .alignof => rw [merge_no]; exact .alignof
  | .deref ha => exact .deref (ha.cong hS τ ht)
  | .struct ha h₁ h₂ h₃ => exact .struct (ha.cong hS τ ht) h₁ h₂ h₃
  | .union ha h₁ h₂ h₃ => exact .union (ha.cong hS τ ht) h₁ h₂ h₃
  | .addrof ha => exact .addrof (ha.cong hS τ ht)
  | .unop ha h₁ =>
    exact .unop (ha.cong hS τ fun b o h => ht b o (.inl h)) (h₁.cong (merge_like (ha.facts hS).2 fun b o h => ht b o (.inr h)))
  | .cast ha h₁ =>
    exact .cast (ha.cong hS τ fun b o h => ht b o (.inl h)) (h₁.cong (merge_like (ha.facts hS).2 fun b o h => ht b o (.inr h)))
  | .paren ha h₁ =>
    exact .paren (ha.cong hS τ fun b o h => ht b o (.inl h)) (h₁.cong (merge_like (ha.facts hS).2 fun b o h => ht b o (.inr h)))
  | .andFalse ha h₁ =>
    exact .andFalse (ha.cong hS τ fun b o h => ht b o (.inl h)) (h₁.cong (merge_like (ha.facts hS).2 fun b o h => ht b o (.inr h)))
  | .orTrue ha h₁ =>
    exact .orTrue (ha.cong hS τ fun b o h => ht b o (.inl h)) (h₁.cong (merge_like (ha.facts hS).2 fun b o h => ht b o (.inr h)))
  | .fetch ha h₁ h₂ =>
    refine .fetch (ha.cong hS τ fun b o h => ht b o (.inl h)) h₁ (h₂.cong fun b o h => ?_)
    have := ht b o (.inr h)
    have := (ha.facts hS).2 b o
    grind [merge]
  | .binop ha hb hap hs =>
    have f := (Den.binop (ty := type_bool) ha hb hap hs).facts hS
    obtain ⟨h₁, h₂, he⟩ := both (ha.cong hS) (hb.cong hS) fun b o h => ht b o (.inl h)
    rw [he]
    refine .binop h₁ h₂ hap ?_
    rw [← he]
    exact hs.cong (merge_like f.2 fun b o h => ht b o (.inr h))
  | .andTrue ha hv hb hd hs =>
    have f := (Den.andTrue (ty := type_bool) ha hv hb hd hs).facts hS
    obtain ⟨h₁, h₂⟩ := seq (ha.cong hS) (hb.cong hS) (ha.facts hS).2 (hb.facts hS).2 fun b o h => ht b o (.inl h)
    exact .andTrue h₁ (hv.cong (merge_like (ha.facts hS).2 fun b o h => ht b o (.inr h))) h₂ hd
      (hs.cong (merge_like f.2 fun b o h => ht b o (.inr h)))
  | .orFalse ha hv hb hd hs =>
    have f := (Den.orFalse (ty := type_bool) ha hv hb hd hs).facts hS
    obtain ⟨h₁, h₂⟩ := seq (ha.cong hS) (hb.cong hS) (ha.facts hS).2 (hb.facts hS).2 fun b o h => ht b o (.inl h)
    exact .orFalse h₁ (hv.cong (merge_like (ha.facts hS).2 fun b o h => ht b o (.inr h))) h₂ hd
      (hs.cong (merge_like f.2 fun b o h => ht b o (.inr h)))
  | .cond (b := b') (c := c') ha hv hb hd hs =>
    have f := (Den.cond (b := b') (c := c') ha hv hb hd hs).facts hS
    obtain ⟨h₁, h₂⟩ := seq (ha.cong hS) (hb.cong hS) (ha.facts hS).2 (hb.facts hS).2 fun b o h => ht b o (.inl h)
    exact .cond h₁ (hv.cong (merge_like (ha.facts hS).2 fun b o h => ht b o (.inr h))) h₂ hd
      (hs.cong (merge_like f.2 fun b o h => ht b o (.inr h)))
  | .comma ha hv hb hd =>
    obtain ⟨h₁, h₂⟩ := seq (ha.cong hS) (hb.cong hS) (ha.facts hS).2 (hb.facts hS).2 ht
    exact .comma h₁ hv h₂ hd
  | .assign (σ₁ := σ₁) (σ₂ := σ₂) (W := W') (V := V') (w := w') ha h₁ hb hap h₂ hs =>
    have f := (Den.assign ha h₁ hb hap h₂ hs).facts hS
    have fa := ha.facts hS
    have fb := hb.facts hS
    obtain ⟨k₁, k₂, he⟩ := both (ha.cong hS) (hb.cong hS) fun b o h => ht b o (.inl (.inl h))
    have k₃ := hs.cong (τ := merge (join W' V') (merge W' σ₁ σ₂) τ) fun b o h => by
      have := ht b o (.inl (.inr h)); grind [merge]
    have hm : ∀ b o, _ := hs.frame
    refine .assign (w := w') k₁ h₁ k₂ hap ?_ ?_ <;> rw [← he]
    · exact h₂.cong fun b o h => by have := ht b o (.inr h); grind [merge]
    · rw [merge_join hs.frame] at k₃; exact k₃
  | .update (σ₁ := σ₁) (σ₂ := σ₂) (W := W') (V := V') (w := w') (u := u') (old := old') ha h₁ hb hap h₂ h₃ h₄ hs =>
    have fa := ha.facts hS
    have fb := hb.facts hS
    obtain ⟨k₁, k₂, he⟩ := both (ha.cong hS) (hb.cong hS) fun b o h => ht b o (.inl (.inl h))
    have k₃ := hs.cong (τ := merge (join W' V') (merge W' σ₁ σ₂) τ) fun b o h => by
      have := ht b o (.inl (.inr (.inr h))); grind [merge]
    have hm : ∀ b o, _ := hs.frame
    refine .update (w := w') (u := u') (old := old') k₁ h₁ k₂ hap ?_ ?_ ?_ ?_ <;> rw [← he]
    · exact h₂.cong fun b o h => by have := ht b o (.inl (.inr (.inl h))); grind [merge]
    · exact h₃.cong fun b o h => by have := ht b o (.inr h); grind [merge]
    · exact h₄.cong fun b o h => by have := ht b o (.inr h); grind [merge]
    · rw [merge_join hs.frame] at k₃; exact k₃
  | .step (σ₁ := σ₁) (W := W') (w' := w') ha h₁ h₂ h₃ h₄ hs =>
    have fa := ha.facts hS
    have hm : ∀ b o, _ := hs.frame
    have k₃ := hs.cong (τ := merge W' σ₁ τ) fun b o h => by
      have := ht b o (.inl (.inr (.inr h))); grind [merge]
    refine .step (w' := w') (ha.cong hS τ fun b o h => ht b o (.inl (.inl h))) h₁ (h₂.cong fun b o h => ?_)
      (h₃.cong fun b o h => ?_) (h₄.cong fun b o h => ?_) ?_
    · have := ht b o (.inl (.inr (.inl h))); grind [merge]
    · have := ht b o (.inr h); grind [merge]
    · have := ht b o (.inr h); grind [merge]
    · rw [merge_join hs.frame] at k₃; exact k₃
  | .call (σ₁ := σ₁) (σ₂ := σ₂) (W := W') (V := V') ha hc hs hap hr hd =>
    have fa := ha.facts hS
    have fb := hs.facts hS
    obtain ⟨k₁, k₂, he⟩ := both (ha.cong hS) (hs.cong hS) fun b o h => ht b o (.inl h)
    have k₃ := hS.cong hr (merge (join W' V') (merge W' σ₁ σ₂) τ) fun b o h => by
      have := ht b o (.inr h); grind [merge]
    have hm := hS.frame hr
    refine .call k₁ hc k₂ hap ?_ hd
    rw [← he]
    rw [merge_join (hS.frame hr)] at k₃; exact k₃

theorem DenArgs.cong (hS : Local S) {σ σ' el ts vs X W T} (h : DenArgs S j σ el ts vs σ' X W T) :
    Moves (fun σ σ' => DenArgs S j σ el ts vs σ' X W T) σ σ' X W := by
  intro τ ht
  match h with
  | .nil => rw [merge_no]; exact .nil
  | .cons ha hc hs hap =>
    have f := (DenArgs.cons ha hc hs hap).facts hS
    obtain ⟨h₁, h₂, he⟩ := both (ha.cong hS) (hs.cong hS) fun b o h => ht b o (.inl h)
    rw [he]
    refine .cons h₁ ?_ h₂ hap
    rw [← he]
    exact hc.cong (merge_like f.2 fun b o h => ht b o (.inr h))
end

end LCC.Cfrontend.C2CProof.Objects
