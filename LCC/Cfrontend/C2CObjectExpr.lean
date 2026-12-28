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

  A last footprint are the slots that calls update: ranges of bytes whose
  integer a function moves by an amount (`n++;` as a statement). Two
  operands without an order may update the same slot, and the cells after
  both are joined from the amounts (`Joins` in C2CObjectSlot).

  Blocks have different numbers in different orders, since calls allocate.
  The rules use the numbers of the typed semantics, and `j` maps those that
  exist already to the numbers of the running program, which occur in the
  expression a. The blocks that a pending call will create count as bytes
  that it writes.

  An operator can ask if a pointer is valid, so its value depends on the
  permissions of a block, which `free` in another operand takes away. The
  footprint L has the headers of the blocks that it asks for.
-/
import LCC.Cfrontend.C2CObjectSlot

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

/-- The effect of a call depends only on the bytes it touches, and on the
    integers in the slots that it updates only by their amounts. -/
structure Local (S : Site) : Prop where
  mark : S.mark < 0
  fact : ∀ {b t vs σ v σ' X W R T}, S.call b t vs σ v σ' X W R T → Fact σ σ' X W R
  high : ∀ {b t vs σ v σ' X W R T}, S.call b t vs σ v σ' X W R T → ∀ c, ¬ covers R c S.mark
  cong : ∀ {b t vs σ v σ' X W R T}, S.call b t vs σ v σ' X W R T → ∀ τ : Cells, Near σ τ X R →
    ∃ τ', S.call b t vs τ v τ' X W R T ∧ Carried σ σ' τ τ' X W R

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
    Cells → Mode → expr → Val → Cells → Foot → Foot → Slots → Trace → Prop where
  | value {σ v v' ty} : Val.inject j v v' → Den S j σ .RV (.Eval v' ty) v σ no no idle []
  | loc {σ b b' o f ty} : j b = some (b', 0) →
      Den S j σ (.LV f) (.Eloc b' o f ty) (.Vptr b o) σ no no idle []
  | name {σ id ty b} : S.find id ty b →
      Den S j σ (.LV .Full) (.Evar id ty) (.Vptr b POfs.zero) σ no no idle []
  | deref {σ a ty b o σ' X W R T} : Den S j σ .RV a (.Vptr b o) σ' X W R T →
      Den S j σ (.LV .Full) (.Ederef a ty) (.Vptr b o) σ' X W R T
  | struct {σ a f ty b o σ' X W R id at' co d g T} : Den S j σ .RV a (.Vptr b o) σ' X W R T →
      typeof a = .Tstruct id at' → PTree.get id S.env = some co →
      field_offset S.env f co.co_members = .ok (d, g) →
      Den S j σ (.LV g) (.Efield a f ty) (.Vptr b (POfs.add o (POfs.repr d))) σ' X W R T
  | union {σ a f ty b o σ' X W R id at' co d g T} : Den S j σ .RV a (.Vptr b o) σ' X W R T →
      typeof a = .Tunion id at' → PTree.get id S.env = some co →
      union_field_offset S.env f co.co_members = .ok (d, g) →
      Den S j σ (.LV g) (.Efield a f ty) (.Vptr b (POfs.add o (POfs.repr d))) σ' X W R T
  | fetch {σ l ty b o f v σ' X W R Y T} : Den S j σ (.LV f) l (.Vptr b o) σ' X W R T → typeof l = ty →
      Fetch ty σ' b o f v Y → Den S j σ .RV (.Evalof l ty) v σ' (join X Y) W R T
  | addrof {σ l ty b o σ' X W R T} : Den S j σ (.LV .Full) l (.Vptr b o) σ' X W R T →
      Den S j σ .RV (.Eaddrof l ty) (.Vptr b o) σ' X W R T
  | sizeof {σ t ty} : Den S j σ .RV (.Esizeof t ty) (Vptrofs (POfs.repr (sizeof S.env t))) σ no no idle []
  | alignof {σ t ty} :
      Den S j σ .RV (.Ealignof t ty) (Vptrofs (POfs.repr (alignof S.env t))) σ no no idle []
  | unop {σ op a ty v w σ' X W R T L} : Den S j σ .RV a v σ' X W R T → Unary σ' L op v (typeof a) w →
      Den S j σ .RV (.Eunop op a ty) w σ' (join X L) W R T
  | binop {σ op a b ty v w u σ₁ σ₂ σ₃ X W R Y V Q T U L} : Den S j σ .RV a v σ₁ X W R T →
      Den S j σ .RV b w σ₂ Y V Q U → Apart X W R Y V Q T U → Joins σ σ₁ σ₂ σ₃ W R Q →
      Binary σ₃ L S.env op v (typeof a) w (typeof b) u →
      Den S j σ .RV (.Ebinop op a b ty) u σ₃ (join (join X Y) L) (join W V) (also R Q) (T ++ U)
  | cast {σ a ty v w σ' X W R T L} : Den S j σ .RV a v σ' X W R T → Casts σ' L v (typeof a) ty w →
      Den S j σ .RV (.Ecast a ty) w σ' (join X L) W R T
  | paren {σ a ty ty' v w σ' X W R T L} : Den S j σ .RV a v σ' X W R T → Casts σ' L v (typeof a) ty w →
      Den S j σ .RV (.Eparen a ty ty') w σ' (join X L) W R T
  | andTrue {σ a b ty v w u σ₁ σ₂ X W R Y V Q T U L} : Den S j σ .RV a v σ₁ X W R T →
      Truth σ₁ L v (typeof a) true → Den S j σ₁ .RV b w σ₂ Y V Q U → Split S W V →
      Casts σ₂ L w (typeof b) type_bool u →
      Den S j σ .RV (.Eseqand a b ty) u σ₂ (join (join X Y) L) (join W V) (also R Q) (T ++ U)
  | andFalse {σ a b ty v σ₁ X W R T L} : Den S j σ .RV a v σ₁ X W R T → Truth σ₁ L v (typeof a) false →
      Den S j σ .RV (.Eseqand a b ty) (.Vint I32.zero) σ₁ (join X L) W R T
  | orTrue {σ a b ty v σ₁ X W R T L} : Den S j σ .RV a v σ₁ X W R T → Truth σ₁ L v (typeof a) true →
      Den S j σ .RV (.Eseqor a b ty) (.Vint I32.one) σ₁ (join X L) W R T
  | orFalse {σ a b ty v w u σ₁ σ₂ X W R Y V Q T U L} : Den S j σ .RV a v σ₁ X W R T →
      Truth σ₁ L v (typeof a) false → Den S j σ₁ .RV b w σ₂ Y V Q U → Split S W V →
      Casts σ₂ L w (typeof b) type_bool u →
      Den S j σ .RV (.Eseqor a b ty) u σ₂ (join (join X Y) L) (join W V) (also R Q) (T ++ U)
  | cond {σ a b c ty v flag w u σ₁ σ₂ X W R Y V Q T U L} : Den S j σ .RV a v σ₁ X W R T →
      Truth σ₁ L v (typeof a) flag →
      Den S j σ₁ .RV (if flag then b else c) w σ₂ Y V Q U → Split S W V →
      Casts σ₂ L w (typeof (if flag then b else c)) ty u →
      Den S j σ .RV (.Econdition a b c ty) u σ₂ (join (join X Y) L) (join W V) (also R Q) (T ++ U)
  | comma {σ a b ty v w σ₁ σ₂ X W R Y V Q T U} : Den S j σ .RV a v σ₁ X W R T → typeof b = ty →
      Den S j σ₁ .RV b w σ₂ Y V Q U → Split S W V →
      Den S j σ .RV (.Ecomma a b ty) w σ₂ (join X Y) (join W V) (also R Q) (T ++ U)
  | assign {σ l a ty b o f v w w' σ₁ σ₂ σ₃ σ₄ X W R Y V Q Z U T T₂ L} :
      Den S j σ (.LV f) l (.Vptr b o) σ₁ X W R T →
      typeof l = ty → Den S j σ .RV a v σ₂ Y V Q T₂ → Apart X W R Y V Q T T₂ →
      Joins σ σ₁ σ₂ σ₃ W R Q → Casts σ₃ L v (typeof a) ty w →
      Store S.env ty σ₃ b o f w w' σ₄ Z U →
      Den S j σ .RV (.Eassign l a ty) w' σ₄ (join (join (join X Y) Z) L) (join (join W V) U) (also R Q)
        (T ++ T₂)
  | update {σ op l a res ty b o f v old u w w' σ₁ σ₂ σ₃ σ₄ X W R Y V Q P Z U T T₂ L} :
      Den S j σ (.LV f) l (.Vptr b o) σ₁ X W R T → typeof l = ty → Den S j σ .RV a v σ₂ Y V Q T₂ →
      Apart X W R Y V Q T T₂ → Joins σ σ₁ σ₂ σ₃ W R Q → Fetch ty σ₃ b o f old P →
      Binary σ₃ L S.env op old ty v (typeof a) u →
      Casts σ₃ L u res ty w →
      Store S.env ty σ₃ b o f w w' σ₄ Z U →
      Den S j σ .RV (.Eassignop op l a res ty) w' σ₄ (join (join (join X Y) (join P Z)) L)
        (join (join W V) U) (also R Q) (T ++ T₂)
  | step {σ d l ty b o f old u w w' σ₁ σ₂ X W R P Z U T L} : Den S j σ (.LV f) l (.Vptr b o) σ₁ X W R T →
      typeof l = ty → Fetch ty σ₁ b o f old P →
      Binary σ₁ L S.env (match d with | .Incr => .Oadd | .Decr => .Osub)
        old ty (.Vint I32.one) type_int32s u →
      Casts σ₁ L u (incrdecr_type ty) ty w →
      Store S.env ty σ₁ b o f w w' σ₂ Z U →
      Den S j σ .RV (.Epostincr d l ty) old σ₂ (join (join X (join P Z)) L) (join W U) R T
  | call {σ a args ty b targs tres cc vs v σ₁ σ₂ σ₃ σ₄ X W R Y V Q Z U P T T₂ T₃} :
      Den S j σ .RV a (.Vptr b POfs.zero) σ₁ X W R T →
      classify_fun (typeof a) = .fun_case_f targs tres cc →
      DenArgs S j σ args targs vs σ₂ Y V Q T₂ → Apart X W R Y V Q T T₂ →
      Joins σ σ₁ σ₂ σ₃ W R Q →
      S.call b (.Tfunction targs tres cc) vs σ₃ v σ₄ Z U P T₃ → Split S (join W V) U →
      Den S j σ .RV (.Ecall a args ty) v σ₄ (join (join X Y) Z) (join (join W V) U)
        (also (also R Q) P) (T ++ T₂ ++ T₃)

/-- Arguments after conversion to the parameter types. -/
inductive DenArgs (S : Site) (j : Val.Meminj) :
    Cells → exprlist → List Ctypes.type → List Val → Cells → Foot → Foot → Slots → Trace → Prop where
  | nil {σ} : DenArgs S j σ .Enil [] [] σ no no idle []
  | cons {σ a el t ts v w vs σ₁ σ₂ σ₃ X W R Y V Q T U L} : Den S j σ .RV a v σ₁ X W R T →
      Casts σ₃ L v (typeof a) t w → DenArgs S j σ el ts vs σ₂ Y V Q U →
      Apart X W R Y V Q T U → Joins σ σ₁ σ₂ σ₃ W R Q →
      DenArgs S j σ (.Econs a el) (t :: ts) (w :: vs) σ₃ (join (join X Y) L) (join W V) (also R Q) (T ++ U)
end

variable {S : Site} {j j₁ : Val.Meminj} {σ σ' σ₁ τ : Cells} {X W Y V X₁ W₁ Y₁ V₁ : Foot} {R Q : Slots}

/-! ## Reads and writes -/

theorem merge_no (σ τ : Cells) : merge no σ τ = τ := by
  funext b o; simp [merge]

mutual
/-- What is written is touched or in a slot, nothing else changes, and a
    slot that is only updated is moved. -/
theorem Den.facts (hS : Local S) {σ σ' K a v X W R T} (h : Den S j σ K a v σ' X W R T) :
    Fact σ σ' X W R := by
  match h with
  | .value _ | .loc _ | .name _ | .sizeof | .alignof => exact Fact.still _
  | .deref ha | .struct ha _ _ _ | .union ha _ _ _ | .addrof ha => exact ha.facts hS
  | .fetch ha _ _ | .unop ha _ | .cast ha _ | .paren ha _ | .andFalse ha _ | .orTrue ha _ =>
    exact (ha.facts hS).look _
  | .binop ha hb hap hj _ => exact ((ha.facts hS).both (hb.facts hS) hap hj).look _
  | .andTrue ha _ hb _ _ | .orFalse ha _ hb _ _ | .cond ha _ hb _ _ =>
    exact ((ha.facts hS).seq (hb.facts hS)).look _
  | .comma ha _ hb _ => exact (ha.facts hS).seq (hb.facts hS)
  | .assign ha _ hb hap hj _ hs =>
    exact (((ha.facts hS).both (hb.facts hS) hap hj).access hs.sub hs.frame).look _
  | .update ha _ hb hap hj _ _ _ hs =>
    exact (((ha.facts hS).both (hb.facts hS) hap hj).access (fun b o h => .inr (hs.sub b o h)) hs.frame).look _
  | .step ha _ _ _ _ hs =>
    exact ((ha.facts hS).access (fun b o h => .inr (hs.sub b o h)) hs.frame).look _
  | .call ha _ hs hap hj hr _ => exact ((ha.facts hS).both (hs.facts hS) hap hj).seq (hS.fact hr)

theorem DenArgs.facts (hS : Local S) {σ σ' el ts vs X W R T} (h : DenArgs S j σ el ts vs σ' X W R T) :
    Fact σ σ' X W R := by
  match h with
  | .nil => exact Fact.still _
  | .cons ha _ hs hap hj => exact ((ha.facts hS).both (hs.facts hS) hap hj).look _
end

mutual
/-- No slot has a byte at the mark. -/
theorem Den.high (hS : Local S) {σ σ' K a v X W R T} (h : Den S j σ K a v σ' X W R T) :
    ∀ c, ¬ covers R c S.mark := by
  have none : ∀ c, ¬ covers idle c S.mark := fun _ ⟨_, h, _⟩ => h
  have both : ∀ {R Q : Slots}, (∀ c, ¬ covers R c S.mark) → (∀ c, ¬ covers Q c S.mark) →
      ∀ c, ¬ covers (also R Q) c S.mark :=
    fun h₁ h₂ c ⟨r, hr, hx⟩ => hr.elim (fun hr => h₁ c ⟨r, hr, hx⟩) fun hr => h₂ c ⟨r, hr, hx⟩
  match h with
  | .value _ | .loc _ | .name _ | .sizeof | .alignof => exact none
  | .deref ha | .struct ha _ _ _ | .union ha _ _ _ | .addrof ha | .fetch ha _ _ | .unop ha _ | .cast ha _
  | .paren ha _ | .andFalse ha _ | .orTrue ha _ | .step ha _ _ _ _ _ => exact ha.high hS
  | .binop ha hb _ _ _ | .andTrue ha _ hb _ _ | .orFalse ha _ hb _ _ | .cond ha _ hb _ _ | .comma ha _ hb _
  | .assign ha _ hb _ _ _ _ | .update ha _ hb _ _ _ _ _ _ => exact both (ha.high hS) (hb.high hS)
  | .call ha _ hs _ _ hr _ => exact both (both (ha.high hS) (hs.high hS)) (hS.high hr)

theorem DenArgs.high (hS : Local S) {σ σ' el ts vs X W R T} (h : DenArgs S j σ el ts vs σ' X W R T) :
    ∀ c, ¬ covers R c S.mark := by
  match h with
  | .nil => exact fun _ ⟨_, h, _⟩ => h
  | .cons ha _ hs _ _ =>
    exact fun c ⟨r, hr, hx⟩ => hr.elim (fun hr => ha.high hS c ⟨r, hr, hx⟩) fun hr => hs.high hS c ⟨r, hr, hx⟩
end

mutual
/-- More blocks exist. -/
theorem Den.mono (hj : inject_incr j j₁) {σ σ' K a v X W R T} (h : Den S j σ K a v σ' X W R T) :
    Den S j₁ σ K a v σ' X W R T := by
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
  | .binop ha hb h₁ h₂ h₃ => exact .binop (ha.mono hj) (hb.mono hj) h₁ h₂ h₃
  | .andTrue ha h₁ hb h₂ h₃ => exact .andTrue (ha.mono hj) h₁ (hb.mono hj) h₂ h₃
  | .orFalse ha h₁ hb h₂ h₃ => exact .orFalse (ha.mono hj) h₁ (hb.mono hj) h₂ h₃
  | .cond ha h₁ hb h₂ h₃ => exact .cond (ha.mono hj) h₁ (hb.mono hj) h₂ h₃
  | .comma ha h₁ hb h₂ => exact .comma (ha.mono hj) h₁ (hb.mono hj) h₂
  | .assign ha h₁ hb h₂ h₃ h₄ h₅ => exact .assign (ha.mono hj) h₁ (hb.mono hj) h₂ h₃ h₄ h₅
  | .update ha h₁ hb h₂ h₃ h₄ h₅ h₆ h₇ =>
    exact .update (ha.mono hj) h₁ (hb.mono hj) h₂ h₃ h₄ h₅ h₆ h₇
  | .step ha h₁ h₂ h₃ h₄ h₅ => exact .step (ha.mono hj) h₁ h₂ h₃ h₄ h₅
  | .call ha h₁ hs h₂ h₃ h₄ h₅ => exact .call (ha.mono hj) h₁ (hs.mono hj) h₂ h₃ h₄ h₅

theorem DenArgs.mono (hj : inject_incr j j₁) {σ σ' el ts vs X W R T}
    (h : DenArgs S j σ el ts vs σ' X W R T) : DenArgs S j₁ σ el ts vs σ' X W R T := by
  match h with
  | .nil => exact .nil
  | .cons ha h₁ hs h₂ h₃ => exact .cons (ha.mono hj) h₁ (hs.mono hj) h₂ h₃
end

/-! ## Change of irrelevant cells -/

/-- A description that holds in all cells that are near: they agree on
    what it touches, and the integers in the slots are moved. -/
def Moves (P : Cells → Cells → Prop) (σ σ' : Cells) (X W : Foot) (R : Slots) : Prop :=
  ∀ τ : Cells, Near σ τ X R → ∃ τ', P τ τ' ∧ Carried σ σ' τ τ' X W R

theorem merge_congr {σ' ρ : Cells} (h : ∀ b o, W b o → ρ b o = σ' b o) (τ : Cells) :
    merge W ρ τ = merge W σ' τ := by
  funext b o; grind [merge]

/-- The cells after a computation that wrote `W`, if it started elsewhere. -/
theorem merge_like {σ σ' τ : Cells} {L : Foot} (hf : ∀ b o, ¬ W b o → σ' b o = σ b o)
    (ht : ∀ b o, L b o → τ b o = σ b o) : ∀ b o, L b o → merge W σ' τ b o = σ' b o := by
  intro b o h; have := hf b o; have := ht b o h; grind [merge]

theorem merge_join {σ' ρ : Cells} (h : ∀ b o, ¬ W b o → σ' b o = ρ b o) (V : Foot) (τ : Cells) :
    merge W σ' (merge V ρ τ) = merge (join V W) σ' τ := by
  funext b o; grind [merge]

private theorem inl₂ {X Y : Foot} : ∀ b o, X b o → join X Y b o := fun _ _ => .inl
private theorem inr₂ {X Y : Foot} : ∀ b o, Y b o → join X Y b o := fun _ _ => .inr
private theorem inl₁ {R Q : Slots} : ∀ r, R r → also R Q r := fun _ => .inl
private theorem inr₁ {R Q : Slots} : ∀ r, Q r → also R Q r := fun _ => .inr
private theorem id₁ {R : Slots} : ∀ r, R r → R r := fun _ h => h

mutual
/-- Only the bytes X and the amounts in the slots matter. -/
theorem Den.cong (hS : Local S) {σ σ' K a v X W R T} (h : Den S j σ K a v σ' X W R T) :
    Moves (fun σ σ' => Den S j σ K a v σ' X W R T) σ σ' X W R := by
  intro τ hn
  match h with
  | .value h => exact ⟨τ, .value h, Carried.still _ _ _⟩
  | .loc h => exact ⟨τ, .loc h, Carried.still _ _ _⟩
  | .name h => exact ⟨τ, .name h, Carried.still _ _ _⟩
  | .sizeof => exact ⟨τ, .sizeof, Carried.still _ _ _⟩
  | .alignof => exact ⟨τ, .alignof, Carried.still _ _ _⟩
  | .deref ha => obtain ⟨τ', h', C⟩ := ha.cong hS τ hn; exact ⟨τ', .deref h', C⟩
  | .struct ha h₁ h₂ h₃ => obtain ⟨τ', h', C⟩ := ha.cong hS τ hn; exact ⟨τ', .struct h' h₁ h₂ h₃, C⟩
  | .union ha h₁ h₂ h₃ => obtain ⟨τ', h', C⟩ := ha.cong hS τ hn; exact ⟨τ', .union h' h₁ h₂ h₃, C⟩
  | .addrof ha => obtain ⟨τ', h', C⟩ := ha.cong hS τ hn; exact ⟨τ', .addrof h', C⟩
  | .unop ha h₁ =>
    obtain ⟨τ', h', C⟩ := ha.cong hS τ (hn.mono inl₂ id₁)
    have on := C.on (ha.facts hS) hn inl₂ id₁
    exact ⟨τ', .unop h' (h₁.cong fun b o h => on b o (.inr h)), C.look _⟩
  | .cast ha h₁ =>
    obtain ⟨τ', h', C⟩ := ha.cong hS τ (hn.mono inl₂ id₁)
    have on := C.on (ha.facts hS) hn inl₂ id₁
    exact ⟨τ', .cast h' (h₁.cong fun b o h => on b o (.inr h)), C.look _⟩
  | .paren ha h₁ =>
    obtain ⟨τ', h', C⟩ := ha.cong hS τ (hn.mono inl₂ id₁)
    have on := C.on (ha.facts hS) hn inl₂ id₁
    exact ⟨τ', .paren h' (h₁.cong fun b o h => on b o (.inr h)), C.look _⟩
  | .andFalse ha h₁ =>
    obtain ⟨τ', h', C⟩ := ha.cong hS τ (hn.mono inl₂ id₁)
    have on := C.on (ha.facts hS) hn inl₂ id₁
    exact ⟨τ', .andFalse h' (h₁.cong fun b o h => on b o (.inr h)), C.look _⟩
  | .orTrue ha h₁ =>
    obtain ⟨τ', h', C⟩ := ha.cong hS τ (hn.mono inl₂ id₁)
    have on := C.on (ha.facts hS) hn inl₂ id₁
    exact ⟨τ', .orTrue h' (h₁.cong fun b o h => on b o (.inr h)), C.look _⟩
  | .fetch ha h₁ h₂ =>
    obtain ⟨τ', h', C⟩ := ha.cong hS τ (hn.mono inl₂ id₁)
    have on := C.on (ha.facts hS) hn inl₂ id₁
    exact ⟨τ', .fetch h' h₁ (h₂.cong fun b o h => on b o (.inr h)), C.look _⟩
  | .binop ha hb hap hj hs =>
    have n := hn.mono inl₂ id₁
    obtain ⟨τ₁, h₁, C₁⟩ := ha.cong hS τ (n.mono inl₂ inl₁)
    obtain ⟨τ₂, h₂, C₂⟩ := hb.cong hS τ (n.mono inr₂ inr₁)
    obtain ⟨τ₃, hk, C₃⟩ := C₁.both (ha.facts hS) C₂ (hb.facts hS) hap hj n
    have on := C₃.on ((ha.facts hS).both (hb.facts hS) hap hj) hn inl₂ id₁
    exact ⟨τ₃, .binop h₁ h₂ hap hk (hs.cong fun b o h => on b o (.inr h)), C₃.look _⟩
  | .andTrue ha hv hb hd hs =>
    have n := hn.mono inl₂ id₁
    obtain ⟨τ₁, h₁, C₁⟩ := ha.cong hS τ (n.mono inl₂ inl₁)
    have n₁ := C₁.near (ha.facts hS) hn (fun b o h => .inl (.inl h)) inl₁
    obtain ⟨τ₂, h₂, C₂⟩ := hb.cong hS τ₁ (n₁.mono (fun b o h => .inl (.inr h)) inr₁)
    have C := C₁.seq (ha.facts hS) C₂ (hb.facts hS) n
    have on := C.on ((ha.facts hS).seq (hb.facts hS)) hn inl₂ id₁
    exact ⟨τ₂, .andTrue h₁ (hv.cong fun b o h => n₁.same b o (.inr h)) h₂ hd
      (hs.cong fun b o h => on b o (.inr h)), C.look _⟩
  | .orFalse ha hv hb hd hs =>
    have n := hn.mono inl₂ id₁
    obtain ⟨τ₁, h₁, C₁⟩ := ha.cong hS τ (n.mono inl₂ inl₁)
    have n₁ := C₁.near (ha.facts hS) hn (fun b o h => .inl (.inl h)) inl₁
    obtain ⟨τ₂, h₂, C₂⟩ := hb.cong hS τ₁ (n₁.mono (fun b o h => .inl (.inr h)) inr₁)
    have C := C₁.seq (ha.facts hS) C₂ (hb.facts hS) n
    have on := C.on ((ha.facts hS).seq (hb.facts hS)) hn inl₂ id₁
    exact ⟨τ₂, .orFalse h₁ (hv.cong fun b o h => n₁.same b o (.inr h)) h₂ hd
      (hs.cong fun b o h => on b o (.inr h)), C.look _⟩
  | .cond ha hv hb hd hs =>
    have n := hn.mono inl₂ id₁
    obtain ⟨τ₁, h₁, C₁⟩ := ha.cong hS τ (n.mono inl₂ inl₁)
    have n₁ := C₁.near (ha.facts hS) hn (fun b o h => .inl (.inl h)) inl₁
    obtain ⟨τ₂, h₂, C₂⟩ := hb.cong hS τ₁ (n₁.mono (fun b o h => .inl (.inr h)) inr₁)
    have C := C₁.seq (ha.facts hS) C₂ (hb.facts hS) n
    have on := C.on ((ha.facts hS).seq (hb.facts hS)) hn inl₂ id₁
    exact ⟨τ₂, .cond h₁ (hv.cong fun b o h => n₁.same b o (.inr h)) h₂ hd
      (hs.cong fun b o h => on b o (.inr h)), C.look _⟩
  | .comma ha hv hb hd =>
    obtain ⟨τ₁, h₁, C₁⟩ := ha.cong hS τ (hn.mono inl₂ inl₁)
    have n₁ := C₁.near (ha.facts hS) hn inl₂ inl₁
    obtain ⟨τ₂, h₂, C₂⟩ := hb.cong hS τ₁ (n₁.mono inr₂ inr₁)
    exact ⟨τ₂, .comma h₁ hv h₂ hd, C₁.seq (ha.facts hS) C₂ (hb.facts hS) hn⟩
  | .assign (w := w') ha hty hb hap hj hc hs =>
    have n := hn.mono (fun b o h => .inl (.inl h)) id₁
    obtain ⟨τ₁, h₁, C₁⟩ := ha.cong hS τ (n.mono inl₂ inl₁)
    obtain ⟨τ₂, h₂, C₂⟩ := hb.cong hS τ (n.mono inr₂ inr₁)
    obtain ⟨τ₃, hk, C₃⟩ := C₁.both (ha.facts hS) C₂ (hb.facts hS) hap hj n
    have F₃ := (ha.facts hS).both (hb.facts hS) hap hj
    have on := C₃.on F₃ hn (fun b o h => .inl (.inl h)) id₁
    exact ⟨_, .assign (w := w') h₁ hty h₂ hap hk (hc.cong fun b o h => on b o (.inr h))
      (hs.cong fun b o h => on b o (.inl (.inr h))),
      (C₃.access F₃ hs.sub hs.frame (hn.mono inl₂ id₁)).look _⟩
  | .update (w := w') (u := u') (old := old') ha hty hb hap hj hf hbin hc hs =>
    have n := hn.mono (fun b o h => .inl (.inl h)) id₁
    obtain ⟨τ₁, h₁, C₁⟩ := ha.cong hS τ (n.mono inl₂ inl₁)
    obtain ⟨τ₂, h₂, C₂⟩ := hb.cong hS τ (n.mono inr₂ inr₁)
    obtain ⟨τ₃, hk, C₃⟩ := C₁.both (ha.facts hS) C₂ (hb.facts hS) hap hj n
    have F₃ := (ha.facts hS).both (hb.facts hS) hap hj
    have on := C₃.on F₃ hn (fun b o h => .inl (.inl h)) id₁
    exact ⟨_, .update (w := w') (u := u') (old := old') h₁ hty h₂ hap hk
      (hf.cong fun b o h => on b o (.inl (.inr (.inl h))))
      (hbin.cong fun b o h => on b o (.inr h)) (hc.cong fun b o h => on b o (.inr h))
      (hs.cong fun b o h => on b o (.inl (.inr (.inr h)))),
      (C₃.access F₃ (fun b o h => .inr (hs.sub b o h)) hs.frame (hn.mono inl₂ id₁)).look _⟩
  | .step (w' := w') ha hty hf hbin hc hs =>
    obtain ⟨τ₁, h₁, C₁⟩ := ha.cong hS τ (hn.mono (fun b o h => .inl (.inl h)) id₁)
    have F₁ := ha.facts hS
    have on := C₁.on F₁ hn (fun b o h => .inl (.inl h)) id₁
    exact ⟨_, .step (w' := w') h₁ hty (hf.cong fun b o h => on b o (.inl (.inr (.inl h))))
      (hbin.cong fun b o h => on b o (.inr h)) (hc.cong fun b o h => on b o (.inr h))
      (hs.cong fun b o h => on b o (.inl (.inr (.inr h)))),
      (C₁.access F₁ (fun b o h => .inr (hs.sub b o h)) hs.frame (hn.mono inl₂ id₁)).look _⟩
  | .call ha hc hs hap hj hr hd =>
    have n := hn.mono inl₂ inl₁
    obtain ⟨τ₁, h₁, C₁⟩ := ha.cong hS τ (n.mono inl₂ inl₁)
    obtain ⟨τ₂, h₂, C₂⟩ := hs.cong hS τ (n.mono inr₂ inr₁)
    obtain ⟨τ₃, hk, C₃⟩ := C₁.both (ha.facts hS) C₂ (hs.facts hS) hap hj n
    have F₃ := (ha.facts hS).both (hs.facts hS) hap hj
    have n₃ := C₃.near F₃ hn inl₂ inl₁
    obtain ⟨τ₄, hr', C₄⟩ := hS.cong hr τ₃ (n₃.mono inr₂ inr₁)
    exact ⟨τ₄, .call h₁ hc h₂ hap hk hr' hd, C₃.seq F₃ C₄ (hS.fact hr) hn⟩

theorem DenArgs.cong (hS : Local S) {σ σ' el ts vs X W R T} (h : DenArgs S j σ el ts vs σ' X W R T) :
    Moves (fun σ σ' => DenArgs S j σ el ts vs σ' X W R T) σ σ' X W R := by
  intro τ hn
  match h with
  | .nil => exact ⟨τ, .nil, Carried.still _ _ _⟩
  | .cons ha hc hs hap hj =>
    have n := hn.mono inl₂ id₁
    obtain ⟨τ₁, h₁, C₁⟩ := ha.cong hS τ (n.mono inl₂ inl₁)
    obtain ⟨τ₂, h₂, C₂⟩ := hs.cong hS τ (n.mono inr₂ inr₁)
    obtain ⟨τ₃, hk, C₃⟩ := C₁.both (ha.facts hS) C₂ (hs.facts hS) hap hj n
    have on := C₃.on ((ha.facts hS).both (hs.facts hS) hap hj) hn inl₂ id₁
    exact ⟨τ₃, .cons h₁ (hc.cong fun b o h => on b o (.inr h)) h₂ hap hk, C₃.look _⟩
end

end LCC.Cfrontend.C2CProof.Objects
