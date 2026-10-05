/-
  LCC — Lean C Compiler
  Port of CompCert `lib/Lattice.v` — constructions of semi-lattices, the
  order-theoretic backbone of the dataflow-analysis framework (Kildall).

  Coq rendering vs. Lean rendering:
  - The module types `SEMILATTICE` / `SEMILATTICE_WITH_TOP` become the
    typeclasses `SemiLattice` / `SemiLatticeWithTop` (carrier, `eq`, `beq`,
    `ge`, `bot`, `lub`, and the axioms as fields).
  - The functors become instances (`LBoolean`, `LFlat`, `LProd`, `LOption`,
    `LPMap1`, `LPMap`); auxiliary operations (`get`, `set`, `gsspec`, …)
    live in namespaces named after the Coq module.

  Note: `LProd` is not in Lattice.v (CompCert has no product functor); it is
  the standard componentwise product, added here because backend clients
  pair lattices (task requirement).
-/
import LCC.Lib.Maps
import LCC.Lib.FSetAVLplus

namespace LCC

/-! ## Signatures of semi-lattices (`Lattice.SEMILATTICE`,
    `Lattice.SEMILATTICE_WITH_TOP`) -/

/-- `Lattice.SEMILATTICE`: a type equipped with an equivalence relation
    `eq`, a sound boolean equivalence test `beq`, a preorder `ge`, a
    smallest element `bot`, and an upper-bound operation `lub`.
    As in CompCert, `lub` is *not* required to be the least upper bound. -/
class SemiLattice (α : Type u) where
  eq : α → α → Prop
  eq_refl : ∀ x, eq x x
  eq_sym : ∀ x y, eq x y → eq y x
  eq_trans : ∀ x y z, eq x y → eq y z → eq x z
  beq : α → α → Bool
  beq_correct : ∀ x y, beq x y = true → eq x y
  ge : α → α → Prop
  ge_refl : ∀ x y, eq x y → ge x y
  ge_trans : ∀ x y z, ge x y → ge y z → ge x z
  bot : α
  ge_bot : ∀ x, ge x bot
  lub : α → α → α
  ge_lub_left : ∀ x y, ge (lub x y) x
  ge_lub_right : ∀ x y, ge (lub x y) y

/-- `Lattice.SEMILATTICE_WITH_TOP`: a semi-lattice with a greatest
    element `top`. -/
class SemiLatticeWithTop (α : Type u) extends SemiLattice α where
  top : α
  ge_top : ∀ x, ge top x

/-! ## Semi-lattice over finite sets (`Lattice.LFSet`) -/

namespace LFSet

variable {A : Type u} [OrderedType A]

/-- Carrier of `Lattice.LFSet`. -/
abbrev t (A : Type u) [OrderedType A] := FSetAVLplus.t A

/-- `LFSet.eq`: extensional set equality. -/
def eq (x y : t A) : Prop := FSetAVLplus.Equal x y

/-- `LFSet.eq_refl`. -/
theorem eq_refl (x : t A) : eq x x := FSetAVLplus.eq_refl x

/-- `LFSet.eq_sym`. -/
theorem eq_sym (x y : t A) (h : eq x y) : eq y x := FSetAVLplus.eq_sym h

/-- `LFSet.eq_trans`. -/
theorem eq_trans (x y z : t A) (hxy : eq x y) (hyz : eq y z) : eq x z :=
  FSetAVLplus.eq_trans hxy hyz

/-- `LFSet.beq`. -/
def beq (x y : t A) : Bool := FSetAVLplus.equal x y

/-- `LFSet.beq_correct`. -/
theorem beq_correct (x y : t A) (h : beq x y = true) : eq x y :=
  FSetAVLplus.equal_2 h

/-- `LFSet.ge`: reverse inclusion. -/
def ge (x y : t A) : Prop := FSetAVLplus.Subset y x

/-- `LFSet.ge_refl`. -/
theorem ge_refl (x y : t A) (h : eq x y) : ge x y := by
  intro a ha
  exact (h a).mpr ha

/-- `LFSet.ge_trans`. -/
theorem ge_trans (x y z : t A) (hxy : ge x y) (hyz : ge y z) : ge x z := by
  intro a ha
  exact hxy (hyz ha)

/-- `LFSet.bot`. -/
def bot : t A := FSetAVLplus.empty

/-- `LFSet.ge_bot`. -/
theorem ge_bot (x : t A) : ge x (bot : t A) := by
  intro a ha
  exact (FSetAVLplus.empty_1 ha).elim

/-- `LFSet.lub`: set union. -/
def lub (x y : t A) : t A := FSetAVLplus.union x y

/-- `LFSet.ge_lub_left`. -/
theorem ge_lub_left (x y : t A) : ge (lub x y) x := by
  intro a ha
  exact FSetAVLplus.union_2 ha

/-- `LFSet.ge_lub_right`. -/
theorem ge_lub_right (x y : t A) : ge (lub x y) y := by
  intro a ha
  exact FSetAVLplus.union_3 ha

/-- `Lattice.LFSet`: finite sets ordered by inclusion, with union as lub. -/
instance instSemiLattice : SemiLattice (t A) where
  eq := eq
  eq_refl := eq_refl
  eq_sym := eq_sym
  eq_trans := eq_trans
  beq := beq
  beq_correct := beq_correct
  ge := ge
  ge_refl := ge_refl
  ge_trans := ge_trans
  bot := bot
  ge_bot := ge_bot
  lub := lub
  ge_lub_left := ge_lub_left
  ge_lub_right := ge_lub_right

end LFSet

/-! ## Boolean semi-lattice (`Lattice.LBoolean`) -/

/-- `Lattice.LBoolean`: the two-point semi-lattice `false < true`. -/
instance LBoolean : SemiLatticeWithTop Bool where
  eq x y := x = y
  eq_refl _ := rfl
  eq_sym _ _ h := h.symm
  eq_trans _ _ _ h1 h2 := h1.trans h2
  beq x y := x == y
  beq_correct _ _ h := by simpa using h
  ge x y := x = y ∨ x = true
  ge_refl _ _ h := Or.inl h
  ge_trans x y z h1 h2 := by
    rcases h1 with rfl | rfl
    · exact h2
    · exact Or.inr rfl
  bot := false
  ge_bot x := by
    cases x
    · exact Or.inl rfl
    · exact Or.inr rfl
  lub x y := x || y
  ge_lub_left x y := by cases x <;> cases y <;> simp
  ge_lub_right x y := by cases x <;> cases y <;> simp
  top := true
  ge_top _ := Or.inr rfl

/-! ## Flat semi-lattice (`Lattice.LFlat`) -/

/-- Carrier of `Lattice.LFlat` (Coq `LFlat.t'`): a type with decidable
    equality complemented with a bottom and a top element, in the flat
    ordering `Bot < Inj x < Top`. -/
inductive LFlat (α : Type u) : Type u where
  | Bot : LFlat α
  | Inj : α → LFlat α
  | Top : LFlat α
  deriving Repr, DecidableEq

namespace LFlat

variable {α : Type u} [DecidableEq α]

/-- `LFlat.beq`. -/
def beq : LFlat α → LFlat α → Bool
  | .Bot, .Bot => true
  | .Inj u, .Inj v => decide (u = v)
  | .Top, .Top => true
  | _, _ => false

/-- `LFlat.beq_correct` (with `eq := Eq`, as in Lattice.v). -/
theorem beq_correct : ∀ x y : LFlat α, beq x y = true → x = y := by
  intro x y h
  cases x <;> cases y <;> first
    | rfl
    | exact Bool.noConfusion h
    | exact congrArg LFlat.Inj (of_decide_eq_true h)

/-- `LFlat.ge` (written out over all nine constructor pairs so the
    equations reduce without conditions). -/
def ge : LFlat α → LFlat α → Prop
  | .Bot, .Bot => True
  | .Bot, .Inj _ => False
  | .Bot, .Top => False
  | .Inj _, .Bot => True
  | .Inj a, .Inj b => a = b
  | .Inj _, .Top => False
  | .Top, .Bot => True
  | .Top, .Inj _ => True
  | .Top, .Top => True

omit [DecidableEq α] in
/-- `LFlat.ge_refl`. -/
theorem ge_refl : ∀ x y : LFlat α, x = y → ge x y := by
  intro x y h
  subst h
  cases x <;> trivial

omit [DecidableEq α] in
/-- `LFlat.ge_trans`. -/
theorem ge_trans : ∀ x y z : LFlat α, ge x y → ge y z → ge x z := by
  intro x y z h1 h2
  cases x <;> cases y <;> cases z <;> first
    | trivial
    | exact h1.elim
    | exact h2.elim
    | exact h1.trans h2

/-- `LFlat.lub`. -/
def lub : LFlat α → LFlat α → LFlat α
  | .Bot, .Bot => .Bot
  | .Bot, .Inj b => .Inj b
  | .Bot, .Top => .Top
  | .Inj a, .Bot => .Inj a
  | .Inj a, .Inj b => if a = b then .Inj a else .Top
  | .Inj _, .Top => .Top
  | .Top, .Bot => .Top
  | .Top, .Inj _ => .Top
  | .Top, .Top => .Top

/-- `LFlat.ge_lub_left`. -/
theorem ge_lub_left : ∀ x y : LFlat α, ge (lub x y) x := by
  intro x y
  cases x <;> cases y <;> try trivial
  rename_i a b
  show ge (if a = b then LFlat.Inj a else LFlat.Top) (LFlat.Inj a)
  by_cases h : a = b
  · rw [if_pos h]; exact rfl
  · rw [if_neg h]; trivial

/-- `LFlat.ge_lub_right`. -/
theorem ge_lub_right : ∀ x y : LFlat α, ge (lub x y) y := by
  intro x y
  cases x <;> cases y <;> try trivial
  rename_i a b
  show ge (if a = b then LFlat.Inj a else LFlat.Top) (LFlat.Inj b)
  by_cases h : a = b
  · rw [if_pos h]; exact h
  · rw [if_neg h]; trivial

/-- `Lattice.LFlat`: flat semi-lattice with top over a type with decidable
    equality (Coq functor argument `X: EQUALITY_TYPE`). -/
instance instSemiLatticeWithTop : SemiLatticeWithTop (LFlat α) where
  eq x y := x = y
  eq_refl _ := rfl
  eq_sym _ _ h := h.symm
  eq_trans _ _ _ h1 h2 := h1.trans h2
  beq := beq
  beq_correct := beq_correct
  ge := ge
  ge_refl := ge_refl
  ge_trans := ge_trans
  bot := .Bot
  ge_bot x := by cases x <;> trivial
  lub := lub
  ge_lub_left := ge_lub_left
  ge_lub_right := ge_lub_right
  top := .Top
  ge_top x := by cases x <;> trivial

end LFlat

/-! ## Product semi-lattice (`LProd` — not in Lattice.v, see header) -/

/-- `LProd`: componentwise product of two semi-lattices. -/
instance LProd [A : SemiLattice α] [B : SemiLattice β] :
    SemiLattice (α × β) where
  eq x y := A.eq x.1 y.1 ∧ B.eq x.2 y.2
  eq_refl _ := ⟨A.eq_refl _, B.eq_refl _⟩
  eq_sym x y h := ⟨A.eq_sym _ _ h.1, B.eq_sym _ _ h.2⟩
  eq_trans x y z h1 h2 :=
    ⟨A.eq_trans _ _ _ h1.1 h2.1, B.eq_trans _ _ _ h1.2 h2.2⟩
  beq x y := A.beq x.1 y.1 && B.beq x.2 y.2
  beq_correct x y h := by
    simp only [Bool.and_eq_true] at h
    exact ⟨A.beq_correct _ _ h.1, B.beq_correct _ _ h.2⟩
  ge x y := A.ge x.1 y.1 ∧ B.ge x.2 y.2
  ge_refl x y h := ⟨A.ge_refl _ _ h.1, B.ge_refl _ _ h.2⟩
  ge_trans x y z h1 h2 :=
    ⟨A.ge_trans _ _ _ h1.1 h2.1, B.ge_trans _ _ _ h1.2 h2.2⟩
  bot := (A.bot, B.bot)
  ge_bot _ := ⟨A.ge_bot _, B.ge_bot _⟩
  lub x y := (A.lub x.1 y.1, B.lub x.2 y.2)
  ge_lub_left _ _ := ⟨A.ge_lub_left _ _, B.ge_lub_left _ _⟩
  ge_lub_right _ _ := ⟨A.ge_lub_right _ _, B.ge_lub_right _ _⟩

/-- `LProd` with tops: the product of two semi-lattices with top. -/
instance LProdTop [A : SemiLatticeWithTop α] [B : SemiLatticeWithTop β] :
    SemiLatticeWithTop (α × β) where
  toSemiLattice := LProd
  top := (A.top, B.top)
  ge_top _ := ⟨A.ge_top _, B.ge_top _⟩

/-! ## Option semi-lattice (`Lattice.LOption`) -/

/-- `Lattice.LOption`: adds a top element (`none`) to a semi-lattice
    (elements injected via `some`). -/
instance LOption [L : SemiLattice α] : SemiLatticeWithTop (Option α) where
  eq x y :=
    match x, y with
    | none, none => True
    | none, some _ => False
    | some _, none => False
    | some x1, some y1 => L.eq x1 y1
  eq_refl x := by
    cases x
    · trivial
    · exact L.eq_refl _
  eq_sym x y h := by
    cases x <;> cases y
    · trivial
    · exact h.elim
    · exact h.elim
    · exact L.eq_sym _ _ h
  eq_trans x y z h1 h2 := by
    cases x <;> cases y <;> cases z <;> first
      | trivial
      | exact h1.elim
      | exact h2.elim
      | exact L.eq_trans _ _ _ h1 h2
  beq x y :=
    match x, y with
    | none, none => true
    | none, some _ => false
    | some _, none => false
    | some x1, some y1 => L.beq x1 y1
  beq_correct x y h := by
    cases x <;> cases y <;> first
      | trivial
      | exact Bool.noConfusion h
      | exact L.beq_correct _ _ h
  ge x y :=
    match x, y with
    | none, none => True
    | none, some _ => True
    | some _, none => False
    | some x1, some y1 => L.ge x1 y1
  ge_refl x y h := by
    cases x <;> cases y <;> first
      | trivial
      | exact h.elim
      | exact L.ge_refl _ _ h
  ge_trans x y z h1 h2 := by
    cases x <;> cases y <;> cases z <;> first
      | trivial
      | exact h1.elim
      | exact h2.elim
      | exact L.ge_trans _ _ _ h1 h2
  bot := some L.bot
  ge_bot x := by
    cases x
    · trivial
    · exact L.ge_bot _
  lub x y :=
    match x, y with
    | none, none => none
    | none, some _ => none
    | some _, none => none
    | some x1, some y1 => some (L.lub x1 y1)
  ge_lub_left x y := by
    cases x <;> cases y <;> first
      | trivial
      | exact L.ge_lub_left _ _
  ge_lub_right x y := by
    cases x <;> cases y <;> first
      | trivial
      | exact L.ge_lub_right _ _
  top := none
  ge_top x := by cases x <;> trivial

/-! ## Semi-lattice over maps, bottoms not smashed (`Lattice.LPMap1`) -/

namespace LPMap1

variable {α : Type u} [L : SemiLattice α]

/-- `LPMap1.get`: lookup, defaulting absent keys to `L.bot`. -/
def get (p : Pos) (x : PTree.t α) : α :=
  match PTree.get p x with
  | none => SemiLattice.bot
  | some v => v

/-- `LPMap1.set`: update; a `bot` value is stored as an absent binding. -/
def set (p : Pos) (v : α) (x : PTree.t α) : PTree.t α :=
  if SemiLattice.beq v (SemiLattice.bot : α) then PTree.remove p x
  else PTree.set p v x

/-- `LPMap1.get_bot`. -/
theorem get_bot (p : Pos) : get p (PTree.empty α) = (SemiLattice.bot : α) :=
  rfl

/-- `LPMap1.gsspec`. -/
theorem gsspec (p : Pos) (v : α) (x : PTree.t α) (q : Pos) :
    SemiLattice.eq (get q (set p v x)) (if q = p then v else get q x) := by
  unfold set
  by_cases hq : q = p
  · subst hq
    rw [if_pos rfl]
    by_cases hb : SemiLattice.beq v (SemiLattice.bot : α) = true
    · rw [if_pos hb]
      unfold get
      rw [PTree.grs]
      exact SemiLattice.eq_sym _ _ (SemiLattice.beq_correct _ _ hb)
    · rw [if_neg hb]
      unfold get
      rw [PTree.gss]
      exact SemiLattice.eq_refl v
  · rw [if_neg hq]
    by_cases hb : SemiLattice.beq v (SemiLattice.bot : α) = true
    · rw [if_pos hb]
      unfold get
      rw [PTree.gro q p x hq]
      exact SemiLattice.eq_refl _
    · rw [if_neg hb]
      unfold get
      rw [PTree.gso q p v x hq]
      exact SemiLattice.eq_refl _

/-- The combining function of `LPMap1.lub`. -/
def lub_fun : Option α → Option α → Option α
  | some u, some v => some (SemiLattice.lub u v)
  | some u, none => some u
  | none, some v => some v
  | none, none => none

/-! ### Sharing-aware `combine`

CompCert's `xcombine` returns a small certificate describing whether the
pointwise result can reuse its left or right input tree.  The recursive
implementation below follows `Node_combine_l`, `Node_combine_r`, and
`Node_combine_2` from `Lattice.v`; in particular, a successful lattice
equivalence test avoids rebuilding an unchanged node.
-/

/-- The four outcomes of CompCert's sharing-aware `xcombine`. -/
inductive CombineResult (α : Type u) where
  | same
  | same1
  | same2
  | changed (m : PTree.t α)

/-- Equality of optional lattice values, using the lattice's equivalence. -/
def optEq : Option α → Option α → Prop
  | none, none => True
  | some x, some y => SemiLattice.eq x y
  | _, _ => False

theorem optEq_refl : ∀ x : Option α, optEq x x := by
  intro x
  cases x
  · trivial
  · exact SemiLattice.eq_refl _

/-- `LPMap1.opt_eq_sym`. -/
theorem optEq_sym (x y : Option α) (h : optEq x y) : optEq y x := by
  cases x <;> cases y <;> first
    | trivial
    | exact h.elim
    | exact SemiLattice.eq_sym _ _ h

/-- `LPMap1.opt_eq_trans`. -/
theorem optEq_trans (x y z : Option α) (hxy : optEq x y) (hyz : optEq y z) :
    optEq x z := by
  cases x <;> cases y <;> cases z <;> first
    | trivial
    | exact hxy.elim
    | exact hyz.elim
    | exact SemiLattice.eq_trans _ _ _ hxy hyz

/-- `LPMap1.opt_beq`. -/
def opt_beq : Option α → Option α → Bool
  | none, none => true
  | some x, some y => SemiLattice.beq x y
  | _, _ => false

/-- `LPMap1.opt_beq_correct`. -/
theorem opt_beq_correct (x y : Option α) (h : opt_beq x y = true) : optEq x y := by
  cases x <;> cases y <;> first
    | trivial
    | exact Bool.noConfusion h
    | exact SemiLattice.beq_correct _ _ h

/-- The lookup/agreement contract for a candidate sharing result. -/
def treeAgree (f : Option α → Option α → Option α)
    (m1 m2 m : PTree.t α) : Prop :=
  ∀ i, optEq (PTree.get i m) (f (PTree.get i m1) (PTree.get i m2))

/-- Agreement is assembled independently at the left child, root, and right
    child of a canonical trie node. -/
theorem treeAgree_node (f : Option α → Option α → Option α)
    (l1 : PTree.t α) (o1 : Option α) (r1 : PTree.t α)
    (l2 : PTree.t α) (o2 : Option α) (r2 : PTree.t α)
    (l : PTree.t α) (o : Option α) (r : PTree.t α)
    (hl : treeAgree f l1 l2 l) (hr : treeAgree f r1 r2 r)
    (ho : optEq (f o1 o2) o) :
    treeAgree f (PTree.Node l1 o1 r1) (PTree.Node l2 o2 r2)
      (PTree.Node l o r) := by
  unfold treeAgree at hl hr ⊢
  intro i
  cases i with
  | xH => simpa only [PTree.gNode] using optEq_sym _ _ ho
  | xO i => simpa only [PTree.gNode] using hl i
  | xI i => simpa only [PTree.gNode] using hr i

/-- A certified `xcombine` result, mirroring Coq's `xcombine_spec`. -/
inductive XCombineSpec (f : Option α → Option α → Option α)
    (m1 m2 : PTree.t α) : CombineResult α → Prop where
  | same (h1 : treeAgree f m1 m2 m1) (h2 : treeAgree f m1 m2 m2) :
      XCombineSpec f m1 m2 .same
  | same1 (h1 : treeAgree f m1 m2 m1) :
      XCombineSpec f m1 m2 .same1
  | same2 (h2 : treeAgree f m1 m2 m2) :
      XCombineSpec f m1 m2 .same2
  | changed (m : PTree.t α) (h : treeAgree f m1 m2 m) :
      XCombineSpec f m1 m2 (.changed m)

/-- Result contract for recursion against an empty right subtree. -/
private def LeftSpec (f : Option α → Option α → Option α)
    (m : PTree.t α) : CombineResult α → Prop
  | .same1 => treeAgree f m .Empty m
  | .changed m' => treeAgree f m .Empty m'
  | _ => False

/-- Result contract for recursion against an empty left subtree. -/
private def RightSpec (f : Option α → Option α → Option α)
    (m : PTree.t α) : CombineResult α → Prop
  | .same2 => treeAgree f .Empty m m
  | .changed m' => treeAgree f .Empty m m'
  | _ => False

/-- Turn a sharing result into the tree that clients observe. -/
def resultTree (m1 m2 : PTree.t α) : CombineResult α → PTree.t α
  | .same => m1
  | .same1 => m1
  | .same2 => m2
  | .changed m => m

/-- CompCert's `Node_combine_l`: combine a nonempty node with an empty
    right-hand tree while preserving unchanged left subtrees. -/
private def nodeCombineLeft (f : Option α → Option α → Option α)
    (l1 : PTree.t α) (lres : CombineResult α) (o1 : Option α)
    (r1 : PTree.t α) (rres : CombineResult α) : CombineResult α :=
  let o := f o1 none
  match lres, rres with
  | .same1, .same1 =>
      if opt_beq o o1 then .same1 else .changed (PTree.Node l1 o r1)
  | .same1, .changed r => .changed (PTree.Node l1 o r)
  | .changed l, .same1 => .changed (PTree.Node l o r1)
  | .changed l, .changed r => .changed (PTree.Node l o r)
  | _, _ => .same

/-- CompCert's `Node_combine_r`: combine an empty left-hand tree with a
    nonempty node while preserving unchanged right subtrees. -/
private def nodeCombineRight (f : Option α → Option α → Option α)
    (l2 : PTree.t α) (lres : CombineResult α) (o2 : Option α)
    (r2 : PTree.t α) (rres : CombineResult α) : CombineResult α :=
  let o := f none o2
  match lres, rres with
  | .same2, .same2 =>
      if opt_beq o o2 then .same2 else .changed (PTree.Node l2 o r2)
  | .same2, .changed r => .changed (PTree.Node l2 o r)
  | .changed l, .same2 => .changed (PTree.Node l o r2)
  | .changed l, .changed r => .changed (PTree.Node l o r)
  | _, _ => .same

/-- CompCert's `Node_combine_2`: combine two nonempty nodes, recording which
    original node can be reused. -/
private def nodeCombineBoth (f : Option α → Option α → Option α)
    (l1 : PTree.t α) (o1 : Option α) (r1 : PTree.t α)
    (l2 : PTree.t α) (o2 : Option α) (r2 : PTree.t α)
    (lres rres : CombineResult α) : CombineResult α :=
  let o := f o1 o2
  match lres, rres with
  | .same, .same =>
      if opt_beq o o1 then
        if opt_beq o o2 then .same else .same1
      else if opt_beq o o2 then .same2 else .changed (PTree.Node l1 o r1)
  | .same, .same1
  | .same1, .same
  | .same1, .same1 =>
      if opt_beq o o1 then .same1 else .changed (PTree.Node l1 o r1)
  | .same, .same2
  | .same2, .same
  | .same2, .same2 =>
      if opt_beq o o2 then .same2 else .changed (PTree.Node l2 o r2)
  | .same, .changed r => .changed (PTree.Node l1 o r)
  | .same1, .same2 => .changed (PTree.Node l1 o r2)
  | .same1, .changed r => .changed (PTree.Node l1 o r)
  | .same2, .same1 => .changed (PTree.Node l2 o r1)
  | .same2, .changed r => .changed (PTree.Node l2 o r)
  | .changed l, .same
  | .changed l, .same1 => .changed (PTree.Node l o r1)
  | .changed l, .same2 => .changed (PTree.Node l o r2)
  | .changed l, .changed r => .changed (PTree.Node l o r)

/-- Left-empty recursion from CompCert's `xcombine_l`. -/
private def xcombineLeft' (f : Option α → Option α → Option α) :
    PTree.tree' α → CombineResult α
  | .Node001 r =>
      nodeCombineLeft f .Empty .same1 none (.Nodes r) (xcombineLeft' f r)
  | .Node010 x =>
      nodeCombineLeft f .Empty .same1 (some x) .Empty .same1
  | .Node011 x r =>
      nodeCombineLeft f .Empty .same1 (some x) (.Nodes r) (xcombineLeft' f r)
  | .Node100 l =>
      nodeCombineLeft f (.Nodes l) (xcombineLeft' f l) none .Empty .same1
  | .Node101 l r =>
      nodeCombineLeft f (.Nodes l) (xcombineLeft' f l) none
        (.Nodes r) (xcombineLeft' f r)
  | .Node110 l x =>
      nodeCombineLeft f (.Nodes l) (xcombineLeft' f l) (some x) .Empty .same1
  | .Node111 l x r =>
      nodeCombineLeft f (.Nodes l) (xcombineLeft' f l) (some x)
        (.Nodes r) (xcombineLeft' f r)

/-- Right-empty recursion from CompCert's `xcombine_r`. -/
private def xcombineRight' (f : Option α → Option α → Option α) :
    PTree.tree' α → CombineResult α
  | .Node001 r =>
      nodeCombineRight f .Empty .same2 none (.Nodes r) (xcombineRight' f r)
  | .Node010 x =>
      nodeCombineRight f .Empty .same2 (some x) .Empty .same2
  | .Node011 x r =>
      nodeCombineRight f .Empty .same2 (some x) (.Nodes r) (xcombineRight' f r)
  | .Node100 l =>
      nodeCombineRight f (.Nodes l) (xcombineRight' f l) none .Empty .same2
  | .Node101 l r =>
      nodeCombineRight f (.Nodes l) (xcombineRight' f l) none
        (.Nodes r) (xcombineRight' f r)
  | .Node110 l x =>
      nodeCombineRight f (.Nodes l) (xcombineRight' f l) (some x) .Empty .same2
  | .Node111 l x r =>
      nodeCombineRight f (.Nodes l) (xcombineRight' f l) (some x)
        (.Nodes r) (xcombineRight' f r)

private theorem treeAgree_empty (f : Option α → Option α → Option α)
    (hf : f none none = none) : treeAgree f .Empty .Empty .Empty := by
  intro i
  simp [hf, optEq]

private theorem leftSpec_empty (f : Option α → Option α → Option α)
    (hf : f none none = none) : LeftSpec f .Empty .same1 :=
  treeAgree_empty f hf

private theorem rightSpec_empty (f : Option α → Option α → Option α)
    (hf : f none none = none) : RightSpec f .Empty .same2 :=
  treeAgree_empty f hf

private theorem nodeCombineLeft_spec (f : Option α → Option α → Option α)
    (l1 : PTree.t α) (lres : CombineResult α) (o1 : Option α)
    (r1 : PTree.t α) (rres : CombineResult α)
    (hl : LeftSpec f l1 lres) (hr : LeftSpec f r1 rres) :
    LeftSpec f (PTree.Node l1 o1 r1)
      (nodeCombineLeft f l1 lres o1 r1 rres) := by
  cases lres with
  | same => exact (show False from hl).elim
  | same2 => exact (show False from hl).elim
  | same1 =>
      change treeAgree f l1 .Empty l1 at hl
      cases rres with
      | same => exact (show False from hr).elim
      | same2 => exact (show False from hr).elim
      | same1 =>
          change treeAgree f r1 .Empty r1 at hr
          by_cases hroot : opt_beq (f o1 none) o1 = true
          · simp only [nodeCombineLeft, hroot, if_true, LeftSpec]
            exact treeAgree_node f l1 o1 r1 .Empty none .Empty l1 o1 r1
              hl hr (opt_beq_correct _ _ hroot)
          · simp only [nodeCombineLeft, hroot, LeftSpec]
            exact treeAgree_node f l1 o1 r1 .Empty none .Empty
              l1 (f o1 none) r1 hl hr (optEq_refl _)
      | changed r =>
          change treeAgree f r1 .Empty r at hr
          simpa only [nodeCombineLeft, LeftSpec, PTree.Node] using
            (treeAgree_node f l1 o1 r1 .Empty none .Empty
              l1 (f o1 none) r hl hr (optEq_refl _))
  | changed l =>
      change treeAgree f l1 .Empty l at hl
      cases rres with
      | same => exact (show False from hr).elim
      | same2 => exact (show False from hr).elim
      | same1 =>
          change treeAgree f r1 .Empty r1 at hr
          simpa only [nodeCombineLeft, LeftSpec, PTree.Node] using
            (treeAgree_node f l1 o1 r1 .Empty none .Empty
              l (f o1 none) r1 hl hr (optEq_refl _))
      | changed r =>
          change treeAgree f r1 .Empty r at hr
          simpa only [nodeCombineLeft, LeftSpec, PTree.Node] using
            (treeAgree_node f l1 o1 r1 .Empty none .Empty
              l (f o1 none) r hl hr (optEq_refl _))

private theorem nodeCombineRight_spec (f : Option α → Option α → Option α)
    (l2 : PTree.t α) (lres : CombineResult α) (o2 : Option α)
    (r2 : PTree.t α) (rres : CombineResult α)
    (hl : RightSpec f l2 lres) (hr : RightSpec f r2 rres) :
    RightSpec f (PTree.Node l2 o2 r2)
      (nodeCombineRight f l2 lres o2 r2 rres) := by
  cases lres with
  | same => exact (show False from hl).elim
  | same1 => exact (show False from hl).elim
  | same2 =>
      change treeAgree f .Empty l2 l2 at hl
      cases rres with
      | same => exact (show False from hr).elim
      | same1 => exact (show False from hr).elim
      | same2 =>
          change treeAgree f .Empty r2 r2 at hr
          by_cases hroot : opt_beq (f none o2) o2 = true
          · simp only [nodeCombineRight, hroot, if_true, RightSpec]
            exact treeAgree_node f .Empty none .Empty l2 o2 r2 l2 o2 r2
              hl hr (opt_beq_correct _ _ hroot)
          · simp only [nodeCombineRight, hroot, RightSpec]
            exact treeAgree_node f .Empty none .Empty l2 o2 r2
              l2 (f none o2) r2 hl hr (optEq_refl _)
      | changed r =>
          change treeAgree f .Empty r2 r at hr
          simpa only [nodeCombineRight, RightSpec, PTree.Node] using
            (treeAgree_node f .Empty none .Empty l2 o2 r2
              l2 (f none o2) r hl hr (optEq_refl _))
  | changed l =>
      change treeAgree f .Empty l2 l at hl
      cases rres with
      | same => exact (show False from hr).elim
      | same1 => exact (show False from hr).elim
      | same2 =>
          change treeAgree f .Empty r2 r2 at hr
          simpa only [nodeCombineRight, RightSpec, PTree.Node] using
            (treeAgree_node f .Empty none .Empty l2 o2 r2
              l (f none o2) r2 hl hr (optEq_refl _))
      | changed r =>
          change treeAgree f .Empty r2 r at hr
          simpa only [nodeCombineRight, RightSpec, PTree.Node] using
            (treeAgree_node f .Empty none .Empty l2 o2 r2
              l (f none o2) r hl hr (optEq_refl _))

private theorem xcombineLeft'_spec (f : Option α → Option α → Option α)
    (hf : f none none = none) (m : PTree.tree' α) :
    LeftSpec f (.Nodes m) (xcombineLeft' f m) := by
  induction m with
  | Node001 r ih =>
      exact nodeCombineLeft_spec f .Empty .same1 none (.Nodes r)
        (xcombineLeft' f r) (leftSpec_empty f hf) ih
  | Node010 x =>
      exact nodeCombineLeft_spec f .Empty .same1 (some x) .Empty .same1
        (leftSpec_empty f hf) (leftSpec_empty f hf)
  | Node011 x r ih =>
      exact nodeCombineLeft_spec f .Empty .same1 (some x) (.Nodes r)
        (xcombineLeft' f r) (leftSpec_empty f hf) ih
  | Node100 l ih =>
      exact nodeCombineLeft_spec f (.Nodes l) (xcombineLeft' f l) none
        .Empty .same1 ih (leftSpec_empty f hf)
  | Node101 l r ihl ihr =>
      exact nodeCombineLeft_spec f (.Nodes l) (xcombineLeft' f l) none
        (.Nodes r) (xcombineLeft' f r) ihl ihr
  | Node110 l x ih =>
      exact nodeCombineLeft_spec f (.Nodes l) (xcombineLeft' f l) (some x)
        .Empty .same1 ih (leftSpec_empty f hf)
  | Node111 l x r ihl ihr =>
      exact nodeCombineLeft_spec f (.Nodes l) (xcombineLeft' f l) (some x)
        (.Nodes r) (xcombineLeft' f r) ihl ihr

private theorem xcombineRight'_spec (f : Option α → Option α → Option α)
    (hf : f none none = none) (m : PTree.tree' α) :
    RightSpec f (.Nodes m) (xcombineRight' f m) := by
  induction m with
  | Node001 r ih =>
      exact nodeCombineRight_spec f .Empty .same2 none (.Nodes r)
        (xcombineRight' f r) (rightSpec_empty f hf) ih
  | Node010 x =>
      exact nodeCombineRight_spec f .Empty .same2 (some x) .Empty .same2
        (rightSpec_empty f hf) (rightSpec_empty f hf)
  | Node011 x r ih =>
      exact nodeCombineRight_spec f .Empty .same2 (some x) (.Nodes r)
        (xcombineRight' f r) (rightSpec_empty f hf) ih
  | Node100 l ih =>
      exact nodeCombineRight_spec f (.Nodes l) (xcombineRight' f l) none
        .Empty .same2 ih (rightSpec_empty f hf)
  | Node101 l r ihl ihr =>
      exact nodeCombineRight_spec f (.Nodes l) (xcombineRight' f l) none
        (.Nodes r) (xcombineRight' f r) ihl ihr
  | Node110 l x ih =>
      exact nodeCombineRight_spec f (.Nodes l) (xcombineRight' f l) (some x)
        .Empty .same2 ih (rightSpec_empty f hf)
  | Node111 l x r ihl ihr =>
      exact nodeCombineRight_spec f (.Nodes l) (xcombineRight' f l) (some x)
        (.Nodes r) (xcombineRight' f r) ihl ihr

private theorem nodeCombineBoth_spec (f : Option α → Option α → Option α)
    (l1 : PTree.t α) (o1 : Option α) (r1 : PTree.t α)
    (l2 : PTree.t α) (o2 : Option α) (r2 : PTree.t α)
    (lres rres : CombineResult α)
    (hl : XCombineSpec f l1 l2 lres) (hr : XCombineSpec f r1 r2 rres) :
    XCombineSpec f (PTree.Node l1 o1 r1) (PTree.Node l2 o2 r2)
      (nodeCombineBoth f l1 o1 r1 l2 o2 r2 lres rres) := by
  cases hl with
  | same hl1 hl2 =>
      cases hr with
      | same hr1 hr2 =>
          by_cases h1 : opt_beq (f o1 o2) o1 = true
          · by_cases h2 : opt_beq (f o1 o2) o2 = true
            · simp only [nodeCombineBoth, h1, if_true, h2]
              exact .same
                (treeAgree_node f l1 o1 r1 l2 o2 r2 l1 o1 r1
                  hl1 hr1 (opt_beq_correct _ _ h1))
                (treeAgree_node f l1 o1 r1 l2 o2 r2 l2 o2 r2
                  hl2 hr2 (opt_beq_correct _ _ h2))
            · simp only [nodeCombineBoth, h1, if_true, h2]
              exact .same1
                (treeAgree_node f l1 o1 r1 l2 o2 r2 l1 o1 r1
                  hl1 hr1 (opt_beq_correct _ _ h1))
          · by_cases h2 : opt_beq (f o1 o2) o2 = true
            · simp only [nodeCombineBoth, h1, h2, if_true]
              exact .same2
                (treeAgree_node f l1 o1 r1 l2 o2 r2 l2 o2 r2
                  hl2 hr2 (opt_beq_correct _ _ h2))
            · simp only [nodeCombineBoth, h1, h2]
              exact .changed _
                (treeAgree_node f l1 o1 r1 l2 o2 r2 l1 (f o1 o2) r1
                  hl1 hr1 (optEq_refl _))
      | same1 hr1 =>
          by_cases hroot : opt_beq (f o1 o2) o1 = true
          · simp only [nodeCombineBoth, hroot, if_true]
            exact .same1
              (treeAgree_node f l1 o1 r1 l2 o2 r2 l1 o1 r1
                hl1 hr1 (opt_beq_correct _ _ hroot))
          · simp only [nodeCombineBoth, hroot]
            exact .changed _
              (treeAgree_node f l1 o1 r1 l2 o2 r2 l1 (f o1 o2) r1
                hl1 hr1 (optEq_refl _))
      | same2 hr2 =>
          by_cases hroot : opt_beq (f o1 o2) o2 = true
          · simp only [nodeCombineBoth, hroot, if_true]
            exact .same2
              (treeAgree_node f l1 o1 r1 l2 o2 r2 l2 o2 r2
                hl2 hr2 (opt_beq_correct _ _ hroot))
          · simp only [nodeCombineBoth, hroot]
            exact .changed _
              (treeAgree_node f l1 o1 r1 l2 o2 r2 l2 (f o1 o2) r2
                hl2 hr2 (optEq_refl _))
      | changed r hr =>
          simpa only [nodeCombineBoth] using
            (XCombineSpec.changed (f := f)
              (m1 := PTree.Node l1 o1 r1) (m2 := PTree.Node l2 o2 r2)
              (PTree.Node l1 (f o1 o2) r)
              (treeAgree_node f l1 o1 r1 l2 o2 r2 l1 (f o1 o2) r
                hl1 hr (optEq_refl _)))
  | same1 hl1 =>
      cases hr with
      | same hr1 _ =>
          by_cases hroot : opt_beq (f o1 o2) o1 = true
          · simp only [nodeCombineBoth, hroot, if_true]
            exact .same1
              (treeAgree_node f l1 o1 r1 l2 o2 r2 l1 o1 r1
                hl1 hr1 (opt_beq_correct _ _ hroot))
          · simp only [nodeCombineBoth, hroot]
            exact .changed _
              (treeAgree_node f l1 o1 r1 l2 o2 r2 l1 (f o1 o2) r1
                hl1 hr1 (optEq_refl _))
      | same1 hr1 =>
          by_cases hroot : opt_beq (f o1 o2) o1 = true
          · simp only [nodeCombineBoth, hroot, if_true]
            exact .same1
              (treeAgree_node f l1 o1 r1 l2 o2 r2 l1 o1 r1
                hl1 hr1 (opt_beq_correct _ _ hroot))
          · simp only [nodeCombineBoth, hroot]
            exact .changed _
              (treeAgree_node f l1 o1 r1 l2 o2 r2 l1 (f o1 o2) r1
                hl1 hr1 (optEq_refl _))
      | same2 hr2 =>
          simpa only [nodeCombineBoth] using
            (XCombineSpec.changed (f := f)
              (m1 := PTree.Node l1 o1 r1) (m2 := PTree.Node l2 o2 r2)
              (PTree.Node l1 (f o1 o2) r2)
              (treeAgree_node f l1 o1 r1 l2 o2 r2 l1 (f o1 o2) r2
                hl1 hr2 (optEq_refl _)))
      | changed r hr =>
          simpa only [nodeCombineBoth] using
            (XCombineSpec.changed (f := f)
              (m1 := PTree.Node l1 o1 r1) (m2 := PTree.Node l2 o2 r2)
              (PTree.Node l1 (f o1 o2) r)
              (treeAgree_node f l1 o1 r1 l2 o2 r2 l1 (f o1 o2) r
                hl1 hr (optEq_refl _)))
  | same2 hl2 =>
      cases hr with
      | same _ hr1 =>
          by_cases hroot : opt_beq (f o1 o2) o2 = true
          · simp only [nodeCombineBoth, hroot, if_true]
            exact .same2
              (treeAgree_node f l1 o1 r1 l2 o2 r2 l2 o2 r2
                hl2 hr1 (opt_beq_correct _ _ hroot))
          · simp only [nodeCombineBoth, hroot]
            exact .changed _
              (treeAgree_node f l1 o1 r1 l2 o2 r2 l2 (f o1 o2) r2
                hl2 hr1 (optEq_refl _))
      | same1 hr1 =>
          simpa only [nodeCombineBoth] using
            (XCombineSpec.changed (f := f)
              (m1 := PTree.Node l1 o1 r1) (m2 := PTree.Node l2 o2 r2)
              (PTree.Node l2 (f o1 o2) r1)
              (treeAgree_node f l1 o1 r1 l2 o2 r2 l2 (f o1 o2) r1
                hl2 hr1 (optEq_refl _)))
      | same2 hr2 =>
          by_cases hroot : opt_beq (f o1 o2) o2 = true
          · simp only [nodeCombineBoth, hroot, if_true]
            exact .same2
              (treeAgree_node f l1 o1 r1 l2 o2 r2 l2 o2 r2
                hl2 hr2 (opt_beq_correct _ _ hroot))
          · simp only [nodeCombineBoth, hroot]
            exact .changed _
              (treeAgree_node f l1 o1 r1 l2 o2 r2 l2 (f o1 o2) r2
                hl2 hr2 (optEq_refl _))
      | changed r hr =>
          simpa only [nodeCombineBoth] using
            (XCombineSpec.changed (f := f)
              (m1 := PTree.Node l1 o1 r1) (m2 := PTree.Node l2 o2 r2)
              (PTree.Node l2 (f o1 o2) r)
              (treeAgree_node f l1 o1 r1 l2 o2 r2 l2 (f o1 o2) r
                hl2 hr (optEq_refl _)))
  | changed l hl =>
      cases hr with
      | same hr1 _ =>
          simpa only [nodeCombineBoth] using
            (XCombineSpec.changed (f := f)
              (m1 := PTree.Node l1 o1 r1) (m2 := PTree.Node l2 o2 r2)
              (PTree.Node l (f o1 o2) r1)
              (treeAgree_node f l1 o1 r1 l2 o2 r2 l (f o1 o2) r1
                hl hr1 (optEq_refl _)))
      | same1 hr1 =>
          simpa only [nodeCombineBoth] using
            (XCombineSpec.changed (f := f)
              (m1 := PTree.Node l1 o1 r1) (m2 := PTree.Node l2 o2 r2)
              (PTree.Node l (f o1 o2) r1)
              (treeAgree_node f l1 o1 r1 l2 o2 r2 l (f o1 o2) r1
                hl hr1 (optEq_refl _)))
      | same2 hr2 =>
          simpa only [nodeCombineBoth] using
            (XCombineSpec.changed (f := f)
              (m1 := PTree.Node l1 o1 r1) (m2 := PTree.Node l2 o2 r2)
              (PTree.Node l (f o1 o2) r2)
              (treeAgree_node f l1 o1 r1 l2 o2 r2 l (f o1 o2) r2
                hl hr2 (optEq_refl _)))
      | changed r hr =>
          simpa only [nodeCombineBoth] using
            (XCombineSpec.changed (f := f)
              (m1 := PTree.Node l1 o1 r1) (m2 := PTree.Node l2 o2 r2)
              (PTree.Node l (f o1 o2) r)
              (treeAgree_node f l1 o1 r1 l2 o2 r2 l (f o1 o2) r
                hl hr (optEq_refl _)))

private theorem leftSpec_xcombineSpec (f : Option α → Option α → Option α)
    (m : PTree.t α) (r : CombineResult α) (h : LeftSpec f m r) :
    XCombineSpec f m .Empty r := by
  cases r with
  | same => exact (show False from h).elim
  | same1 => exact .same1 h
  | same2 => exact (show False from h).elim
  | changed m' => exact .changed m' h

private theorem nodeCombineBoth_spec_of_eq
    (f : Option α → Option α → Option α)
    (m1 m2 : PTree.t α)
    (l1 : PTree.t α) (o1 : Option α) (r1 : PTree.t α)
    (l2 : PTree.t α) (o2 : Option α) (r2 : PTree.t α)
    (lres rres : CombineResult α)
    (hm1 : m1 = PTree.Node l1 o1 r1) (hm2 : m2 = PTree.Node l2 o2 r2)
    (hl : XCombineSpec f l1 l2 lres) (hr : XCombineSpec f r1 r2 rres) :
    XCombineSpec f m1 m2
      (nodeCombineBoth f l1 o1 r1 l2 o2 r2 lres rres) := by
  subst m1
  subst m2
  exact nodeCombineBoth_spec f l1 o1 r1 l2 o2 r2 lres rres hl hr

private theorem rightSpec_xcombineSpec (f : Option α → Option α → Option α)
    (m : PTree.t α) (r : CombineResult α) (h : RightSpec f m r) :
    XCombineSpec f .Empty m r := by
  cases r with
  | same => exact (show False from h).elim
  | same1 => exact (show False from h).elim
  | same2 => exact .same2 h
  | changed m' => exact .changed m' h

/-- Decompose a canonical nonempty trie into CompCert's `Node` view. -/
private def nodeView : PTree.tree' α → PTree.t α × Option α × PTree.t α
  | .Node001 r => (.Empty, none, .Nodes r)
  | .Node010 x => (.Empty, some x, .Empty)
  | .Node011 x r => (.Empty, some x, .Nodes r)
  | .Node100 l => (.Nodes l, none, .Empty)
  | .Node101 l r => (.Nodes l, none, .Nodes r)
  | .Node110 l x => (.Nodes l, some x, .Empty)
  | .Node111 l x r => (.Nodes l, some x, .Nodes r)

/-- Combine an empty left subtree with a possibly empty right subtree. -/
private def xcombineFromEmpty (f : Option α → Option α → Option α) :
    PTree.t α → CombineResult α
  | .Empty => .same
  | .Nodes m => xcombineRight' f m

/-- Combine a possibly empty left subtree with an empty right subtree. -/
private def xcombineToEmpty (f : Option α → Option α → Option α) :
    PTree.t α → CombineResult α
  | .Empty => .same
  | .Nodes m => xcombineLeft' f m

private theorem xcombineFromEmpty_spec
    (f : Option α → Option α → Option α) (hf : f none none = none)
    (m : PTree.t α) : XCombineSpec f .Empty m (xcombineFromEmpty f m) := by
  cases m with
  | Empty =>
      exact .same (treeAgree_empty f hf) (treeAgree_empty f hf)
  | Nodes m' =>
      exact rightSpec_xcombineSpec f (.Nodes m') (xcombineRight' f m')
        (xcombineRight'_spec f hf m')

private theorem xcombineToEmpty_spec
    (f : Option α → Option α → Option α) (hf : f none none = none)
    (m : PTree.t α) : XCombineSpec f m .Empty (xcombineToEmpty f m) := by
  cases m with
  | Empty =>
      exact .same (treeAgree_empty f hf) (treeAgree_empty f hf)
  | Nodes m' =>
      exact leftSpec_xcombineSpec f (.Nodes m') (xcombineLeft' f m')
        (xcombineLeft'_spec f hf m')

/-- CompCert's sharing-aware recursion when both trees are nonempty.  The
    first trie drives structural recursion; calls where one child is empty
    are discharged by `xcombineLeft'` or `xcombineRight'`. -/
private def xcombineBoth' (f : Option α → Option α → Option α) :
    PTree.tree' α → PTree.tree' α → CombineResult α
  | .Node001 r1, m2 =>
      let (l2, o2, r2) := nodeView m2
      nodeCombineBoth f .Empty none (.Nodes r1) l2 o2 r2
        (xcombineFromEmpty f l2)
        (match r2 with
         | .Empty => xcombineLeft' f r1
         | .Nodes r2' => xcombineBoth' f r1 r2')
  | .Node010 x1, m2 =>
      let (l2, o2, r2) := nodeView m2
      nodeCombineBoth f .Empty (some x1) .Empty l2 o2 r2
        (xcombineFromEmpty f l2) (xcombineFromEmpty f r2)
  | .Node011 x1 r1, m2 =>
      let (l2, o2, r2) := nodeView m2
      nodeCombineBoth f .Empty (some x1) (.Nodes r1) l2 o2 r2
        (xcombineFromEmpty f l2)
        (match r2 with
         | .Empty => xcombineLeft' f r1
         | .Nodes r2' => xcombineBoth' f r1 r2')
  | .Node100 l1, m2 =>
      let (l2, o2, r2) := nodeView m2
      nodeCombineBoth f (.Nodes l1) none .Empty l2 o2 r2
        (match l2 with
         | .Empty => xcombineLeft' f l1
         | .Nodes l2' => xcombineBoth' f l1 l2')
        (xcombineFromEmpty f r2)
  | .Node101 l1 r1, m2 =>
      let (l2, o2, r2) := nodeView m2
      nodeCombineBoth f (.Nodes l1) none (.Nodes r1) l2 o2 r2
        (match l2 with
         | .Empty => xcombineLeft' f l1
         | .Nodes l2' => xcombineBoth' f l1 l2')
        (match r2 with
         | .Empty => xcombineLeft' f r1
         | .Nodes r2' => xcombineBoth' f r1 r2')
  | .Node110 l1 x1, m2 =>
      let (l2, o2, r2) := nodeView m2
      nodeCombineBoth f (.Nodes l1) (some x1) .Empty l2 o2 r2
        (match l2 with
         | .Empty => xcombineLeft' f l1
         | .Nodes l2' => xcombineBoth' f l1 l2')
        (xcombineFromEmpty f r2)
  | .Node111 l1 x1 r1, m2 =>
      let (l2, o2, r2) := nodeView m2
      nodeCombineBoth f (.Nodes l1) (some x1) (.Nodes r1) l2 o2 r2
        (match l2 with
         | .Empty => xcombineLeft' f l1
         | .Nodes l2' => xcombineBoth' f l1 l2')
        (match r2 with
         | .Empty => xcombineLeft' f r1
         | .Nodes r2' => xcombineBoth' f r1 r2')

private theorem xcombineBoth'_spec
    (f : Option α → Option α → Option α) (hf : f none none = none)
    (m1 m2 : PTree.tree' α) :
    XCombineSpec f (.Nodes m1) (.Nodes m2) (xcombineBoth' f m1 m2) := by
  induction m1 generalizing m2 with
  | Node001 r1 ihr =>
      cases m2 <;> simp only [xcombineBoth', nodeView]
      all_goals apply nodeCombineBoth_spec_of_eq
      all_goals first
        | rfl
        | exact xcombineFromEmpty_spec f hf _
        | exact xcombineToEmpty_spec f hf _
        | exact ihr _
  | Node010 x1 =>
      cases m2 <;> simp only [xcombineBoth', nodeView]
      all_goals apply nodeCombineBoth_spec_of_eq
      all_goals first
        | rfl
        | exact xcombineFromEmpty_spec f hf _
  | Node011 x1 r1 ihr =>
      cases m2 <;> simp only [xcombineBoth', nodeView]
      all_goals apply nodeCombineBoth_spec_of_eq
      all_goals first
        | rfl
        | exact xcombineFromEmpty_spec f hf _
        | exact xcombineToEmpty_spec f hf _
        | exact ihr _
  | Node100 l1 ihl =>
      cases m2 <;> simp only [xcombineBoth', nodeView]
      all_goals apply nodeCombineBoth_spec_of_eq
      all_goals first
        | rfl
        | exact xcombineFromEmpty_spec f hf _
        | exact xcombineToEmpty_spec f hf _
        | exact ihl _
  | Node101 l1 r1 ihl ihr =>
      cases m2 <;> simp only [xcombineBoth', nodeView]
      all_goals apply nodeCombineBoth_spec_of_eq
      all_goals first
        | rfl
        | exact xcombineFromEmpty_spec f hf _
        | exact xcombineToEmpty_spec f hf _
        | exact ihl _
        | exact ihr _
  | Node110 l1 x1 ihl =>
      cases m2 <;> simp only [xcombineBoth', nodeView]
      all_goals apply nodeCombineBoth_spec_of_eq
      all_goals first
        | rfl
        | exact xcombineFromEmpty_spec f hf _
        | exact xcombineToEmpty_spec f hf _
        | exact ihl _
  | Node111 l1 x1 r1 ihl ihr =>
      cases m2 <;> simp only [xcombineBoth', nodeView]
      all_goals apply nodeCombineBoth_spec_of_eq
      all_goals first
        | rfl
        | exact xcombineFromEmpty_spec f hf _
        | exact xcombineToEmpty_spec f hf _
        | exact ihl _
        | exact ihr _

/-- `LPMap1.xcombine`, with the same reuse outcomes as extracted CompCert. -/
def xcombine (f : Option α → Option α → Option α)
    (m1 m2 : PTree.t α) : CombineResult α :=
  match m1, m2 with
  | .Empty, .Empty => .same
  | .Empty, .Nodes m2' => xcombineRight' f m2'
  | .Nodes m1', .Empty => xcombineLeft' f m1'
  | .Nodes m1', .Nodes m2' => xcombineBoth' f m1' m2'

/-- `LPMap1.combine`: materialize a sharing result, reusing an input tree
    whenever `xcombine` proves that it already represents the result. -/
def combine (f : Option α → Option α → Option α)
    (m1 m2 : PTree.t α) : PTree.t α :=
  resultTree m1 m2 (xcombine f m1 m2)

theorem treeAgree_combine (f : Option α → Option α → Option α)
    (hf : f none none = none) (m1 m2 : PTree.t α) :
    treeAgree f m1 m2 (PTree.combine f m1 m2) := by
  intro i
  unfold optEq
  rw [PTree.gcombine f hf]
  exact optEq_refl _

/-- `LPMap1.gxcombine`: correctness of every sharing decision. -/
theorem xcombine_spec (f : Option α → Option α → Option α)
    (hf : f none none = none) (m1 m2 : PTree.t α) :
    XCombineSpec f m1 m2 (xcombine f m1 m2) := by
  cases m1 with
  | Empty =>
      cases m2 with
      | Empty =>
          exact .same (treeAgree_empty f hf) (treeAgree_empty f hf)
      | Nodes m2' =>
          exact rightSpec_xcombineSpec f (.Nodes m2') (xcombineRight' f m2')
            (xcombineRight'_spec f hf m2')
  | Nodes m1' =>
      cases m2 with
      | Empty =>
          exact leftSpec_xcombineSpec f (.Nodes m1') (xcombineLeft' f m1')
            (xcombineLeft'_spec f hf m1')
      | Nodes m2' => exact xcombineBoth'_spec f hf m1' m2'

/-- Any certified result has the pointwise lookup behavior of `f`. -/
theorem resultTree_agree
    (f : Option α → Option α → Option α) (m1 m2 : PTree.t α)
    (r : CombineResult α) (h : XCombineSpec f m1 m2 r) :
    treeAgree f m1 m2 (resultTree m1 m2 r) := by
  cases h with
  | same h1 _ => exact h1
  | same1 h1 => exact h1
  | same2 h2 => exact h2
  | changed m h => exact h

/-- Lookup form of `resultTree_agree`, convenient for dataflow proofs. -/
theorem resultTree_get
    (f : Option α → Option α → Option α) (m1 m2 : PTree.t α)
    (r : CombineResult α) (h : XCombineSpec f m1 m2 r) (i : Pos) :
    optEq (PTree.get i (resultTree m1 m2 r))
      (f (PTree.get i m1) (PTree.get i m2)) :=
  resultTree_agree f m1 m2 r h i

/-- `LPMap1.gcombine`: lookup semantics of the sharing-aware `combine`. -/
theorem gcombine (f : Option α → Option α → Option α)
    (hf : f none none = none) (m1 m2 : PTree.t α) (i : Pos) :
    optEq (PTree.get i (combine f m1 m2))
      (f (PTree.get i m1) (PTree.get i m2)) := by
  exact resultTree_get f m1 m2 (xcombine f m1 m2)
    (xcombine_spec f hf m1 m2) i

/-- `LPMap1.gcombine_bot`: lift `gcombine` through the default-bottom lookup
    used by `LPMap1.get`. -/
theorem gcombine_bot (f : Option α → Option α → Option α)
    (hf : f none none = none) (m1 m2 : PTree.t α) (i : Pos) :
    SemiLattice.eq (get i (combine f m1 m2))
      (match f (PTree.get i m1) (PTree.get i m2) with
       | none => SemiLattice.bot
       | some x => x) := by
  have h := gcombine f hf m1 m2 i
  unfold get
  cases hc : PTree.get i (combine f m1 m2) <;>
    cases hv : f (PTree.get i m1) (PTree.get i m2) <;>
    simp only [hc, hv, optEq] at h ⊢
  all_goals first
    | exact SemiLattice.eq_refl _
    | exact h

/-- `LPMap1.lub`, via CompCert's sharing-aware `combine`. -/
def lub (x y : PTree.t α) : PTree.t α :=
  combine lub_fun x y

/-- `LPMap1.ge_lub_left` (stated pointwise through `get`). -/
theorem ge_lub_left (x y : PTree.t α) (p : Pos) :
    SemiLattice.ge (get p (lub x y)) (get p x) := by
  unfold lub
  apply SemiLattice.ge_trans _
    (match lub_fun (PTree.get p x) (PTree.get p y) with
     | none => SemiLattice.bot
     | some v => v) _
  · exact SemiLattice.ge_refl _ _ (gcombine_bot lub_fun rfl x y p)
  · unfold get
    cases PTree.get p x <;> cases PTree.get p y
    · exact SemiLattice.ge_bot _
    · exact SemiLattice.ge_bot _
    · exact SemiLattice.ge_refl _ _ (SemiLattice.eq_refl _)
    · exact SemiLattice.ge_lub_left _ _

/-- `LPMap1.ge_lub_right` (stated pointwise through `get`). -/
theorem ge_lub_right (x y : PTree.t α) (p : Pos) :
    SemiLattice.ge (get p (lub x y)) (get p y) := by
  unfold lub
  apply SemiLattice.ge_trans _
    (match lub_fun (PTree.get p x) (PTree.get p y) with
     | none => SemiLattice.bot
     | some v => v) _
  · exact SemiLattice.ge_refl _ _ (gcombine_bot lub_fun rfl x y p)
  · unfold get
    cases PTree.get p x <;> cases PTree.get p y
    · exact SemiLattice.ge_bot _
    · exact SemiLattice.ge_refl _ _ (SemiLattice.eq_refl _)
    · exact SemiLattice.ge_bot _
    · exact SemiLattice.ge_lub_right _ _

/-- `Lattice.LPMap1`: semi-lattice of finite maps from positives to a
    semi-lattice `L`, defaulting to `L.bot`; bottoms are not smashed. -/
instance instSemiLattice : SemiLattice (PTree.t α) where
  eq x y := ∀ p, SemiLattice.eq (get p x) (get p y)
  eq_refl x p := SemiLattice.eq_refl _
  eq_sym x y h p := SemiLattice.eq_sym _ _ (h p)
  eq_trans x y z h1 h2 p := SemiLattice.eq_trans _ _ _ (h1 p) (h2 p)
  beq x y := PTree.beq SemiLattice.beq x y
  beq_correct x y h p := by
    have hp := (PTree.beq_correct SemiLattice.beq x y).mp h p
    unfold get
    revert hp
    cases PTree.get p x <;> cases PTree.get p y <;> intro hp
    · exact SemiLattice.eq_refl _
    · exact hp.elim
    · exact hp.elim
    · exact SemiLattice.beq_correct _ _ hp
  ge x y := ∀ p, SemiLattice.ge (get p x) (get p y)
  ge_refl x y h p := SemiLattice.ge_refl _ _ (h p)
  ge_trans x y z h1 h2 p := SemiLattice.ge_trans _ _ _ (h1 p) (h2 p)
  bot := PTree.empty α
  ge_bot x p := SemiLattice.ge_bot _
  lub := lub
  ge_lub_left := ge_lub_left
  ge_lub_right := ge_lub_right

/-! ### Focused executable parity guards

These exercise all four extracted `xcombine` outcomes and a rebuilt union.
-/

private def sharingGuardLeft : PTree.t Bool :=
  PTree.set .xH true (PTree.empty Bool)

private def sharingGuardFalse : PTree.t Bool :=
  PTree.set .xH false (PTree.empty Bool)

private def sharingGuardRight : PTree.t Bool :=
  PTree.set (.xO .xH) true (PTree.empty Bool)

#guard
  match xcombine lub_fun (PTree.empty Bool) (PTree.empty Bool) with
  | .same => true
  | _ => false

#guard
  match xcombine lub_fun sharingGuardLeft (PTree.empty Bool) with
  | .same1 => true
  | _ => false

#guard
  match xcombine lub_fun (PTree.empty Bool) sharingGuardRight with
  | .same2 => true
  | _ => false

#guard
  match xcombine lub_fun sharingGuardLeft sharingGuardLeft with
  | .same => true
  | _ => false

#guard
  match xcombine lub_fun sharingGuardLeft sharingGuardFalse with
  | .same1 => true
  | _ => false

#guard
  match xcombine lub_fun sharingGuardFalse sharingGuardLeft with
  | .same2 => true
  | _ => false

#guard
  match xcombine lub_fun sharingGuardLeft sharingGuardRight with
  | .changed _ => true
  | _ => false

#guard PTree.get .xH (combine lub_fun sharingGuardLeft sharingGuardRight) == some true
#guard PTree.get (.xO .xH) (combine lub_fun sharingGuardLeft sharingGuardRight) == some true

end LPMap1

/-! ## Semi-lattice over maps with top, bottoms smashed
    (`Lattice.LPMap`) -/

/-- Carrier of `Lattice.LPMap` (Coq `LPMap.t'`): either everything is
    `bot`, or the map is `top` except at finitely many keys. -/
inductive LPMap (α : Type u) : Type u where
  | Bot : LPMap α
  | Top_except : PTree.t α → LPMap α

namespace LPMap

variable {α : Type u} [L : SemiLatticeWithTop α]

/-- `LPMap.get`. -/
def get (p : Pos) : LPMap α → α
  | .Bot => SemiLattice.bot
  | .Top_except m =>
    match PTree.get p m with
    | none => SemiLatticeWithTop.top
    | some v => v

/-- `LPMap.set`: `bot` values smash the whole map to `Bot`; `top` values
    are stored as absent bindings. -/
def set (p : Pos) (v : α) : LPMap α → LPMap α
  | .Bot => .Bot
  | .Top_except m =>
    if SemiLattice.beq v (SemiLattice.bot : α) then .Bot
    else
      .Top_except
        (if SemiLattice.beq v (SemiLatticeWithTop.top : α) then
           PTree.remove p m
         else PTree.set p v m)

/-- `LPMap.get_bot`. -/
theorem get_bot (p : Pos) : get p (.Bot : LPMap α) = (SemiLattice.bot : α) :=
  rfl

/-- `LPMap.get_top`. -/
theorem get_top (p : Pos) :
    get p (.Top_except (PTree.empty α)) = (SemiLatticeWithTop.top : α) :=
  rfl

/-- `LPMap.gsspec`. -/
theorem gsspec (p : Pos) (v : α) (x : LPMap α) (q : Pos)
    (hx : x ≠ .Bot) (hv : ¬ SemiLattice.eq v (SemiLattice.bot : α)) :
    SemiLattice.eq (get q (set p v x)) (if q = p then v else get q x) := by
  cases x with
  | Bot => exact absurd rfl hx
  | Top_except m =>
    simp only [set]
    have hb : ¬ SemiLattice.beq v (SemiLattice.bot : α) = true := fun h =>
      hv (SemiLattice.beq_correct _ _ h)
    rw [if_neg hb]
    by_cases ht : SemiLattice.beq v (SemiLatticeWithTop.top : α) = true
    · rw [if_pos ht]
      by_cases hq : q = p
      · subst hq
        rw [if_pos rfl]
        simp only [get]
        rw [PTree.grs]
        exact SemiLattice.eq_sym _ _ (SemiLattice.beq_correct _ _ ht)
      · rw [if_neg hq]
        simp only [get]
        rw [PTree.gro q p m hq]
        exact SemiLattice.eq_refl _
    · rw [if_neg ht]
      by_cases hq : q = p
      · subst hq
        rw [if_pos rfl]
        simp only [get]
        rw [PTree.gss]
        exact SemiLattice.eq_refl _
      · rw [if_neg hq]
        simp only [get]
        rw [PTree.gso q p v m hq]
        exact SemiLattice.eq_refl _

/-- `LPMap.opt_lub`: the lub, with `top` results smashed to `none`. -/
def opt_lub (x y : α) : Option α :=
  if SemiLattice.beq (SemiLattice.lub x y) (SemiLatticeWithTop.top : α) then
    none
  else some (SemiLattice.lub x y)

/-- The combining function of `LPMap.lub` (default is `top`, so a `none`
    on either side lubs to `top`, i.e. `none`). -/
def lub_fun : Option α → Option α → Option α
  | some u, some v => opt_lub u v
  | some _, none => none
  | none, some _ => none
  | none, none => none

/-- `LPMap.lub`. -/
def lub : LPMap α → LPMap α → LPMap α
  | .Bot, y => y
  | .Top_except m, .Bot => .Top_except m
  | .Top_except m, .Top_except n => .Top_except (LPMap1.combine lub_fun m n)

/-- `LPMap.gcombine_top`: lift `LPMap1.gcombine` through the default-top
    lookup used by `LPMap.get`. -/
theorem gcombine_top (f : Option α → Option α → Option α)
    (hf : f none none = none) (m1 m2 : PTree.t α) (i : Pos) :
    SemiLattice.eq (get i (.Top_except (LPMap1.combine f m1 m2)))
      (match f (PTree.get i m1) (PTree.get i m2) with
       | none => SemiLatticeWithTop.top
       | some x => x) := by
  have h := LPMap1.gcombine f hf m1 m2 i
  simp only [get]
  cases hc : PTree.get i (LPMap1.combine f m1 m2) <;>
    cases hv : f (PTree.get i m1) (PTree.get i m2) <;>
    simp only [hc, hv, LPMap1.optEq] at h ⊢
  all_goals first
    | exact SemiLattice.eq_refl _
    | exact h

/-- `LPMap.ge_lub_left` (stated pointwise through `get`). -/
theorem ge_lub_left (x y : LPMap α) (p : Pos) :
    SemiLattice.ge (get p (lub x y)) (get p x) := by
  cases x with
  | Bot => exact SemiLattice.ge_bot _
  | Top_except m =>
    cases y with
    | Bot => exact SemiLattice.ge_refl _ _ (SemiLattice.eq_refl _)
    | Top_except n =>
      show SemiLattice.ge (get p (.Top_except (LPMap1.combine lub_fun m n)))
        (get p (.Top_except m))
      apply SemiLattice.ge_trans _
        (match lub_fun (PTree.get p m) (PTree.get p n) with
         | none => SemiLatticeWithTop.top
         | some v => v) _
      · exact SemiLattice.ge_refl _ _ (gcombine_top lub_fun rfl m n p)
      · simp only [get]
        cases PTree.get p m <;> cases PTree.get p n
        · exact SemiLatticeWithTop.ge_top _
        · exact SemiLatticeWithTop.ge_top _
        · exact SemiLatticeWithTop.ge_top _
        · rename_i u v
          show SemiLattice.ge
            (match opt_lub u v with
             | none => SemiLatticeWithTop.top
             | some w => w) u
          unfold opt_lub
          by_cases hb :
              SemiLattice.beq (SemiLattice.lub u v)
                (SemiLatticeWithTop.top : α) = true
          · rw [if_pos hb]; exact SemiLatticeWithTop.ge_top _
          · rw [if_neg hb]; exact SemiLattice.ge_lub_left _ _

/-- `LPMap.ge_lub_right` (stated pointwise through `get`). -/
theorem ge_lub_right (x y : LPMap α) (p : Pos) :
    SemiLattice.ge (get p (lub x y)) (get p y) := by
  cases x with
  | Bot => exact SemiLattice.ge_refl _ _ (SemiLattice.eq_refl _)
  | Top_except m =>
    cases y with
    | Bot => exact SemiLattice.ge_bot _
    | Top_except n =>
      show SemiLattice.ge (get p (.Top_except (LPMap1.combine lub_fun m n)))
        (get p (.Top_except n))
      apply SemiLattice.ge_trans _
        (match lub_fun (PTree.get p m) (PTree.get p n) with
         | none => SemiLatticeWithTop.top
         | some v => v) _
      · exact SemiLattice.ge_refl _ _ (gcombine_top lub_fun rfl m n p)
      · simp only [get]
        cases PTree.get p m <;> cases PTree.get p n
        · exact SemiLatticeWithTop.ge_top _
        · exact SemiLatticeWithTop.ge_top _
        · exact SemiLatticeWithTop.ge_top _
        · rename_i u v
          show SemiLattice.ge
            (match opt_lub u v with
             | none => SemiLatticeWithTop.top
             | some w => w) v
          unfold opt_lub
          by_cases hb :
              SemiLattice.beq (SemiLattice.lub u v)
                (SemiLatticeWithTop.top : α) = true
          · rw [if_pos hb]; exact SemiLatticeWithTop.ge_top _
          · rw [if_neg hb]; exact SemiLattice.ge_lub_right _ _

/-- `Lattice.LPMap`: semi-lattice with top of finite maps from positives
    to a semi-lattice-with-top `L`, defaulting to `L.top`; bottoms are
    smashed. -/
instance instSemiLatticeWithTop : SemiLatticeWithTop (LPMap α) where
  eq x y := ∀ p, SemiLattice.eq (get p x) (get p y)
  eq_refl x p := SemiLattice.eq_refl _
  eq_sym x y h p := SemiLattice.eq_sym _ _ (h p)
  eq_trans x y z h1 h2 p := SemiLattice.eq_trans _ _ _ (h1 p) (h2 p)
  beq x y :=
    match x, y with
    | .Bot, .Bot => true
    | .Bot, .Top_except _ => false
    | .Top_except _, .Bot => false
    | .Top_except m, .Top_except n => PTree.beq SemiLattice.beq m n
  beq_correct x y h p := by
    cases x <;> cases y
    · exact SemiLattice.eq_refl _
    · exact Bool.noConfusion h
    · exact Bool.noConfusion h
    · rename_i m n
      have hp := (PTree.beq_correct (SemiLattice.beq (α := α)) m n).mp h p
      simp only [get]
      revert hp
      cases PTree.get p m <;> cases PTree.get p n <;> intro hp
      · exact SemiLattice.eq_refl _
      · exact hp.elim
      · exact hp.elim
      · exact SemiLattice.beq_correct _ _ hp
  ge x y := ∀ p, SemiLattice.ge (get p x) (get p y)
  ge_refl x y h p := SemiLattice.ge_refl _ _ (h p)
  ge_trans x y z h1 h2 p := SemiLattice.ge_trans _ _ _ (h1 p) (h2 p)
  bot := .Bot
  ge_bot x p := SemiLattice.ge_bot _
  lub := lub
  ge_lub_left := ge_lub_left
  ge_lub_right := ge_lub_right
  top := .Top_except (PTree.empty α)
  ge_top x p := SemiLatticeWithTop.ge_top _

end LPMap

end LCC
