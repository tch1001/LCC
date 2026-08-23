/-
  LCC — Lean C Compiler
  Kernel-reducible replacement for the fragments of the Coq stdlib's
  `FSetAVL.Make` / `FMapAVL.Make` functors used by MenhirLib
  (`Validator_complete.v` instantiates them as `TerminalSet` and
  `StateProdPosMap`; `Interpreter_complete.v` consumes the lemmas).

  Design notes:
  - The Coq validators are checked by `vm_compute`; LCC must check them by
    kernel reduction (`native_decide` is banned).  `Std.TreeMap` reduces
    too slowly in the kernel (~30s for 4000 inserts, times out at 16000 on
    this machine), so this file implements a bare AVL tree (`Raw`) with
    plain structural recursion — measured ~2× faster and it scales.
  - MenhirLib only ever needs the *soundness* direction of each membership
    lemma (`mem_2`, `subset_2`, `find_2`, …), never completeness
    (`mem_1`).  Soundness holds for arbitrary trees, so no binary-search
    invariant is tracked anywhere: balancing is purely an efficiency
    device, and every lemma is proved by plain structural induction.
    If a later wave needs `mem_1`/`subset_1`, a sortedness invariant will
    have to be added.
  - The set/map orders come from `Comparable` instances directly, playing
    the role of Coq's `OrderedType_from_ComparableM` bridge functors
    (see `LCC/MenhirLib/Alphabet.lean`).
  - Lemmas about insertion require the comparison to decide Leibniz
    equality (Coq gets this from `ComparableLeibnizEq` in the same
    places); they take the corresponding hypothesis `hleib` explicitly at
    the `Raw` level and a `[ComparableLeibnizEq A]` instance at the
    `FSet`/`FMap` level.
-/
import LCC.MenhirLib.Alphabet

namespace LCC.MenhirLib

/-- A bare AVL tree.  `h` caches the height (`FSetAVL.Raw.tree`). -/
inductive Raw (α : Type) : Type where
  | leaf
  | node (l : Raw α) (x : α) (h : Nat) (r : Raw α)

namespace Raw

variable {α β : Type}

/-- Height of a tree (cached at nodes). -/
def height : Raw α → Nat
  | .leaf => 0
  | .node _ _ h _ => h

/-- Smart node constructor recomputing the height. -/
def mk (l : Raw α) (x : α) (r : Raw α) : Raw α :=
  .node l x (Nat.succ (Nat.max (height l) (height r))) r

/-- Rebalancing constructor (single/double rotations, as in
    `FSetAVL.bal`).  No invariant is tracked: on ill-formed input it
    still returns a tree with the same inorder traversal. -/
def bal (l : Raw α) (x : α) (r : Raw α) : Raw α :=
  if height l > height r + 1 then
    match l with
    | .leaf => mk l x r
    | .node ll lx _ lr =>
      if height ll ≥ height lr then
        mk ll lx (mk lr x r)
      else
        match lr with
        | .leaf => mk l x r
        | .node lrl lrx _ lrr => mk (mk ll lx lrl) lrx (mk lrr x r)
  else if height r > height l + 1 then
    match r with
    | .leaf => mk l x r
    | .node rl rx _ rr =>
      if height rr ≥ height rl then
        mk (mk l x rl) rx rr
      else
        match rl with
        | .leaf => mk l x r
        | .node rll rlx _ rlr => mk (mk l x rll) rlx (mk rlr rx rr)
  else mk l x r

/-- Insert-or-replace, ordered by `cmp` (`FSetAVL.add` /
    `FMapAVL.add`).  On `.eq` the stored element is replaced by the new
    one (this is what makes `FMap.add` update bindings). -/
def insert (cmp : α → α → Ordering) (x : α) : Raw α → Raw α
  | .leaf => .node .leaf x 1 .leaf
  | .node l k h r =>
    match cmp x k with
    | .lt => bal (insert cmp x l) k r
    | .eq => .node l x h r
    | .gt => bal l k (insert cmp x r)

/-- Search guided by an `Ordering`-valued probe: `f k` says how the
    searched-for element compares to `k` (`.lt`: it is to the left).
    Generalizes `FSetAVL.mem` / `FMapAVL.find`. -/
def findP (f : α → Ordering) : Raw α → Option α
  | .leaf => none
  | .node l k _ r =>
    match f k with
    | .lt => findP f l
    | .eq => some k
    | .gt => findP f r

/-- Inorder fold (`FSetAVL.fold` / `FMapAVL.fold`). -/
def fold (f : α → β → β) : Raw α → β → β
  | .leaf, acc => acc
  | .node l x _ r, acc => fold f r (f x (fold f l acc))

/-- Inorder traversal, accumulator-passing (`FSetAVL.elements`). -/
def toListAux : Raw α → List α → List α
  | .leaf, acc => acc
  | .node l x _ r, acc => toListAux l (x :: toListAux r acc)

/-- Inorder traversal. -/
def toList (t : Raw α) : List α :=
  toListAux t []

theorem toListAux_eq (t : Raw α) (acc : List α) :
    toListAux t acc = toList t ++ acc := by
  induction t generalizing acc with
  | leaf => rfl
  | node l x h r ihl ihr =>
    show toListAux l (x :: toListAux r acc) = toListAux l (x :: toListAux r []) ++ acc
    simp only [ihl, ihr]
    simp [List.append_assoc]

@[simp] theorem toList_leaf : toList (.leaf : Raw α) = [] := rfl

@[simp] theorem toList_node (l : Raw α) (x : α) (h : Nat) (r : Raw α) :
    toList (.node l x h r) = toList l ++ x :: toList r := by
  show toListAux l (x :: toListAux r []) = toList l ++ x :: toList r
  rw [toListAux_eq l, toListAux_eq r]
  simp

@[simp] theorem toList_mk (l : Raw α) (x : α) (r : Raw α) :
    toList (mk l x r) = toList l ++ x :: toList r := by
  simp [mk]

/-- Rotations preserve the inorder traversal. -/
theorem toList_bal (l : Raw α) (x : α) (r : Raw α) :
    toList (bal l x r) = toList l ++ x :: toList r := by
  unfold bal
  repeat' split
  all_goals simp [List.append_assoc]

variable {cmp : α → α → Ordering}

/-- The inserted element is in the result. -/
theorem mem_insert_self (x : α) (t : Raw α) :
    x ∈ toList (insert cmp x t) := by
  induction t with
  | leaf => simp [insert]
  | node l k h r ihl ihr =>
    simp only [insert]
    cases hc : cmp x k <;> simp only []
    · rw [toList_bal]; simp only [List.mem_append]; exact Or.inl ihl
    · simp
    · rw [toList_bal]; simp only [List.mem_append, List.mem_cons]
      exact Or.inr (Or.inr ihr)

/-- Insertion preserves existing elements (needs Leibniz-deciding
    comparison, because `.eq` replaces the stored element). -/
theorem mem_insert_of_mem (hleib : ∀ a b : α, cmp a b = .eq → a = b)
    {y : α} (x : α) {t : Raw α} (hy : y ∈ toList t) :
    y ∈ toList (insert cmp x t) := by
  induction t with
  | leaf => exact absurd hy (List.not_mem_nil)
  | node l k h r ihl ihr =>
    rw [toList_node] at hy
    simp only [List.mem_append, List.mem_cons] at hy
    simp only [insert]
    cases hc : cmp x k <;> simp only []
    · rw [toList_bal]; simp only [List.mem_append, List.mem_cons]
      rcases hy with hy | hy | hy
      · exact Or.inl (ihl hy)
      · exact Or.inr (Or.inl hy)
      · exact Or.inr (Or.inr hy)
    · have hxk : x = k := hleib _ _ hc
      subst hxk
      rw [toList_node]
      simp only [List.mem_append, List.mem_cons]
      exact hy
    · rw [toList_bal]; simp only [List.mem_append, List.mem_cons]
      rcases hy with hy | hy | hy
      · exact Or.inl hy
      · exact Or.inr (Or.inl hy)
      · exact Or.inr (Or.inr (ihr hy))

/-- Insertion introduces no element other than the inserted one. -/
theorem mem_of_mem_insert {y x : α} {t : Raw α}
    (hy : y ∈ toList (insert cmp x t)) :
    y = x ∨ y ∈ toList t := by
  induction t with
  | leaf => simpa [insert] using hy
  | node l k h r ihl ihr =>
    rw [toList_node]
    simp only [insert] at hy
    cases hc : cmp x k <;> rw [hc] at hy <;> simp only [] at hy
    · rw [toList_bal] at hy
      simp only [List.mem_append, List.mem_cons] at hy ⊢
      rcases hy with hy | hy | hy
      · rcases ihl hy with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl hy))
      · exact Or.inr (Or.inr (Or.inr hy))
    · rw [toList_node] at hy
      simp only [List.mem_append, List.mem_cons] at hy ⊢
      rcases hy with hy | hy | hy
      · exact Or.inr (Or.inl hy)
      · exact Or.inl hy
      · exact Or.inr (Or.inr (Or.inr hy))
    · rw [toList_bal] at hy
      simp only [List.mem_append, List.mem_cons] at hy ⊢
      rcases hy with hy | hy | hy
      · exact Or.inr (Or.inl hy)
      · exact Or.inr (Or.inr (Or.inl hy))
      · rcases ihr hy with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inr h))

/-- A successful probed search returns an element of the tree on which
    the probe answered `.eq`. -/
theorem findP_some {f : α → Ordering} {t : Raw α} {y : α}
    (h : findP f t = some y) :
    y ∈ toList t ∧ f y = .eq := by
  induction t with
  | leaf => exact absurd h (by simp [findP])
  | node l k hh r ihl ihr =>
    simp only [findP] at h
    rw [toList_node]
    cases hc : f k <;> rw [hc] at h <;> simp only [] at h
    · rcases ihl h with ⟨hmem, heq⟩
      exact ⟨by simp [hmem], heq⟩
    · cases h
      exact ⟨by simp, hc⟩
    · rcases ihr h with ⟨hmem, heq⟩
      exact ⟨by simp [hmem], heq⟩

/-- `fold` is the left fold over the inorder traversal
    (`FSetAVL.fold_1` / `FMapAVL.fold_1`). -/
theorem fold_eq (f : α → β → β) (t : Raw α) (init : β) :
    fold f t init = (toList t).foldl (fun acc x => f x acc) init := by
  induction t generalizing init with
  | leaf => rfl
  | node l x h r ihl ihr =>
    simp only [fold, toList_node, List.foldl_append, List.foldl_cons, ihl, ihr]

/-! ### Folding insertions (used for `FSet.union`) -/

/-- Elements of the accumulator survive folding insertions. -/
theorem mem_foldins_of_mem_acc (hleib : ∀ a b : α, cmp a b = .eq → a = b)
    {y : α} {t acc : Raw α} (hy : y ∈ toList acc) :
    y ∈ toList (fold (fun x a => insert cmp x a) t acc) := by
  induction t generalizing acc with
  | leaf => exact hy
  | node l x h r ihl ihr =>
    exact ihr (mem_insert_of_mem hleib x (ihl hy))

/-- Elements of the folded tree end up in the result. -/
theorem mem_foldins_of_mem (hleib : ∀ a b : α, cmp a b = .eq → a = b)
    {y : α} {t acc : Raw α} (hy : y ∈ toList t) :
    y ∈ toList (fold (fun x a => insert cmp x a) t acc) := by
  induction t generalizing acc with
  | leaf => exact absurd hy (List.not_mem_nil)
  | node l x h r ihl ihr =>
    rw [toList_node] at hy
    simp only [List.mem_append, List.mem_cons] at hy
    simp only [fold]
    rcases hy with hy | hy | hy
    · exact mem_foldins_of_mem_acc hleib
        (mem_insert_of_mem hleib x (ihl hy))
    · subst hy
      exact mem_foldins_of_mem_acc hleib (mem_insert_self y _)
    · exact ihr hy

/-- Folding insertions introduces no foreign elements. -/
theorem mem_of_mem_foldins {y : α} {t acc : Raw α}
    (hy : y ∈ toList (fold (fun x a => insert cmp x a) t acc)) :
    y ∈ toList t ∨ y ∈ toList acc := by
  induction t generalizing acc with
  | leaf => exact Or.inr hy
  | node l x h r ihl ihr =>
    rw [toList_node]
    simp only [fold] at hy
    simp only [List.mem_append, List.mem_cons]
    rcases ihr hy with hy' | hy'
    · exact Or.inl (Or.inr (Or.inr hy'))
    · rcases mem_of_mem_insert hy' with h | h
      · exact Or.inl (Or.inr (Or.inl h))
      · rcases ihl h with h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inr h

end Raw

/-! ## `FSet`: finite sets over a `Comparable` (Coq `FSetAVL.Make`) -/

/-- Finite sets of `A`, ordered by the `Comparable A` instance. -/
def FSet (A : Type) [Comparable A] : Type := Raw A

namespace FSet

variable {A : Type} [Comparable A] {β : Type}

/-- `FSetAVL.empty`. -/
def empty : FSet A := Raw.leaf

/-- `FSetAVL.elements` (inorder listing). -/
def elements (s : FSet A) : List A := Raw.toList s

/-- `FSetAVL.In`.  Because only soundness lemmas are needed, plain list
    membership of the traversal is the right notion (Coq uses `InA eq`,
    which collapses to this for Leibniz `eq`). -/
def In (x : A) (s : FSet A) : Prop := x ∈ elements s

/-- `FSetAVL.Subset`. -/
def Subset (s1 s2 : FSet A) : Prop := ∀ a : A, In a s1 → In a s2

/-- `FSetAVL.mem`. -/
def mem (x : A) (s : FSet A) : Bool :=
  (Raw.findP (Comparable.compare x) s).isSome

/-- `FSetAVL.add`. -/
def add (x : A) (s : FSet A) : FSet A :=
  Raw.insert Comparable.compare x s

/-- `FSetAVL.singleton`. -/
def singleton (x : A) : FSet A := add x empty

/-- `FSetAVL.union` (fold-insert of `s1` into `s2`). -/
def union (s1 s2 : FSet A) : FSet A :=
  Raw.fold (fun x a => Raw.insert Comparable.compare x a) s1 s2

/-- `FSetAVL.subset`. -/
def subset (s1 s2 : FSet A) : Bool :=
  (elements s1).all fun x => mem x s2

/-- `FSetAVL.fold`. -/
def fold (f : A → β → β) (s : FSet A) (init : β) : β :=
  Raw.fold f s init

section Lemmas

variable [ComparableLeibnizEq A]

private theorem hleib : ∀ a b : A, Comparable.compare a b = .eq → a = b :=
  fun a b h => compare_eq a b h

omit [ComparableLeibnizEq A] in
/-- `FSetAVL.empty_1`. -/
theorem empty_1 {x : A} : ¬ In x (empty : FSet A) := by
  intro h; exact List.not_mem_nil h

omit [ComparableLeibnizEq A] in
/-- `FSetAVL.elements_1` (with Leibniz equality, `InA` is `∈`). -/
theorem elements_1 {x : A} {s : FSet A} (h : In x s) : x ∈ elements s := h

/-- `FSetAVL.mem_2`. -/
theorem mem_2 {x : A} {s : FSet A} (h : mem x s = true) : In x s := by
  unfold mem at h
  cases hf : Raw.findP (Comparable.compare x) s with
  | none => rw [hf] at h; exact Bool.noConfusion h
  | some y =>
    rcases Raw.findP_some hf with ⟨hmem, heq⟩
    have hxy : x = y := compare_eq x y heq
    subst hxy
    exact hmem

omit [ComparableLeibnizEq A] in
/-- `FSetAVL.add_1`. -/
theorem add_1 {x y : A} (s : FSet A) (h : x = y) : In y (add x s) := by
  subst h; exact Raw.mem_insert_self x s

/-- `FSetAVL.add_2`. -/
theorem add_2 {y : A} (x : A) {s : FSet A} (h : In y s) : In y (add x s) :=
  Raw.mem_insert_of_mem hleib x h

omit [ComparableLeibnizEq A] in
/-- `FSetAVL.add_3`. -/
theorem add_3 {x y : A} {s : FSet A} (hne : x ≠ y) (h : In y (add x s)) :
    In y s := by
  rcases Raw.mem_of_mem_insert h with h' | h'
  · exact absurd h'.symm hne
  · exact h'

omit [ComparableLeibnizEq A] in
/-- `FSetAVL.singleton_2`. -/
theorem singleton_2 {x y : A} (h : x = y) : In y (singleton x) :=
  add_1 empty h

omit [ComparableLeibnizEq A] in
/-- `FSetAVL.union_1`. -/
theorem union_1 {x : A} {s1 s2 : FSet A} (h : In x (union s1 s2)) :
    In x s1 ∨ In x s2 :=
  Raw.mem_of_mem_foldins h

/-- `FSetAVL.union_2`. -/
theorem union_2 {x : A} {s1 : FSet A} (s2 : FSet A) (h : In x s1) :
    In x (union s1 s2) :=
  Raw.mem_foldins_of_mem hleib h

/-- `FSetAVL.union_3`. -/
theorem union_3 {x : A} (s1 : FSet A) {s2 : FSet A} (h : In x s2) :
    In x (union s1 s2) :=
  Raw.mem_foldins_of_mem_acc hleib h

/-- `FSetAVL.subset_2`. -/
theorem subset_2 {s1 s2 : FSet A} (h : subset s1 s2 = true) :
    Subset s1 s2 := by
  intro a ha
  unfold subset at h
  rw [List.all_eq_true] at h
  exact mem_2 (h a (elements_1 ha))

end Lemmas

/-- `FSetAVL.fold_1`. -/
theorem fold_1 (f : A → β → β) (s : FSet A) (init : β) :
    fold f s init = (elements s).foldl (fun acc x => f x acc) init :=
  Raw.fold_eq f s init

end FSet

/-! ## `FMap`: finite maps over a `Comparable` key (Coq `FMapAVL.Make`) -/

/-- Finite maps from `A` to `B`, ordered by the `Comparable A` instance
    on keys.  Represented as a tree of key/value pairs compared on the
    key only, so `Raw.insert`'s replace-on-`.eq` is exactly binding
    update. -/
def FMap (A B : Type) [Comparable A] : Type := Raw (A × B)

namespace FMap

variable {A B C : Type} [Comparable A]

/-- Key-only comparison on bindings. -/
def keyCompare (p q : A × B) : Ordering := Comparable.compare p.1 q.1

/-- `FMapAVL.empty`. -/
def empty : FMap A B := Raw.leaf

/-- `FMapAVL.add`. -/
def add (k : A) (v : B) (m : FMap A B) : FMap A B :=
  Raw.insert keyCompare (k, v) m

/-- `FMapAVL.find`. -/
def find (k : A) (m : FMap A B) : Option B :=
  (Raw.findP (fun p => Comparable.compare k p.1) m).map (·.2)

/-- `FMapAVL.fold`. -/
def fold (f : A → B → C → C) (m : FMap A B) (init : C) : C :=
  Raw.fold (fun p acc => f p.1 p.2 acc) m init

/-- `FMapAVL.elements` (bindings in inorder). -/
def elements (m : FMap A B) : List (A × B) := Raw.toList m

/-- Combination of `FMapAVL.find_2` and `FMapAVL.elements_1`: a
    successful lookup is one of the listed bindings (with Leibniz
    equality on keys, `InA eq_key_elt` is `∈`). -/
theorem find_2 [ComparableLeibnizEq A] {k : A} {v : B} {m : FMap A B}
    (h : find k m = some v) : (k, v) ∈ elements m := by
  unfold find at h
  cases hf : Raw.findP (fun p => Comparable.compare k p.1) m with
  | none => rw [hf] at h; simp at h
  | some p =>
    rw [hf] at h
    rcases Raw.findP_some hf with ⟨hmem, heq⟩
    have hk : k = p.1 := compare_eq _ _ heq
    have hv : v = p.2 := by
      simp only [Option.map_some] at h
      exact (Option.some.inj h).symm
    rw [hk, hv]
    exact hmem

/-- `FMapAVL.fold_1`. -/
theorem fold_1 (f : A → B → C → C) (m : FMap A B) (init : C) :
    fold f m init = (elements m).foldl (fun acc p => f p.1 p.2 acc) init :=
  Raw.fold_eq _ m init

end FMap

/-! ## Tests (kernel-reduction evidence)

    The generated parser must check `safe_validator … = true` /
    `complete_validator … = true` by kernel reduction, and those
    validators are built on these sets/maps.  Each `example` below is
    closed by `rfl`, i.e. by kernel reduction alone. -/

section Tests

example : FSet.mem 3 (FSet.add 3 (FSet.add 1 (FSet.add 2 (FSet.empty : FSet Nat)))) = true := by rfl
example : FSet.mem 7 (FSet.add 3 (FSet.add 1 (FSet.empty : FSet Nat))) = false := by rfl
example : FSet.subset (FSet.add 1 (FSet.add 3 FSet.empty))
    (FSet.add 3 (FSet.add 2 (FSet.add 1 (FSet.empty : FSet Nat)))) = true := by rfl
example : FSet.subset (FSet.add 5 FSet.empty) (FSet.add 3 (FSet.empty : FSet Nat)) = false := by rfl
example : FMap.find 2 (FMap.add 2 10 (FMap.add 1 20 (FMap.empty : FMap Nat Nat))) = some 10 := by rfl
example : (FSet.elements (FSet.union (FSet.add 4 (FSet.add 1 FSet.empty))
    (FSet.add 2 (FSet.empty : FSet Nat)))) = [1, 2, 4] := by rfl

end Tests

end LCC.MenhirLib
