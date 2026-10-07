/-
  LCC — Lean C Compiler
  Port of the client-visible part of CompCert `lib/Heaps.v`.

  CompCert implements `SplayHeapSet` with Okasaki's splay partitioning.  This
  port uses the same partitioning insertion, including duplicate elimination,
  and keeps the same abstract set API and proved specifications.
-/
import LCC.Lib.Ordered

namespace LCC

namespace SplayHeapSet

/-! ## Raw ordered heaps -/

namespace Raw

/-- The raw binary tree underlying an ordered heap set. -/
inductive heap (α : Type u) where
  | empty
  | node (left : heap α) (value : α) (right : heap α)

variable {α : Type u} [O : OrderedType α]

/-- Membership in a raw heap.  This is CompCert `SplayHeapSet.R.In`. -/
def mem (x : α) : heap α → Prop
  | .empty => False
  | .node l y r => mem x l ∨ x = y ∨ mem x r

/-- Every element of `h` is strictly below `x`. -/
def ltHeap (h : heap α) (x : α) : Prop :=
  ∀ y, mem y h → O.lt y x

/-- Every element of `h` is strictly above `x`. -/
def gtHeap (h : heap α) (x : α) : Prop :=
  ∀ y, mem y h → O.lt x y

/-- Binary-search-tree invariant. -/
def bst : heap α → Prop
  | .empty => True
  | .node l x r => bst l ∧ bst r ∧ ltHeap l x ∧ gtHeap r x

/-- Split a search tree around `pivot`, using Okasaki's top-down splay
    partitioning.  The first result contains values below `pivot`; the second
    contains values above it.  A value equal to `pivot` is omitted. -/
def partition (pivot : α) : heap α → heap α × heap α
  | .empty => (.empty, .empty)
  | h@(.node a x b) =>
      match O.compare x pivot with
      | .eq => (a, b)
      | .lt =>
          match b with
          | .empty => (h, .empty)
          | .node b₁ y b₂ =>
              match O.compare y pivot with
              | .eq => (.node a x b₁, b₂)
              | .lt =>
                  let (small, big) := partition pivot b₂
                  (.node (.node a x b₁) y small, big)
              | .gt =>
                  let (small, big) := partition pivot b₁
                  (.node a x small, .node big y b₂)
      | .gt =>
          match a with
          | .empty => (.empty, h)
          | .node a₁ y a₂ =>
              match O.compare y pivot with
              | .eq => (a₁, .node a₂ x b)
              | .lt =>
                  let (small, big) := partition pivot a₂
                  (.node a₁ y small, .node big x b)
              | .gt =>
                  let (small, big) := partition pivot a₁
                  (small, .node big y (.node a₂ x b))

/-- Splay-heap insertion with duplicate elimination. -/
def insert (x : α) (h : heap α) : heap α :=
  let (small, big) := partition x h
  .node small x big

/-- Find the leftmost element. -/
def findMin : heap α → Option α
  | .empty => none
  | .node .empty x _ => some x
  | .node l _ _ => findMin l

/-- Remove the leftmost element. -/
def deleteMin : heap α → heap α
  | .empty => .empty
  | .node .empty _ r => r
  | .node (.node .empty _ b) y c => .node b y c
  | .node (.node a x b) y c => .node (deleteMin a) x (.node b y c)

/-- Find the rightmost element. -/
def findMax : heap α → Option α
  | .empty => none
  | .node _ x .empty => some x
  | .node _ _ r => findMax r

/-- Remove the rightmost element. -/
def deleteMax : heap α → heap α
  | .empty => .empty
  | .node l _ .empty => l
  | .node b x (.node c _ .empty) => .node b x c
  | .node a x (.node b y c) => .node (.node a x b) y (deleteMax c)

/-! ### Membership and invariant lemmas -/

/-- Each output of `partition` contains only elements of its input. -/
theorem partition_subset (pivot : α) (h : heap α) (z : α) :
    (mem z (partition pivot h).1 → mem z h) ∧
    (mem z (partition pivot h).2 → mem z h) := by
  fun_induction partition pivot h <;> simp_all [mem] <;> grind

theorem partition_fst_subset {pivot : α} {h small big : heap α}
    (hp : partition pivot h = (small, big)) {z : α} (hz : mem z small) : mem z h := by
  have hs := (partition_subset pivot h z).1
  rw [hp] at hs
  exact hs hz

theorem partition_snd_subset {pivot : α} {h small big : heap α}
    (hp : partition pivot h = (small, big)) {z : α} (hz : mem z big) : mem z h := by
  have hs := (partition_subset pivot h z).2
  rw [hp] at hs
  exact hs hz

/-- Apart from the pivot, `partition` preserves every input element. -/
theorem mem_partition (pivot : α) (h : heap α) (z : α) (hne : z ≠ pivot) :
    mem z h ↔ mem z (partition pivot h).1 ∨ mem z (partition pivot h).2 := by
  fun_induction partition pivot h <;> simp_all [mem] <;>
    grind [OrderedType.compare_eq]

/-- Raw membership characterization of insertion. -/
theorem mem_insert (x : α) (h : heap α) (y : α) :
    mem y (insert x h) ↔ y = x ∨ mem y h := by
  simp only [insert, mem]
  constructor
  · intro hy
    rcases hy with hy | hy | hy
    · exact Or.inr ((partition_subset x h y).1 hy)
    · exact Or.inl hy
    · exact Or.inr ((partition_subset x h y).2 hy)
  · intro hy
    rcases hy with rfl | hy
    · exact Or.inr (Or.inl rfl)
    · by_cases hne : y = x
      · exact Or.inr (Or.inl hne)
      · rcases (mem_partition x h y hne).mp hy with hy | hy
        · exact Or.inl hy
        · exact Or.inr (Or.inr hy)

omit O in
/-- Deleting the minimum never introduces an element. -/
theorem mem_deleteMin_subset (h : heap α) (y : α) :
    mem y (deleteMin h) → mem y h := by
  fun_induction deleteMin h <;> simp_all [mem] <;> grind

omit O in
/-- Deleting the maximum never introduces an element. -/
theorem mem_deleteMax_subset (h : heap α) (y : α) :
    mem y (deleteMax h) → mem y h := by
  fun_induction deleteMax h <;> simp_all [mem] <;> grind

omit O in
/-- `findMin` returns `none` exactly on the empty raw heap. -/
theorem findMin_none_iff (h : heap α) : findMin h = none ↔ h = .empty := by
  induction h with
  | empty => simp [findMin]
  | node l x r ihl _ =>
    cases l with
    | empty => simp [findMin]
    | node ll lx lr =>
      simp only [findMin]
      constructor
      · intro hf
        have he : heap.node ll lx lr = (.empty : heap α) := ihl.mp hf
        cases he
      · intro he
        cases he

omit O in
/-- `findMax` returns `none` exactly on the empty raw heap. -/
theorem findMax_none_iff (h : heap α) : findMax h = none ↔ h = .empty := by
  induction h with
  | empty => simp [findMax]
  | node l x r _ ihr =>
    cases r with
    | empty => simp [findMax]
    | node rl rx rr =>
      simp only [findMax]
      constructor
      · intro hf
        have he : heap.node rl rx rr = (.empty : heap α) := ihr.mp hf
        cases he
      · intro he
        cases he

omit O in
/-- A returned minimum belongs to the raw heap. -/
theorem findMin_mem {h : heap α} {x : α} (hf : findMin h = some x) : mem x h := by
  induction h with
  | empty => simp [findMin] at hf
  | node l y r ihl _ =>
    cases l with
    | empty =>
      simp only [findMin, Option.some.injEq] at hf
      exact Or.inr (Or.inl hf.symm)
    | node ll ly lr =>
      exact Or.inl (ihl hf)

omit O in
/-- A returned maximum belongs to the raw heap. -/
theorem findMax_mem {h : heap α} {x : α} (hf : findMax h = some x) : mem x h := by
  induction h with
  | empty => simp [findMax] at hf
  | node l y r _ ihr =>
    cases r with
    | empty =>
      simp only [findMax, Option.some.injEq] at hf
      exact Or.inr (Or.inl hf.symm)
    | node rl ry rr =>
      exact Or.inr (Or.inr (ihr hf))

omit O in
/-- Membership after deleting the minimum, CompCert `R.In_deleteMin`. -/
theorem mem_deleteMin {h : heap α} {x : α} (hf : findMin h = some x) (y : α) :
    mem y h ↔ y = x ∨ mem y (deleteMin h) := by
  fun_induction deleteMin h generalizing x <;>
    simp_all [findMin, mem] <;> grind

omit O in
/-- Membership after deleting the maximum, CompCert `R.In_deleteMax`. -/
theorem mem_deleteMax {h : heap α} {x : α} (hf : findMax h = some x) (y : α) :
    mem y h ↔ y = x ∨ mem y (deleteMax h) := by
  fun_induction deleteMax h generalizing x <;>
    simp_all [findMax, mem] <;> grind

/-- The two outputs of `partition` lie on the proper sides of the pivot. -/
theorem partition_split (pivot : α) (h : heap α) (hb : bst h) :
    ltHeap (partition pivot h).1 pivot ∧ gtHeap (partition pivot h).2 pivot := by
  fun_induction partition pivot h with
  | case5 a x hcx b₁ y b₂ hcy small big hp _ ih =>
      rcases hb with ⟨hba, hbb, hlax, hgbx⟩
      rcases hbb with ⟨hbb₁, hbb₂, hlb₁y, hgb₂y⟩
      have his := ih hbb₂
      rw [hp] at his
      have hxp : O.lt x pivot := O.compare_lt hcx
      have hyp : O.lt y pivot := O.compare_lt hcy
      simp only [ltHeap, gtHeap, mem]
      refine ⟨?_, his.2⟩
      intro z hz
      rcases hz with (hz | rfl | hz) | rfl | hz
      · exact O.lt_trans (hlax z hz) hxp
      · exact hxp
      · exact O.lt_trans (hlb₁y z hz) hyp
      · exact hyp
      · exact his.1 z hz
  | case6 a x hcx b₁ y b₂ hcy small big hp _ ih =>
      rcases hb with ⟨hba, hbb, hlax, hgbx⟩
      rcases hbb with ⟨hbb₁, hbb₂, hlb₁y, hgb₂y⟩
      have his := ih hbb₁
      rw [hp] at his
      have hxp : O.lt x pivot := O.compare_lt hcx
      have hpy : O.lt pivot y := O.compare_gt hcy
      simp only [ltHeap, gtHeap, mem]
      constructor
      · intro z hz
        rcases hz with hz | rfl | hz
        · exact O.lt_trans (hlax z hz) hxp
        · exact hxp
        · exact his.1 z hz
      · intro z hz
        rcases hz with hz | rfl | hz
        · exact his.2 z hz
        · exact hpy
        · exact O.lt_trans hpy (hgb₂y z hz)
  | case9 x b hcx a₁ y a₂ hcy small big hp _ ih =>
      rcases hb with ⟨hba, hbb, hlax, hgbx⟩
      rcases hba with ⟨hba₁, hba₂, hla₁y, hga₂y⟩
      have his := ih hba₂
      rw [hp] at his
      have hyp : O.lt y pivot := O.compare_lt hcy
      have hpx : O.lt pivot x := O.compare_gt hcx
      simp only [ltHeap, gtHeap, mem]
      constructor
      · intro z hz
        rcases hz with hz | rfl | hz
        · exact O.lt_trans (hla₁y z hz) hyp
        · exact hyp
        · exact his.1 z hz
      · intro z hz
        rcases hz with hz | rfl | hz
        · exact his.2 z hz
        · exact hpx
        · exact O.lt_trans hpx (hgbx z hz)
  | case10 x b hcx a₁ y a₂ hcy small big hp _ ih =>
      rcases hb with ⟨hba, hbb, hlax, hgbx⟩
      rcases hba with ⟨hba₁, hba₂, hla₁y, hga₂y⟩
      have his := ih hba₁
      rw [hp] at his
      have hpy : O.lt pivot y := O.compare_gt hcy
      have hpx : O.lt pivot x := O.compare_gt hcx
      simp only [ltHeap, gtHeap, mem]
      refine ⟨his.1, ?_⟩
      intro z hz
      rcases hz with hz | rfl | (hz | rfl | hz)
      · exact his.2 z hz
      · exact hpy
      · exact O.lt_trans hpy (hga₂y z hz)
      · exact hpx
      · exact O.lt_trans hpx (hgbx z hz)
  | _ =>
      simp_all [bst, ltHeap, gtHeap, mem] <;>
      grind [OrderedType.compare_lt, OrderedType.compare_gt,
        OrderedType.compare_eq, OrderedType.lt_trans]

/-- Partitioning preserves the search-tree invariant in both outputs. -/
theorem partition_bst (pivot : α) (h : heap α) (hb : bst h) :
    bst (partition pivot h).1 ∧ bst (partition pivot h).2 := by
  fun_induction partition pivot h with
  | case5 a x hcx b₁ y b₂ hcy small big hp _ ih =>
      rcases hb with ⟨hba, hbb, hlax, hgbx⟩
      rcases hbb with ⟨hbb₁, hbb₂, hlb₁y, hgb₂y⟩
      have hib := ih hbb₂
      rw [hp] at hib
      have hxy : O.lt x y := hgbx y (Or.inr (Or.inl rfl))
      simp only [bst]
      refine ⟨⟨⟨hba, hbb₁, hlax, ?_⟩, hib.1, ?_, ?_⟩, hib.2⟩
      · intro z hz
        exact hgbx z (Or.inl hz)
      · intro z hz
        rcases hz with hz | rfl | hz
        · exact O.lt_trans (hlax z hz) hxy
        · exact hxy
        · exact hlb₁y z hz
      · intro z hz
        exact hgb₂y z (partition_fst_subset hp hz)
  | case6 a x hcx b₁ y b₂ hcy small big hp _ ih =>
      rcases hb with ⟨hba, hbb, hlax, hgbx⟩
      rcases hbb with ⟨hbb₁, hbb₂, hlb₁y, hgb₂y⟩
      have hib := ih hbb₁
      rw [hp] at hib
      simp only [bst]
      constructor
      · refine ⟨hba, hib.1, hlax, ?_⟩
        intro z hz
        exact hgbx z (Or.inl (partition_fst_subset hp hz))
      · refine ⟨hib.2, hbb₂, ?_, hgb₂y⟩
        intro z hz
        exact hlb₁y z (partition_snd_subset hp hz)
  | case9 x b hcx a₁ y a₂ hcy small big hp _ ih =>
      rcases hb with ⟨hba, hbb, hlax, hgbx⟩
      rcases hba with ⟨hba₁, hba₂, hla₁y, hga₂y⟩
      have hia := ih hba₂
      rw [hp] at hia
      simp only [bst]
      constructor
      · refine ⟨hba₁, hia.1, hla₁y, ?_⟩
        intro z hz
        exact hga₂y z (partition_fst_subset hp hz)
      · refine ⟨hia.2, hbb, ?_, hgbx⟩
        intro z hz
        exact hlax z (Or.inr (Or.inr (partition_snd_subset hp hz)))
  | case10 x b hcx a₁ y a₂ hcy small big hp _ ih =>
      rcases hb with ⟨hba, hbb, hlax, hgbx⟩
      rcases hba with ⟨hba₁, hba₂, hla₁y, hga₂y⟩
      have hia := ih hba₁
      rw [hp] at hia
      have hyx : O.lt y x := hlax y (Or.inr (Or.inl rfl))
      have hba₂xb : bst (.node a₂ x b) := by
        refine ⟨hba₂, hbb, ?_, hgbx⟩
        intro z hz
        exact hlax z (Or.inr (Or.inr hz))
      simp only [bst]
      refine ⟨hia.1, ⟨hia.2, hba₂xb, ?_, ?_⟩⟩
      · intro z hz
        exact hla₁y z (partition_snd_subset hp hz)
      · intro z hz
        rcases hz with hz | rfl | hz
        · exact hga₂y z hz
        · exact hyx
        · exact O.lt_trans hyx (hgbx z hz)
  | _ =>
      simp_all [bst, ltHeap, gtHeap, mem] <;>
      grind [OrderedType.compare_lt, OrderedType.compare_gt,
        OrderedType.compare_eq, OrderedType.lt_trans]

/-- Insertion preserves the binary-search-tree invariant. -/
theorem insert_bst (x : α) (h : heap α) (hb : bst h) : bst (insert x h) := by
  have hbst := partition_bst x h hb
  have hsplit := partition_split x h hb
  exact ⟨hbst.1, hbst.2, hsplit.1, hsplit.2⟩

/-- Deleting the minimum preserves the search-tree invariant. -/
theorem deleteMin_bst (h : heap α) (hb : bst h) : bst (deleteMin h) := by
  fun_induction deleteMin h <;>
    simp_all [bst, ltHeap, gtHeap, mem] <;>
    grind [mem_deleteMin_subset, OrderedType.lt_trans]

/-- Deleting the maximum preserves the search-tree invariant. -/
theorem deleteMax_bst (h : heap α) (hb : bst h) : bst (deleteMax h) := by
  fun_induction deleteMax h <;>
    simp_all [bst, ltHeap, gtHeap, mem] <;>
    grind [mem_deleteMax_subset, OrderedType.lt_trans]

/-- The leftmost element is least in a search tree. -/
theorem findMin_min {h : heap α} {x : α} (hf : findMin h = some x)
    (hb : bst h) (y : α) (hy : mem y h) : x = y ∨ O.lt x y := by
  induction h generalizing x y with
  | empty => simp [findMin] at hf
  | node l z r ihl _ =>
    rcases hb with ⟨hbl, hbr, hlt, hgt⟩
    cases l with
    | empty =>
      simp only [findMin, Option.some.injEq] at hf
      subst x
      rcases hy with hl | hy | hr
      · contradiction
      · exact Or.inl hy.symm
      · exact Or.inr (hgt y hr)
    | node ll lz lr =>
      have hxmin : mem x (.node ll lz lr) := findMin_mem hf
      have hxz : O.lt x z := hlt x hxmin
      rcases hy with hl | hy | hr
      · exact ihl hf hbl y hl
      · subst y
        exact Or.inr hxz
      · exact Or.inr (O.lt_trans hxz (hgt y hr))

/-- The rightmost element is greatest in a search tree. -/
theorem findMax_max {h : heap α} {x : α} (hf : findMax h = some x)
    (hb : bst h) (y : α) (hy : mem y h) : y = x ∨ O.lt y x := by
  induction h generalizing x y with
  | empty => simp [findMax] at hf
  | node l z r _ ihr =>
    rcases hb with ⟨hbl, hbr, hlt, hgt⟩
    cases r with
    | empty =>
      simp only [findMax, Option.some.injEq] at hf
      subst x
      rcases hy with hl | hy | hr
      · exact Or.inr (hlt y hl)
      · exact Or.inl hy
      · contradiction
    | node rl rz rr =>
      have hxmax : mem x (.node rl rz rr) := findMax_mem hf
      have hzx : O.lt z x := hgt x hxmax
      rcases hy with hl | hy | hr
      · exact Or.inr (O.lt_trans (hlt y hl) hzx)
      · subst y
        exact Or.inr hzx
      · exact ihr hf hbr y hr

/-! Kernel regression guards for the formerly quadratic ordered-insert path. -/

private def insertAll (xs : List Pos) : heap Pos :=
  xs.foldl (fun h x => insert x h) .empty

private def orderedValuesGuard : List Pos :=
  (List.range 64).map (fun n => Pos.ofNat (n + 1))

private def ascendingInsertGuard : heap Pos :=
  insertAll orderedValuesGuard

private def descendingInsertGuard : heap Pos :=
  insertAll orderedValuesGuard.reverse

private def rootValue : heap Pos → Option Pos
  | .empty => none
  | .node _ x _ => some x

private def leftIsEmpty : heap Pos → Bool
  | .node .empty _ _ => true
  | _ => false

private def rightIsEmpty : heap Pos → Bool
  | .node _ _ .empty => true
  | _ => false

private def drainMinGuard : Nat → heap Pos → List Pos
  | 0, _ => []
  | n + 1, h =>
      match findMin h with
      | none => []
      | some x => x :: drainMinGuard n (deleteMin h)

private def drainMaxGuard : Nat → heap Pos → List Pos
  | 0, _ => []
  | n + 1, h =>
      match findMax h with
      | none => []
      | some x => x :: drainMaxGuard n (deleteMax h)

#guard rootValue ascendingInsertGuard == some (Pos.ofNat 64)
#guard rightIsEmpty ascendingInsertGuard
#guard rootValue descendingInsertGuard == some (Pos.ofNat 1)
#guard leftIsEmpty descendingInsertGuard
#guard drainMinGuard 64 ascendingInsertGuard == orderedValuesGuard
#guard drainMaxGuard 64 ascendingInsertGuard == orderedValuesGuard.reverse
#guard drainMinGuard 64 descendingInsertGuard == orderedValuesGuard
#guard drainMaxGuard 64 descendingInsertGuard == orderedValuesGuard.reverse

end Raw

/-! ## Proof-carrying public heap sets -/

variable {α : Type u} [O : OrderedType α]

/-- CompCert `SplayHeapSet.t`: a raw heap satisfying the search-tree
    invariant. -/
def t (α : Type u) [OrderedType α] := { h : Raw.heap α // Raw.bst h }

/-- CompCert `SplayHeapSet.empty`. -/
def empty : t α := ⟨Raw.heap.empty, trivial⟩

/-- CompCert `SplayHeapSet.insert`. -/
def insert (x : α) (h : t α) : t α :=
  ⟨Raw.insert x h.1, Raw.insert_bst x h.1 h.2⟩

/-- CompCert `SplayHeapSet.findMin`. -/
def findMin (h : t α) : Option α := Raw.findMin h.1

/-- CompCert `SplayHeapSet.deleteMin`. -/
def deleteMin (h : t α) : t α :=
  ⟨Raw.deleteMin h.1, Raw.deleteMin_bst h.1 h.2⟩

/-- CompCert `SplayHeapSet.findMax`. -/
def findMax (h : t α) : Option α := Raw.findMax h.1

/-- CompCert `SplayHeapSet.deleteMax`. -/
def deleteMax (h : t α) : t α :=
  ⟨Raw.deleteMax h.1, Raw.deleteMax_bst h.1 h.2⟩

/-- CompCert `SplayHeapSet.In`. -/
def In (x : α) (h : t α) : Prop := Raw.mem x h.1

/-- CompCert `SplayHeapSet.In_empty`. -/
theorem In_empty (x : α) : ¬ In x (empty : t α) := by
  simp [In, empty, Raw.mem]

/-- CompCert `SplayHeapSet.In_insert`. -/
theorem In_insert (x : α) (h : t α) (y : α) :
    In y (insert x h) ↔ y = x ∨ In y h := by
  exact Raw.mem_insert x h.1 y

/-- CompCert `SplayHeapSet.findMin_empty`. -/
theorem findMin_empty (h : t α) (y : α) (hf : findMin h = none) : ¬ In y h := by
  have he : h.1 = .empty := (Raw.findMin_none_iff h.1).mp hf
  simp [In, he, Raw.mem]

/-- CompCert `SplayHeapSet.findMin_min`. -/
theorem findMin_min (h : t α) (x y : α) (hf : findMin h = some x)
    (hy : In y h) : x = y ∨ O.lt x y :=
  Raw.findMin_min hf h.2 y hy

/-- CompCert `SplayHeapSet.In_deleteMin`. -/
theorem In_deleteMin (h : t α) (x y : α) (hf : findMin h = some x) :
    In y h ↔ y = x ∨ In y (deleteMin h) :=
  Raw.mem_deleteMin hf y

/-- CompCert `SplayHeapSet.findMax_empty`. -/
theorem findMax_empty (h : t α) (y : α) (hf : findMax h = none) : ¬ In y h := by
  have he : h.1 = .empty := (Raw.findMax_none_iff h.1).mp hf
  simp [In, he, Raw.mem]

/-- CompCert `SplayHeapSet.findMax_max`. -/
theorem findMax_max (h : t α) (x y : α) (hf : findMax h = some x)
    (hy : In y h) : y = x ∨ O.lt y x :=
  Raw.findMax_max hf h.2 y hy

/-- CompCert `SplayHeapSet.In_deleteMax`. -/
theorem In_deleteMax (h : t α) (x y : α) (hf : findMax h = some x) :
    In y h ↔ y = x ∨ In y (deleteMax h) :=
  Raw.mem_deleteMax hf y

end SplayHeapSet

/-! ## Instantiation over CompCert positive numbers (`PHeap`) -/

namespace PHeap

abbrev t := SplayHeapSet.t Pos

def empty : t := SplayHeapSet.empty
def insert (x : Pos) (h : t) : t := SplayHeapSet.insert x h
def findMin (h : t) : Option Pos := SplayHeapSet.findMin h
def deleteMin (h : t) : t := SplayHeapSet.deleteMin h
def findMax (h : t) : Option Pos := SplayHeapSet.findMax h
def deleteMax (h : t) : t := SplayHeapSet.deleteMax h
def In (x : Pos) (h : t) : Prop := SplayHeapSet.In x h

theorem In_empty (x : Pos) : ¬ In x empty := SplayHeapSet.In_empty x

theorem In_insert (x : Pos) (h : t) (y : Pos) :
    In y (insert x h) ↔ y = x ∨ In y h :=
  SplayHeapSet.In_insert x h y

theorem findMin_empty (h : t) (y : Pos) (hf : findMin h = none) : ¬ In y h :=
  SplayHeapSet.findMin_empty h y hf

theorem findMin_min (h : t) (x y : Pos) (hf : findMin h = some x)
    (hy : In y h) : x = y ∨ Pos.lt x y :=
  SplayHeapSet.findMin_min h x y hf hy

theorem In_deleteMin (h : t) (x y : Pos) (hf : findMin h = some x) :
    In y h ↔ y = x ∨ In y (deleteMin h) :=
  SplayHeapSet.In_deleteMin h x y hf

theorem findMax_empty (h : t) (y : Pos) (hf : findMax h = none) : ¬ In y h :=
  SplayHeapSet.findMax_empty h y hf

theorem findMax_max (h : t) (x y : Pos) (hf : findMax h = some x)
    (hy : In y h) : y = x ∨ Pos.lt y x :=
  SplayHeapSet.findMax_max h x y hf hy

theorem In_deleteMax (h : t) (x y : Pos) (hf : findMax h = some x) :
    In y h ↔ y = x ∨ In y (deleteMax h) :=
  SplayHeapSet.In_deleteMax h x y hf

end PHeap

end LCC
