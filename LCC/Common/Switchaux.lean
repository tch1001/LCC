/-
  LCC — Lean C Compiler
  Port of Switchaux.ml (OCaml, unverified in CompCert too): compiling a
  switch table into a decision tree.

  UNVERIFIED GLUE.  In CompCert, `Selection.compile_switch` is a Coq
  `Parameter` bound at extraction time (`extraction/extraction.v`:
  `Extract Constant Selection.compile_switch => "Switchaux.compile_switch"`)
  to the untrusted OCaml heuristic in `common/Switchaux.ml`; the generated
  tree is then checked by `Switch.validate_switch` at the use site.  Lean
  needs no extraction hook, so `compile_switch` below is the faithful port
  of that heuristic (balanced search tree over the sorted keys, or a jump
  table when the keys are dense enough) and `Selection.compile_switch` is
  wired to it directly.  Its output is still validated by `Selection`.

  The module also keeps `compile_switch_chain`, the earlier constructive
  fallback (a linear chain of equality tests) together with the proofs that
  the validator accepts it.  It is not used by `Selection` any more but
  documents, in the vocabulary of `Switch.v`, what the validator requires.

  OCaml's `ZSet` (`Set.Make(Z)`) is represented by a duplicate-free
  `List Int`; the mutable array of `compile_switch_as_jumptable` by a
  functional `Array Nat`.
-/
import LCC.Common.Switch

namespace LCC
namespace Switchaux

/-! ## The OCaml heuristic -/

/-- `Switchaux.ZSet` (`Set.Make(Z)`), as a duplicate-free list. -/
abbrev ZSet : Type := List Int

namespace ZSet
/-- `ZSet.empty`. -/
def empty : ZSet := []
/-- `ZSet.mem`. -/
def mem (z : Int) (s : ZSet) : Bool := s.contains z
/-- `ZSet.add`. -/
def add (z : Int) (s : ZSet) : ZSet := if mem z s then s else z :: s
/-- `ZSet.is_empty`. -/
def is_empty (s : ZSet) : Bool := s.isEmpty
/-- `ZSet.min_elt` (the OCaml raises `Not_found` on the empty set; here the
    empty set answers `0`, and `compile_switch` never asks). -/
def min_elt (s : ZSet) : Int := s.foldl min (s.headD 0)
/-- `ZSet.max_elt` (same convention as `min_elt`). -/
def max_elt (s : ZSet) : Int := s.foldl max (s.headD 0)
end ZSet

/-- `Switchaux.normalize_table`: drop the entries whose key already
    occurred (the first occurrence wins, as `switch_target` requires).  The
    returned table is in reverse order, like the OCaml accumulator; the
    key set comes with it. -/
def normalize_table (tbl : Table) : Table × ZSet :=
  let rec norm (keys : ZSet) (accu : Table) : Table → Table × ZSet
    | [] => (accu, keys)
    | (key, act) :: rem =>
        if ZSet.mem key keys then norm keys accu rem
        else norm (ZSet.add key keys) ((key, act) :: accu) rem
  norm ZSet.empty [] tbl

/-- `Switchaux.compile_switch_as_tree`: a balanced binary search tree
    (`CTiflt` on the median key) whose leaves are small `CTifeq` chains.
    `minval`/`maxval` bound the values reaching a subtree, so a leaf whose
    key range is fully covered needs no default test.

    The OCaml stable-sorts an array; here the table is `mergeSort`ed (also
    stable) and turned into an array.  The recursion measure is `hi - lo`. -/
def compile_switch_as_tree (modulus : Int) (default : Nat) (tbl : Table) :
    Comptree :=
  let sw : Array (Int × Nat) :=
    (tbl.mergeSort fun (n1, _) (n2, _) => decide (n1 ≤ n2)).toArray
  let rec build (lo hi : Nat) (minval maxval : Int) : Comptree :=
    if _h0 : hi - lo = 0 then
      .CTaction default
    else if _h1 : hi - lo = 1 then
      let (key, act) := sw[lo]!
      if maxval - minval = 0
      then .CTaction act
      else .CTifeq key act (.CTaction default)
    else if _h2 : hi - lo = 2 then
      let (key1, act1) := sw[lo]!
      let (key2, act2) := sw[lo + 1]!
      .CTifeq key1 act1
        (if maxval - minval = 1
         then .CTaction act2
         else .CTifeq key2 act2 (.CTaction default))
    else if _h3 : hi - lo = 3 then
      let (key1, act1) := sw[lo]!
      let (key2, act2) := sw[lo + 1]!
      let (key3, act3) := sw[lo + 2]!
      .CTifeq key1 act1
        (.CTifeq key2 act2
          (if maxval - minval = 2
           then .CTaction act3
           else .CTifeq key3 act3 (.CTaction default)))
    else
      let mid := (lo + hi) / 2
      let (pivot, _) := sw[mid]!
      .CTiflt pivot
        (build lo mid minval (pivot - 1))
        (build mid hi pivot maxval)
  termination_by hi - lo
  decreasing_by all_goals omega
  build 0 sw.size 0 modulus

/-- `Switchaux.compile_switch_as_jumptable`: one table slot per value in
    `[minkey, maxkey]`, `default` where no case applies.  The OCaml asserts
    `0 ≤ tblsize ≤ Sys.max_array_length`; `dense_enough` guarantees it. -/
def compile_switch_as_jumptable (default : Nat) (cases : Table)
    (minkey maxkey : Int) : Comptree :=
  let tblsize : Nat := (1 + (maxkey - minkey)).toNat
  let tbl : Array Nat :=
    cases.foldl
      (fun tbl (key, act) =>
        let pos := (key - minkey).toNat
        if h : pos < tbl.size then tbl.set pos act h else tbl)
      (Array.replicate tblsize default)
  .CTjumptable minkey (tblsize : Int) tbl.toList (.CTaction default)

/-- OCaml `Sys.max_array_length` on a 64-bit platform (`2^54 - 1`). -/
def max_array_length : Int := 2 ^ 54 - 1

/-- `Switchaux.dense_enough`: use a jump table when there are at least 7
    cases (small jump tables are always less efficient) and the table
    (`8 + span` words) is no bigger than the tree (`4 * numcases`). -/
def dense_enough (numcases : Nat) (minkey maxkey : Int) : Bool :=
  let span := maxkey - minkey
  let tree_size : Int := 4 * numcases
  let table_size : Int := 8 + span
  numcases ≥ 7           -- small jump tables are always less efficient
  && table_size ≤ tree_size
  && span < max_array_length

/-- `Switchaux.compile_switch`: CompCert's switch-compilation heuristic,
    the value bound to `Selection.compile_switch`. -/
def compile_switch (modulus : Int) (default : Nat) (table : Table) :
    Comptree :=
  let (tbl, keys) := normalize_table table
  if ZSet.is_empty keys then .CTaction default
  else
    let minkey := ZSet.min_elt keys
    let maxkey := ZSet.max_elt keys
    if dense_enough tbl.length minkey maxkey
    then compile_switch_as_jumptable default tbl minkey maxkey
    else compile_switch_as_tree modulus default tbl

/-! ## The constructive fallback, with its validation proofs -/

/-- Compile a switch table to an equality-test chain.

    The `modulus` argument is retained to match CompCert's extracted API.  It
    is used by the validator and tree semantics, while this conservative
    compiler itself does not need it. -/
def compile_switch_chain (_modulus : Int) (default : Nat) : Table → Comptree
  | [] => .CTaction default
  | (key, action) :: cases =>
      .CTifeq key action (compile_switch_chain _modulus default cases)

/-- The generated decision tree implements `switch_target` for every key.
    This proof is independent of key-range well-formedness. -/
theorem compile_switch_chain_match (modulus n : Int) (default : Nat) (cases : Table) :
    comptree_match modulus n (compile_switch_chain modulus default cases) =
      some (switch_target n default cases) := by
  induction cases with
  | nil => rfl
  | cons entry cases ih =>
      obtain ⟨key, action⟩ := entry
      simp only [compile_switch_chain, comptree_match, switch_target]
      by_cases h : n = key
      · simp [h]
      · simp [h, ih]

/-- The generated tree is structurally well formed whenever all table keys
    lie in the machine-word range expected by `validate_switch`. -/
theorem compile_switch_chain_wf (modulus : Int) (default : Nat) (cases : Table)
    (hkeys : ∀ key action, (key, action) ∈ cases → 0 ≤ key ∧ key < modulus) :
    wf_comptree modulus (compile_switch_chain modulus default cases) := by
  induction cases with
  | nil => exact .wf_action default
  | cons entry cases ih =>
      obtain ⟨key, action⟩ := entry
      have hk := hkeys key action (by simp)
      exact .wf_ifeq key action _ hk.1 hk.2
        (ih (fun k a ha => hkeys k a (by simp [ha])))

/-- Direct semantic specification in the vocabulary of `Switch.v`. -/
theorem compile_switch_chain_agree (modulus : Int) (default : Nat) (cases : Table) :
    table_tree_agree modulus default cases
      (compile_switch_chain modulus default cases) := by
  intro n _ _
  exact compile_switch_chain_match modulus n default cases

/-- Splitting on a key absent from a table leaves that table unchanged. -/
private theorem split_eq_absent (key : Int) :
    ∀ cases : Table, key ∉ cases.map Prod.fst →
      split_eq key cases = (none, cases) := by
  intro cases
  induction cases with
  | nil => simp [split_eq]
  | cons entry cases ih =>
      obtain ⟨other, action⟩ := entry
      intro h
      simp only [List.map_cons, List.mem_cons, not_or] at h
      rw [split_eq]
      rw [ih h.2]
      have hne : other ≠ key := fun heq => h.1 heq.symm
      simp [hne]

/-- The conservative compiler is accepted by CompCert's validator for the
    well-formed switch tables produced by the front end: keys are distinct
    unsigned machine integers. -/
theorem validate_compile_switch_chain (modulus : Int) (default : Nat) (cases : Table)
    (hkeys : ∀ key action, (key, action) ∈ cases → 0 ≤ key ∧ key < modulus)
    (hnodup : (cases.map Prod.fst).Nodup) :
    validate_switch modulus default cases
      (compile_switch_chain modulus default cases) = true := by
  unfold validate_switch
  suffices hrec : ∀ (cases : Table),
      (∀ key action, (key, action) ∈ cases → 0 ≤ key ∧ key < modulus) →
      (cases.map Prod.fst).Nodup →
      ∀ lo hi,
        validate modulus default cases
          (compile_switch_chain modulus default cases) lo hi = true by
    exact hrec cases hkeys hnodup 0 (modulus - 1)
  intro cs
  induction cs with
  | nil =>
      intro _ _ lo hi
      simp [compile_switch_chain, validate]
  | cons entry cs ih =>
      obtain ⟨key, action⟩ := entry
      intro hrange hnr lo hi
      simp only [List.map_cons, List.nodup_cons] at hnr
      have hk := hrange key action (by simp)
      have hsplit : split_eq key ((key, action) :: cs) = (some action, cs) := by
        simp only [split_eq]
        rw [split_eq_absent key cs hnr.1]
        simp
      simp only [compile_switch_chain, validate]
      rw [hsplit]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨hk.1, hk.2⟩, True.intro,
        ih (fun k a ha => hrange k a (by simp [ha])) hnr.2 _ _⟩

end Switchaux
end LCC
