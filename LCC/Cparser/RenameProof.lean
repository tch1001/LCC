/-
  LCC — Lean C Compiler
  Alpha-renaming: freshness of generated names and local binding stability.
-/
import LCC.Cparser.Rename
import LCC.Cparser.CSemantics
import Std.Data.String.ToNat
import Std.Data.TreeMap.Lemmas

namespace LCC.Cparser.Rename
open C Cutil

private theorem coverage (xs ys : List String) (hn : xs.Nodup)
    (h : ∀ x ∈ xs, x ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx, ht⟩ := List.nodup_cons.mp hn
    have hy := h x (by simp)
    have hm := ih (ys.erase x) ht (by
      intro y he
      rw [List.mem_erase_of_ne (show y ≠ x from fun e => hx (e ▸ he))]
      exact h y (by simp [he]))
    rw [List.length_erase_of_mem hy] at hm
    have hlen := List.length_pos_of_mem hy
    simp only [List.length_cons]
    omega

private theorem candidates_nodup (base : String) (n : Nat) :
    ((List.range n).map (fun i => s!"{base}__{i + 1}")).Nodup := by
  rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
  apply List.nodup_range.imp
  intro i j h he
  apply h
  change (base ++ "__") ++ Nat.repr (i+1) = (base ++ "__") ++ Nat.repr (j+1) at he
  exact Nat.succ.inj (Nat.repr_injective ((String.append_right_inj _).mp he))

private theorem mem_false {s : String} {xs : List String}
    (h : (!string_mem s xs) = true) : s ∉ xs := by
  intro hm
  simp [string_mem] at h
  exact h _ hm rfl

/-- Even with duplicates and adversarial suffixes in the used-name set, one
    of the first length+1 decimal suffixes must be available. -/
theorem fresh_name_unused (base : String) (used : List String) :
    fresh_name base used ∉ used := by
  unfold fresh_name
  split
  · exact mem_false ‹(!string_mem base used) = true›
  · let xs := (List.range (used.length + 1)).map (fun i => s!"{base}__{i + 1}")
    cases h : xs.find? (fun s => !string_mem s used) with
    | none =>
      have hall : ∀ x ∈ xs, x ∈ used := by
        simpa [string_mem] using List.find?_eq_none.mp h
      have hlen := coverage _ _ (candidates_nodup _ _) hall
      simp at hlen
      omega
    | some name =>
      dsimp only
      rw [show _ = some name from h]
      have hv := List.find?_some h
      exact mem_false hv

private theorem ident_cmp :
    compare (α := ident) = compareLex (compareOn ident.name) (compareOn ident.stamp) := by
  funext a b
  cases a; cases b
  simp [compare, instOrdIdent.ord, compareLex, compareOn]

private theorem cmp_eq (a b : ident) : compare a b = .eq ↔ a = b := by
  rw [ident_cmp, compareLex_eq_eq]
  cases a; cases b
  simp [compareOn]

private theorem lookup_add (m : IdentMap ident) (i j v : ident) :
    IdentMap.find j (IdentMap.add i v m) = if i = j then some v else IdentMap.find j m := by
  letI : Std.TransOrd ident := by
    unfold Std.TransOrd
    rw [ident_cmp]
    infer_instance
  simp [IdentMap.find, IdentMap.add, Std.TreeMap.get?_eq_getElem?,
    Std.TreeMap.getElem?_insert, cmp_eq]

/-- Reusing a binding preserves the environment, while allocating a new
    one makes its fresh spelling unavailable to all following allocations. -/
theorem rename_id_new (e : rename_env) (i : ident)
    (hi : IdentMap.find i e.re_id = none) :
    let v := (rename_id e i).1
    let e' := (rename_id e i).2
    v.stamp = i.stamp ∧ v.name ∉ e.re_used ∧
    e'.re_used = v.name :: e.re_used ∧
    ∀ j, IdentMap.find j e'.re_id =
      if i = j then some v else IdentMap.find j e.re_id := by
  dsimp only
  unfold rename_id
  rw [hi]
  exact ⟨rfl, fresh_name_unused _ _, rfl, fun _ => lookup_add _ _ _ _⟩

theorem rename_id_lookup (e : rename_env) (i : ident) :
    lookup_id (rename_id e i).2 i = (rename_id e i).1 := by
  cases h : IdentMap.find i e.re_id with
  | none => simp [lookup_id, rename_id, h, lookup_add]
  | some v => simp [rename_id, lookup_id, h]



def Extends (e e' : rename_env) : Prop :=
  ∀ i v, IdentMap.find i e.re_id = some v → IdentMap.find i e'.re_id = some v

theorem rename_id_extends (e : rename_env) (i : ident) : Extends e (rename_id e i).2 := by
  intro j v hj
  cases hi : IdentMap.find i e.re_id with
  | some w => simp [rename_id, hi, hj]
  | none =>
    have hne : i ≠ j := by intro he; subst j; simp [hi] at hj
    simp [rename_id, hi, lookup_add, hne, hj]

theorem decls_extend (fuel : Nat) (e : rename_env) (ds : List decl) :
    Extends e (decls_fuel fuel e ds).2 := by
  induction fuel generalizing e ds with
  | zero => simp [Extends, decls_fuel]
  | succ n ih =>
    cases ds with
    | nil => simp [Extends, decls_fuel]
    | cons d ds =>
      rw [decls_fuel]
      have hd : Extends e (decl_fuel n e d).2 := by
        cases n with
        | zero => simp [Extends, decl_fuel]
        | succ n =>
          cases d
          rw [decl_fuel]
          exact rename_id_extends _ _
      exact fun i v h => ih _ _ i v (hd i v h)

/-- A local declaration list has distinct source identifiers not previously
    allocated in this scope. Their source *spellings* may all coincide. -/
def NewLocals (e : rename_env) (ds : List decl) : Prop :=
  (ds.map decl.id).Nodup ∧ ∀ i ∈ ds.map decl.id, IdentMap.find i e.re_id = none

/-- The actual local-declaration loop cannot capture an older binding or
    another local. It preserves stamps and resolves all the declarations
    to their emitted names in the environment used by the function body. -/
theorem decls_safe (fuel : Nat) (e : rename_env) (ds : List decl)
    (hf : ds.length < fuel) (hd : NewLocals e ds) :
    let out := (decls_fuel fuel e ds).1
    let e' := (decls_fuel fuel e ds).2
    (out.map (fun d => d.id.name)).Nodup ∧
    (∀ name ∈ out.map (fun d => d.id.name), name ∉ e.re_used) ∧
    out.map (fun d => d.id.stamp) = ds.map (fun d => d.id.stamp) ∧
    out.map decl.id = ds.map (fun d => lookup_id e' d.id) := by
  dsimp only
  induction ds generalizing fuel e with
  | nil => cases fuel <;> simp [decls_fuel]
  | cons d ds ih =>
    cases fuel with
    | zero => omega
    | succ n =>
      simp only [List.length_cons] at hf
      have hn : 0 < n := by omega
      obtain ⟨hs, hu⟩ := hd
      rw [List.map_cons, List.nodup_cons] at hs
      rw [List.map_cons] at hu
      have hi := hu d.id (by simp)
      obtain ⟨hv, hname, hused, hfind⟩ := rename_id_new e d.id hi
      have htail : NewLocals (rename_id e d.id).2 ds := by
        refine ⟨hs.2, ?_⟩
        intro i hmem
        have hne : d.id ≠ i := by intro h; exact hs.1 (h ▸ hmem)
        rw [hfind, if_neg hne]
        exact hu i (by simp [hmem])
      have hb := decls_extend n (rename_id e d.id).2 ds d.id (rename_id e d.id).1
        (by rw [hfind, if_pos rfl])
      obtain ⟨nd, names, stamps, ids⟩ := ih n _ (by omega) htail
      have hnew := fun x hmem => names x hmem
      rw [hused] at hnew
      have hfirst : (decl_fuel n e d).1.id = (rename_id e d.id).1 ∧
          (decl_fuel n e d).2 = (rename_id e d.id).2 := by
        cases n with
        | zero => omega
        | succ n => cases d; simp [decl_fuel]
      rw [decls_fuel]
      simp only [hfirst.2, List.map_cons, hfirst.1, List.nodup_cons]
      refine ⟨⟨?_, nd⟩, ?_, ?_, ?_⟩
      · exact fun hf => hnew _ hf (by simp)
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hrest
        · exact hname
        · exact fun h => hnew x hrest (by simp [h])
      · rw [hv, stamps]
      · rw [ids]
        simp only [lookup_id, hb, Option.getD_some]

/-- Public declarations can deliberately coalesce across different stamps.
    The following fragment requires that this has not happened. -/
def SameStamps (e : rename_env) : Prop := ∀ i, (lookup_id e i).stamp = i.stamp

theorem empty_sameStamps : SameStamps empty_env := by
  intro i
  rfl

theorem rename_id_sameStamps (e : rename_env) (i : ident) (h : SameStamps e) :
    SameStamps (rename_id e i).2 := by
  intro j
  cases hi : IdentMap.find i e.re_id with
  | some v => simpa only [rename_id, hi] using h j
  | none =>
    have hn := rename_id_new e i hi
    dsimp only at hn
    rw [lookup_id, hn.2.2.2]
    split
    · subst j
      exact hn.1
    · exact h j

theorem decls_sameStamps (fuel : Nat) (e : rename_env) (ds : List decl)
    (h : SameStamps e) : SameStamps (decls_fuel fuel e ds).2 := by
  induction fuel generalizing e ds with
  | zero => rw [decls_fuel]; exact h
  | succ n ih =>
    cases ds with
    | nil => rw [decls_fuel]; exact h
    | cons d ds =>
      rw [decls_fuel]
      apply ih
      cases n with
      | zero => rw [decl_fuel]; exact h
      | succ n =>
        cases d
        rw [decl_fuel]
        exact rename_id_sameStamps _ _ h

/-- Syntactic domain of the shared pure expression evaluator. -/
inductive IntExpr : C.exp → Prop where
  | literal (n : Int) (text : String) :
      IntExpr ⟨.EConst (.CInt n .IInt text), .TInt .IInt []⟩
  | var (id : ident) : IntExpr ⟨.EVar id, .TInt .IInt []⟩
  | unop (op : unary_operator) {a} (ha : IntExpr a) :
      IntExpr ⟨.EUnop op a, .TInt .IInt []⟩
  | binop (op : binary_operator) {a b} (ha : IntExpr a) (hb : IntExpr b) :
      IntExpr ⟨.EBinop op a b (.TInt .IInt []), .TInt .IInt []⟩
  | cond {c a b} (hc : IntExpr c) (ha : IntExpr a) (hb : IntExpr b) :
      IntExpr ⟨.EConditional c a b, .TInt .IInt []⟩
  | cast {a} (ha : IntExpr a) :
      IntExpr ⟨.ECast (.TInt .IInt []) a, .TInt .IInt []⟩

private theorem int_type (n : Nat) (e : rename_env) :
    typ_fuel n e (.TInt .IInt []) = .TInt .IInt [] := by
  cases n <;> simp [typ_fuel]

/-- Direct preservation for all stores and all traversal fuel amounts.
    Renaming only part of an expression cannot affect its stamp semantics. -/
theorem evalExp_renamed (fuel : Nat) (env : rename_env) (he : SameStamps env)
    (ρ : Nat → Option Int32) {a : C.exp} (ha : IntExpr a) :
    CSemantics.evalExp ρ (exp_fuel fuel env a) = CSemantics.evalExp ρ a := by
  induction ha generalizing fuel <;> cases fuel with
  | zero => rw [exp_fuel]
  | succ n =>
    cases n with
    | zero => rw [exp_fuel, exp_desc_fuel, int_type]
    | succ n =>
      rw [exp_fuel, exp_desc_fuel, int_type]
      first | rfl | simp_all only [int_type, CSemantics.evalExp, SameStamps]

theorem evalExp_after_locals (fuel n : Nat) (env : rename_env) (he : SameStamps env)
    (ds : List decl) (ρ : Nat → Option Int32) {a : C.exp} (ha : IntExpr a) :
    CSemantics.evalExp ρ (exp_fuel n (decls_fuel fuel env ds).2 a) =
      CSemantics.evalExp ρ a :=
  evalExp_renamed _ _ (decls_sameStamps _ _ _ he) _ ha

end LCC.Cparser.Rename
