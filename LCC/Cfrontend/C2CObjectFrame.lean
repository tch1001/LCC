/-
  The objects of an activation in Csem and in the typed semantics. Both
  allocate them in the order of their declarations and give the parameters
  their values, so the memories are equal. At the end Csem frees them in
  the order of their atoms, which gives the same memory.
-/
import LCC.Cfrontend.C2CObjectJump
import LCC.Cfrontend.C2CObjectUnitTree
import LCC.Cfrontend.C2CScalarFrame

namespace LCC.Cfrontend.C2CProof.Objects
open Cparser Csem Ctypes Csyntax Cop
open Cparser.CSemantics.Objects hiding Local World Room join After
open Mem (valid_block perm)

/-! ## Allocation -/

variable {ge : genv} {N : Names} {e : env} {m m' : Mem}

/-- A slot of the typed activation holds a variable. -/
def Holds (N : Names) (e : env) (x : Nat × Ident × Ctypes.type) (s : Nat × Block × Int) : Prop :=
  s.1 = x.1 ∧ PTree.get x.2.1 e = some (s.2.1, x.2.2) ∧ s.2.2 = N.size x.2.2

theorem alloc_vars (hN : ge.genv_cenv = N.env) : ∀ (vs : Vars) (e : env) (m : Mem),
    (vs.map (·.2.1)).Nodup → ∃ e',
      alloc_variables ge e m (vs.map (·.2)) e'
        (allocate (vs.map fun x => (x.1, N.size x.2.2, true)) m).2 ∧
      (∀ a, a ∉ vs.map (·.2.1) → PTree.get a e' = PTree.get a e) ∧
      ListForall2 (Holds N e') vs (allocate (vs.map fun x => (x.1, N.size x.2.2, true)) m).1
  | [], e, m, _ => ⟨e, .alloc_variables_nil e m, fun _ _ => rfl, .nil⟩
  | (i, a, t) :: vs, e, m, h => by
      simp only [List.map_cons, List.nodup_cons] at h
      cases ha : Mem.alloc m 0 (N.size t) with
      | mk m₁ b =>
      obtain ⟨e', h₁, h₂, h₃⟩ := alloc_vars hN vs (PTree.set a (b, t) e) m₁ h.2
      refine ⟨e', ?_, ?_, ?_⟩
      · simp only [List.map_cons, allocate, if_true, ha]
        refine .alloc_variables_cons _ _ _ _ _ _ _ _ _ ?_ h₁
        rw [show sizeof ge t = N.size t by unfold Composites.size; rw [← hN]]
        exact ha
      · intro c hc
        simp only [List.map_cons, List.mem_cons, not_or] at hc
        rw [h₂ c hc.2, PTree.gso _ _ _ _ hc.1]
      · simp only [List.map_cons, allocate, if_true, ha]
        exact .cons ⟨rfl, by rw [h₂ a h.1, PTree.gss], rfl⟩ h₃

theorem Holds.mem {vs : Vars} {E : List (Nat × Block × Int)} (h : ListForall2 (Holds N e) vs E) :
    ∀ x ∈ vs, ∃ s ∈ E, Holds N e x s := by
  induction h with
  | nil => simp
  | cons ha _ ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨_, by simp, ha⟩
    · obtain ⟨s, hs, h⟩ := ih x hx; exact ⟨s, by simp [hs], h⟩

/-- A stamp has the same variable on both sides. -/
theorem Holds.lookup {vs : Vars} {E : List (Nat × Block × Int)} (h : ListForall2 (Holds N e) vs E)
    (i : Nat) : (vs.lookup i = none ∧ E.lookup i = none) ∨ ∃ a t b n, vs.lookup i = some (a, t) ∧
      E.lookup i = some (b, n) ∧ PTree.get a e = some (b, t) := by
  induction h with
  | nil => exact .inl ⟨rfl, rfl⟩
  | cons ha _ ih =>
    rename_i x s _ _ _
    rcases x with ⟨j, a, t⟩
    rcases s with ⟨j', b, n⟩
    obtain ⟨hj, hb, _⟩ := ha
    cases hj
    simp only [List.lookup_cons]
    cases hi : i == j
    · exact ih
    · exact .inr ⟨a, t, b, n, rfl, rfl, hb⟩

/-! ## Parameters -/

theorem bind_vars (hN : ge.genv_cenv = N.env) : ∀ (ps : List (C.ident × C.typ)) (xs ys : Vars)
    (E : List (Nat × Block × Int)) (vs : List Val) (m m' : Mem),
    ps.mapM (fun p => N.type p.2) = some (xs.map (·.2.2)) →
    ListForall2 (Holds N e) (xs ++ ys) E → bindParams N ps E vs m = some m' →
    bind_parameters ge e m (xs.map (·.2)) vs m'
  | [], xs, ys, E, vs, m, m', ht, _, h => by
      cases xs with
      | cons => simp at ht
      | nil =>
        cases vs with
        | nil => simp only [bindParams] at h; cases h; exact .bind_parameters_nil m
        | cons => simp [bindParams] at h
  | p :: ps, xs, ys, E, vs, m, m', ht, hE, h => by
      rw [List.mapM_cons] at ht
      obtain ⟨t, htp, ht⟩ := Option.bind_eq_some_iff.mp ht
      obtain ⟨ts, hts, ht⟩ := Option.bind_eq_some_iff.mp ht
      cases xs with
      | nil => simp at ht
      | cons x xs =>
        simp only [Option.pure_def, Option.some.injEq, List.map_cons, List.cons.injEq] at ht
        obtain ⟨rfl, rfl⟩ := ht
        cases hE with
        | cons hx hE =>
        rename_i s E
        rcases s with ⟨i, b, n⟩
        cases vs with
        | nil => simp [bindParams] at h
        | cons v vs =>
          simp only [bindParams, htp, Option.bind_eq_bind, Option.bind_some] at h
          obtain ⟨⟨_, m₁, Z⟩, ha, h⟩ := Option.bind_eq_some_iff.mp h
          refine .bind_parameters_cons _ _ _ _ _ _ v _ _ _ hx.2.1 ?_
            (bind_vars hN ps xs ys E vs m₁ m' hts hE h)
          unfold assign at ha
          split at ha
          · rename_i chunk hm
            obtain ⟨_, hv, ha⟩ := Option.bind_eq_some_iff.mp ha
            obtain ⟨m₂, hs, ha⟩ := Option.bind_eq_some_iff.mp ha
            cases ha
            exact .assign_loc_value _ _ _ hm (by simpa [guard] using hv) hs
          · rename_i hm
            split at ha
            · rename_i c q
              obtain ⟨hg, ha⟩ := guard_inv ha
              obtain ⟨bytes, hl, ha⟩ := Option.bind_eq_some_iff.mp ha
              obtain ⟨m₂, hs, ha⟩ := Option.bind_eq_some_iff.mp ha
              cases ha
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
              have h₁ := hg.1.1
              have h₂ := hg.1.2
              have h₃ := hg.2
              rw [← hN] at h₁ h₂
              refine .assign_loc_copy _ _ _ _ hm h₁ h₂ ?_ (by rw [hN]; exact hl) hs
              rw [hN]
              simp only [separate, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, decide_eq_true_eq] at h₃
              tauto
            · contradiction
          · contradiction

/-! ## The end of the activation -/

theorem free_swap {m m₁ m₂ : Mem} {b c : Block} {lo hi lo' hi' : Int} (hn : b ≠ c)
    (h : Mem.free m b lo hi = some m₁) (k : Mem.free m₁ c lo' hi' = some m₂) :
    ∃ m₃, Mem.free m c lo' hi' = some m₃ ∧ Mem.free m₃ b lo hi = some m₂ := by
  have hr := Mem.free_range_perm _ _ _ _ _ h
  have kr := Mem.free_range_perm _ _ _ _ _ k
  obtain ⟨m₃, h₃⟩ := Mem.range_perm_free m c lo' hi' fun o ho =>
    Mem.perm_free_3 _ _ _ _ _ h _ _ _ _ (kr o ho)
  obtain ⟨m₄, h₄⟩ := Mem.range_perm_free m₃ b lo hi fun o ho =>
    Mem.perm_free_1 _ _ _ _ _ h₃ _ _ _ _ (.inl hn) (hr o ho)
  refine ⟨m₃, h₃, ?_⟩
  rw [h₄]
  congr 1
  rw [Mem.free_result _ _ _ _ _ h₄, Mem.free_result _ _ _ _ _ h₃, Mem.free_result _ _ _ _ _ k,
    Mem.free_result _ _ _ _ _ h]
  simp only [Mem.unchecked_free, PMap.gso _ _ _ _ hn, PMap.gso _ _ _ _ (Ne.symm hn)]
  congr 1
  refine Prod.ext rfl ?_
  refine PTree.extensionality _ _ fun i => ?_
  simp only [PMap.set, PTree.gsspec]
  by_cases h₁ : i = b <;> by_cases h₂ : i = c <;> simp_all

/-- The order in which different blocks are freed does not matter. -/
theorem free_perm {xs ys : List (Block × Int × Int)} (h : xs.Perm ys) :
    (xs.map (·.1)).Nodup → ∀ {m m' : Mem}, Mem.free_list m xs = some m' →
      Mem.free_list m ys = some m' := by
  induction h with
  | nil => exact fun _ _ _ h => h
  | cons x _ ih =>
    rcases x with ⟨b, lo, hi⟩
    intro hn m m' h
    simp only [List.map_cons, List.nodup_cons] at hn
    simp only [Mem.free_list] at h ⊢
    cases hf : Mem.free m b lo hi with
    | none => rw [hf] at h; contradiction
    | some m₁ => rw [hf] at h; exact ih hn.2 h
  | swap x y l =>
    rcases x with ⟨b, lo, hi⟩
    rcases y with ⟨c, lo', hi'⟩
    intro hn m m' h
    simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at hn
    simp only [Mem.free_list] at h ⊢
    cases hf : Mem.free m c lo' hi' with
    | none => rw [hf] at h; contradiction
    | some m₁ =>
      rw [hf] at h
      dsimp only at h
      cases hf' : Mem.free m₁ b lo hi with
      | none => rw [hf'] at h; contradiction
      | some m₂ =>
        rw [hf'] at h
        obtain ⟨m₃, h₁, h₂⟩ := free_swap hn.1.1 hf hf'
        rw [h₁]; dsimp only; rw [h₂]; exact h
  | trans h _ ih₁ ih₂ =>
    intro hn m m' hm
    exact ih₂ ((h.map _).nodup_iff.mp hn) (ih₁ hn hm)

theorem nodup {l : List Ident} (h : ListNorepet l) : l.Nodup := by
  induction h with
  | nil => exact .nil
  | cons h _ ih => exact List.nodup_cons.mpr ⟨h, ih⟩

/-- The blocks that Csem frees are those of the typed activation. -/
theorem env_blocks (hN : ge.genv_cenv = N.env) {vs : Vars} {E : List (Nat × Block × Int)}
    (h : ListForall2 (Holds N e) vs E) (hn : (vs.map (·.2.1)).Nodup)
    (hout : ∀ a, a ∉ vs.map (·.2.1) → PTree.get a e = none) :
    (E.map whole).Perm (blocks_of_env ge e) := by
  -- the environment as a list
  let l : List (Ident × (Block × Ctypes.type)) := (vs.zip E).map fun p => (p.1.2.1, p.2.2.1, p.1.2.2)
  have hkeys : l.map Prod.fst = vs.map (·.2.1) := by
    simp only [l, List.map_map]
    clear hn hout
    induction h with
    | nil => rfl
    | cons _ _ ih => simpa using ih
  have hblocks : l.map (block_of_binding ge) = E.map whole := by
    simp only [l, List.map_map]
    clear hn hout hkeys l
    induction h with
    | nil => rfl
    | cons ha _ ih =>
      simp only [List.zip_cons_cons, List.map_cons, List.cons.injEq]
      refine ⟨?_, ih⟩
      simp only [Function.comp_apply, block_of_binding, whole, ha.2.2, Composites.size, hN]
  have hget : ∀ x ∈ l, PTree.get x.1 e = some x.2 := by
    intro x hx
    obtain ⟨⟨y, s⟩, hy, rfl⟩ := List.mem_map.mp hx
    clear hn hout hkeys hblocks hx l
    induction h with
    | nil => simp at hy
    | cons ha _ ih =>
      simp only [List.zip_cons_cons, List.mem_cons] at hy
      rcases hy with hy | hy
      · cases hy; exact ha.2.1
      · exact ih hy
  rw [← hblocks]
  refine List.Perm.map _ ?_
  refine (List.perm_ext_iff_of_nodup (List.Nodup.of_map _ (hkeys ▸ hn))
    (List.Nodup.of_map _ (nodup (PTree.elements_keys_norepet e)))).mpr fun x => ?_
  constructor
  · exact fun hx => PTree.elements_correct e x.1 x.2 (hget x hx)
  · intro hx
    have hx := PTree.elements_complete e x.1 x.2 hx
    by_cases ha : x.1 ∈ vs.map (·.2.1)
    · rw [← hkeys] at ha
      obtain ⟨y, hy, he⟩ := List.mem_map.mp ha
      have := hget y hy
      rw [he, hx] at this
      have : y = x := Prod.ext he (Option.some.inj this).symm
      exact this ▸ hy
    · rw [hout _ ha] at hx; contradiction

end LCC.Cfrontend.C2CProof.Objects
