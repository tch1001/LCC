/-
  Entry to a function of the scalar fragment. Allocation and the storing
  of the arguments give an activation whose cells agree with the typed
  store, and a block for every variable.
-/
import LCC.Cfrontend.C2CScalarMemory
import LCC.Cfrontend.C2CScalarDen
import Mathlib.Data.List.Nodup

namespace LCC.Cfrontend.C2CProof.Scalars
open Cparser Csem Ctypes Csyntax Cop
open Cparser.CSemantics.Scalars hiding Args

/-- The conversion of a function. -/
def trFun (F : Names) (f : C.fundef) : function :=
  { fn_return := cty f.fd_ret, fn_callconv := cc_default
    fn_params := f.fd_params.map fun p => (F p.1.name, cty p.2)
    fn_vars := f.fd_locals.map fun d => (F d.id.name, cty d.ty)
    fn_body := trS F f.fd_body }

variable {G : Typing} {σ γ : Cells} {m m' m₀ m₁ m₂ : Mem} {b : Block} {ty : Ctypes.type} {e : env}
  {ge : genv}

/-- Before the frame exists, only the shared cells are known. -/
theorem Active.start (hr : Realizes G γ m) :
    Active G empty_env m (fun b => if G b = none then none else γ b) m := by
  have hc : Scalars.cells G empty_env = G := by
    funext b
    cases h : Scalars.cells G empty_env b with
    | none =>
      cases hg : G b with
      | none => rfl
      | some t => rw [cells_shared hg] at h; contradiction
    | some t =>
      rcases cells_inv h with h | ⟨_, i, hi⟩
      · exact h.symm
      · simp [empty_env, PTree.gempty] at hi
  refine ⟨Frame.empty m, by simp [empty_env, PTree.gempty], fun b ty hb => hr.valid hb,
    Grows.refl G m, ?_⟩
  rw [hc]
  exact hr.weaken fun b v hb hv => by simpa [hb] using hv

theorem Active.alloc (h : Active G e m₀ σ m) (i : Ident)
    (ht : Cell ty) (ha : Mem.alloc m 0 (sizeof ge.genv_cenv ty) = (m', b)) (hs : σ b = none) :
    Active G (PTree.set i (b, ty) e) m₀ σ m' := by
  have hf := h.frame.add i ht ha
  have new := Mem.fresh_block_alloc _ _ _ _ _ ha
  have hg : G b = none := by
    cases hg : G b with
    | none => rfl
    | some t => exact (new (h.grows.valid (h.old b t hg))).elim
  have back : ∀ {b' ty'}, Scalars.cells G (PTree.set i (b, ty) e) b' = some ty' →
      b' = b ∧ ty' = ty ∨ Scalars.cells G e b' = some ty' := by
    intro b' ty' hb
    rcases cells_inv hb with hb | ⟨hn, j, hj⟩
    · exact .inr (cells_shared hb)
    · by_cases he : j = i
      · subst j; rw [PTree.gss] at hj; cases hj; exact .inl ⟨rfl, rfl⟩
      · rw [PTree.gso _ _ _ _ he] at hj
        exact .inr (cells_frame h.frame hn hj)
  refine ⟨hf, ?_, h.old, h.grows.alloc ha, ?_⟩
  · intro j b' t hj
    by_cases he : j = i
    · subst j; rw [PTree.gss] at hj; cases hj
      exact fun hv => new (h.grows.valid hv)
    · rw [PTree.gso _ _ _ _ he] at hj
      exact h.fresh j b' t hj
  · refine ⟨fun b' t hb => ?_, fun b' t c hb hc => ?_, fun b' t c v hb hc hv => ?_⟩
    · rcases back hb with ⟨rfl, rfl⟩ | hb
      · exact ht
      · exact h.cells.cell _ _ hb
    · rcases back hb with ⟨rfl, rfl⟩ | hb
      · exact Mem.valid_access_freeable_any _ _ _ _ _ (hf.access i _ _ c (PTree.gss _ _ _) hc)
      · exact Mem.valid_access_alloc_other _ _ _ _ _ ha _ _ _ _ (h.cells.access b' t c hb hc)
    · rcases back hb with ⟨rfl, rfl⟩ | hb
      · rw [hs] at hv; contradiction
      · exact Mem.load_alloc_other _ _ _ _ _ ha _ _ _ _ (h.cells.read b' t c v hb hc hv)

/-- Allocation of all variables. -/
theorem Active.alloc_all {l : List (Ident × Ctypes.type)} (h : Active G e m₀ σ m)
    (hn : (l.map Prod.fst).Nodup) (hc : ∀ x ∈ l, Cell x.2)
    (hs : ∀ b, ¬ Mem.valid_block m₀ b → σ b = none) :
    let (e', m') := Cexec.do_alloc_variables ge e m l
    Active G e' m₀ σ m' ∧ (∀ x ∈ l, ∃ b, PTree.get x.1 e' = some (b, x.2)) ∧
      ∀ i, i ∉ l.map Prod.fst → PTree.get i e' = PTree.get i e := by
  induction l generalizing e m with
  | nil => exact ⟨h, by simp, fun _ _ => rfl⟩
  | cons x l ih =>
    obtain ⟨i, ty⟩ := x
    simp only [List.map_cons, List.nodup_cons] at hn
    let q := Mem.alloc m 0 (sizeof ge.genv_cenv ty)
    have ha : Mem.alloc m 0 (sizeof ge.genv_cenv ty) = (q.1, q.2) := rfl
    have hnew : σ q.2 = none := hs _ fun hv =>
      Mem.fresh_block_alloc _ _ _ _ _ ha (h.grows.valid hv)
    have h₁ := h.alloc i (hc _ (.head _)) ha hnew
    obtain ⟨h₂, hin, hout⟩ := ih h₁ hn.2 (fun x hx => hc x (.tail _ hx))
    refine ⟨h₂, ?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨q.2, (hout i hn.1).trans (PTree.gss _ _ _)⟩
      · exact hin x hx
    · intro j hj
      simp only [List.map_cons, List.mem_cons, not_or] at hj
      exact (hout j hj.2).trans (PTree.gso _ _ _ _ hj.1)

/-- Storing the arguments. -/
theorem Active.bind {l : List (Ident × Ctypes.type)} {vs : List Val} (h : Active G e m₀ σ m)
    (hn : (l.map Prod.fst).Nodup) (hb : ∀ x ∈ l, ∃ b, PTree.get x.1 e = some (b, x.2))
    (hlen : l.length = vs.length) (hc : ∀ x ∈ l.zip vs, val_casted x.2 x.1.2) :
    ∃ σ' m', bind_parameters ge e m l vs m' ∧ Active G e m₀ σ' m' ∧
      (∀ x ∈ l.zip vs, ∀ b ty, PTree.get x.1.1 e = some (b, ty) → σ' b = some x.2) ∧
      ∀ b, (∀ x ∈ l, ∀ ty, PTree.get x.1 e ≠ some (b, ty)) → σ' b = σ b := by
  induction l generalizing σ m vs with
  | nil =>
    cases vs with
    | nil => exact ⟨σ, m, .bind_parameters_nil _, h, by simp, fun _ _ => rfl⟩
    | cons => contradiction
  | cons x l ih =>
    obtain ⟨i, ty⟩ := x
    cases vs with
    | nil => contradiction
    | cons v vs =>
      simp only [List.map_cons, List.nodup_cons] at hn
      obtain ⟨b, hi⟩ := hb _ (.head _)
      dsimp only at hi
      obtain ⟨c, m₁, hp, hs, h₁⟩ := h.write (cells_frame h.frame (h.private_ hi) hi)
        (hc ((i, ty), v) (by simp))
      obtain ⟨hmode, hvol⟩ := plainChunk_inv hp
      obtain ⟨σ', m₂, hbind, h₂, hin, hout⟩ := ih h₁ hn.2 (fun x hx => hb x (.tail _ hx))
        (by simpa using hlen) (fun x hx => hc x (by simp [hx]))
      refine ⟨σ', m₂, .bind_parameters_cons _ _ _ _ _ _ _ _ _ _ hi
        (.assign_loc_value _ _ _ hmode hvol hs) hbind, h₂, ?_, ?_⟩
      · intro x hx b' ty' hb'
        simp only [List.zip_cons_cons, List.mem_cons] at hx
        rcases hx with rfl | hx
        · cases hi.symm.trans hb'
          rw [hout b fun y hy t hy' => hn.1 (List.mem_map.mpr ⟨y, hy,
            h.frame.unique _ _ _ _ _ hy' hi⟩)]
          simp [Cells.set]
        · exact hin x hx b' ty' hb'
      · intro b' hb'
        rw [hout b' fun x hx => hb' x (.tail _ hx)]
        simp only [Cells.set]
        rw [if_neg fun he => hb' _ (.head _) ty (by rw [he]; exact hi)]

/-! ## Entry -/

theorem slots_types {ps : List (C.ident × C.typ)} {xs : Vars} (h : slots ps = some xs)
    (F : Names) : (ps.map fun p => (F p.1.name, cty p.2)) =
      xs.map fun p => (F p.1.name, kindType p.2) := by
  induction ps generalizing xs with
  | nil => cases h; rfl
  | cons p ps ih =>
    obtain ⟨k, vars', hk, hs, rfl⟩ := slots_cons h
    rw [List.map_cons, List.map_cons, ih hs, kind_inv hk]
    rfl

theorem args_length {vs : List Val} {ks : List C.ikind} (h : CSemantics.Scalars.Args vs ks) :
    vs.length = ks.length := by
  induction vs generalizing ks with
  | nil => cases ks with
    | nil => rfl
    | cons => exact h.elim
  | cons v vs ih => cases ks with
    | nil => exact h.elim
    | cons k ks => simp [ih h.2]

theorem args_zip {vs : List Val} {xs : Vars}
    (h : CSemantics.Scalars.Args vs (xs.map Prod.snd)) : ∀ x ∈ xs.zip vs, Num x.2 (kindType x.1.2) := by
  induction xs generalizing vs with
  | nil => simp
  | cons p xs ih => cases vs with
    | nil => simp
    | cons v vs =>
      intro x hx
      simp only [List.zip_cons_cons, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact h.1
      · exact ih h.2 x hx

/-- The values that parameters have on entry. -/
theorem bindParams_zip {ps : List (C.ident × C.typ)} {xs : Vars} (hx : slots ps = some xs)
    {vs : List Val} {ρ : Store} (h : bindParams ps vs = some ρ) :
    ∀ i v, ρ i = some v → ∃ p, (p, v) ∈ xs.zip vs ∧ p.1.stamp = i := by
  induction ps generalizing xs vs ρ with
  | nil =>
    cases vs with
    | nil => cases h; exact nofun
    | cons => simp [bindParams] at h
  | cons p ps ih =>
    obtain ⟨k, ys, hk, hy, rfl⟩ := slots_cons hx
    cases vs with
    | nil => simp [bindParams] at h
    | cons v vs =>
      obtain ⟨id, t⟩ := p
      simp only [bindParams, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
      obtain ⟨ρ', hρ, rfl⟩ := h
      intro i w hw
      simp only [Store.set] at hw
      split at hw
      · rename_i he
        cases hw
        exact ⟨(id, k), by simp, he.symm⟩
      · obtain ⟨q, hq, he⟩ := ih hy hρ i w hw
        exact ⟨q, by simp [hq], he⟩

private def noWorld : LCC.World :=
  ⟨fun _ _ _ => none, fun _ _ _ _ => none, fun _ _ _ _ _ => none, []⟩

theorem bind_unique {l : List (Ident × Ctypes.type)} {vs : List Val}
    (h : bind_parameters ge e m l vs m₁) (h' : bind_parameters ge e m l vs m₂) : m₁ = m₂ :=
  Option.some.inj ((Cexec.sem_bind_parameters_complete ge (w := noWorld) h).symm.trans
    (Cexec.sem_bind_parameters_complete ge h'))

variable {F : Names} {f : C.fundef} {xs ys : Vars}

/-- Every variable has a block of its own. -/
theorem layout_exists (hF : Function.Injective F) (h : Active G e m₀ σ m) {ids : Vars}
    (hn : (ids.map (·.1.name)).Nodup) (hs : (ids.map (·.1.stamp)).Nodup)
    (hb : ∀ p ∈ ids, ∃ b, PTree.get (F p.1.name) e = some (b, kindType p.2)) :
    ∃ loc, (∀ p ∈ ids, PTree.get (F p.1.name) e = some (loc p.1.stamp, kindType p.2)) ∧
      Layout F ids loc ge e (Scalars.cells G e) := by
  classical
  have same : ∀ p ∈ ids, ∀ q ∈ ids, p.1.stamp = q.1.stamp → p = q := fun p hp q hq he =>
    List.inj_on_of_nodup_map hs hp hq he
  let loc : Nat → Block := fun n =>
    if h : ∃ b, ∃ p ∈ ids, p.1.stamp = n ∧ PTree.get (F p.1.name) e = some (b, kindType p.2)
    then h.choose else .xH
  have hloc : ∀ p ∈ ids, PTree.get (F p.1.name) e = some (loc p.1.stamp, kindType p.2) := by
    intro p hp
    obtain ⟨b, hb⟩ := hb p hp
    have hex : ∃ b, ∃ q ∈ ids, q.1.stamp = p.1.stamp ∧
        PTree.get (F q.1.name) e = some (b, kindType q.2) := ⟨b, p, hp, rfl, hb⟩
    obtain ⟨q, hq, he, hq'⟩ := hex.choose_spec
    cases same q hq p hp he
    simp only [loc, dif_pos hex]
    exact hq'
  refine ⟨loc, hloc, fun p hp => .inl (hloc p hp), fun p hp => ?_, fun p hp q hq he => ?_⟩
  · exact cells_frame h.frame (h.private_ (hloc p hp)) (hloc p hp)
  · have hp' := hloc p hp
    have hq' := hloc q hq
    rw [← he] at hq'
    have := hF (h.frame.unique _ _ _ _ _ hp' hq')
    rw [List.inj_on_of_nodup_map hn hp hq this]

/-- What the body of a function finds on entry. -/
structure Entered (G : Typing) (F : Names) (ids : Vars) (ge : genv) (ρ : Store) (γ : Cells)
    (m₀ : Mem) (loc : Nat → Block) (e : env) (σ : Cells) (m : Mem) : Prop where
  active : Active G e m₀ σ m
  shared : ∀ b, G b ≠ none → σ b = γ b
  layout : Layout F ids loc ge e (Scalars.cells G e)
  hidden : ∀ name, (∀ p ∈ ids, p.1.name ≠ name) → PTree.get (F name) e = none
  holds : Holds ids loc ρ σ

theorem norepet {l : List Ident} (h : l.Nodup) : ListNorepet l := by
  induction l with
  | nil => exact .nil
  | cons a l ih =>
    obtain ⟨hn, ht⟩ := List.nodup_cons.mp h
    exact .cons hn (ih ht)

/-- Entering a function: every execution reaches the body, in a frame of
    its own that holds the arguments. -/
theorem enter [ExternalCalls] (hF : Function.Injective F) (hx : slots f.fd_params = some xs)
    (hy : slots (f.fd_locals.map fun d => (d.id, d.ty)) = some ys)
    (hn : ((xs ++ ys).map (·.1.name)).Nodup) (hs : ((xs ++ ys).map (·.1.stamp)).Nodup)
    {vs : List Val} (ha : CSemantics.Scalars.Args vs (xs.map Prod.snd)) {ρ : Store}
    (hρ : bindParams f.fd_params vs = some ρ) (hr : Realizes G γ m) {k : cont} {r : Int32}
    (body : ∀ loc e σ m', Entered G F (xs ++ ys) ge ρ γ m loc e σ m' →
      Exits ge r (.State (trFun F f) (trS F f.fd_body) k e m')) :
    Exits ge r (.Callstate (.Internal (trFun F f)) vs k m) := by
  let l := (xs ++ ys).map fun p => (F p.1.name, kindType p.2)
  have hparams : (trFun F f).fn_params = xs.map fun p => (F p.1.name, kindType p.2) :=
    slots_types hx F
  have hvars : (trFun F f).fn_vars = ys.map fun p => (F p.1.name, kindType p.2) := by
    rw [← slots_types hy F, List.map_map]; rfl
  have hl : (trFun F f).fn_params ++ (trFun F f).fn_vars = l := by
    rw [hparams, hvars, ← List.map_append]
  have names : (l.map Prod.fst).Nodup := by
    have : l.map Prod.fst = ((xs ++ ys).map (·.1.name)).map F := by
      simp only [l, List.map_map]; rfl
    rw [this]
    exact hn.map hF
  have h₀ := Active.start hr
  have halloc := Cexec.do_alloc_variables_sound ge l empty_env m
  have h₁ := h₀.alloc_all (ge := ge) names
    (fun x hx => by obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx; exact ⟨_, rfl⟩)
    (fun b hb => by
      cases hg : G b with
      | none => simp
      | some t => exact (hb (hr.valid hg)).elim)
  generalize Cexec.do_alloc_variables ge empty_env m l = q at halloc h₁
  obtain ⟨e, m₁⟩ := q
  dsimp only at halloc h₁
  obtain ⟨h₁, hin, hout⟩ := h₁
  have hin' : ∀ p ∈ xs ++ ys, ∃ b, PTree.get (F p.1.name) e = some (b, kindType p.2) :=
    fun p hp => hin _ (List.mem_map.mpr ⟨p, hp, rfl⟩)
  have hlen := args_length ha
  have namesx : ((xs.map fun p => (F p.1.name, kindType p.2)).map Prod.fst).Nodup := by
    have : l.map Prod.fst = (xs.map fun p => (F p.1.name, kindType p.2)).map Prod.fst ++
        (ys.map fun p => (F p.1.name, kindType p.2)).map Prod.fst := by simp [l]
    rw [this] at names
    exact (List.nodup_append.mp names).1
  obtain ⟨σ, m₂, hbind, h₂, hval, hkeep⟩ := h₁.bind (l := xs.map fun p => (F p.1.name, kindType p.2))
    (vs := vs) namesx
    (fun x hx => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
      exact hin' p (List.mem_append_left _ hp))
    (by simpa using hlen.symm)
    (fun x hx => by
      rw [List.zip_map_left] at hx
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
      exact (args_zip ha p hp).casted)
  obtain ⟨loc, hloc, hlay⟩ := layout_exists (ge := ge) hF h₂ hn hs hin'
  have next := body loc e σ m₂ ⟨h₂, ?_, hlay, ?_, ?_⟩
  · refine Exits.unique_step (.inr (.step_internal_function (trFun F f) _ k _ _ _ _ ?_
      (by rw [hl]; exact halloc) (by rw [hparams]; exact hbind))) (by intro x hx; cases hx) ?_ next
    · have : var_names (trFun F f).fn_params ++ var_names (trFun F f).fn_vars = l.map Prod.fst := by
        rw [← hl]; simp [var_names]
      rw [this]
      exact norepet names
    · intro t z hz
      rcases hz with hz | hz
      · cases hz
      cases hz with
      | step_internal_function _ _ _ _ _ _ _ _ ha hb =>
        rw [hl] at ha
        have heq := (Cexec.do_alloc_variables_complete ge ha).symm.trans
          (Cexec.do_alloc_variables_complete ge halloc)
        cases heq
        rw [hparams] at hb
        cases bind_unique hb hbind
        exact ⟨rfl, rfl⟩
  · intro b hb
    rw [hkeep b fun x hx ty hi => hb (h₂.private_ hi), if_neg hb]
  · intro name hne
    have : F name ∉ l.map Prod.fst := by
      intro hm
      simp only [l, List.map_map, List.mem_map] at hm
      obtain ⟨p, hp, he⟩ := hm
      exact hne p hp (hF he)
    rw [hout _ this]
    exact PTree.gempty ..
  · intro p hp v hv
    obtain ⟨q, hq, he⟩ := bindParams_zip hx hρ _ v hv
    have hqx := (List.of_mem_zip hq).1
    cases List.inj_on_of_nodup_map hs (List.mem_append_left _ hqx) hp he
    refine hval ((F p.1.name, kindType p.2), v) ?_ _ _ (hloc p (List.mem_append_left _ hqx))
    rw [List.zip_map_left]
    exact List.mem_map.mpr ⟨_, hq, rfl⟩

end LCC.Cfrontend.C2CProof.Scalars
