/-
  Entry to an int function with parameters. Allocation and the storing of
  arguments give a frame which agrees with the typed activation store.
-/
import LCC.Cfrontend.C2CCallLoop

namespace LCC.Cfrontend.C2CProof.Calls
open Cparser Cparser.CSemantics Ctypes Csyntax Cop Csem Direct
open Cparser.CSemantics.Calls hiding intTy

variable {Γ Γp Γl : Scope} {ρ σ : Store} {ge : genv} {e : env} {m₀ m m₁ m₂ : Mem}

/-- A frame depends on the typed store only through its defined reads. -/
theorem Active.congr (h : Active Γ ρ e m₀ m) (he : ∀ n v, read σ n = some v → read ρ n = some v) :
    Active Γ σ e m₀ m :=
  ⟨fun id i hi v hv => h.reads id i hi v (he _ _ hv), h.slots, h.distinct, h.only, h.owned⟩

theorem read_cons (ρ : Store) (s : Nat) (v : Option Int32) (n : Nat) :
    read ((s, v) :: ρ) n = if n = s then v else read ρ n := by
  unfold CSemantics.read
  rw [List.lookup_cons]
  by_cases h : n = s
  · simp [h]
  · simp [h, beq_eq_false_iff_ne.mpr h]

theorem read_unbound {n : Nat} (h : (ρ.lookup n).isNone) : read ρ n = none := by
  unfold CSemantics.read
  rw [Option.isNone_iff_eq_none.mp h]
  rfl

/-- Storing the arguments in the parameter slots. -/
theorem Active.bind {ps : List (C.ident × C.typ)} {vs : List Int32}
    (h : Active Γ ρ e m₀ m) (ge : genv) (hsub : ∀ p ∈ Γp, p ∈ Γ)
    (hp : ps.map Prod.fst = Γp.map Prod.fst) (hb : bindParams ρ ps vs = some σ) :
    ∃ m', bind_parameters ge e m (variables Γp) (vs.map .Vint) m' ∧ Active Γ σ e m₀ m' := by
  induction Γp generalizing ρ m ps vs with
  | nil =>
    cases ps with
    | cons => contradiction
    | nil =>
      cases vs with
      | cons => rw [bindParams] at hb <;> first | contradiction | nofun
      | nil =>
        rw [bindParams] at hb
        cases hb
        exact ⟨m, .bind_parameters_nil _, h⟩
  | cons p Γp ih =>
    obtain ⟨id, i⟩ := p
    cases ps with
    | nil => contradiction
    | cons q ps =>
      obtain ⟨id', t⟩ := q
      obtain ⟨rfl, htail⟩ := List.cons.inj hp
      unfold bindParams at hb
      split at hb <;> try contradiction
      rename_i v vs' he
      cases he
      simp only [bind, Option.bind_eq_some_iff] at hb
      obtain ⟨_, hg, hb⟩ := hb
      have hn : (ρ.lookup id'.stamp).isNone := by
        cases hx : (ρ.lookup id'.stamp).isNone
        · rw [hx] at hg; contradiction
        · rfl
      have hi : (id', i) ∈ Γ := hsub _ (.head _)
      -- the slot is declared but has no value yet
      have h₀ : Active Γ ((id'.stamp, none) :: ρ) e m₀ m := by
        refine h.congr fun n w hr => ?_
        rw [read_cons] at hr
        split at hr <;> first | contradiction | exact hr
      have hw : CSemantics.write ((id'.stamp, none) :: ρ) id'.stamp v =
          some ((id'.stamp, some v) :: (id'.stamp, none) :: ρ) := by simp [CSemantics.write, List.lookup]
      obtain ⟨b, m₁, hslot, hs, h₁⟩ := h₀.write ge hi hw
      have h₂ : Active Γ ((id'.stamp, some v) :: ρ) e m₀ m₁ := by
        refine h₁.congr fun n w hr => ?_
        rw [read_cons] at hr ⊢
        rw [read_cons]
        split at hr <;> rename_i hs
        · simp [hs, hr]
        · simp [hs, hr]
      obtain ⟨m₂, hm₂, h'⟩ := ih h₂ (fun p hp => hsub p (.tail _ hp)) htail hb
      exact ⟨m₂, .bind_parameters_cons _ _ _ _ _ _ _ _ _ _ hslot
        (.assign_loc_value _ .Mint32 _ rfl rfl hs) hm₂, h'⟩

/-- Declaring the remaining locals does not define any of them. -/
theorem locals_read {ids : List C.ident}
    (h : (ids.map localDecl).foldlM enterLocal ρ = some σ) :
    ∀ n v, read σ n = some v → read ρ n = some v := by
  induction ids generalizing ρ with
  | nil => cases h; exact fun _ _ h => h
  | cons id ids ih =>
    simp only [List.map_cons, List.foldlM_cons, bind, Option.bind_eq_some_iff] at h
    obtain ⟨ρ', hd, hs⟩ := h
    intro n v hr
    have := ih hs n v hr
    unfold enterLocal at hd
    simp [localDecl, CSemantics.declare, Direct.intTy] at hd
    cases he : ρ.lookup id.stamp <;> rw [he] at hd <;> try contradiction
    cases hd
    rw [read_cons] at this
    split at this <;> first | contradiction | exact this

theorem norepet {l : List Ident} (h : l.Nodup) : ListNorepet l := by
  induction l with
  | nil => exact .nil
  | cons a l ih =>
    obtain ⟨hn, ht⟩ := List.nodup_cons.mp h
    exact .cons hn (ih ht)

/-- Parameters in Γp, other locals in Γl. -/
def intFunction (Γp Γl : Scope) (u : statement) : function :=
  { fn_return := type_int32s, fn_callconv := cc_default, fn_params := variables Γp,
    fn_vars := variables Γl, fn_body := u }

theorem var_names_variables (Γ : Scope) : var_names (variables Γ) = Γ.map Prod.snd := by
  simp [var_names, variables, Function.comp_def]

private def noWorld : LCC.World := ⟨fun _ _ _ => none, fun _ _ _ _ => none, fun _ _ _ _ _ => none, []⟩

theorem bind_unique {l : List (Ident × Ctypes.type)} {vs : List Val}
    (h : bind_parameters ge e m l vs m₁) (h' : bind_parameters ge e m l vs m₂) : m₁ = m₂ :=
  Option.some.inj ((Cexec.sem_bind_parameters_complete ge (w := noWorld) h).symm.trans
    (Cexec.sem_bind_parameters_complete ge h'))

/-- Entering an int function. The body starts in a frame of its own,
    which holds the arguments and reads as the typed store. -/
theorem Exits.enter [ExternalCalls] {fd : C.fundef} {vs : List Int32} {u : statement}
    (he : Calls.enter fd vs = some σ)
    (hp : fd.fd_params.map Prod.fst = Γp.map Prod.fst)
    (hl : fd.fd_locals = (Γl.map Prod.fst).map localDecl)
    (hd : Distinct (Γp ++ Γl)) (hn : ((Γp ++ Γl).map Prod.snd).Nodup) {k : cont} {r : Int32}
    (body : ∀ e m', Active (Γp ++ Γl) σ e m m' →
      Exits ge r (.State (intFunction Γp Γl u) u k e m')) :
    Exits ge r (.Callstate (.Internal (intFunction Γp Γl u)) (vs.map .Vint) k m) := by
  unfold Calls.enter at he
  simp only [bind, Option.bind_eq_some_iff] at he
  obtain ⟨_, _, ρ, hb, hlocals⟩ := he
  rw [hl] at hlocals
  have halloc := Cexec.do_alloc_variables_sound ge (variables (Γp ++ Γl)) empty_env m
  have ho := (Owned.empty m).alloc ge (Γp ++ Γl)
  generalize Cexec.do_alloc_variables ge empty_env m (variables (Γp ++ Γl)) = q at halloc ho
  obtain ⟨e, m₁⟩ := q
  dsimp only at halloc ho
  obtain ⟨ho, hin, hout⟩ := ho
  have start : Active (Γp ++ Γl) [] e m m₁ := by
    refine ⟨nofun, fun id i hi => hin i (.inl (List.mem_map.mpr ⟨_, hi, rfl⟩)), hd, ?_, ho⟩
    intro i hi
    exact hout i hi (PTree.gempty ..)
  obtain ⟨m₂, hbind, h₂⟩ := start.bind ge (fun p hp => List.mem_append_left _ hp) hp hb
  have h := body e m₂ (h₂.congr (locals_read hlocals))
  have hvars : variables (Γp ++ Γl) = variables Γp ++ variables Γl := by simp [variables]
  rw [hvars] at halloc
  have nodup : ListNorepet (var_names (variables Γp) ++ var_names (variables Γl)) := by
    rw [var_names_variables, var_names_variables, ← List.map_append]
    exact norepet hn
  refine Exits.unique_step (.inr (.step_internal_function (intFunction Γp Γl u) _ k _ _ _ _
    nodup halloc hbind)) (by intro x hx; cases hx) ?_ h
  intro t z hz
  rcases hz with hz | hz
  · cases hz
  cases hz with
  | step_internal_function _ _ _ _ _ _ _ _ ha hb =>
    have heq := (Cexec.do_alloc_variables_complete ge ha).symm.trans
      (Cexec.do_alloc_variables_complete ge halloc)
    cases heq
    cases bind_unique hb hbind
    exact ⟨rfl, rfl⟩

end LCC.Cfrontend.C2CProof.Calls
