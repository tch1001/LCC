/-
  Ordered signed-int declaration groups. Elab folds left over the
  declarators, prepends each declaration, then reverses the result.
  Each initializer sees exactly the names introduced up to that point.
-/
import LCC.Cparser.ElabLocalProof

namespace LCC.Cparser.ElabProof

def spelling : init_name → String
  | .Init_name (.Name x _ _ _) _ => x

inductive DirectGroup : Scope → Nat → List init_name → Prop where
  | nil {Γ g} : DirectGroup Γ g []
  | cons {Γ g x m ie ns} :
      DirectInit (⟨x, g+1⟩ :: Γ) ie →
      DirectGroup (⟨x, g+1⟩ :: Γ) (g+1) ns →
      DirectGroup Γ g (.Init_name (.Name x .JUSTBASE [] m) ie :: ns)

def FreshNames (env : Env.t) (ns : List init_name) : Prop :=
  ∀ x ∈ ns.map spelling, Elab.redef Env.lookup_typedef env x = false ∧
    Elab.redef Env.lookup_ident env x = false

theorem FreshNames.nested {env g} (h : Bounded env g) (ns : List init_name) :
    FreshNames (Env.new_scope' g env) ns :=
  fun x _ => h.fresh_scope x

private theorem FreshNames.tail {env ns a} (fresh : FreshNames env (a :: ns))
    (distinct : spelling a ∉ ns.map spelling) (k : Nat) :
    FreshNames (refined env ⟨spelling a, k⟩) ns := by
  intro x hx
  have ne : spelling a ≠ x := fun eq => distinct (eq.symm ▸ hx)
  have old := fresh x (List.mem_cons_of_mem _ hx)
  refine ⟨old.1, ?_⟩
  simp only [refined, Elab.redef, Elab.previous_def, lookup_add, ne, ↓reduceIte]
  exact old.2

private structure Introduced (Γ Δ : Context) (ns : List init_name) : Prop where
  mono : Γ.next ≤ Δ.next
  names : ∃ added, Δ.ids = added ++ Γ.ids ∧
    added.map C.ident.name = (ns.map spelling).reverse

private theorem Introduced.cons {Γ Δ ns a g}
    (h : Introduced (Γ.push ⟨spelling a, g⟩) Δ ns) (fresh : Γ.next ≤ g) :
    Introduced Γ Δ (a :: ns) := by
  obtain ⟨ids, suffix, names⟩ := h.names
  refine ⟨Nat.le_trans (Nat.le_succ_of_le fresh) h.mono, ids ++ [⟨spelling a, g⟩], ?_, ?_⟩
  · simpa [Context.push] using suffix
  · simp [names]

private theorem Introduced.block {Γ Δ ns} (h : Introduced Γ Δ ns)
    (distinct : (ns.map spelling).Nodup) : BlockScope Γ Δ := by
  obtain ⟨ids, suffix, names⟩ := h.names
  unfold BlockScope
  simp [suffix, names, h.mono]
  exact (List.reverse_perm _).nodup_iff.mpr distinct

def groupDecl (ns : List init_name) (l : loc) : definition :=
  .DECDEF ([.SpecType .Tint], ns) l

def declareAt (l : loc) (d : C.decl) : C.stmt := .mk (.Sdecl d) (Elab.elab_loc l)

private def foldName (inline : Bool) :=
  Elab.elab_decdef_one false true inline .Storage_default false false false intTy

private theorem DirectGroup.fold {Γ : Context} {env ns} (inline : Bool)
    (l : loc) (st : Elab.ElabState) (group : DirectGroup Γ.ids st.gensym.next ns)
    (scope : LocalScope Γ env) (bound : Γ.next ≤ st.gensym.next+1)
    (fresh : FreshNames env ns) (distinct : (ns.map spelling).Nodup)
    (acc : List C.decl) :
    ∃ (ds : List C.decl) (env' : Env.t) (Δ : Context),
      StateT.run (ns.foldlM (foldName inline) (acc, env)) st =
        pure ((ds.reverse ++ acc, env'), {st with gensym := ⟨st.gensym.next + ns.length⟩}) ∧
      TypedBlock Γ (ns.map (singletonDecl l)) (ds.map (declareAt l)) Δ ∧
      LocalScope Δ env' ∧ Introduced Γ Δ ns := by
  induction ns generalizing Γ env st acc with
  | nil =>
      exact ⟨[], env, Γ, rfl, .nil, scope, Nat.le_refl _, [], rfl, rfl⟩
  | cons a ns ih =>
      cases group with
      | @cons _ _ x m ie _ init tail =>
          let i : C.ident := ⟨x, st.gensym.next+1⟩
          let st' := { st with gensym := (⟨i.stamp⟩ : Env.Gensym) }
          obtain ⟨ht, hi⟩ := fresh x (by simp [spelling])
          obtain ⟨value, typed, initial⟩ := init.elaborates (scope.push i bound) m x
          let d := C.decl.mk .Storage_auto i intTy value
          have first : StateT.run (foldName inline (acc, env)
              (.Init_name (.Name x .JUSTBASE [] m) ie)) st =
              pure ((d :: acc, refined env i), st') := by
            rw [foldName, Elab.elab_decdef_one_int]
            exact elab_enter_decdef_auto m st ht hi inline acc initial
          have nodup := List.nodup_cons.mp distinct
          obtain ⟨ds, env', Δ, run, block, localScope, added⟩ :=
            ih st' tail (scope.rebind i bound) (Nat.le_refl _) (fresh.tail nodup.1 _)
              nodup.2 (d :: acc)
          refine ⟨d :: ds, env', Δ, ?_, .cons (.decl rfl bound typed) block, localScope,
            .cons added bound⟩
          rw [List.foldlM_cons, StateT.run_bind, first, pure_bind]
          simpa [st', i, Nat.add_assoc, Nat.add_comm 1] using run

private theorem group_action {env : Env.t} {ns : List init_name} (l : loc)
    (inline : Bool) (nonempty : ns ≠ []) :
    Elab.elab_definition false true inline env (groupDecl ns l) =
      (do let (ds, env') ← ns.foldlM (foldName inline) ([], env)
          return (ds.reverse, env')) := by
  have notEmpty : ns.isEmpty = false := by cases ns <;> simp_all
  rw [groupDecl, Elab.local_definition, Elab.elab_decdef]
  simp only [notEmpty, Elab.elab_int_specifier, pure_bind]
  rfl

private theorem group_expand {ns : List init_name} (l : loc) (nonempty : ns ≠ []) :
    expandDecls [.DEFINITION (groupDecl ns l)] = ns.map (singletonDecl l) := by
  cases ns with
  | nil => contradiction
  | cons a ns => simp [groupDecl, expandDecls]

/-- Elab emits the declarations in source order and advances the counter
    once per declarator, even for a mixed initialized and uninitialized
    group. Freshness of the names is relative to the current scope. -/
theorem DirectGroup.elaborates {Γ : Context} {env ns} (inline : Bool)
    (l : loc) (st : Elab.ElabState) (group : DirectGroup Γ.ids st.gensym.next ns)
    (scope : LocalScope Γ env) (bound : Γ.next ≤ st.gensym.next+1)
    (fresh : FreshNames env ns) (distinct : (ns.map spelling).Nodup)
    (nonempty : ns ≠ []) :
    ∃ (ds : List C.decl) (env' : Env.t) (Δ : Context),
      StateT.run (Elab.elab_definition false true inline env (groupDecl ns l)) st =
        pure ((ds, env'), {st with gensym := ⟨st.gensym.next + ns.length⟩}) ∧
      TypedBlock Γ (expandDecls [.DEFINITION (groupDecl ns l)]) (ds.map (declareAt l)) Δ ∧
      LocalScope Δ env' ∧ BlockScope Γ Δ := by
  obtain ⟨ds, env', Δ, run, typed, visible, introduced⟩ :=
    group.fold inline l st scope bound fresh distinct []
  refine ⟨ds, env', Δ, ?_, ?_, visible, introduced.block distinct⟩
  · rw [group_action l inline nonempty, StateT.run_bind, run, pure_bind]
    simp
  · rw [group_expand l nonempty]
    exact typed

/-- Execution and semantic agreement in a fresh nested scope. Outer
    names may be shadowed by new locals. Distinct spellings are required
    only within this declaration group. -/
theorem DirectGroup.nested {Γ : Context} {env ns} (inline : Bool)
    (l : loc) (st : Elab.ElabState) (group : DirectGroup Γ.ids st.gensym.next ns)
    (scope : LocalScope Γ env) (bound : Γ.next ≤ st.gensym.next+1)
    (bounded : Bounded env st.gensym) (distinct : (ns.map spelling).Nodup)
    (nonempty : ns ≠ []) (diag : Diagnostics.DiagState) :
    let enclosing := Env.new_scope' st.gensym env
    ∃ (ds : List C.decl) (env' : Env.t) (Δ : Context),
      Diagnostics.Diag.run (StateT.run
        (Elab.elab_definition false true inline enclosing (groupDecl ns l)) st) diag =
        .ok (((ds, env'), {st with gensym := ⟨st.gensym.next + ns.length⟩}), diag) ∧
      LocalScope Δ env' ∧ BlockScope Γ Δ ∧
      ∀ ρ σ, MatchStore Γ ρ σ →
        MatchOutcome Δ (evalBlock ρ [.DEFINITION (groupDecl ns l)])
          (CSemantics.evalBlock σ (ds.map (declareAt l))) := by
  obtain ⟨ds, env', Δ, run, typed, visible, block⟩ :=
    group.elaborates inline l st (scope.new_scope _) bound (.nested bounded ns) distinct nonempty
  refine ⟨ds, env', Δ, ?_, visible, block, ?_⟩
  · rw [run]
    rfl
  · intro ρ σ agree
    have result := typed.preserve agree
    rw [evalBlock_expand] at result
    exact result

end LCC.Cparser.ElabProof
