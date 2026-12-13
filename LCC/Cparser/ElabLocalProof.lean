/-
  Direct scalar automatic declaration elaboration. Elab binds the
  identifier before processing the initializer, then installs the
  refined type again. Both insertions preserve name and stamp lookup.
-/
import LCC.Cparser.ElabBodyProof

namespace LCC.Cparser.ElabProof

theorem LocalScope.refresh {Γ env} (h : LocalScope Γ env) {i : C.ident}
    (current : resolve Γ.ids i.name = some i) :
    LocalScope Γ (Env.add_ident env i .Storage_auto intTy) := by
  constructor
  · intro x j bound
    rw [lookup_add]
    split
    · rename_i eq
      rw [← eq, current] at bound
      cases bound
      rfl
    · exact h.visible x j bound
  · intro j hj
    rw [find_add]
    split
    · rfl
    · exact h.stamped j hj
  · exact h.below

def refined (env : Env.t) (i : C.ident) : Env.t :=
  Env.add_ident (Env.add_ident env i .Storage_auto intTy) i .Storage_auto intTy

theorem LocalScope.rebind {Γ env} (h : LocalScope Γ env) (i : C.ident)
    (fresh : Γ.next ≤ i.stamp) :
    LocalScope (Γ.push i) (ElabProof.refined env i) :=
  (h.push i fresh).refresh (by simp [Context.push, resolve])

inductive DirectInit (Γ : Scope) : init_expression → Prop where
  | uninitialized : DirectInit Γ .NO_INIT
  | single {e} : Budgeted Γ e → DirectInit Γ (.SINGLE_INIT e)

private theorem enter {env : Env.t} {x : String} (l : loc)
    (st : Elab.ElabState) (ht : Elab.redef Env.lookup_typedef env x = false)
    (hi : Elab.redef Env.lookup_ident env x = false) :
    let i : C.ident := ⟨x, st.gensym.next + 1⟩
    StateT.run (Elab.enter_or_refine_ident true l env x .Storage_auto intTy) st =
      pure ((i, .Storage_auto, Env.add_ident env i .Storage_auto intTy, intTy, false),
        {st with gensym := ⟨i.stamp⟩}) := by
  funext ds
  exact enter_auto_run l intTy st ds ht hi

theorem elab_enter_decdef_auto {env : Env.t} {x : String} (l : loc)
    (st : Elab.ElabState) (ht : Elab.redef Env.lookup_typedef env x = false)
    (hi : Elab.redef Env.lookup_ident env x = false) (inline : Bool) (decls : List C.decl)
    {ie : init_expression} {init : Option C.init}
    (run : let env' := Env.add_ident env ⟨x, st.gensym.next+1⟩ .Storage_auto intTy
           Elab.elab_initializer Elab.elab_expr_f l env' x intTy ie = pure (intTy, init, env')) :
    let i : C.ident := ⟨x, st.gensym.next+1⟩
    StateT.run (Elab.enter_decdef true inline l .Storage_default decls env x intTy ie) st =
      pure (((.mk .Storage_auto i intTy init :: decls), refined env i),
        {st with gensym := ⟨i.stamp⟩}) := by
  intro i
  have nf : Cutil.is_function_type env intTy = false := rfl
  have qa : Cutil.is_qualified_array intTy = false := rfl
  have nd (e : Env.t) : Cutil.incomplete_type e intTy = false := rfl
  have nv (e : Env.t) : Cutil.is_void_type e intTy = false := rfl
  have auto : (C.storage.Storage_default == .Storage_default) = true := rfl
  have reg : (C.storage.Storage_default == .Storage_register) = false := rfl
  have ext : (C.storage.Storage_default == .Storage_extern) = false := rfl
  have aligned : Elab.check_reduced_alignment l env intTy = pure () := rfl
  have automatic : (C.storage.Storage_auto == .Storage_static) = false := rfl
  have initEq := run
  dsimp only at initEq
  simp only [Elab.enter_decdef, nf, qa, nd, nv, reg, ext, auto, Bool.false_and, Bool.true_and,
    Bool.and_false, Bool.and_true, Bool.not_false, Bool.not_true, Bool.false_or,
    Bool.false_eq_true, ↓reduceIte, pure_bind, StateT.run_bind, enter l st ht hi, initEq, aligned, automatic]
  rfl

theorem DirectInit.elaborates {Γ : Context} {env ie}
    (h : DirectInit Γ.ids ie) (lexical : LocalScope Γ env) (l : loc) (x : String) :
    ∃ init, TypedInit Γ.ids ie init ∧
      Elab.elab_initializer Elab.elab_expr_f l env x intTy ie = pure (intTy, init, env) := by
  cases h with
  | uninitialized => exact ⟨none, .uninitialized, rfl⟩
  | single e =>
      obtain ⟨t, typed, run⟩ := e.compile lexical
      exact ⟨_, .single typed,
        Elab.elab_initializer_int (ee := Elab.elab_expr_f)
          (run lexical Elab.ctx_constexp l) typed.type x⟩

def localDecl (x : String) (ie : init_expression) (m l : loc) : definition :=
  .DECDEF ([.SpecType .Tint], [.Init_name (.Name x .JUSTBASE [] m) ie]) l

/-- Success of the actual definition elaborator with a singleton
    signed-int declarator. The expression runs after the first binding,
    including in the self-initialization case. -/
theorem LocalScope.declare {Γ env} (lexical : LocalScope Γ env)
    (x : String) (m l : loc) (inline : Bool) (st : Elab.ElabState)
    (ht : Elab.redef Env.lookup_typedef env x = false)
    (hi : Elab.redef Env.lookup_ident env x = false)
    (fresh : Γ.next ≤ st.gensym.next + 1)
    {ie : init_expression} (h : DirectInit (⟨x, st.gensym.next+1⟩ :: Γ.ids) ie) :
    let i : C.ident := ⟨x, st.gensym.next+1⟩
    ∃ d,
      StateT.run (Elab.elab_definition false true inline env (localDecl x ie m l)) st =
        pure (([d], refined env i), {st with gensym := ⟨i.stamp⟩}) ∧
      TypedStmt Γ (.DEFINITION (localDecl x ie m l)) (.mk (.Sdecl d) (Elab.elab_loc l))
        (Γ.push i) ∧
      LocalScope (Γ.push i) (refined env i) := by
  intro i
  obtain ⟨init, typed, run⟩ := h.elaborates (lexical.push i fresh) m x
  refine ⟨_, ?_, .decl rfl fresh typed, lexical.rebind i fresh⟩
  have entered := elab_enter_decdef_auto m st ht hi inline [] run
  rw [localDecl, Elab.local_definition, Elab.elab_decdef]
  simp only [List.isEmpty_cons, Elab.elab_int_specifier, pure_bind, Bool.false_eq_true,
    ↓reduceIte, Bool.and_false, Bool.not_true, List.foldlM_cons, List.foldlM_nil,
    Elab.elab_decdef_one_int, StateT.run_bind, entered]
  rfl

/-- Entering a nested block discharges the name-conflict checks for
    any bounded enclosing environment. -/
theorem LocalScope.declare_nested {Γ env} (lexical : LocalScope Γ env)
    (x : String) (m l : loc) (inline : Bool) (st : Elab.ElabState)
    (bounded : Bounded env st.gensym) (fresh : Γ.next ≤ st.gensym.next + 1)
    {ie : init_expression} (h : DirectInit (⟨x, st.gensym.next+1⟩ :: Γ.ids) ie) :
    let i : C.ident := ⟨x, st.gensym.next+1⟩
    let nested := Env.new_scope' st.gensym env
    ∃ d,
      StateT.run (Elab.elab_definition false true inline nested (localDecl x ie m l)) st =
        pure (([d], refined nested i), {st with gensym := ⟨i.stamp⟩}) ∧
      TypedStmt Γ (.DEFINITION (localDecl x ie m l)) (.mk (.Sdecl d) (Elab.elab_loc l))
        (Γ.push i) ∧
      LocalScope (Γ.push i) (refined nested i) := by
  obtain ⟨ht, hi⟩ := bounded.fresh_scope x
  exact (lexical.new_scope st.gensym).declare x m l inline st ht hi fresh h

end LCC.Cparser.ElabProof
