/-
  Direct elaboration of an int main(void) definition. This module
  specifies the raw reverse-order output before Cleanup.
-/
import LCC.Cparser.ElabBodyProof

namespace LCC.Cparser.ElabProof.Main

open Elab

def proto (param : loc) : decl_type :=
  .PROTO .JUSTBASE ([.PARAM [.SpecType .Tvoid] none .JUSTBASE [] param], false)

def source (nm param block l : loc) (ss : List statement) : definition :=
  .FUNDEF [.SpecType .Tint] (.Name "main" (proto param) [] nm) [] (.BLOCK ss block) l

abbrev ftype := C.typ.TFun intTy (some []) false []

def target (stamp : Nat) (block l : loc) (ts : List C.stmt) : C.globdecl :=
  ⟨.Gfundef ⟨.Storage_default, false, ⟨"main", stamp⟩, [], intTy, [], false, [],
    .mk (.Sseq (.mk (.Sblock ts) (elab_loc block))
      (.mk (.Sreturn (some (Cutil.intconst 0 .IInt))) Cutil.no_loc)) Cutil.no_loc⟩, elab_loc l⟩

def array (stamp : Nat) (l : loc) : C.globdecl :=
  let (ty, init) := __func__type_and_init "main"
  ⟨.Gdecl ⟨.Storage_static, ⟨"__func__", stamp⟩, ty, some init⟩, elab_loc l⟩

/-- Sufficient freshness conditions for the two reserved names. Other
    builtin variables, functions and typedefs can be present. -/
structure Fresh (env : Env.t) : Prop where
  mainId : previous_def Env.lookup_ident env "main" = none
  mainType : previous_def Env.lookup_typedef env "main" = none
  funcId : previous_def Env.lookup_ident env "__func__" = none
  funcType : previous_def Env.lookup_typedef env "__func__" = none

theorem Fresh.empty : Fresh Env.empty := by
  constructor <;> rfl

private theorem getState (st : ElabState) :
    StateT.run (getThe ElabState : ElabM _) st = pure (st, st) := rfl

private theorem Fresh.enter {env : Env.t} (h : Fresh env) (l : loc) (n : Nat)
    (st : ElabState) (top : st.top_environment = Env.empty) :
    StateT.run (enter_or_refine_function l env ⟨"main", n⟩ .Storage_default ftype) st =
    pure ((⟨"main", n⟩, .Storage_default,
      Env.add_ident env ⟨"main", n⟩ .Storage_default ftype, ftype, true), st) := by
  unfold enter_or_refine_function enter_or_refine_ident_base
  simp only [Bool.false_and, redef, h.mainType, h.mainId, Bool.false_eq_true, ↓reduceIte, pure_bind,
    StateT.run_bind, getState, top]
  rfl

def localEnv (env : Env.t) (n : Nat) : Env.t :=
  Env.add_ident
    (Env.add_ident (Env.new_scope' ⟨n+1⟩ env) ⟨"", n+2⟩ .Storage_default (.TVoid []))
    ⟨"main", n+1⟩ .Storage_default ftype

private theorem Fresh.static {env : Env.t} (h : Fresh env) (l : loc) (n : Nat) (ty : C.typ)
    (st : ElabState) :
    let id := (⟨"__func__", st.gensym.next+1⟩ : C.ident)
    StateT.run (enter_or_refine_ident true l (localEnv env n) "__func__" .Storage_static ty) st =
    pure ((id, .Storage_static, Env.add_ident (localEnv env n) id .Storage_static ty, ty, false),
      { st with gensym := ⟨st.gensym.next+1⟩ }) := by
  have ht : previous_def Env.lookup_typedef (localEnv env n) "__func__" = none := h.funcType
  have hi : previous_def Env.lookup_ident (localEnv env n) "__func__" = none := by
    simp only [localEnv, previous_def, lookup_add, show "main" ≠ "__func__" by decide,
      show "" ≠ "__func__" by decide, ↓reduceIte]
    exact h.funcId
  intro id
  have eq : enter_or_refine_ident_base true l (localEnv env n) id .Storage_static ty =
      pure (id, .Storage_static, Env.add_ident (localEnv env n) id .Storage_static ty, ty, false) := by
    simp only [enter_or_refine_ident_base, redef, id, ht, hi, Bool.false_eq_true, ↓reduceIte]
    rfl
  change (enter_or_refine_ident_base true l (localEnv env n) id .Storage_static ty)
      { st with gensym := ⟨st.gensym.next+1⟩ } = _
  rw [eq]
  rfl

private theorem define (st : ElabState) (l : loc) (clear : st.global_defines = ∅) :
    StateT.run (add_global_define l "main") st =
      pure ((), { st with global_defines := st.global_defines.insert "main" }) := by
  unfold add_global_define
  have absent : st.global_defines.contains "main" = false := by rw [clear]; rfl
  simp only [StateT.run_bind, getState, pure_bind, absent, Bool.false_eq_true, ↓reduceIte]
  rfl

set_option maxHeartbeats 1800000 in
private theorem definition_run {env : Env.t} (fresh : Fresh env)
    (nm param block l : loc) {ss ts n} (st : ElabState)
    (top : st.top_environment = Env.empty) (clear : st.global_defines = ∅)
    (notBuiltin : Env.is_builtin st.initial "main" = false)
    (labels : stmt_labels (.BLOCK ss block) = pure {})
    (body : ∀ localEnv ctx, ctx.ctx_return_typ = intTy → StableBody localEnv ctx n ss ts)
    (bound : n+3 ≤ 64 * ((reprStr (source nm param block l ss)).length + 2)) :
    ∃ e st',
      StateT.run (elab_definition false false false env (source nm param block l ss)) st =
        pure (([], e), st') ∧
      st'.top_declarations =
        target (st.gensym.next+1) block l ts :: array (st.gensym.next+3) l :: st.top_declarations ∧
      st'.gensym.next = st.gensym.next+3 := by
  rw [elab_definition, definitionBudget]
  generalize he : 64 * ((reprStr (source nm param block l ss)).length + 2) = f at bound ⊢
  obtain _ | _ | _ | f := f
  · omega
  · omega
  · omega
  have bodyEq (lenv : Env.t) :=
    StableBody.funbodyStep false false labels (body lenv) (f := f) (by omega)
  rw [source, proto, definitionStep, fuelStep, pure_bind]
  simp only [Bool.false_eq_true, ↓reduceIte, fundefStep, fuelStep, pure_bind]
  have sto : (C.storage.Storage_default == .Storage_auto ||
    C.storage.Storage_default == .Storage_register) = false := rfl
  have align : Cutil.has_std_alignas env ftype = false := rfl
  have complete : Cutil.incomplete_type env intTy = false := rfl
  have un (e : Env.t) : Cutil.unroll e intTy = intTy := rfl
  have attr (e : Env.t) : Cutil.attributes_of_type e ftype = [] := rfl
  let st₁ := { st with gensym := ⟨st.gensym.next+2⟩ }
  let st₂ := { st₁ with global_defines := st.global_defines.insert "main" }
  have enterEq := fresh.enter l (st.gensym.next+1) st₁ top
  have defEq := define st₁ l clear
  have staticEq := fresh.static l st.gensym.next (__func__type_and_init "main").1 st₂
  simp only [st₁, st₂, localEnv, ftype, intTy] at align complete un attr enterEq defEq staticEq
  simp only [StateT.run_bind, elab_fundef_name_int_void, getState, pure_bind, notBuiltin,
    Bool.false_eq_true, ↓reduceIte, StateT.run_pure, sto, align, complete, Bool.false_and,
    List.foldlM_nil, List.foldl_nil, bodyEq, beq_self_eq_true, un, attr,
    Cutil.find_custom_attributes, List.isEmpty_nil, Bool.not_true, Bool.or_false, ↓reduceIte,
    enterEq, defEq, staticEq]
  exact ⟨_, _, rfl, rfl, rfl⟩

/-- No target premise. Elaborate a single C99 main definition, obtaining
    the exact emitted buffer including the normally removed __func__
    object and the implicit return 0. The projected singleton function
    is well typed and agrees on partial return values. -/
theorem elaborate {env : Env.t} (fresh : Fresh env)
    (nm param block l : loc) {ss n} (st : ElabState)
    (top : st.top_environment = Env.empty) (clear : st.global_defines = ∅)
    (notBuiltin : Env.is_builtin st.initial "main" = false)
    (body : DirectBody [] ss n)
    (bound : n+3 ≤ 64 * ((reprStr (source nm param block l ss)).length + 2)) :
    ∃ e st' ts,
      StateT.run (elab_definition false false false env (source nm param block l ss)) st =
        pure (([], e), st') ∧
      st'.top_declarations =
        target (st.gensym.next+1) block l ts :: array (st.gensym.next+3) l :: st.top_declarations ∧
      st'.gensym.next = st.gensym.next+3 ∧
      TypedProgram [source nm param block l ss] [target (st.gensym.next+1) block l ts] ∧
      evalProgram [source nm param block l ss] =
        CSemantics.evalProgram [target (st.gensym.next+1) block l ts] := by
  obtain ⟨ts, typed, run⟩ := body.compile (LocalScope.empty env)
  have labels : stmt_labels (.BLOCK ss block) = pure {} := by
    rw [stmt_labels, stmt_labels_do, body.labels]
  obtain ⟨e, st', result, emitted, stamps⟩ := definition_run fresh nm param block l st
    top clear notBuiltin labels (fun lenv => run (LocalScope.empty lenv)) bound
  have typedProgram : TypedProgram [source nm param block l ss]
      [target (st.gensym.next+1) block l ts] := by
    rw [← body.expand] at typed
    exact .main (ss := ss) (ts := ts) rfl rfl typed (by simp [BlockScope])
  exact ⟨e, st', ts, result, emitted, stamps, typedProgram, typedProgram.eval_eq⟩

end LCC.Cparser.ElabProof.Main
