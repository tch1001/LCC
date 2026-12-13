/-
  Clight local simplification. The lifting decision is independent of
  pointer width. Cast elision, debug signatures and the normalization
  of lifted parameters still depend on the selected machine.
-/
import LCC.Target.Cshmgen
import LCC.Cfrontend.SimplLocals

namespace LCC.Target.SimplLocals

open Ctypes Cop Clight LCC.SimplLocals

def makeCast (t : Target) (a : expr) (tto : Ctypes.type) : expr :=
  match Cshmgen.classifyCast t (typeof a) tto with
  | .cast_case_pointer
  | .cast_case_i2i .I32 _
  | .cast_case_f2f
  | .cast_case_s2s
  | .cast_case_l2l
  | .cast_case_struct ..
  | .cast_case_union ..
  | .cast_case_void => a
  | _ => .Ecast a tto

def debugTemp (t : Target) (id : Ident) (ty : Ctypes.type) : statement :=
  .Sbuiltin none (.EF_debug (.xO .xH) id [t.typ_of_type ty])
    [typeconv ty] [.Etempvar id ty]

def debugVar (t : Target) (id : Ident) (ty : Ctypes.type) : statement :=
  .Sbuiltin none (.EF_debug (.xI (.xO .xH)) id [t.Tptr])
    [.Tpointer ty noattr] [.Eaddrof (.Evar id ty) (.Tpointer ty noattr)]

def setDebug [CompilerOptions] (t : Target) (id : Ident) (ty : Ctypes.type)
    (a : expr) : statement :=
  if debug () then
    .Ssequence (.Sset id (makeCast t a ty)) (debugTemp t id ty)
  else .Sset id (makeCast t a ty)

mutual
  def simplStmt [CompilerOptions] (t : Target) (cenv : compilenv) : statement → Res statement
    | .Sskip => .ok .Sskip
    | .Sassign lhs rhs =>
        match is_liftable_var cenv lhs with
        | some id => .ok (setDebug t id (typeof lhs) (simpl_expr cenv rhs))
        | none => .ok (.Sassign (simpl_expr cenv lhs) (simpl_expr cenv rhs))
    | .Sset id rhs => do
        let _ ← check_temp cenv id
        .ok (.Sset id (simpl_expr cenv rhs))
    | .Scall dst fn args => do
        let _ ← check_opttemp cenv dst
        .ok (.Scall dst (simpl_expr cenv fn) (simpl_exprlist cenv args))
    | .Sbuiltin dst ef tyargs args => do
        let _ ← check_opttemp cenv dst
        .ok (.Sbuiltin dst ef tyargs (simpl_exprlist cenv args))
    | .Ssequence first second => do
        let first' ← simplStmt t cenv first
        let second' ← simplStmt t cenv second
        .ok (.Ssequence first' second')
    | .Sifthenelse cond ifso ifnot => do
        let ifso' ← simplStmt t cenv ifso
        let ifnot' ← simplStmt t cenv ifnot
        .ok (.Sifthenelse (simpl_expr cenv cond) ifso' ifnot')
    | .Sloop body iter => do
        let body' ← simplStmt t cenv body
        let iter' ← simplStmt t cenv iter
        .ok (.Sloop body' iter')
    | .Sbreak => .ok .Sbreak
    | .Scontinue => .ok .Scontinue
    | .Sreturn result => .ok (.Sreturn (result.map (simpl_expr cenv)))
    | .Sswitch arg cases => do
        let cases' ← simplLabels t cenv cases
        .ok (.Sswitch (simpl_expr cenv arg) cases')
    | .Slabel lbl body => do
        let body' ← simplStmt t cenv body
        .ok (.Slabel lbl body')
    | .Sgoto lbl => .ok (.Sgoto lbl)

  def simplLabels [CompilerOptions] (t : Target) (cenv : compilenv) :
      labeled_statements → Res labeled_statements
    | .LSnil => .ok .LSnil
    | .LScons key body tail => do
        let body' ← simplStmt t cenv body
        let tail' ← simplLabels t cenv tail
        .ok (.LScons key body' tail')
end

def storeParams (t : Target) (cenv : compilenv) :
    List (Ident × Ctypes.type) → statement → statement
  | [], s => s
  | (id, ty) :: params, s =>
      if VSet.mem id cenv then
        if t.normalizeParameter (argtype_of_type ty) then
          .Ssequence (.Sset id (makeCast t (.Etempvar id ty) ty))
            (storeParams t cenv params s)
        else storeParams t cenv params s
      else
        .Ssequence (.Sassign (.Evar id ty) (.Etempvar id ty))
          (storeParams t cenv params s)

def addLocalVariable (t : Target) (atk : VSet.t) (idTy : Ident × Ctypes.type)
    (cenv : compilenv) : compilenv :=
  match idTy with
  | (id, ty) =>
      match t.access_mode ty with
      | .By_value _ => if VSet.mem id atk then cenv else VSet.add id cenv
      | _ => cenv

def environment (t : Target) (f : function) : compilenv :=
  let atk := addr_taken_stmt f.fn_body
  (f.fn_params ++ f.fn_vars).foldr (addLocalVariable t atk) VSet.empty

def addDebugVar (t : Target) (idTy : Ident × Ctypes.type) (s : statement) : statement :=
  .Ssequence (debugVar t idTy.1 idTy.2) s

def addDebugVars [CompilerOptions] (t : Target) (vars : List (Ident × Ctypes.type))
    (s : statement) : statement :=
  if debug () then vars.foldr (addDebugVar t) s else s

def addDebugParam (t : Target) (idTy : Ident × Ctypes.type) (s : statement) : statement :=
  .Ssequence (debugTemp t idTy.1 idTy.2) s

def addDebugParams [CompilerOptions] (t : Target) (params : List (Ident × Ctypes.type))
    (s : statement) : statement :=
  if debug () then params.foldr (addDebugParam t) s else s

def transfFunction [CompilerOptions] (t : Target) (f : function) : Res function := do
  let cenv := environment t f
  if !decide (ListDisjoint (var_names f.fn_params) (var_names f.fn_temps)) then
    Res.assertionFailed
  else
    let body' ← simplStmt t cenv f.fn_body
    let vars' := remove_lifted cenv (f.fn_params ++ f.fn_vars)
    let temps' := add_lifted cenv f.fn_vars f.fn_temps
    .ok
      { fn_return := f.fn_return
        fn_callconv := f.fn_callconv
        fn_params := f.fn_params
        fn_vars := vars'
        fn_temps := temps'
        fn_body := addDebugParams t f.fn_params
          (storeParams t cenv f.fn_params (addDebugVars t vars' body')) }

def transfFundef [CompilerOptions] (t : Target) : fundef → Res fundef
  | .Internal f => do
      let tf ← transfFunction t f
      .ok (.Internal tf)
  | .External ef args res cc => .ok (.External ef args res cc)

def transfProgram [CompilerOptions] (t : Target) (p : program) : Res program := do
  let p₁ ← transform_partial_program (transfFundef t)
    (Ctypes.program_of_program p)
  .ok
    { prog_defs := p₁.prog_defs
      prog_public := p₁.prog_public
      prog_main := p₁.prog_main
      prog_types := p.prog_types
      prog_comp_env := p.prog_comp_env
      prog_comp_env_eq := p.prog_comp_env_eq }

theorem addLocalVariable_eq (t : Target) :
    addLocalVariable t = add_local_variable := by
  funext atk x env
  obtain ⟨id, ty⟩ := x
  cases ty <;> rfl

theorem environment_eq (t : Target) (f : function) : environment t f = cenv_for f := by
  rw [environment, addLocalVariable_eq]
  rfl

theorem makeCast_built : makeCast built = LCC.SimplLocals.make_cast := by
  funext e ty
  unfold makeCast
  rw [Cshmgen.classifyCast_built]
  rfl

theorem debugTemp_built : debugTemp built = Sdebug_temp := by
  funext id ty
  unfold debugTemp
  rw [built_access.2]
  rfl

theorem debugVar_built : debugVar built = Sdebug_var := rfl

theorem storeParams_built (env : compilenv) (params : List (Ident × type)) (s : statement) :
    storeParams built env params s = store_params env params s := by
  induction params with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨id, ty⟩ := x
    simp only [storeParams, store_params, Cshmgen.normalizeParameter_built, makeCast_built, ih]

variable [CompilerOptions]

theorem setDebug_built : setDebug built = Sset_debug := by
  funext id ty e
  unfold setDebug
  rw [makeCast_built, debugTemp_built]
  rfl

theorem simplStmt_built (env : compilenv) (s : statement) :
    simplStmt built env s = simpl_stmt env s := by
  apply statement.rec
    (motive_1 := fun s => simplStmt built env s = simpl_stmt env s)
    (motive_2 := fun ls => simplLabels built env ls = simpl_lblstmt env ls)
  all_goals
    intros
    simp_all only [simplStmt, simplLabels, simpl_stmt, simpl_lblstmt, setDebug_built]
  all_goals rfl

theorem addDebugVars_built : addDebugVars built = add_debug_vars := rfl

theorem addDebugParams_built : addDebugParams built = add_debug_params := by
  have h : addDebugParam built = add_debug_param := by
    funext p s
    unfold addDebugParam
    rw [debugTemp_built]
    rfl
  funext params s
  unfold addDebugParams
  rw [h]
  rfl

theorem transfFunction_built (f : function) : transfFunction built f = transf_function f := by
  simp only [transfFunction, transf_function, environment_eq, simplStmt_built, addDebugVars_built,
    addDebugParams_built, storeParams_built]

theorem transfFundef_built : transfFundef built = LCC.SimplLocals.transf_fundef := by
  funext f
  cases f <;> simp only [transfFundef, LCC.SimplLocals.transf_fundef, transfFunction_built]

theorem transfProgram_built (p : program) : transfProgram built p = transf_program p := by
  unfold transfProgram
  rw [transfFundef_built]
  rfl

theorem function_layout {t : Target} {f g : function} (h : transfFunction t f = .ok g) :
    type_of_function g = type_of_function f ∧
    g.fn_vars = remove_lifted (cenv_for f) (f.fn_params ++ f.fn_vars) ∧
    g.fn_temps = add_lifted (cenv_for f) f.fn_vars f.fn_temps := by
  simp only [transfFunction, environment_eq] at h
  split at h
  · contradiction
  · obtain ⟨body, _, hb⟩ := Res.bind_inversion h
    cases hb
    exact ⟨rfl, rfl, rfl⟩

theorem signature_preserved {t : Target} {f g : fundef} (h : transfFundef t f = .ok g) :
    type_of_fundef g = type_of_fundef f := by
  cases f with
  | Internal fn =>
    simp only [transfFundef] at h
    obtain ⟨g, hg, he⟩ := Res.bind_inversion h
    cases he
    exact (function_layout hg).1
  | External => cases h; rfl

theorem symbols_preserved {t : Target} {p q : program} (h : transfProgram t p = .ok q)
    (id : Ident) :
    Genv.find_symbol (Clight.globalenv q).genv_genv id =
      Genv.find_symbol (Clight.globalenv p).genv_genv id := by
  obtain ⟨g, hg, he⟩ := Res.bind_inversion h
  cases he
  exact Genv.find_symbol_transf_partial (transfFundef t)
    (match_transform_partial_program (transfFundef t) _ _ hg) id

end LCC.Target.SimplLocals
