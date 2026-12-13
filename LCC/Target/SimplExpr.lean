/-
  Csyntax to Clight. Choose a checked layout before extracting side
  effects. The legacy composite environment is carried only as metadata
  for compatibility with the original program type.
-/
import LCC.Target.SimplExprOps

namespace LCC.Target.SimplExpr

open Ctypes Cop LCC.SimplExpr

section Translation
variable {t : Target} (ce : Layout t)

mutual
  def translExpr (dest : destination) : Csyntax.expr → mon (List statement × expr)
    | .Eloc .. => error (msg "SimplExpr.transl_expr: Eloc")
    | .Evar id ty => ret (finish dest [] (.Evar id ty))
    | .Ederef arg ty => do
        let (statements, arg') ← translExpr .For_val arg
        ret (finish dest statements (Ederef' arg' ty))
    | .Efield record field ty => do
        let (statements, record') ← translExpr .For_val record
        ret (finish dest statements (.Efield record' field ty))
    | .Eval (.Vint value) ty => ret (finish dest [] (.Econst_int value ty))
    | .Eval (.Vfloat value) ty => ret (finish dest [] (.Econst_float value ty))
    | .Eval (.Vsingle value) ty => ret (finish dest [] (.Econst_single value ty))
    | .Eval (.Vlong value) ty => ret (finish dest [] (.Econst_long value ty))
    | .Eval _ _ => error (msg "SimplExpr.transl_expr: Eval")
    | .Esizeof source ty => ret (finish dest [] (.Esizeof source ty))
    | .Ealignof source ty => ret (finish dest [] (.Ealignof source ty))
    | .Evalof lvalue _ => do
        let (statements₁, lvalue') ← translExpr .For_val lvalue
        let (statements₂, arg') ← translValof ce (Csyntax.typeof lvalue) lvalue'
        ret (finish dest (statements₁ ++ statements₂) arg')
    | .Eaddrof lvalue ty => do
        let (statements, lvalue') ← translExpr .For_val lvalue
        ret (finish dest statements (Eaddrof' lvalue' ty))
    | .Eunop op arg ty => do
        let (statements, arg') ← translExpr .For_val arg
        ret (finish dest statements (.Eunop op arg' ty))
    | .Ebinop op left right ty => do
        let (statements₁, left') ← translExpr .For_val left
        let (statements₂, right') ← translExpr .For_val right
        ret (finish dest (statements₁ ++ statements₂)
          (.Ebinop op left' right' ty))
    | .Ecast arg ty =>
        match dest with
        | .For_val | .For_set _ => do
            let (statements, arg') ← translExpr .For_val arg
            ret (finish dest statements (.Ecast arg' ty))
        | .For_effects => translExpr .For_effects arg
    | .Eseqand left right ty => do
        let (statements₁, left') ← translExpr .For_val left
        match dest with
        | .For_val => do
            let temp ← gensym ty
            let setDest := set_destination.SDbase type_bool ty temp
            let (statements₂, _) ← translExpr (.For_set setDest) right
            ret
              (statements₁ ++
                [makeIf t left' (makeseq statements₂)
                  (.Sset temp (.Econst_int I32.zero ty))],
               .Etempvar temp ty)
        | .For_effects => do
            let (statements₂, _) ← translExpr .For_effects right
            ret
              (statements₁ ++ [makeIf t left' (makeseq statements₂) .Sskip],
               dummy_expr)
        | .For_set setDest => do
            let temp ← temp_for_sd ty setDest
            let setDest' := set_destination.SDcons type_bool ty temp setDest
            let (statements₂, _) ← translExpr (.For_set setDest') right
            ret
              (statements₁ ++
                [makeIf t left' (makeseq statements₂)
                  (makeseq (do_set setDest (.Econst_int I32.zero ty)))],
               dummy_expr)
    | .Eseqor left right ty => do
        let (statements₁, left') ← translExpr .For_val left
        match dest with
        | .For_val => do
            let temp ← gensym ty
            let setDest := set_destination.SDbase type_bool ty temp
            let (statements₂, _) ← translExpr (.For_set setDest) right
            ret
              (statements₁ ++
                [makeIf t left' (.Sset temp (.Econst_int I32.one ty))
                  (makeseq statements₂)],
               .Etempvar temp ty)
        | .For_effects => do
            let (statements₂, _) ← translExpr .For_effects right
            ret
              (statements₁ ++ [makeIf t left' .Sskip (makeseq statements₂)],
               dummy_expr)
        | .For_set setDest => do
            let temp ← temp_for_sd ty setDest
            let setDest' := set_destination.SDcons type_bool ty temp setDest
            let (statements₂, _) ← translExpr (.For_set setDest') right
            ret
              (statements₁ ++
                [makeIf t left'
                  (makeseq (do_set setDest (.Econst_int I32.one ty)))
                  (makeseq statements₂)],
               dummy_expr)
    | .Econdition cond ifso ifnot ty => do
        let (statements₁, cond') ← translExpr .For_val cond
        match dest with
        | .For_val => do
            let temp ← gensym ty
            let setDest := set_destination.SDbase ty ty temp
            let (statements₂, _) ← translExpr (.For_set setDest) ifso
            let (statements₃, _) ← translExpr (.For_set setDest) ifnot
            ret
              (statements₁ ++
                [makeIf t cond' (makeseq statements₂) (makeseq statements₃)],
               .Etempvar temp ty)
        | .For_effects => do
            let (statements₂, _) ← translExpr .For_effects ifso
            let (statements₃, _) ← translExpr .For_effects ifnot
            ret
              (statements₁ ++
                [makeIf t cond' (makeseq statements₂) (makeseq statements₃)],
               dummy_expr)
        | .For_set setDest => do
            let temp ← temp_for_sd ty setDest
            let setDest' := set_destination.SDcons ty ty temp setDest
            let (statements₂, _) ← translExpr (.For_set setDest') ifso
            let (statements₃, _) ← translExpr (.For_set setDest') ifnot
            ret
              (statements₁ ++
                [makeIf t cond' (makeseq statements₂) (makeseq statements₃)],
               dummy_expr)
    | .Eassign left right _ => do
        let (statements₁, left') ← translExpr .For_val left
        let (statements₂, right') ← translExpr .For_val right
        let bf ← bitfieldAccess ce left'
        let leftTy := Csyntax.typeof left
        match dest with
        | .For_val | .For_set _ => do
            let temp ← gensym leftTy
            ret (finish dest
              (statements₁ ++ statements₂ ++
                [.Sset temp (.Ecast right' leftTy),
                 makeAssign t bf left' (.Etempvar temp leftTy)])
              (make_assign_value bf (.Etempvar temp leftTy)))
        | .For_effects =>
            ret
              (statements₁ ++ statements₂ ++ [makeAssign t bf left' right'],
               dummy_expr)
    | .Eassignop op left right resultTy _ => do
        let leftTy := Csyntax.typeof left
        let (statements₁, left') ← translExpr .For_val left
        let (statements₂, right') ← translExpr .For_val right
        let (statements₃, oldValue) ← translValof ce leftTy left'
        let bf ← bitfieldAccess ce left'
        match dest with
        | .For_val | .For_set _ => do
            let temp ← gensym leftTy
            ret (finish dest
              (statements₁ ++ statements₂ ++ statements₃ ++
                [.Sset temp (.Ecast (.Ebinop op oldValue right' resultTy) leftTy),
                 makeAssign t bf left' (.Etempvar temp leftTy)])
              (make_assign_value bf (.Etempvar temp leftTy)))
        | .For_effects =>
            ret
              (statements₁ ++ statements₂ ++ statements₃ ++
                [makeAssign t bf left' (.Ebinop op oldValue right' resultTy)],
               dummy_expr)
    | .Epostincr kind lvalue _ => do
        let ty := Csyntax.typeof lvalue
        let (statements₁, lvalue') ← translExpr .For_val lvalue
        let bf ← bitfieldAccess ce lvalue'
        match dest with
        | .For_val | .For_set _ => do
            let temp ← gensym ty
            ret (finish dest
              (statements₁ ++
                [makeSet t bf temp lvalue',
                 makeAssign t bf lvalue'
                   (transl_incrdecr kind (.Etempvar temp ty) ty)])
              (.Etempvar temp ty))
        | .For_effects => do
            let (statements₂, oldValue) ← translValof ce ty lvalue'
            ret
              (statements₁ ++ statements₂ ++
                [makeAssign t bf lvalue' (transl_incrdecr kind oldValue ty)],
               dummy_expr)
    | .Ecomma first second _ => do
        let (statements₁, _) ← translExpr .For_effects first
        let (statements₂, result) ← translExpr dest second
        ret (statements₁ ++ statements₂, result)
    | .Ecall fn args ty => do
        let (statements₁, fn') ← translExpr .For_val fn
        let (statements₂, args') ← translExprlist args
        match dest with
        | .For_val | .For_set _ => do
            let temp ← gensym ty
            ret (finish dest
              (statements₁ ++ statements₂ ++ [.Scall (some temp) fn' args'])
              (.Etempvar temp ty))
        | .For_effects =>
            ret (statements₁ ++ statements₂ ++ [.Scall none fn' args'],
              dummy_expr)
    | .Ebuiltin ef argTys args ty => do
        let (statements, args') ← translExprlist args
        match dest with
        | .For_val | .For_set _ => do
            let temp ← gensym ty
            ret (finish dest
              (statements ++ [.Sbuiltin (some temp) ef argTys args'])
              (.Etempvar temp ty))
        | .For_effects =>
            ret (statements ++ [.Sbuiltin none ef argTys args'], dummy_expr)
    | .Eparen .. => error (msg "SimplExpr.transl_expr: paren")

  def translExprlist : Csyntax.exprlist → mon (List statement × List expr)
    | .Enil => ret ([], [])
    | .Econs head tail => do
        let (statements₁, head') ← translExpr .For_val head
        let (statements₂, tail') ← translExprlist tail
        ret (statements₁ ++ statements₂, head' :: tail')
end

def translExpression (source : Csyntax.expr) : mon (statement × expr) := do
  let (statements, result) ← translExpr ce .For_val source
  ret (makeseq statements, result)

def translExprStmt (source : Csyntax.expr) : mon statement := do
  let (statements, _) ← translExpr ce .For_effects source
  ret (makeseq statements)

def translIf (source : Csyntax.expr) (ifso ifnot : statement) : mon statement := do
  let (statements, result) ← translExpr ce .For_val source
  ret (makeseq (statements ++ [makeIf t result ifso ifnot]))

mutual
  def translStmt : Csyntax.statement → mon statement
    | .Sskip => ret .Sskip
    | .Sdo arg => translExprStmt ce arg
    | .Ssequence first second => do
        let first' ← translStmt first
        let second' ← translStmt second
        ret (.Ssequence first' second')
    | .Sifthenelse cond ifso ifnot => do
        let ifso' ← translStmt ifso
        let ifnot' ← translStmt ifnot
        let (condStmt, cond') ← translExpression ce cond
        if is_Sskip ifso && is_Sskip ifnot then
          ret (.Ssequence condStmt .Sskip)
        else
          ret (.Ssequence condStmt (.Sifthenelse cond' ifso' ifnot'))
    | .Swhile cond body => do
        let cond' ← translIf ce cond .Sskip .Sbreak
        let body' ← translStmt body
        ret (.Sloop (.Ssequence cond' body') .Sskip)
    | .Sdowhile cond body => do
        let cond' ← translIf ce cond .Sskip .Sbreak
        let body' ← translStmt body
        ret (.Sloop body' cond')
    | .Sfor init cond iter body => do
        let init' ← translStmt init
        let cond' ← translIf ce cond .Sskip .Sbreak
        let iter' ← translStmt iter
        let body' ← translStmt body
        if is_Sskip init then
          ret (.Sloop (.Ssequence cond' body') iter')
        else
          ret (.Ssequence init' (.Sloop (.Ssequence cond' body') iter'))
    | .Sbreak => ret .Sbreak
    | .Scontinue => ret .Scontinue
    | .Sreturn none => ret (.Sreturn none)
    | .Sreturn (some result) => do
        let (resultStmt, result') ← translExpression ce result
        ret (.Ssequence resultStmt (.Sreturn (some result')))
    | .Sswitch arg cases => do
        let (argStmt, arg') ← translExpression ce arg
        let cases' ← translLabels cases
        ret (.Ssequence argStmt (.Sswitch arg' cases'))
    | .Slabel label body => do
        let body' ← translStmt body
        ret (.Slabel label body')
    | .Sgoto label => ret (.Sgoto label)

  def translLabels : Csyntax.labeled_statements → mon labeled_statements
    | .LSnil => ret .LSnil
    | .LScons key body tail => do
        let body' ← translStmt body
        let tail' ← translLabels tail
        ret (.LScons key body' tail')
end

def translFunction [FreshIdentOracle] (f : Csyntax.function) : Res function :=
  match translStmt ce f.fn_body (initial_generator ()) with
  | .Err message => .error message
  | .Res body g _ => .ok
      { fn_return := f.fn_return
        fn_callconv := f.fn_callconv
        fn_params := f.fn_params
        fn_vars := f.fn_vars
        fn_temps := g.gen_trail
        fn_body := body }

def translFundef [FreshIdentOracle] : Csyntax.fundef → Res fundef
  | .Internal f => do
      let f' ← translFunction ce f
      .ok (.Internal f')
  | .External ef args res cc => .ok (.External ef args res cc)

end Translation

def translProgram [FreshIdentOracle] (t : Target) (p : Csyntax.program) : Res program := do
  let ce ← t.layout p.prog_types
  let p' ← transform_partial_program (translFundef ce)
    (Ctypes.program_of_program p)
  .ok
    { prog_defs := p'.prog_defs
      prog_public := p'.prog_public
      prog_main := p'.prog_main
      prog_types := p.prog_types
      prog_comp_env := p.prog_comp_env
      prog_comp_env_eq := p.prog_comp_env_eq }

variable (l : Layout built)

theorem translExpr_built (dest : destination) (e : Csyntax.expr) :
    translExpr l dest e = transl_expr l.builtEnv dest e := by
  revert dest
  apply Csyntax.expr.rec
    (motive_1 := fun x => ∀ d, translExpr l d x = transl_expr l.builtEnv d x)
    (motive_2 := fun xs => translExprlist l xs = transl_exprlist l.builtEnv xs)
  case Eval => intro v; cases v <;> intros <;> rfl
  all_goals
    intros
    simp_all only [translExpr, translExprlist, transl_expr, transl_exprlist,
      translValof_built, bitfieldAccess_built, makeIf_built, makeSet_built, makeAssign_built]
  all_goals rfl

theorem translExpression_built (x : Csyntax.expr) :
    translExpression l x = transl_expression l.builtEnv x := by
  simp only [translExpression, transl_expression, translExpr_built]

theorem translExprStmt_built (x : Csyntax.expr) :
    translExprStmt l x = transl_expr_stmt l.builtEnv x := by
  simp only [translExprStmt, transl_expr_stmt, translExpr_built]

theorem translIf_built (x : Csyntax.expr) (yes no : statement) :
    translIf l x yes no = transl_if l.builtEnv x yes no := by
  simp only [translIf, transl_if, translExpr_built, makeIf_built]

theorem translStmt_built (s : Csyntax.statement) :
    translStmt l s = transl_stmt l.builtEnv s := by
  apply Csyntax.statement.rec
    (motive_1 := fun s => translStmt l s = transl_stmt l.builtEnv s)
    (motive_2 := fun ls => translLabels l ls = transl_lblstmt l.builtEnv ls)
  case Sreturn =>
    intro e
    cases e <;> simp only [translStmt, transl_stmt, translExpression_built]
  all_goals
    intros
    simp_all only [translStmt, translLabels, transl_stmt, transl_lblstmt,
      translExpression_built, translExprStmt_built, translIf_built]
  all_goals rfl

variable [FreshIdentOracle]

theorem translFunction_built (f : Csyntax.function) :
    translFunction l f = transl_function l.builtEnv f := by
  unfold translFunction
  rw [translStmt_built]
  rfl

theorem translFundef_built : translFundef l = transl_fundef l.builtEnv := by
  funext f
  cases f <;> simp only [translFundef, transl_fundef, translFunction_built]

theorem translProgram_built (p : Csyntax.program) :
    translProgram built p = transl_program p := by
  obtain ⟨ce, hce, he⟩ := Layout.layout_built p.prog_comp_env_eq
  simp only [translProgram, hce, Res.bind_def, Res.bind, translFundef_built, he, transl_program]

variable {t : Target}

theorem function_layout {ce : Layout t} {f : Csyntax.function} {g : Clight.function}
    (h : translFunction ce f = .ok g) :
    Clight.type_of_function g = Csyntax.type_of_function f ∧
      g.fn_params = f.fn_params ∧ g.fn_vars = f.fn_vars ∧
      ∃ next, Pos.le (first_unused_ident ()) next ∧
        ∃ hle, translStmt ce f.fn_body (initial_generator ()) =
          .Res g.fn_body ⟨next, g.fn_temps⟩ hle := by
  unfold translFunction at h
  cases he : translStmt ce f.fn_body (initial_generator ()) with
  | Err => rw [he] at h; contradiction
  | Res body gen hle =>
    rw [he] at h
    cases h
    exact ⟨rfl, rfl, rfl, gen.gen_next, hle, hle, rfl⟩

theorem type_preserved {ce : Layout t} {f : Csyntax.fundef} {g : Clight.fundef}
    (h : translFundef ce f = .ok g) :
    Clight.type_of_fundef g = Csyntax.type_of_fundef f := by
  cases f with
  | Internal fn =>
    simp only [translFundef] at h
    obtain ⟨g, hg, he⟩ := Res.bind_inversion h
    cases he
    exact (function_layout hg).1
  | External => cases h; rfl

theorem translProgram_match {p : Csyntax.program} {q : Clight.program}
    (h : translProgram t p = .ok q) :
    ∃ ce, t.layout p.prog_types = .ok ce ∧ q.prog_types = p.prog_types ∧
      match_program (fun _ f g => translFundef ce f = .ok g) Eq
        (Ctypes.program_of_program p) (Ctypes.program_of_program q) := by
  obtain ⟨ce, hce, he⟩ := Res.bind_inversion h
  obtain ⟨g, hg, hq⟩ := Res.bind_inversion he
  cases hq
  exact ⟨ce, hce, rfl, match_transform_partial_program (translFundef ce) _ _ hg⟩

theorem symbols_preserved {p : Csyntax.program} {q : Clight.program}
    (h : translProgram t p = .ok q) (id : Ident) :
    Genv.find_symbol (Genv.globalenv (Ctypes.program_of_program q)) id =
      Genv.find_symbol (Genv.globalenv (Ctypes.program_of_program p)) id := by
  obtain ⟨ce, _, _, hm⟩ := translProgram_match h
  exact Genv.find_symbol_transf_partial (translFundef ce) hm id

theorem function_ptr_preserved {p : Csyntax.program} {q : Clight.program}
    {b : Block} {f : Csyntax.fundef} (h : translProgram t p = .ok q)
    (hf : Genv.find_funct_ptr (Genv.globalenv (Ctypes.program_of_program p)) b = some f) :
    ∃ g, Genv.find_funct_ptr (Genv.globalenv (Ctypes.program_of_program q)) b = some g ∧
      Clight.type_of_fundef g = Csyntax.type_of_fundef f := by
  obtain ⟨ce, _, _, hm⟩ := translProgram_match h
  obtain ⟨g,hg,ht⟩ := Genv.find_funct_ptr_transf_partial (translFundef ce) hm hf
  exact ⟨g,hg,type_preserved ht⟩

end LCC.Target.SimplExpr
