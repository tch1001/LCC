/-
  Clight to Csharpminor on an explicit target. Rebuild composite layouts
  from their declarations. A Clight.program with a checked x86 environment
  is optional, since translDefs accepts declarations and the raw AST.
-/
import LCC.Target.CshmgenAccess

namespace LCC.Target.Cshmgen

open Ctypes Cop LCC.Cshmgen
variable {t : Target}

mutual
  def translExpr (ce : Layout t) : Clight.expr → Res expr
    | .Econst_int n _ => .ok (make_intconst n)
    | .Econst_float n _ => .ok (make_floatconst n)
    | .Econst_single n _ => .ok (make_singleconst n)
    | .Econst_long n _ => .ok (make_longconst n)
    | .Evar id ty => makeLoad t (.Eaddrof id) ty .Full
    | .Etempvar id _ => .ok (.Evar id)
    | .Ederef arg ty => do
        let targ ← translExpr ce arg
        makeLoad t targ ty .Full
    | .Eaddrof arg _ => do
        let (targ, bf) ← translLvalue ce arg
        match bf with
        | .Full => .ok targ
        | .Bits .. => .error (msg "Cshmgen.transl_expr: addrof bitfield")
    | .Eunop op arg _ => do
        let targ ← translExpr ce arg
        translUnop t op targ (Clight.typeof arg)
    | .Ebinop op left right _ => do
        let tleft ← translExpr ce left
        let tright ← translExpr ce right
        translBinop ce op tleft (Clight.typeof left) tright (Clight.typeof right)
    | .Ecast arg ty => do
        let targ ← translExpr ce arg
        makeCast t (Clight.typeof arg) ty targ
    | .Efield arg field ty => do
        let targ ← translExpr ce arg
        let (addr, bf) ← makeField ce (Clight.typeof arg) field targ
        makeLoad t addr ty bf
    | .Esizeof ty _ => do
        let sz ← checkedSize ce ty
        .ok (ptrConst t sz)
    | .Ealignof ty _ => do
        let al ← checkedAlign ce ty
        .ok (ptrConst t al)

  def translLvalue (ce : Layout t) : Clight.expr → Res (expr × bitfield)
    | .Evar id _ => .ok (.Eaddrof id, .Full)
    | .Ederef arg _ => do
        let targ ← translExpr ce arg
        .ok (targ, .Full)
    | .Efield arg field _ => do
        let targ ← translExpr ce arg
        makeField ce (Clight.typeof arg) field targ
    | _ => .error (msg "Cshmgen.transl_lvalue")
end

def translArglist (ce : Layout t) :
    List Clight.expr → List Ctypes.type → Res (List expr)
  | [], [] => .ok []
  | arg :: args, ty :: tys => do
      let targ ← translExpr ce arg
      let targ' ← makeCast t (Clight.typeof arg) ty targ
      let targs ← translArglist ce args tys
      .ok (targ' :: targs)
  | arg :: args, [] => do
      let targ ← translExpr ce arg
      let targ' ← makeCast t (Clight.typeof arg)
        (default_argument_conversion (Clight.typeof arg)) targ
      let targs ← translArglist ce args []
      .ok (targ' :: targs)
  | _, _ => .error (msg "Cshmgen.transl_arglist: arity mismatch")

def makeFuncall (t : Target) (dst : Option Ident) (tres : Ctypes.type) (sg : Signature)
    (fn : expr) (args : List expr) : stmt :=
  match dst, t.normalizeResult sg.sig_res with
  | some id, true =>
      .Sseq (.Scall dst sg fn args) (.Sset id (make_normalization tres (.Evar id)))
  | _, _ => .Scall dst sg fn args

mutual
  def translStatement (ce : Layout t) (tyret : Ctypes.type)
      (nbrk ncnt : Nat) : Clight.statement → Res stmt
    | .Sskip => .ok .Sskip
    | .Sassign lhs rhs => do
        let (tlhs, bf) ← translLvalue ce lhs
        let trhs ← translExpr ce rhs
        let trhs' ← makeCast t (Clight.typeof rhs) (Clight.typeof lhs) trhs
        makeStore ce tlhs (Clight.typeof lhs) bf trhs'
    | .Sset id rhs => do
        let trhs ← translExpr ce rhs
        .ok (.Sset id trhs)
    | .Scall dst fn args =>
        match classify_fun (Clight.typeof fn) with
        | .fun_case_f params res cc => do
            let tfn ← translExpr ce fn
            let targs ← translArglist ce args params
            let sg : Signature :=
              { sig_args := typlist_of_arglist args params
                sig_res := rettype_of_type res
                sig_cc := cc }
            .ok (makeFuncall t dst res sg tfn targs)
        | _ => .error (msg "Cshmgen.transl_stmt(call)")
    | .Sbuiltin dst ef tyargs args => do
        let targs ← translArglist ce args tyargs
        .ok (.Sbuiltin dst ef targs)
    | .Ssequence first second => do
        let first' ← translStatement ce tyret nbrk ncnt first
        let second' ← translStatement ce tyret nbrk ncnt second
        .ok (.Sseq first' second')
    | .Sifthenelse cond ifso ifnot => do
        let tcond ← translExpr ce cond
        let ifso' ← translStatement ce tyret nbrk ncnt ifso
        let ifnot' ← translStatement ce tyret nbrk ncnt ifnot
        .ok (.Sifthenelse (makeBoolean t tcond (Clight.typeof cond)) ifso' ifnot')
    | .Sloop body iter => do
        let body' ← translStatement ce tyret 1 0 body
        let iter' ← translStatement ce tyret 0 (ncnt + 1) iter
        .ok (.Sblock (.Sloop (.Sseq (.Sblock body') iter')))
    | .Sbreak => .ok (.Sexit nbrk)
    | .Scontinue => .ok (.Sexit ncnt)
    | .Sreturn (some arg) => do
        let targ ← translExpr ce arg
        let targ' ← makeCast t (Clight.typeof arg) tyret targ
        .ok (.Sreturn (some targ'))
    | .Sreturn none => .ok (.Sreturn none)
    | .Sswitch arg cases => do
        let targ ← translExpr ce arg
        let cases' ← translLabels ce tyret 0 (ncnt + 1) cases
        match classify_switch (Clight.typeof arg) with
        | .switch_case_i => .ok (.Sblock (.Sswitch false targ cases'))
        | .switch_case_l => .ok (.Sblock (.Sswitch true targ cases'))
        | .switch_default => .error (msg "Cshmgen.transl_stmt(switch)")
    | .Slabel lbl body => do
        let body' ← translStatement ce tyret nbrk ncnt body
        .ok (.Slabel lbl body')
    | .Sgoto lbl => .ok (.Sgoto lbl)

  def translLabels (ce : Layout t) (tyret : Ctypes.type)
      (nbrk ncnt : Nat) : Clight.labeled_statements → Res lbl_stmt
    | .LSnil => .ok .LSnil
    | .LScons key body tail => do
        let body' ← translStatement ce tyret nbrk ncnt body
        let tail' ← translLabels ce tyret nbrk ncnt tail
        .ok (.LScons key body' tail')
end

def translVar (ce : Layout t) (v : Ident × Ctypes.type) :
    Res (Ident × Int) := do
  let sz ← checkedSize ce v.2
  .ok (v.1, sz)

def translFunction (ce : Layout t) (f : Clight.function) : Res function := do
  let body ← translStatement ce f.fn_return 1 0 f.fn_body
  let vars ← Res.mmap (translVar ce) f.fn_vars
  .ok
    { fn_sig := signature_of_function f
      fn_params := f.fn_params.map Prod.fst
      fn_vars := vars
      fn_temps := f.fn_temps.map Prod.fst
      fn_body := body }

def translFundef (ce : Layout t) (_id : Ident) :
    Clight.fundef → Res fundef
  | .Internal f => do
      let tf ← translFunction ce f
      .ok (.Internal tf)
  | .External ef args res cc =>
      if t.efSig ef = signature_of_type args res cc then .ok (.External ef)
      else .error (msg "Cshmgen.transl_fundef: wrong external signature")

/-- Input types and initializers must already be for the selected ABI. -/
def translDefs (t : Target) (types : List composite_definition)
    (p : Program Clight.fundef type) : Res Csharpminor.program := do
  let ce ← t.layout types
  transform_partial_program2 (translFundef ce) transl_globvar p

def translProgram (t : Target) (p : Clight.program) : Res Csharpminor.program :=
  translDefs t p.prog_types (Ctypes.program_of_program p)

variable (l : Layout built)

private theorem expr_built (e : Clight.expr) :
    translExpr l e = transl_expr l.builtEnv e ∧
    translLvalue l e = transl_lvalue l.builtEnv e := by
  induction e <;> simp_all only [translExpr, translLvalue, transl_expr, transl_lvalue,
    makeLoad_built, makeField_built, makeCast_built, translUnop_built, translBinop_built,
    checkedSize_built, checkedAlign_built, ptrConst_built, and_self]
  exact ⟨rfl, trivial⟩

theorem translExpr_built (e : Clight.expr) :
    translExpr l e = transl_expr l.builtEnv e := (expr_built l e).1

theorem translLvalue_built (e : Clight.expr) :
    translLvalue l e = transl_lvalue l.builtEnv e := (expr_built l e).2

theorem translArglist_built (args : List Clight.expr) (types : List type) :
    translArglist l args types = transl_arglist l.builtEnv args types := by
  induction args generalizing types <;> cases types <;>
    simp_all only [translArglist, transl_arglist, makeCast_built, translExpr_built]

theorem makeFuncall_built : makeFuncall built = make_funcall := by
  funext dst tres sg fn args
  unfold makeFuncall
  rw [normalizeResult_built]
  rfl

theorem translStatement_built (ty : type) (br cnt : Nat) (s : Clight.statement) :
    translStatement l ty br cnt s = transl_statement l.builtEnv ty br cnt s := by
  revert br cnt
  apply Clight.statement.rec
    (motive_1 := fun s => ∀ br cnt,
      translStatement l ty br cnt s = transl_statement l.builtEnv ty br cnt s)
    (motive_2 := fun ls => ∀ br cnt,
      translLabels l ty br cnt ls = transl_lbl_stmt l.builtEnv ty br cnt ls)
  case Sreturn =>
    intro e
    cases e <;> intros <;> simp only [translStatement, transl_statement,
      makeCast_built, translExpr_built]
  all_goals
    intros
    simp_all only [translStatement, translLabels, transl_statement, transl_lbl_stmt,
      translExpr_built, translLvalue_built, translArglist_built, makeCast_built,
      makeStore_built, makeFuncall_built, makeBoolean_built]
  all_goals rfl

theorem translVar_built : translVar l = transl_var l.builtEnv := by
  funext v
  unfold translVar
  rw [checkedSize_built]
  rfl

theorem translFunction_built (f : Clight.function) :
    translFunction l f = transl_function l.builtEnv f := by
  simp only [translFunction, transl_function, translVar_built, translStatement_built]

theorem translFundef_built : translFundef l = transl_fundef l.builtEnv := by
  funext id fd
  cases fd <;> simp only [translFundef, transl_fundef, translFunction_built, efSig_built]

theorem translProgram_built (p : Clight.program) :
    translProgram built p = transl_program p := by
  obtain ⟨ce, hce, he⟩ := Layout.layout_built p.prog_comp_env_eq
  simp only [translProgram, translDefs, hce, Res.bind_def, Res.bind,
    translFundef_built, he, transl_program]

theorem sig_preserved {ce : Layout t} {id : Ident} {f : Clight.fundef}
    {tf : Csharpminor.fundef} {args : List type} {res : type} {cc : CallingConvention}
    (h : translFundef ce id f = .ok tf)
    (ht : Clight.type_of_fundef f = .Tfunction args res cc) :
    t.csharpminorSig tf = signature_of_type args res cc := by
  cases f with
  | Internal fn =>
    simp only [translFundef, translFunction] at h
    obtain ⟨g, hg, he⟩ := Res.bind_inversion h
    obtain ⟨body, _, hr⟩ := Res.bind_inversion hg
    obtain ⟨vars, _, hv⟩ := Res.bind_inversion hr
    cases hv
    cases he
    simp only [Clight.type_of_fundef, Clight.type_of_function] at ht
    cases ht
    simp [csharpminorSig, signature_of_function, signature_of_type, type_of_params, List.map_map]
  | External ef ta tr c =>
    simp only [translFundef] at h
    simp only [Clight.type_of_fundef] at ht
    cases ht
    split at h
    · rename_i hsig
      cases h
      exact hsig
    · contradiction

end LCC.Target.Cshmgen
