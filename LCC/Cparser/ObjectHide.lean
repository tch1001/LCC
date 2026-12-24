/-
  Functions with structures as results in the form in which they run: the
  first parameter is the address for the result, and `return e` stores
  the value of `e` there. The types of such functions change everywhere in
  the unit. The calls do not change, `Temp.eval` adds the address.
-/
import LCC.Cparser.ObjectTemp

namespace LCC.Cparser.CSemantics.Objects.Temp

/-- What the pass needs from the unit: the types that are structures or
    unions, and a stamp that the unit does not use. -/
structure Hide where
  composite : C.typ → Bool
  stamp : Nat

variable (H : Hide)

def Hide.param (t : C.typ) : C.ident × C.typ := (⟨"_res", H.stamp⟩, .TPtr t [])

def structret : C.attribute' := .Attr "__structreturn" []

mutual
def Hide.type : C.typ → C.typ
  | .TPtr t a => .TPtr (Hide.type t) a
  | .TArray t n a => .TArray (Hide.type t) n a
  | .TFun r (some ps) v a =>
      if H.composite r then
        .TFun (.TVoid []) (some (H.param (Hide.type r) :: Hide.params ps)) v (structret :: a)
      else .TFun (Hide.type r) (some (Hide.params ps)) v a
  | t => t

def Hide.params : List (C.ident × C.typ) → List (C.ident × C.typ)
  | [] => []
  | (i, t) :: ps => (i, Hide.type t) :: Hide.params ps
end

def Hide.field (f : C.field) : C.field := { f with fld_typ := H.type f.fld_typ }

mutual
def Hide.exp : C.exp → C.exp
  | .mk d t => .mk (Hide.desc d) (H.type t)

def Hide.desc : C.exp_desc → C.exp_desc
  | .EConst c => .EConst c
  | .ESizeof t => .ESizeof (H.type t)
  | .EAlignof t => .EAlignof (H.type t)
  | .EVar id => .EVar id
  | .EUnop op e => .EUnop op (Hide.exp e)
  | .EBinop op a b t => .EBinop op (Hide.exp a) (Hide.exp b) (H.type t)
  | .EConditional c a b => .EConditional (Hide.exp c) (Hide.exp a) (Hide.exp b)
  | .ECast t e => .ECast (H.type t) (Hide.exp e)
  | .ECompound t i => .ECompound (H.type t) (Hide.init i)
  | .ECall f as => .ECall (Hide.exp f) (Hide.exps as)

def Hide.exps : List C.exp → List C.exp
  | [] => []
  | e :: es => Hide.exp e :: Hide.exps es

def Hide.init : C.init → C.init
  | .Init_single e => .Init_single (Hide.exp e)
  | .Init_array is => .Init_array (Hide.inits is)
  | .Init_struct id fs => .Init_struct id (Hide.fields fs)
  | .Init_union id f i => .Init_union id (H.field f) (Hide.init i)

def Hide.inits : List C.init → List C.init
  | [] => []
  | i :: is => Hide.init i :: Hide.inits is

def Hide.fields : List (C.field × C.init) → List (C.field × C.init)
  | [] => []
  | (f, i) :: fs => (H.field f, Hide.init i) :: Hide.fields fs
end

def Hide.decl : C.decl → C.decl
  | .mk s id t i => .mk s id (H.type t) (i.map H.init)

mutual
/-- `out` is the object for the result, if it is a structure. -/
def Hide.stmt (out : Option C.exp) : C.stmt → C.stmt
  | .mk d l => match d with
    | .Sdo e => .mk (.Sdo (H.exp e)) l
    | .Sseq a b => .mk (.Sseq (Hide.stmt out a) (Hide.stmt out b)) l
    | .Sif e a b => .mk (.Sif (H.exp e) (Hide.stmt out a) (Hide.stmt out b)) l
    | .Swhile e b => .mk (.Swhile (H.exp e) (Hide.stmt out b)) l
    | .Sdowhile b e => .mk (.Sdowhile (Hide.stmt out b) (H.exp e)) l
    | .Sfor i e j b => .mk (.Sfor (Hide.stmt out i) (H.exp e) (Hide.stmt out j) (Hide.stmt out b)) l
    | .Sswitch e b => .mk (.Sswitch (H.exp e) (Hide.stmt out b)) l
    | .Slabeled k s => .mk (.Slabeled k (Hide.stmt out s)) l
    | .Sreturn (some e) => match out with
      | some x => .mk (.Sseq (.mk (.Sdo (gets x (H.exp e))) l) (.mk (.Sreturn none) l)) l
      | none => .mk (.Sreturn (some (H.exp e))) l
    | .Sblock ss => .mk (.Sblock (Hide.stmts out ss)) l
    | .Sdecl d => .mk (.Sdecl (H.decl d)) l
    | d => .mk d l

def Hide.stmts (out : Option C.exp) : List C.stmt → List C.stmt
  | [] => []
  | s :: ss => Hide.stmt out s :: Hide.stmts out ss
end

def Hide.function (f : C.fundef) : C.fundef :=
  let r := H.type f.fd_ret
  let g := { f with fd_params := H.params f.fd_params, fd_locals := f.fd_locals.map H.decl }
  if H.composite f.fd_ret then
    let p := H.param r
    let out : C.exp := .mk (.EUnop .Oderef (.mk (.EVar p.1) p.2)) r
    { g with
      fd_attrib := structret :: f.fd_attrib
      fd_ret := .TVoid []
      fd_params := p :: g.fd_params
      fd_body := H.stmt (some out) f.fd_body }
  else { g with fd_ret := r, fd_body := H.stmt none f.fd_body }

def Hide.global (g : C.globdecl) : C.globdecl :=
  { g with gdesc := match g.gdesc with
    | .Gdecl d => .Gdecl (H.decl d)
    | .Gfundef f => .Gfundef (H.function f)
    | .Gcompositedef su id a fs => .Gcompositedef su id a (fs.map H.field)
    | .Gtypedef id t => .Gtypedef id (H.type t)
    | d => d }

/-! ## Units -/

def stamps (g : C.globdecl) : List Nat := match g.gdesc with
  | .Gdecl (.mk _ id _ _) => [id.stamp]
  | .Gfundef f => f.fd_name.stamp :: (frame f ++ nested f.fd_body).map (·.1.stamp)
  | _ => []

/-- A stamp above those of all objects. -/
def top (p : C.program) : Nat := (p.flatMap stamps).foldl max 0 + 1

def hide (N : Names) (p : C.program) : C.program :=
  p.map (Hide.global {
    composite := fun t => match N.unroll t with
      | .TStruct .. | .TUnion .. => true
      | _ => false
    stamp := top p })

/-- As `Objects.runLinked`, for units from Elab. -/
def runHidden (X : Model) (n : Nat) (p : C.program) (N : Names := {}) : Option (Int32 × Trace) := do
  let I ← link p N
  let [f] := mains p | none
  runLinkedMain X n I f

def runLinked (X : Model) (n : Nat) (p : C.program) (N : Names := {}) : Option (Int32 × Trace) := do
  runHidden X n (hide (← names p N) p) N

/-- With external functions that behave like `X`, the unit from Elab makes the
    events `t` and returns `r`. -/
def Behaves (X : Model) (p : C.program) (t : Trace) (r : Int32) (N : Names := {}) : Prop :=
  ∃ n, runLinked X n p N = some (r, t)

end LCC.Cparser.CSemantics.Objects.Temp
