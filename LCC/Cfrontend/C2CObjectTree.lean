/-
  C2C on units with objects as a pure translation of trees. The types are
  the ones that the typed semantics computes, with `volatile`. The atoms of objects,
  functions and literals come from a table, since the converter makes them
  while it runs.
-/
import LCC.Cfrontend.C2CObjectDrop
import LCC.Cfrontend.C2CScalarTree
import LCC.Cfrontend.C2CObjectCalm

namespace LCC.Cfrontend.C2CProof.Objects
open Cparser Csem Ctypes Csyntax Cop
open Cparser.CSemantics.Objects
open Scalars (one stepOp caseKey)
open Cparser.CSemantics.Scalars (kindType literal)

/-- The atoms of a scope. A name has one at its type if the declaration in
    scope is the one that the typed tree refers to. -/
structure Scope where
  names : Names
  name : C.ident → Ctypes.type → Option Ident
  literal : C.constant → Option Ident
  label : String → Option Ident
  /-- The import of a function with variable arguments, for these types of all
      arguments, and its type. -/
  variant : C.ident → List Ctypes.type → Option (Ident × Ctypes.type) := fun _ _ => none
  /-- The expression is the function `__builtin_fabs`, whose calls C2C
      replaces by an operator. -/
  absolute : C.exp → Bool := fun _ => false

/-- The type in the tree. It has the qualifier `volatile`. -/
abbrev Scope.type (K : Scope) : C.typ → Option Ctypes.type := Names.ctype K.names

/-- The converter distinguishes places from values. -/
inductive Side where
  | left (l : expr)
  | right (r : expr)

/-- An operand of an operator. -/
def Side.value : Side → expr
  | .left l => .Evalof l (typeof l)
  | .right r => r

def Side.place : Side → Option expr
  | .left l => some l
  | .right _ => none

/-- The tree has the type of the typed tree. -/
def Side.at (x : Side) (t : Ctypes.type) : Option Side :=
  if typeof x.value = t then some x else none

/-- If the member is a bit-field, `t` is the type of its values. C2C gives it
    this type whatever the tree has. -/
def memberTyped (e : composite_env) (s : Ctypes.type) (f : Ident) (t : Ctypes.type) : Bool :=
  let ok (r : Res (Int × bitfield)) : Bool := match r with
    | .ok (_, .Bits sz sg _ width) => calm t = memberType sz sg width
    | _ => true
  match s with
  | .Tstruct i _ => match PTree.get i e with
    | some co => ok (field_offset e f co.co_members)
    | none => true
  | .Tunion i _ => match PTree.get i e with
    | some co => ok (union_field_offset e f co.co_members)
    | none => true
  | _ => true

/-- An operator applied to an operand of type `s`, with a result of type `t`. -/
def trUnary (N : Names) (op : C.unary_operator) (s t : Ctypes.type) (x : Side) : Option Side :=
  match op with
  | .Oderef => some (.left (.Ederef x.value t))
  | .Oaddrof => do return .right (.Eaddrof (← x.place) t)
  | .Odot f => do
      guard (memberTyped N.env s (N.atom f) t)
      return .left (.Efield (.Evalof (← x.place) s) (N.atom f) t)
  | .Oarrow f => do
      let .Tpointer u _ := typeconv s | none
      guard (memberTyped N.env u (N.atom f) t)
      return .left (.Efield (.Evalof (.Ederef x.value u) u) (N.atom f) t)
  | op =>
      match Cparser.CSemantics.Scalars.unary op with
      | .value u => some (.right (.Eunop u x.value t))
      | .same => some (.right x.value)
      | .step d true => do
          return .right (.Eassignop (stepOp d) (← x.place) one (incrdecr_type s) s)
      | .step d false => do return .right (.Epostincr d (← x.place) s)
      | .none => none

/-- `u` is the type in which a compound assignment computes. -/
def trBinary (op : C.binary_operator) (s : Ctypes.type) (u : Option Ctypes.type) (t : Ctypes.type)
    (x y : Side) : Option Side :=
  match op with
  | .Oindex => some (.left (.Ederef (.Ebinop .Oadd x.value y.value (.Tpointer t noattr)) t))
  | op =>
      match Cparser.CSemantics.Scalars.binary op with
      | .value o => some (.right (.Ebinop o x.value y.value t))
      | .comma => some (.right (.Ecomma x.value y.value (typeof y.value)))
      | .both => some (.right (.Eseqand x.value y.value t))
      | .either => some (.right (.Eseqor x.value y.value t))
      | .assign => do return .right (.Eassign (← x.place) y.value s)
      | .update o => do return .right (.Eassignop o (← x.place) y.value (← u) s)
      | .none => none

/-- A call without arguments beyond the parameters. Csem has no others. -/
def exact (t : Ctypes.type) (n : Nat) : Bool :=
  match classify_fun t with
  | .fun_case_f ts _ _ => n == ts.length
  | .fun_default => false

/-- The types of all arguments. Those after the parameters are promoted. -/
def argTypes (N : Names) (t : Ctypes.type) (args : List C.exp) : Option (List Ctypes.type) :=
  match t with
  | .Tfunction ts _ cc =>
      if cc.cc_vararg.isSome then do
        return ts ++ (← (args.drop ts.length).mapM fun e => (N.type e.etyp).map default_argument_conversion)
      else none
  | _ => none

/-- The function part of a call. With arguments beyond the parameters it
    is an import that has a parameter for each of them. -/
def trCallee (K : Scope) (f : C.exp) (x : Side) (args : List C.exp) : Option expr :=
  if exact (typeof x.value) args.length then some x.value
  else match f with
  | .mk (.EVar id) _ => do
      let (a, u) ← K.variant id (← argTypes K.names (typeof x.value) args)
      return .Evalof (.Evar a u) u
  | _ => none

/-- For a value of this type the operator is the conversion to `double` and
    the function. -/
def absolutes : Ctypes.type → Bool
  | .Tfloat .. | .Tlong .. | .Tint .I32 _ _ | .Tint _ .Signed _ => true
  | _ => false

/-- `__builtin_fabs` with these arguments. -/
def trAbsolute : exprlist → Option expr
  | .Econs a .Enil => if absolutes (typeof a) then some (.Eunop .Oabsfloat a (.Tfloat .F64 noattr)) else none
  | _ => none

mutual
/-- The conversion of an expression. -/
def tr (K : Scope) : C.exp → Option Side
  | .mk (.EConst c) ty => do
      let t ← K.type ty
      match c with
      | .CInt n k _ => return .right (.Eval (literal k n) t)
      | .CEnum _ n => return .right (.Eval (literal .IInt n) t)
      | .CFloat f k => return .right (.Eval (← real f k) t)
      | c => return .left (.Evar (← K.literal c) t)
  | .mk (.ESizeof u) ty => do return .right (.Esizeof (← K.type u) (← K.type ty))
  | .mk (.EAlignof u) ty => do return .right (.Ealignof (← K.type u) (← K.type ty))
  | .mk (.EVar id) ty => do
      let t ← K.type ty
      return .left (.Evar (← K.name id t) t)
  | .mk (.EUnop op a) ty => do
      let t ← K.type ty
      (← trUnary K.names op (← K.type a.etyp) t (← tr K a)).at t
  | .mk (.EBinop op a b u) ty => do
      let t ← K.type ty
      (← trBinary op (← K.type a.etyp) (K.type u) t (← tr K a) (← tr K b)).at t
  | .mk (.EConditional c a b) ty => do
      return .right (.Econdition (← tr K c).value (← tr K a).value (← tr K b).value
        (← K.type ty))
  | .mk (.ECast u a) ty => do
      (Side.right (.Ecast (← tr K a).value (← K.type u))).at (← K.type ty)
  | .mk (.ECall f args) ty => do
      let as ← trArgs K args
      let t ← K.type ty
      if K.absolute f then (Side.right (← trAbsolute as)).at t
      else return .right (.Ecall (← trCallee K f (← tr K f) args) as t)
  | .mk (.ECompound ..) _ => none

def trArgs (K : Scope) : List C.exp → Option exprlist
  | [] => some .Enil
  | a :: as => do return .Econs (← tr K a).value (← trArgs K as)
end

/-! ## Statements -/

/-- The conversion of a full expression. -/
def full (K : Scope) (e : C.exp) : Option Side := tr K (plain K.names e)

/-- The conversion of an expression whose value is dropped. -/
def dropped (K : Scope) (e : C.exp) : Option Side := full K (settled K.names e)

/-- A clause of a for loop. -/
def trClause (K : Scope) : C.stmt → Option statement
  | .mk .Sskip _ => some .Sskip
  | .mk (.Sdo e) _ => do return .Sdo (← dropped K e).value
  | _ => none

/-- The selector of a switch has 64 bits. -/
def wideType (t : Ctypes.type) : Bool := classify_switch t == .switch_case_l

/-- The labels of the arms of a switch. -/
def armKey (wide : Bool) : C.slabel → Option (Option Int)
  | .Slabel _ => none
  | l => some (caseKey wide l)

mutual
/-- The conversion of a statement without blocks, in which the body of a
    switch is a list of arms. -/
def trS (K : Scope) : C.stmt → Option statement
  | .mk .Sskip _ => some .Sskip
  | .mk (.Sdo e) _ => do return .Sdo (← dropped K e).value
  | .mk (.Sseq a b) _ => do return .Ssequence (← trS K a) (← trS K b)
  | .mk (.Sif e a b) _ => do return .Sifthenelse (← full K e).value (← trS K a) (← trS K b)
  | .mk (.Swhile e b) _ => do return .Swhile (← full K e).value (← trS K b)
  | .mk (.Sdowhile b e) _ => do return .Sdowhile (← full K e).value (← trS K b)
  | .mk (.Sfor i e j b) _ => do
      return .Sfor (← trClause K i) (← full K e).value (← trClause K j) (← trS K b)
  | .mk .Sbreak _ => some .Sbreak
  | .mk .Scontinue _ => some .Scontinue
  | .mk (.Sswitch e b) _ => do
      let x ← full K e
      return .Sswitch x.value (← trC K (wideType (typeof x.value)) b)
  | .mk (.Slabeled (.Slabel l) s) _ => do return .Slabel (← K.label l) (← trS K s)
  | .mk (.Sgoto l) _ => do return .Sgoto (← K.label l)
  | .mk (.Sreturn none) _ => some (.Sreturn none)
  | .mk (.Sreturn (some e)) _ => do return .Sreturn (some (← full K e).value)
  | _ => none

def trC (K : Scope) (wide : Bool) : C.stmt → Option labeled_statements
  | .mk .Sskip _ => some .LSnil
  | .mk (.Slabeled l s) _ => do return .LScons (← armKey wide l) (← trS K s) .LSnil
  | .mk (.Sseq (.mk (.Slabeled l s) _) rest) _ => do
      return .LScons (← armKey wide l) (← trS K s) (← trC K wide rest)
  | _ => none
end

variable {K : Scope}

theorem Side.at_inv {x y : Side} {t : Ctypes.type} (h : x.at t = some y) :
    x = y ∧ typeof y.value = t := by
  unfold Side.at at h
  split at h
  · cases h; exact ⟨rfl, by assumption⟩
  · contradiction

/-- The type of the converted tree. -/
theorem tr_type {e : C.exp} {x : Side} (h : tr K e = some x) :
    K.type e.etyp = some (typeof x.value) := by
  obtain ⟨d, ty⟩ := e
  change K.type ty = _
  cases d with
  | EConst c =>
    rw [tr] at h
    obtain ⟨t, ht, h⟩ := Option.bind_eq_some_iff.mp h
    rw [ht]
    cases c with
    | CInt | CEnum => cases h; rfl
    | CFloat | CStr | CWStr => obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h; cases h; rfl
  | ESizeof | EAlignof =>
    rw [tr] at h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨t, ht, h⟩ := Option.bind_eq_some_iff.mp h
    cases h; exact ht
  | EVar =>
    rw [tr] at h
    obtain ⟨t, ht, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    cases h; exact ht
  | EUnop =>
    rw [tr] at h
    obtain ⟨t, ht, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    rw [ht, (Side.at_inv h).2]
  | EBinop =>
    rw [tr] at h
    obtain ⟨t, ht, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    rw [ht, (Side.at_inv h).2]
  | EConditional =>
    rw [tr] at h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨t, ht, h⟩ := Option.bind_eq_some_iff.mp h
    cases h; exact ht
  | ECast =>
    rw [tr] at h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨t, ht, h⟩ := Option.bind_eq_some_iff.mp h
    rw [ht, (Side.at_inv h).2]
  | ECall =>
    rw [tr] at h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨t, ht, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
      rw [ht, (Side.at_inv h).2]
    · obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
      cases h; exact ht
  | ECompound => rw [tr] at h; contradiction

/-- The type of the typed semantics. -/
theorem tr_calm {e : C.exp} {x : Side} (h : tr K e = some x) :
    K.names.type e.etyp = some (calm (typeof x.value)) := Names.ctype_iff (tr_type h)

end LCC.Cfrontend.C2CProof.Objects
