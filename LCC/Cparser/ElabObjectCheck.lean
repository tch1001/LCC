/-
  Typing of a unit with objects in memory between Cabs and the tree from
  Elab, with a checker that returns the derivation.

  Every node of the typed tree must have the type that the source
  semantics computes for the expression, as a type of CompCert C. Objects
  are matched by position: `Links` pairs the source's names for objects
  with stamps. All functions and branches are checked, including those
  that are never executed.
-/
import LCC.Cparser.ElabExprProof
import LCC.Cparser.ElabObjectUnit
import LCC.Cparser.ObjectHide
import LCC.Cparser.ObjectParts

namespace LCC.Cparser.ElabProof.Objects

open Scalars (number)
open CSemantics.Objects (Names)
open CSemantics.Objects.Temp (origin)
open CSemantics.Objects.Temp.Literal (Part parts)

/-! ## Links -/

/-- The stamps of the local objects of one function and of the objects of
    the unit. -/
structure Links where
  slots : List (Nat × Nat)
  symbols : List (Symbol × Nat)

/-- An object known to the source has the stamp `k`. A symbol without a
    definition has no block on either side. -/
def Links.Refers (L : Links) (r : Ref) (k : Nat) : Prop :=
  match r with
  | .slot i => L.slots.lookup i = some k
  | .symbol s => k ∉ L.slots.map Prod.snd ∧
      (L.symbols.lookup s = some k ∨ L.symbols.lookup s = none ∧ k ∉ L.symbols.map Prod.snd)

instance {L : Links} {r k} : Decidable (L.Refers r k) := by
  unfold Links.Refers; split <;> infer_instance

/-- What a derivation refers to: the names of the typed unit, the layout of
    the structures of the source, and the objects. With `temps`, functions can
    return structures. -/
structure World where
  names : Names
  env : Ctypes.composite_env
  links : Links
  temps : Bool := false

/-! ## Parts of objects -/

/-- The place in the block. -/
def spotOf : CSemantics.Objects.Item → Option Spot
  | .place _ o => some ⟨o, .Full⟩
  | .bits _ o sz sg pos width => some ⟨o, .Bits sz sg pos width⟩
  | .value _ => none

/-- The object and the place in it that an access path of an initializer
    denotes. -/
def locate (N : Names) : C.exp → Option (Nat × Spot)
  | .mk (.EVar i) _ => some (i.stamp, {})
  | .mk (.EBinop .Oindex p (.mk (.EConst (.CInt n .IInt _)) (.TInt .IInt [])) _) _ => do
      let (k, ⟨o, .Full⟩) ← locate N p | none
      let .Tarray t _ _ ← N.type p.etyp | none
      return (k, ⟨POfs.add o (I64.mul (POfs.repr (Ctypes.sizeof N.env t))
        (Cop.ptrofs_of_int .Signed (I32.repr n))), .Full⟩)
  | .mk (.EUnop (.Odot f) p) _ => do
      let (k, ⟨o, .Full⟩) ← locate N p | none
      let i ← CSemantics.Objects.member N.toComposites f (← N.type p.etyp) .xH o
      return (k, ← spotOf i)
  | _ => none

/-- A constant for a part of an object, and the expression that Elab made of it. -/
inductive TypedConstant : Source → C.exp → Prop where
  | number {n} : CSemantics.Scalars.literal .IInt n = Scalars.number .IInt n →
      TypedConstant (.number n) (CSemantics.Objects.number n)
  | real : TypedConstant .real CSemantics.Objects.zeroReal
  | null : TypedConstant .null CSemantics.Objects.null

/-- The access path `p` denotes the part of the object with the stamp `k`
    that `s` initializes. The declared type of a bit-field does not matter. -/
structure Aims (N : Names) (k : Nat) (s : Step) (p : C.exp) : Prop where
  place : locate N p = some (k, s.spot)
  type : if s.spot.bits = .Full then N.type p.etyp = some s.type else (N.type p.etyp).isSome

variable (W : World)

/-! ## Expressions -/

def isUpdate (op : binary_operator) : Bool :=
  match Scalars.binary op with
  | .update _ => true
  | _ => false

mutual
/-- `TypedExpr W ρ e t`: t is the elaborated e. -/
inductive TypedExpr (ρ : Scope) : expression → C.exp → Prop where
  | const {s s' m n k k' ty} : Scalars.literal s = some (m, k) →
      CSemantics.Scalars.literal k' n = number k m →
      typeOf W.env ρ (.CONSTANT (.CONST_INT s)) = W.names.type ty →
      TypedExpr ρ (.CONSTANT (.CONST_INT s)) (.mk (.EConst (.CInt n k' s')) ty)
  | char {enc cs s' m n k k' ty} : charConstant enc cs = some (m, k) →
      CSemantics.Scalars.literal k' n = number k m →
      typeOf W.env ρ (.CONSTANT (.CONST_CHAR enc cs)) = W.names.type ty →
      TypedExpr ρ (.CONSTANT (.CONST_CHAR enc cs)) (.mk (.EConst (.CInt n k' s')) ty)
  | real {f f' k t v ty} : floating f = some (t, v) → CSemantics.Objects.real f' k = some v →
      typeOf W.env ρ (.CONSTANT (.CONST_FLOAT f)) = W.names.type ty →
      TypedExpr ρ (.CONSTANT (.CONST_FLOAT f)) (.mk (.EConst (.CFloat f' k)) ty)
  | string {cs s ty} : text cs = .CStr s →
      typeOf W.env ρ (.CONSTANT (.CONST_STRING .EncNone cs)) = W.names.type ty →
      TypedExpr ρ (.CONSTANT (.CONST_STRING .EncNone cs)) (.mk (.EConst (.CStr s)) ty)
  | var {x t r i ty} : ρ.find x = some (.object t r) → W.links.Refers r i.stamp →
      typeOf W.env ρ (.VARIABLE x) = W.names.type ty →
      TypedExpr ρ (.VARIABLE x) (.mk (.EVar i) ty)
  | enumerator {x n i n' ty} : ρ.find x = some (.constant n) →
      CSemantics.Scalars.literal .IInt n' = number .IInt n →
      typeOf W.env ρ (.VARIABLE x) = W.names.type ty →
      TypedExpr ρ (.VARIABLE x) (.mk (.EConst (.CEnum i n')) ty)
  | sizeofExpr {a u ty} : sized W.env (typeOf ρ.env ρ a) = W.names.type u →
      typeOf W.env ρ (.EXPR_SIZEOF a) = W.names.type ty →
      TypedExpr ρ (.EXPR_SIZEOF a) (.mk (.ESizeof u) ty)
  | sizeofType {n u ty} : sized W.env (typeName ρ n) = W.names.type u →
      typeOf W.env ρ (.TYPE_SIZEOF n) = W.names.type ty →
      TypedExpr ρ (.TYPE_SIZEOF n) (.mk (.ESizeof u) ty)
  | alignof {n u ty} : sized W.env (typeName ρ n) = W.names.type u →
      typeOf W.env ρ (.ALIGNOF n) = W.names.type ty →
      TypedExpr ρ (.ALIGNOF n) (.mk (.EAlignof u) ty)
  | function {op a a' t} : typeOf W.env ρ a = some t → (isDeref op && isFunction t) = true →
      TypedExpr ρ a a' → TypedExpr ρ (.UNARY op a) a'
  | unary {op a a' t ty} : typeOf W.env ρ a = some t → (isDeref op && isFunction t) = false →
      TypedExpr ρ a a' → typeOf W.env ρ (.UNARY op a) = W.names.type ty →
      TypedExpr ρ (.UNARY op a) (.mk (.EUnop (unaryTo op) a') ty)
  | binary {op a b a' b' s t u ty} : typeOf W.env ρ a = some s → typeOf W.env ρ b = some t →
      TypedOperand ρ (isCompare op && isNull t a) a a' →
      TypedOperand ρ (isCompare op && isNull s b) b b' →
      (isUpdate op = true → computeType op s t = W.names.type u) →
      typeOf W.env ρ (.BINARY op a b) = W.names.type ty →
      TypedExpr ρ (.BINARY op a b) (.mk (.EBinop (binaryTo op) a' b' u) ty)
  | index {a b a' b' u ty} : TypedExpr ρ a a' → TypedExpr ρ b b' →
      typeOf W.env ρ (.INDEX a b) = W.names.type ty →
      TypedExpr ρ (.INDEX a b) (.mk (.EBinop .Oindex a' b' u) ty)
  | offsetof {n ws t v s' m k' ty} : constant ρ (.BUILTIN_OFFSETOF n ws) = some (t, v) →
      CSemantics.Scalars.literal k' m = v →
      typeOf W.env ρ (.BUILTIN_OFFSETOF n ws) = W.names.type ty →
      TypedExpr ρ (.BUILTIN_OFFSETOF n ws) (.mk (.EConst (.CInt m k' s')) ty)
  | member {a f t ops e} : typeOf W.env ρ a = some t → accesses W.env false t f = some ops →
      TypedAccess ρ a t ops e → TypedExpr ρ (.MEMBEROF a f) e
  | arrow {a f t ops e} : typeOf W.env ρ a = some t → accesses W.env true t f = some ops →
      TypedAccess ρ a t ops e → TypedExpr ρ (.MEMBEROFPTR a f) e
  | cond {c a b c' a' b' s t r ty} : typeOf W.env ρ a = some s → typeOf W.env ρ b = some t →
      branchType s t a b = some r → W.names.type ty = some r →
      TypedExpr ρ c c' → TypedOperand ρ (isNull t a) a a' → TypedOperand ρ (isNull s b) b b' →
      TypedExpr ρ (.QUESTION c a b) (.mk (.EConditional c' a' b') ty)
  | cast {n a a' u ty} : typeName ρ n = W.names.type u → TypedExpr ρ a a' →
      typeOf W.env ρ (.CAST n (.SINGLE_INIT a)) = W.names.type ty →
      TypedExpr ρ (.CAST n (.SINGLE_INIT a)) (.mk (.ECast u a') ty)
  | literal {n is t u i ty ss ps} : typeOf W.env ρ (.CAST n (.COMPOUND_INIT is)) = some t →
      W.names.type u = some t → W.names.type ty = some t →
      plan ρ W.env true t {} (.COMPOUND_INIT is) = some ss →
      parts W.names (.mk (.EVar origin) u) i = some ps → TypedParts ρ ss ps →
      TypedExpr ρ (.CAST n (.COMPOUND_INIT is)) (.mk (.ECompound u i) ty)
  | call {f f' as as' ty} : TypedExpr ρ f f' → TypedArgs ρ as as' →
      typeOf W.env ρ (.CALL f as) = W.names.type ty →
      TypedExpr ρ (.CALL f as) (.mk (.ECall f' as') ty)
  | generic {a as e e'} : selection W.env ρ a as = some e → TypedExpr ρ e e' →
      TypedExpr ρ (.GENERIC a as) e'

/-- The accesses `ops` to an expression of type `t`, the last one first. -/
inductive TypedAccess (ρ : Scope) : expression → Ty → List C.unary_operator → C.exp → Prop where
  | nil {a t e} : TypedExpr ρ a e → TypedAccess ρ a t [] e
  | cons {a t op ops e ty} : TypedAccess ρ a t ops e →
      accessedType W.env t (op :: ops) = W.names.type ty →
      TypedAccess ρ a t (op :: ops) (.mk (.EUnop op e) ty)

/-- An operand, or the null pointer that Elab puts in its place. -/
inductive TypedOperand (ρ : Scope) : Bool → expression → C.exp → Prop where
  | null {e} : TypedOperand ρ true e CSemantics.Objects.null
  | expr {e t} : TypedExpr ρ e t → TypedOperand ρ false e t

inductive TypedArgs (ρ : Scope) : List expression → List C.exp → Prop where
  | nil : TypedArgs ρ [] []
  | cons {e t es ts} : TypedExpr ρ e t → TypedArgs ρ es ts → TypedArgs ρ (e :: es) (t :: ts)

/-- The parts of a compound literal, in the order of the assignments. -/
inductive TypedParts (ρ : Scope) : List Step → List Part → Prop where
  | nil : TypedParts ρ [] []
  | expr {o t a p e ss ps} : Aims W.names origin.stamp ⟨o, t, .expr a⟩ p → TypedExpr ρ a e →
      TypedParts ρ ss ps → TypedParts ρ (⟨o, t, .expr a⟩ :: ss) (.give p e :: ps)
  | constant {s p e ss ps} : Aims W.names origin.stamp s p → TypedConstant s.source e →
      TypedParts ρ ss ps → TypedParts ρ (s :: ss) (.give p e :: ps)
  | zero {s p e u ty ss ps} : Aims W.names origin.stamp s p → (W.names.type ty).isSome →
      TypedConstant s.source e → TypedParts ρ ss ps →
      TypedParts ρ (s :: ss) (.zero (.mk (.EBinop .Oassign p e u) ty) :: ps)
end

theorem isDeref_type {op : unary_operator} {t : Ty} (h : (isDeref op && isFunction t) = true) :
    op = .MEMOF ∧ ok (Ctyping.type_deref t) = some t := by
  cases op <;> cases t <;> simp_all [isDeref, isFunction, Ctyping.type_deref, ok]

variable {W}

/-- A null pointer from Elab. -/
def checkNull (t : C.exp) : Checked (t = CSemantics.Objects.null) :=
  match t with
  | .mk (.ECast (.TPtr (.TVoid []) []) (.mk (.EConst (.CInt n .IInt "")) (.TInt .IInt [])))
      (.TPtr (.TVoid []) []) => if h : n = 0 then some ⟨by subst h; rfl⟩ else none
  | _ => none

def checkConstant (s : Source) (e : C.exp) : Checked (TypedConstant s e) :=
  match s with
  | .expr _ => none
  | .number n =>
      match e with
      | .mk (.EConst (.CInt n' .IInt "")) (.TInt .IInt []) =>
          if h : n' = n ∧ CSemantics.Scalars.literal .IInt n = Scalars.number .IInt n then
            some ⟨by obtain ⟨rfl, h⟩ := h; exact .number h⟩
          else none
      | _ => none
  | .real =>
      match e with
      | .mk (.EConst (.CFloat ⟨false, "0", "0", "0"⟩ .FDouble)) (.TFloat .FDouble []) => some ⟨.real⟩
      | _ => none
  | .null => checkNull e >>= fun h => some ⟨h.down ▸ .null⟩

def checkAims (N : Names) (k : Nat) (s : Step) (p : C.exp) : Checked (Aims N k s p) :=
  verify (P := locate N p = some (k, s.spot)) >>= fun hp =>
  verify (P := if s.spot.bits = .Full then N.type p.etyp = some s.type else (N.type p.etyp).isSome)
    >>= fun ht => some ⟨⟨hp.down, ht.down⟩⟩

variable (W)

mutual
def checkExpr (ρ : Scope) (e : expression) (t : C.exp) : Checked (TypedExpr W ρ e t) :=
  match e, t with
  | .CONSTANT (.CONST_INT s), .mk (.EConst (.CInt n k' _)) ty =>
      match hl : Scalars.literal s with
      | none => none
      | some (m, k) =>
          verify (P := CSemantics.Scalars.literal k' n = number k m) >>= fun h =>
          verify (P := typeOf W.env ρ (.CONSTANT (.CONST_INT s)) = W.names.type ty) >>= fun hy =>
          some ⟨.const hl h.down hy.down⟩
  | .CONSTANT (.CONST_CHAR enc cs), .mk (.EConst (.CInt n k' _)) ty =>
      match hl : charConstant enc cs with
      | none => none
      | some (m, k) =>
          verify (P := CSemantics.Scalars.literal k' n = number k m) >>= fun h =>
          verify (P := typeOf W.env ρ (.CONSTANT (.CONST_CHAR enc cs)) = W.names.type ty)
            >>= fun hy =>
          some ⟨.char hl h.down hy.down⟩
  | .CONSTANT (.CONST_FLOAT f), .mk (.EConst (.CFloat f' k)) ty =>
      match hl : floating f with
      | none => none
      | some (_, v) =>
          verify (P := CSemantics.Objects.real f' k = some v) >>= fun h =>
          verify (P := typeOf W.env ρ (.CONSTANT (.CONST_FLOAT f)) = W.names.type ty) >>= fun hy =>
          some ⟨.real hl h.down hy.down⟩
  | .CONSTANT (.CONST_STRING .EncNone cs), .mk (.EConst (.CStr s)) ty =>
      verify (P := text cs = .CStr s) >>= fun h =>
      verify (P := typeOf W.env ρ (.CONSTANT (.CONST_STRING .EncNone cs)) = W.names.type ty)
        >>= fun hy =>
      some ⟨.string h.down hy.down⟩
  | .VARIABLE x, .mk (.EVar i) ty =>
      match hx : ρ.find x with
      | some (.object _ r) =>
          verify (P := W.links.Refers r i.stamp) >>= fun h =>
          verify (P := typeOf W.env ρ (.VARIABLE x) = W.names.type ty) >>= fun hy =>
          some ⟨.var hx h.down hy.down⟩
      | _ => none
  | .VARIABLE x, .mk (.EConst (.CEnum _ n')) ty =>
      match hx : ρ.find x with
      | some (.constant n) =>
          verify (P := CSemantics.Scalars.literal .IInt n' = number .IInt n) >>= fun h =>
          verify (P := typeOf W.env ρ (.VARIABLE x) = W.names.type ty) >>= fun hy =>
          some ⟨.enumerator hx h.down hy.down⟩
      | _ => none
  | .EXPR_SIZEOF a, .mk (.ESizeof u) ty =>
      verify (P := sized W.env (typeOf ρ.env ρ a) = W.names.type u) >>= fun h =>
      verify (P := typeOf W.env ρ (.EXPR_SIZEOF a) = W.names.type ty) >>= fun hy =>
      some ⟨.sizeofExpr h.down hy.down⟩
  | .TYPE_SIZEOF n, .mk (.ESizeof u) ty =>
      verify (P := sized W.env (typeName ρ n) = W.names.type u) >>= fun h =>
      verify (P := typeOf W.env ρ (.TYPE_SIZEOF n) = W.names.type ty) >>= fun hy =>
      some ⟨.sizeofType h.down hy.down⟩
  | .ALIGNOF n, .mk (.EAlignof u) ty =>
      verify (P := sized W.env (typeName ρ n) = W.names.type u) >>= fun h =>
      verify (P := typeOf W.env ρ (.ALIGNOF n) = W.names.type ty) >>= fun hy =>
      some ⟨.alignof h.down hy.down⟩
  | .UNARY op a, t =>
      match hs : typeOf W.env ρ a with
      | none => none
      | some s =>
          if hf : (isDeref op && isFunction s) = true then
            checkExpr ρ a t >>= fun h => some ⟨.function hs hf h.down⟩
          else match t with
            | .mk (.EUnop op' a') ty =>
                if ho : op' = unaryTo op then
                  checkExpr ρ a a' >>= fun h =>
                  verify (P := typeOf W.env ρ (.UNARY op a) = W.names.type ty) >>= fun hy =>
                  some ⟨ho ▸ .unary hs (Bool.eq_false_iff.mpr hf) h.down hy.down⟩
                else none
            | _ => none
  | .BINARY op a b, .mk (.EBinop op' a' b' u) ty =>
      if ho : op' = binaryTo op then
        match hs : typeOf W.env ρ a, ht : typeOf W.env ρ b with
        | some s, some t =>
            checkOperand ρ (isCompare op && isNull t a) a a' >>= fun ha =>
            checkOperand ρ (isCompare op && isNull s b) b b' >>= fun hb =>
            verify (P := isUpdate op = true → computeType op s t = W.names.type u) >>= fun hu =>
            verify (P := typeOf W.env ρ (.BINARY op a b) = W.names.type ty) >>= fun hy =>
            some ⟨ho ▸ .binary hs ht ha.down hb.down hu.down hy.down⟩
        | _, _ => none
      else none
  | .INDEX a b, .mk (.EBinop .Oindex a' b' _) ty =>
      checkExpr ρ a a' >>= fun ha =>
      checkExpr ρ b b' >>= fun hb =>
      verify (P := typeOf W.env ρ (.INDEX a b) = W.names.type ty) >>= fun hy =>
      some ⟨.index ha.down hb.down hy.down⟩
  | .BUILTIN_OFFSETOF n ws, .mk (.EConst (.CInt m k' _)) ty =>
      match hl : constant ρ (.BUILTIN_OFFSETOF n ws) with
      | none => none
      | some (_, v) =>
          verify (P := CSemantics.Scalars.literal k' m = v) >>= fun h =>
          verify (P := typeOf W.env ρ (.BUILTIN_OFFSETOF n ws) = W.names.type ty) >>= fun hy =>
          some ⟨.offsetof hl h.down hy.down⟩
  | .MEMBEROF a f, e =>
      match ht : typeOf W.env ρ a with
      | none => none
      | some t =>
          match ho : accesses W.env false t f with
          | none => none
          | some ops => checkAccess ρ a t ops e >>= fun h => some ⟨.member ht ho h.down⟩
  | .MEMBEROFPTR a f, e =>
      match ht : typeOf W.env ρ a with
      | none => none
      | some t =>
          match ho : accesses W.env true t f with
          | none => none
          | some ops => checkAccess ρ a t ops e >>= fun h => some ⟨.arrow ht ho h.down⟩
  | .QUESTION c a b, .mk (.EConditional c' a' b') ty =>
      match hs : typeOf W.env ρ a, ht : typeOf W.env ρ b with
      | some s, some t =>
          match hr : branchType s t a b with
          | none => none
          | some r =>
              verify (P := W.names.type ty = some r) >>= fun hy =>
              checkExpr ρ c c' >>= fun hc =>
              checkOperand ρ (isNull t a) a a' >>= fun ha =>
              checkOperand ρ (isNull s b) b b' >>= fun hb =>
              some ⟨.cond hs ht hr hy.down hc.down ha.down hb.down⟩
      | _, _ => none
  | .CAST n (.SINGLE_INIT a), .mk (.ECast u a') ty =>
      verify (P := typeName ρ n = W.names.type u) >>= fun hu =>
      checkExpr ρ a a' >>= fun ha =>
      verify (P := typeOf W.env ρ (.CAST n (.SINGLE_INIT a)) = W.names.type ty) >>= fun hy =>
      some ⟨.cast hu.down ha.down hy.down⟩
  | .CAST n (.COMPOUND_INIT is), .mk (.ECompound u i) ty =>
      match ht : typeOf W.env ρ (.CAST n (.COMPOUND_INIT is)) with
      | none => none
      | some t =>
          verify (P := W.names.type u = some t) >>= fun hu =>
          verify (P := W.names.type ty = some t) >>= fun hy =>
          match hs : plan ρ W.env true t {} (.COMPOUND_INIT is),
              hp : parts W.names (.mk (.EVar origin) u) i with
          | some ss, some ps =>
              checkParts ρ (.COMPOUND_INIT is) ss (plan_within hs) ps >>= fun h =>
              some ⟨.literal ht hu.down hy.down hs hp h.down⟩
          | _, _ => none
  | .CALL f as, .mk (.ECall f' as') ty =>
      checkExpr ρ f f' >>= fun hf =>
      checkArgs ρ as as' >>= fun hs =>
      verify (P := typeOf W.env ρ (.CALL f as) = W.names.type ty) >>= fun hy =>
      some ⟨.call hf.down hs.down hy.down⟩
  | .GENERIC a as, t =>
      match hs : selection W.env ρ a as with
      | none => none
      | some e => checkExpr ρ e t >>= fun h => some ⟨.generic hs h.down⟩
  | _, _ => none
termination_by (sizeOf e, 0)
decreasing_by all_goals (try have := selection_size hs); (simp_wf <;> omega)

def checkAccess (ρ : Scope) (a : expression) (t : Ty) (ops : List C.unary_operator) (e : C.exp) :
    Checked (TypedAccess W ρ a t ops e) :=
  match ops, e with
  | [], e => checkExpr ρ a e >>= fun h => some ⟨.nil h.down⟩
  | op :: ops, .mk (.EUnop op' e) ty =>
      if ho : op' = op then
        checkAccess ρ a t ops e >>= fun h =>
        verify (P := accessedType W.env t (op :: ops) = W.names.type ty) >>= fun hy =>
        some ⟨by subst ho; exact .cons h.down hy.down⟩
      else none
  | _, _ => none
termination_by (sizeOf a, ops.length + 1)
decreasing_by all_goals (simp_wf <;> omega)

def checkOperand (ρ : Scope) (null : Bool) (e : expression) (t : C.exp) :
    Checked (TypedOperand W ρ null e t) :=
  match null with
  | true => checkNull t >>= fun h => some ⟨h.down ▸ .null⟩
  | false => checkExpr ρ e t >>= fun h => some ⟨.expr h.down⟩
termination_by (sizeOf e, 1)
decreasing_by all_goals (simp_wf <;> omega)

def checkArgs (ρ : Scope) (es : List expression) (ts : List C.exp) :
    Checked (TypedArgs W ρ es ts) :=
  match es, ts with
  | [], [] => some ⟨.nil⟩
  | e :: es, t :: ts =>
      checkExpr ρ e t >>= fun h => checkArgs ρ es ts >>= fun hs => some ⟨.cons h.down hs.down⟩
  | _, _ => none
termination_by (sizeOf es, 0)
decreasing_by all_goals (simp_wf <;> omega)

def checkParts (ρ : Scope) (i : init_expression) (ss : List Step)
    (within : ∀ s ∈ ss, s.Within (sizeOf i)) (ps : List Part) : Checked (TypedParts W ρ ss ps) :=
  match ss, ps with
  | [], [] => some ⟨.nil⟩
  | ⟨o, t, .expr a⟩ :: ss, .give p e :: ps =>
      checkAims W.names origin.stamp ⟨o, t, .expr a⟩ p >>= fun ha =>
      checkExpr ρ a e >>= fun h =>
      checkParts ρ i ss (fun s hs => within s (List.mem_cons_of_mem _ hs)) ps >>= fun hs =>
      some ⟨.expr ha.down h.down hs.down⟩
  | s :: ss, .give p e :: ps =>
      checkAims W.names origin.stamp s p >>= fun ha =>
      checkConstant s.source e >>= fun h =>
      checkParts ρ i ss (fun s hs => within s (List.mem_cons_of_mem _ hs)) ps >>= fun hs =>
      some ⟨.constant ha.down h.down hs.down⟩
  | s :: ss, .zero (.mk (.EBinop .Oassign p e _) ty) :: ps =>
      checkAims W.names origin.stamp s p >>= fun ha =>
      verify (P := (W.names.type ty).isSome) >>= fun hy =>
      checkConstant s.source e >>= fun h =>
      checkParts ρ i ss (fun s hs => within s (List.mem_cons_of_mem _ hs)) ps >>= fun hs =>
      some ⟨.zero ha.down hy.down h.down hs.down⟩
  | _, _ => none
termination_by (sizeOf i, ss.length)
decreasing_by
  all_goals first
    | (have := within _ List.mem_cons_self a rfl; simp_wf; omega)
    | (simp_wf; omega)
    | simp_wf
end

/-! ## Initializers

Both sides turn an initializer into assignments to the parts of an object.
The two lists are computed and compared. -/

/-- An initial value and the expression that Elab made of it. -/
inductive TypedSource (ρ : Scope) : Source → C.exp → Prop where
  | expr {e t} : TypedExpr W ρ e t → TypedSource ρ (.expr e) t
  | constant {s e} : TypedConstant s e → TypedSource ρ s e

/-- An assignment to a part of the object with the stamp `k`. -/
inductive TypedStep (ρ : Scope) (k : Nat) : Step → C.exp → Prop where
  | mk {s p e u ty} : Aims W.names k s p → (W.names.type ty).isSome →
      TypedSource W ρ s.source e → TypedStep ρ k s (.mk (.EBinop .Oassign p e u) ty)

inductive TypedSteps (ρ : Scope) (k : Nat) : List Step → List C.exp → Prop where
  | nil : TypedSteps ρ k [] []
  | cons {s e ss es} : TypedStep W ρ k s e → TypedSteps ρ k ss es →
      TypedSteps ρ k (s :: ss) (e :: es)

/-- The initializers `i` and `i'` of an object of the types `t` and `ty`
    make the same assignments. -/
inductive TypedInit (ρ : Scope) (fill : Bool) (t : Ty) (i : init_expression) (id : C.ident)
    (ty : C.typ) (i' : C.init) : Prop where
  | mk {ss es} : plan ρ W.env fill t {} i = some ss →
      CSemantics.Objects.steps W.names fill (.mk (.EVar id) ty) i' = some es →
      TypedSteps W ρ id.stamp ss es → TypedInit ρ fill t i id ty i'

def checkSource (ρ : Scope) (s : Source) (e : C.exp) : Checked (TypedSource W ρ s e) :=
  match s with
  | .expr a => checkExpr W ρ a e >>= fun h => some ⟨.expr h.down⟩
  | s => checkConstant s e >>= fun h => some ⟨.constant h.down⟩

def checkStep (ρ : Scope) (k : Nat) (s : Step) (e : C.exp) : Checked (TypedStep W ρ k s e) :=
  match e with
  | .mk (.EBinop .Oassign p e _) ty =>
      checkAims W.names k s p >>= fun ha =>
      verify (P := (W.names.type ty).isSome) >>= fun hy =>
      checkSource W ρ s.source e >>= fun h => some ⟨.mk ha.down hy.down h.down⟩
  | _ => none

def checkSteps (ρ : Scope) (k : Nat) : (ss : List Step) → (es : List C.exp) →
    Checked (TypedSteps W ρ k ss es)
  | [], [] => some ⟨.nil⟩
  | s :: ss, e :: es =>
      checkStep W ρ k s e >>= fun h =>
      checkSteps ρ k ss es >>= fun hs => some ⟨.cons h.down hs.down⟩
  | _, _ => none

def checkInit (ρ : Scope) (fill : Bool) (t : Ty) (i : init_expression) (id : C.ident)
    (ty : C.typ) (i' : C.init) : Checked (TypedInit W ρ fill t i id ty i') :=
  match hs : plan ρ W.env fill t {} i,
      he : CSemantics.Objects.steps W.names fill (.mk (.EVar id) ty) i' with
  | some ss, some es => checkSteps W ρ id.stamp ss es >>= fun h => some ⟨.mk hs he h.down⟩
  | _, _ => none

/-! ## Declarations -/

/-- A local object of the source has a declaration with its stamp. -/
inductive TypedLocal : Local → C.decl → Prop where
  | plain {l sto id ty} : CSemantics.Objects.automatic sto = true →
      W.links.slots.lookup l.index = some id.stamp → l.init = .NO_INIT →
      TypedLocal l (.mk sto id ty none)
  | init {l sto id ty i} : CSemantics.Objects.automatic sto = true →
      W.links.slots.lookup l.index = some id.stamp →
      TypedInit W l.scope true l.type l.init id ty i → TypedLocal l (.mk sto id ty (some i))

/-- Elab makes one statement of each variable, in order, except for static
    ones, which it moves out of the function. -/
inductive TypedLocals : List Local → List C.stmt → Prop where
  | nil : TypedLocals [] []
  | static {l ls ds} : l.static = true → TypedLocals ls ds → TypedLocals (l :: ls) ds
  | auto {l ls d p ds} : l.static = false → TypedLocal W l d → TypedLocals ls ds →
      TypedLocals (l :: ls) (.mk (.Sdecl d) p :: ds)

def checkLocal (l : Local) (d : C.decl) : Checked (TypedLocal W l d) :=
  match d with
  | .mk sto id ty i =>
      verify (P := CSemantics.Objects.automatic sto = true) >>= fun ha =>
      verify (P := W.links.slots.lookup l.index = some id.stamp) >>= fun h =>
      match i with
      | none => match hi : l.init with
          | .NO_INIT => some ⟨.plain ha.down h.down hi⟩
          | _ => none
      | some i => checkInit W l.scope true l.type l.init id ty i >>= fun hi =>
          some ⟨.init ha.down h.down hi.down⟩

/-- The statements for some variables and those after them. -/
structure Split (ls : List Local) (ts : List C.stmt) where
  ds : List C.stmt
  rest : List C.stmt
  eq : ds ++ rest = ts
  typed : TypedLocals W ls ds

def checkLocals : (ls : List Local) → (ts : List C.stmt) → Option (Split W ls ts)
  | [], ts => some ⟨[], ts, rfl, .nil⟩
  | l :: ls, ts =>
      if hs : l.static = true then
        checkLocals ls ts >>= fun r => some ⟨r.ds, r.rest, r.eq, .static hs r.typed⟩
      else match ts with
        | .mk (.Sdecl d) p :: ts =>
            checkLocal W l d >>= fun h =>
            checkLocals ls ts >>= fun r =>
            some ⟨.mk (.Sdecl d) p :: r.ds, r.rest, congrArg (_ :: ·) r.eq,
              .auto (Bool.eq_false_iff.mpr hs) h.down r.typed⟩
        | _ => none

/-! ## Statements -/

/-- An expression statement or an omitted clause of a for loop. -/
inductive TypedAction (ρ : Scope) : Option expression → C.stmt → Prop where
  | skip {l} : TypedAction ρ none (.mk .Sskip l)
  | expr {e t l} : TypedExpr W ρ e t → TypedAction ρ (some e) (.mk (.Sdo t) l)

def checkAction (ρ : Scope) (a : Option expression) (t : C.stmt) :
    Checked (TypedAction W ρ a t) :=
  match a, t with
  | none, .mk .Sskip _ => some ⟨.skip⟩
  | some e, .mk (.Sdo t) _ => checkExpr W ρ e t >>= fun h => some ⟨.expr h.down⟩
  | _, _ => none

/-- An omitted test is the constant one. -/
inductive TypedTest (ρ : Scope) : Option expression → C.exp → Prop where
  | always : TypedTest ρ none (CSemantics.Objects.number 1)
  | expr {e t} : TypedExpr W ρ e t → TypedTest ρ (some e) t

def checkTest (ρ : Scope) (a : Option expression) (t : C.exp) : Checked (TypedTest W ρ a t) :=
  match a, t with
  | none, .mk (.EConst (.CInt 1 .IInt "")) (.TInt .IInt []) => some ⟨.always⟩
  | some e, t => checkExpr W ρ e t >>= fun h => some ⟨.expr h.down⟩
  | _, _ => none

/-- Whether a selector of the type has 64 bits. -/
def wide (t : Ty) : Bool := Cop.classify_switch t == .switch_case_l

mutual
/-- `sw` is the width of the selector of the nearest enclosing switch. A
    case label has the number that Elab computed, which must be that of the
    source expression at this width. -/
inductive TypedStmt : Option Bool → Scope → statement → C.stmt → Prop where
  | skip {sw ρ l m} : TypedStmt sw ρ (.NOP l) (.mk .Sskip m)
  | computation {sw ρ e t l m} : TypedExpr W ρ e t →
      TypedStmt sw ρ (.COMPUTATION e l) (.mk (.Sdo t) m)
  | ret {sw ρ e t l m} : ρ.out = none → TypedExpr W ρ e t →
      TypedStmt sw ρ (.RETURN (some e) l) (.mk (.Sreturn (some t)) m)
  | give {sw ρ s i e t u v r r' l m m' m''} : ρ.out = some s →
      W.links.Refers (.slot 0) i.stamp →
      W.names.type r = some (.Tpointer s Ctypes.noattr) → W.names.type r' = some s →
      W.names.type v = some s → TypedExpr W ρ e t →
      TypedStmt sw ρ (.RETURN (some e) l) (.mk (.Sseq (.mk (.Sdo (.mk (.EBinop .Oassign
        (.mk (.EUnop .Oderef (.mk (.EVar i) r)) r') t u) v)) m') (.mk (.Sreturn none) m'')) m)
  | leave {sw ρ l m} : TypedStmt sw ρ (.RETURN none l) (.mk (.Sreturn none) m)
  | stop {sw ρ l m} : TypedStmt sw ρ (.BREAK l) (.mk .Sbreak m)
  | next {sw ρ l m} : TypedStmt sw ρ (.CONTINUE l) (.mk .Scontinue m)
  | goto {sw ρ x l m} : TypedStmt sw ρ (.GOTO x l) (.mk (.Sgoto x) m)
  | label {sw ρ x s t l m} : TypedStmt sw ρ s t →
      TypedStmt sw ρ (.LABEL x s l) (.mk (.Slabeled (.Slabel x) t) m)
  | case {w ρ e e' n s t l m} :
      caseValue ρ w e = some (CSemantics.Scalars.caseValue w n) → TypedStmt (some w) ρ s t →
      TypedStmt (some w) ρ (.CASE e s l) (.mk (.Slabeled (.Scase e' n) t) m)
  | default {w ρ s t l m} : TypedStmt (some w) ρ s t →
      TypedStmt (some w) ρ (.DEFAULT s l) (.mk (.Slabeled .Sdefault t) m)
  | ifThen {sw ρ c c' a a' l m m'} : TypedExpr W ρ c c' → TypedStmt sw ρ a a' →
      TypedStmt sw ρ (.If c a none l) (.mk (.Sif c' a' (.mk .Sskip m')) m)
  | ifElse {sw ρ c c' a a' b b' l m} : TypedExpr W ρ c c' → TypedStmt sw ρ a a' →
      TypedStmt sw (ρ.past (extent a)) b b' →
      TypedStmt sw ρ (.If c a (some b) l) (.mk (.Sif c' a' b') m)
  | while {sw ρ c c' b b' l m} : TypedExpr W ρ c c' → TypedStmt sw ρ b b' →
      TypedStmt sw ρ (.WHILE c b l) (.mk (.Swhile c' b') m)
  | doWhile {sw ρ c c' b b' l m} : TypedExpr W ρ c c' → TypedStmt sw ρ b b' →
      TypedStmt sw ρ (.DOWHILE c b l) (.mk (.Sdowhile b' c') m)
  | for {sw ρ i i' c c' j j' b b' l m} : TypedAction W ρ i i' → TypedTest W ρ c c' →
      TypedAction W ρ j j' → TypedStmt sw ρ b b' →
      TypedStmt sw ρ (.FOR (i.map for_clause.FC_EXP) c j b l) (.mk (.Sfor i' c' j' b') m)
  | forDecl {sw ρ σ d ls ds c c' j j' b b' l m m' m''} : introduce ρ d = some (σ, ls) →
      TypedLocals W ls ds → TypedTest W σ c c' → TypedAction W σ j j' → TypedStmt sw σ b b' →
      TypedStmt sw ρ (.FOR (some (.FC_DECL d)) c j b l)
        (.mk (.Sblock (ds ++ [.mk (.Sfor (.mk .Sskip m') c' j' b') m''])) m)
  | switch {sw ρ e e' t b b' l m} : TypedExpr W ρ e e' → typeOf W.env ρ e = some t →
      TypedStmt (some (wide t)) ρ b b' →
      TypedStmt sw ρ (.SWITCH e b l) (.mk (.Sswitch e' b') m)
  | block {sw ρ ss ts l m} : TypedList sw ρ ss ts →
      TypedStmt sw ρ (.BLOCK ss l) (.mk (.Sblock ts) m)

inductive TypedList : Option Bool → Scope → List statement → List C.stmt → Prop where
  | nil {sw ρ} : TypedList sw ρ [] []
  | decl {sw ρ σ d ls ds ss ts} : introduce ρ d = some (σ, ls) → TypedLocals W ls ds →
      TypedList sw σ ss ts → TypedList sw ρ (.DEFINITION d :: ss) (ds ++ ts)
  | cons {sw ρ s t ss ts} : TypedStmt sw ρ s t →
      TypedList sw (ρ.past (extent s)) ss ts → TypedList sw ρ (s :: ss) (t :: ts)
end

mutual
def checkStmt (sw : Option Bool) (ρ : Scope) (s : statement) (t : C.stmt) :
    Checked (TypedStmt W sw ρ s t) :=
  match sw, s, t with
  | _, .NOP _, .mk .Sskip _ => some ⟨.skip⟩
  | _, .COMPUTATION e _, .mk (.Sdo t) _ =>
      checkExpr W ρ e t >>= fun h => some ⟨.computation h.down⟩
  | _, .RETURN (some e) _, .mk (.Sreturn (some t)) _ =>
      verify (P := ρ.out = none) >>= fun ho =>
      checkExpr W ρ e t >>= fun h => some ⟨.ret ho.down h.down⟩
  | _, .RETURN (some e) _, .mk (.Sseq (.mk (.Sdo (.mk (.EBinop .Oassign
      (.mk (.EUnop .Oderef (.mk (.EVar i) r)) r') t _) v)) _) (.mk (.Sreturn none) _)) _ =>
      match ho : ρ.out with
      | none => none
      | some s =>
          verify (P := W.links.Refers (.slot 0) i.stamp) >>= fun hi =>
          verify (P := W.names.type r = some (.Tpointer s Ctypes.noattr)) >>= fun hr =>
          verify (P := W.names.type r' = some s) >>= fun hr' =>
          verify (P := W.names.type v = some s) >>= fun hv =>
          checkExpr W ρ e t >>= fun h =>
          some ⟨.give ho hi.down hr.down hr'.down hv.down h.down⟩
  | _, .RETURN none _, .mk (.Sreturn none) _ => some ⟨.leave⟩
  | _, .BREAK _, .mk .Sbreak _ => some ⟨.stop⟩
  | _, .CONTINUE _, .mk .Scontinue _ => some ⟨.next⟩
  | _, .GOTO x _, .mk (.Sgoto y) _ => if h : x = y then some ⟨h ▸ .goto⟩ else none
  | sw, .LABEL x s _, .mk (.Slabeled (.Slabel y) t) _ =>
      if h : x = y then checkStmt sw ρ s t >>= fun hs => some ⟨h ▸ .label hs.down⟩ else none
  | some w, .CASE e s _, .mk (.Slabeled (.Scase _ n) t) _ =>
      verify (P := caseValue ρ w e = some (CSemantics.Scalars.caseValue w n)) >>= fun h =>
      checkStmt (some w) ρ s t >>= fun hs => some ⟨.case h.down hs.down⟩
  | some w, .DEFAULT s _, .mk (.Slabeled .Sdefault t) _ =>
      checkStmt (some w) ρ s t >>= fun hs => some ⟨.default hs.down⟩
  | sw, .If c a none _, .mk (.Sif c' a' (.mk .Sskip _)) _ =>
      checkExpr W ρ c c' >>= fun hc =>
      checkStmt sw ρ a a' >>= fun ha => some ⟨.ifThen hc.down ha.down⟩
  | sw, .If c a (some b) _, .mk (.Sif c' a' b') _ =>
      checkExpr W ρ c c' >>= fun hc =>
      checkStmt sw ρ a a' >>= fun ha =>
      checkStmt sw (ρ.past (extent a)) b b' >>= fun hb =>
      some ⟨.ifElse hc.down ha.down hb.down⟩
  | sw, .WHILE c b _, .mk (.Swhile c' b') _ =>
      checkExpr W ρ c c' >>= fun hc =>
      checkStmt sw ρ b b' >>= fun hb => some ⟨.while hc.down hb.down⟩
  | sw, .DOWHILE c b _, .mk (.Sdowhile b' c') _ =>
      checkExpr W ρ c c' >>= fun hc =>
      checkStmt sw ρ b b' >>= fun hb => some ⟨.doWhile hc.down hb.down⟩
  | sw, .FOR none c j b _, .mk (.Sfor i' c' j' b') _ =>
      checkAction W ρ none i' >>= fun hi =>
      checkTest W ρ c c' >>= fun hc =>
      checkAction W ρ j j' >>= fun hj =>
      checkStmt sw ρ b b' >>= fun hb =>
      some ⟨.for (i := none) hi.down hc.down hj.down hb.down⟩
  | sw, .FOR (some (.FC_EXP i)) c j b _, .mk (.Sfor i' c' j' b') _ =>
      checkAction W ρ (some i) i' >>= fun hi =>
      checkTest W ρ c c' >>= fun hc =>
      checkAction W ρ j j' >>= fun hj =>
      checkStmt sw ρ b b' >>= fun hb =>
      some ⟨.for (i := some i) hi.down hc.down hj.down hb.down⟩
  | sw, .FOR (some (.FC_DECL d)) c j b _, .mk (.Sblock ts) _ =>
      match hd : introduce ρ d with
      | none => none
      | some (σ, ls) =>
        checkLocals W ls ts >>= fun r =>
        match hr : r.rest with
        | [.mk (.Sfor (.mk .Sskip _) c' j' b') _] =>
            checkTest W σ c c' >>= fun hc =>
            checkAction W σ j j' >>= fun hj =>
            checkStmt sw σ b b' >>= fun hb =>
            some ⟨by
              have eq := r.eq
              rw [hr] at eq
              exact eq ▸ .forDecl hd r.typed hc.down hj.down hb.down⟩
        | _ => none
  | _, .SWITCH e b _, .mk (.Sswitch e' b') _ =>
      match ht : typeOf W.env ρ e with
      | none => none
      | some t =>
          checkExpr W ρ e e' >>= fun he =>
          checkStmt (some (wide t)) ρ b b' >>= fun hb => some ⟨.switch he.down ht hb.down⟩
  | sw, .BLOCK ss _, .mk (.Sblock ts) _ =>
      checkList sw ρ ss ts >>= fun hs => some ⟨.block hs.down⟩
  | _, _, _ => none
termination_by sizeOf s
decreasing_by all_goals (simp_wf <;> omega)

def checkList (sw : Option Bool) (ρ : Scope) (ss : List statement) (ts : List C.stmt) :
    Checked (TypedList W sw ρ ss ts) :=
  match ss, ts with
  | [], [] => some ⟨.nil⟩
  | .DEFINITION d :: ss, ts =>
      match hd : introduce ρ d with
      | none => none
      | some (σ, ls) =>
        checkLocals W ls ts >>= fun r =>
        checkList sw σ ss r.rest >>= fun hs => some ⟨r.eq ▸ .decl hd r.typed hs.down⟩
  | s :: ss, t :: ts =>
      checkStmt sw ρ s t >>= fun h =>
      checkList sw (ρ.past (extent s)) ss ts >>= fun hs => some ⟨.cons h.down hs.down⟩
  | _, _ => none
termination_by sizeOf ss
decreasing_by all_goals (simp_wf <;> omega)
end

/-! ## Functions -/

/-- Elab adds `return 0` at the end of main, whose result is an int. -/
inductive TypedBody (d : Function) (t : C.stmt) : C.stmt → Prop where
  | other : d.name ≠ "main" → TypedBody d t t
  | main {l m} : d.name = "main" → d.ret = int →
      TypedBody d t (.mk (.Sseq t (.mk (.Sreturn (some (CSemantics.Objects.number 0))) l)) m)

/-- The world of a function: its local objects have the stamps `ks`, in the
    order of the text. -/
def World.enter (W : World) (is ks : List Nat) : World :=
  { W with links := { W.links with slots := is.zip ks } }

/-- The objects of an activation have the same sizes on both sides, and
    different stamps. `W` is the world of the unit. -/
inductive TypedFunction (d : Function) (f : C.fundef) : Prop where
  | mk {t ls ps is} : d.scope.temps = W.temps → CSemantics.Objects.header f = true →
      f.fd_name.name = d.name →
      W.names.type f.fd_ret = some d.ret →
      CSemantics.Objects.funType W.names f = some d.type →
      f.fd_params.mapM (fun p => W.names.type p.2) = some d.params →
      nested d.scope d.body = some ls →
      CSemantics.Objects.sizes W.names true (CSemantics.Objects.frame f) = some ps →
      CSemantics.Objects.sizes W.names false (CSemantics.Objects.nested f.fd_body) = some is →
      ps.length = d.params.length →
      (d.objects W.env ls).map Prod.snd = (ps ++ is).map Prod.snd →
      ((ps ++ is).map Prod.fst).Nodup → TypedBody d t f.fd_body →
      TypedStmt (W.enter ((d.objects W.env ls).map Prod.fst) ((ps ++ is).map Prod.fst))
        none d.scope d.body t →
      TypedFunction d f

def checkBody (d : Function) (b : C.stmt) : Option {t : C.stmt // TypedBody d t b} :=
  if h : d.name = "main" then
    match b with
    | .mk (.Sseq t (.mk (.Sreturn (some
        (.mk (.EConst (.CInt 0 .IInt "")) (.TInt .IInt [])))) _)) _ =>
          verify (P := d.ret = int) >>= fun hr => some ⟨t, .main h hr.down⟩
    | _ => none
  else some ⟨b, .other h⟩

def checkFunction (d : Function) (f : C.fundef) : Checked (TypedFunction W d f) :=
  verify (P := d.scope.temps = W.temps) >>= fun temps =>
  verify (P := CSemantics.Objects.header f = true) >>= fun header =>
  verify (P := f.fd_name.name = d.name) >>= fun name =>
  verify (P := W.names.type f.fd_ret = some d.ret) >>= fun ret =>
  verify (P := CSemantics.Objects.funType W.names f = some d.type) >>= fun type =>
  verify (P := f.fd_params.mapM (fun p => W.names.type p.2) = some d.params) >>= fun params =>
  match hl : nested d.scope d.body,
      hp : CSemantics.Objects.sizes W.names true (CSemantics.Objects.frame f),
      hi : CSemantics.Objects.sizes W.names false (CSemantics.Objects.nested f.fd_body) with
  | some ls, some ps, some is =>
      verify (P := ps.length = d.params.length) >>= fun len =>
      verify (P := (d.objects W.env ls).map Prod.snd = (ps ++ is).map Prod.snd) >>= fun sizes =>
      verify (P := ((ps ++ is).map Prod.fst).Nodup) >>= fun distinct =>
      checkBody d f.fd_body >>= fun b =>
      checkStmt (W.enter ((d.objects W.env ls).map Prod.fst) ((ps ++ is).map Prod.fst))
        none d.scope d.body b.val >>= fun body =>
      some ⟨.mk temps.down header.down name.down ret.down type.down params.down hl hp hi len.down sizes.down
        distinct.down b.property body.down⟩
  | _, _, _ => none

/-! ## Units -/

/-- A definition of the unit. An object without an initializer is zero. -/
inductive TypedObject : Object → CSemantics.Objects.Object → Prop where
  | function {d f} : TypedFunction W d f → TypedObject (.function d) (.function f)
  | zero {s t c ρ id ty} : TypedObject (.variable s t c .NO_INIT ρ) (.variable id ty none)
  | variable {s t c i ρ id ty i'} : W.links.Refers (.symbol s) id.stamp →
      TypedInit W ρ false t i id ty i' →
      TypedObject (.variable s t c i ρ) (.variable id ty (some i'))
  | external {x t id ty} : id.name = x → W.names.type ty = some t →
      TypedObject (.external x t) (.external id ty)

inductive TypedObjects : List Object → List CSemantics.Objects.Object → Prop where
  | nil : TypedObjects [] []
  | cons {a b as bs} : TypedObject W a b → TypedObjects as bs → TypedObjects (a :: as) (b :: bs)

def checkObject (a : Object) (b : CSemantics.Objects.Object) : Checked (TypedObject W a b) :=
  match a, b with
  | .function d, .function f => checkFunction W d f >>= fun h => some ⟨.function h.down⟩
  | .variable _ _ _ .NO_INIT _, .variable _ _ none => some ⟨.zero⟩
  | .variable s t _ i ρ, .variable id ty (some i') =>
      verify (P := W.links.Refers (.symbol s) id.stamp) >>= fun hr =>
      checkInit W ρ false t i id ty i' >>= fun h => some ⟨.variable hr.down h.down⟩
  | .external x t, .external id ty =>
      verify (P := id.name = x) >>= fun hx =>
      verify (P := W.names.type ty = some t) >>= fun ht => some ⟨.external hx.down ht.down⟩
  | _, _ => none

def checkObjects : (as : List Object) → (bs : List CSemantics.Objects.Object) →
    Checked (TypedObjects W as bs)
  | [], [] => some ⟨.nil⟩
  | a :: as, b :: bs =>
      checkObject W a b >>= fun h => checkObjects as bs >>= fun hs => some ⟨.cons h.down hs.down⟩
  | _, _ => none

deriving instance DecidableEq for Ctypes.composite

/-- The objects of a unit with their stamps. -/
def unitLinks (as : List Object) (bs : List CSemantics.Objects.Object) : Links :=
  ⟨[], (as.map Object.symbol).zip (bs.map CSemantics.Objects.Object.stamp)⟩

/-- The definitions of the unit are those of the source, in the same order
    and with the same structures, and so are the functions that it uses
    without a definition. The names `N` contain a choice of atoms. -/
inductive TypedProgram (src : List definition) (p : C.program) (N : Names)
    (temps : Bool := false) : Prop where
  | mk {T N' os} : table src temps = some T → CSemantics.Objects.names p N = some N' →
      ok (Ctypes.build_composite_env T.defs) = some N'.env →
      CSemantics.Objects.objects p = some os →
      ((T.objects ++ T.externals).map Object.symbol).Nodup →
      ((os ++ CSemantics.Objects.externals p os).map CSemantics.Objects.Object.stamp).Nodup →
      T.objects.flatMap (Object.literals N'.env) =
        os.flatMap CSemantics.Objects.objectLiterals →
      os.mapM (CSemantics.Objects.Object.extent N') = some (T.objects.map (Object.extent N'.env)) →
      TypedObjects ⟨N', N'.env, unitLinks (T.objects ++ T.externals)
        (os ++ CSemantics.Objects.externals p os), temps⟩ T.objects os →
      TypedObjects ⟨N', N'.env, unitLinks (T.objects ++ T.externals)
        (os ++ CSemantics.Objects.externals p os), temps⟩ T.externals (CSemantics.Objects.externals p os) →
      TypedProgram src p N temps

def checkProgram (src : List definition) (p : C.program) (N : Names) (temps : Bool := false) :
    Checked (TypedProgram src p N temps) :=
  match ht : table src temps, hn : CSemantics.Objects.names p N, ho : CSemantics.Objects.objects p with
  | some T, some N', some os =>
      let W : World := ⟨N', N'.env, unitLinks (T.objects ++ T.externals)
        (os ++ CSemantics.Objects.externals p os), temps⟩
      verify (P := ok (Ctypes.build_composite_env T.defs) = some N'.env) >>= fun env =>
      verify (P := ((T.objects ++ T.externals).map Object.symbol).Nodup) >>= fun symbols =>
      verify (P := ((os ++ CSemantics.Objects.externals p os).map
        CSemantics.Objects.Object.stamp).Nodup) >>= fun stamps =>
      verify (P := T.objects.flatMap (Object.literals N'.env) =
        os.flatMap CSemantics.Objects.objectLiterals) >>= fun literals =>
      verify (P := os.mapM (CSemantics.Objects.Object.extent N') =
        some (T.objects.map (Object.extent N'.env))) >>= fun extents =>
      checkObjects W T.objects os >>= fun h =>
      checkObjects W T.externals (CSemantics.Objects.externals p os) >>= fun h' =>
      some ⟨.mk ht hn env.down ho symbols.down stamps.down literals.down extents.down h.down h'.down⟩
  | _, _, _ => none

/-- The atoms that the source gives to the tags of a unit, by stamp. The
    definitions of structures and unions are those of the source in the same
    order. A tag without a definition is found by its name. -/
def knownTags (src : List definition) (p : C.program) : List (Nat × Ident) :=
  let T := (table src).getD {}
  let defined := (p.filterMap fun g => match g.gdesc with
    | .Gcompositedef _ id _ _ => some id.stamp
    | _ => none).zip (T.defs.map definitionId)
  let declared := p.filterMap fun g => match g.gdesc with
    | .Gcompositedecl _ id _ =>
        match defined.lookup id.stamp, T.scope.tags.lookup id.name with
        | none, some (.composite _ i) => some (id.stamp, i)
        | _, _ => none
    | _ => none
  defined ++ declared.eraseDups

/-- Names with these atoms. The other stamps follow, so different stamps
    have different atoms. -/
def numbered (src : List definition) (p : C.program) : Names :=
  let known := knownTags src p
  if (known.map Prod.snd).Nodup then
    let bound := known.foldl (fun n p => max n (Pos.toNat p.2)) 0
    { tag := fun i => (known.lookup i).getD (Pos.ofNat2 (bound + i + 1)) }
  else {}

def validate (src : List definition) (p : C.program) : Bool :=
  (checkProgram src p (numbered src p)).isSome

theorem validate_typed {src p} (h : validate src p = true) :
    TypedProgram src p (numbered src p) :=
  checked_sound (c := checkProgram src p (numbered src p)) h

/-- The same for units with functions that return structures. The derivation
    is about the form in which Elab's tree runs, where these functions get the
    address for the result as first argument. -/
def validateTemps (src : List definition) (p : C.program) : Bool :=
  match CSemantics.Objects.names p (numbered src p) with
  | some N => (checkProgram src (CSemantics.Objects.Temp.hide N p) (numbered src p) true).isSome
  | none => false

theorem validateTemps_typed {src p} (h : validateTemps src p = true) :
    ∃ N, CSemantics.Objects.names p (numbered src p) = some N ∧
      TypedProgram src (CSemantics.Objects.Temp.hide N p) (numbered src p) true := by
  unfold validateTemps at h
  split at h
  · exact ⟨_, by assumption, checked_sound h⟩
  · cases h

end LCC.Cparser.ElabProof.Objects
