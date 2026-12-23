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

namespace LCC.Cparser.ElabProof.Objects

open Scalars (number)
open CSemantics.Objects (Names)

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
    the structures of the source, and the objects. -/
structure World where
  names : Names
  env : Ctypes.composite_env
  links : Links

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
  | char {c s' m n k' ty} : Scalars.character c = some m →
      CSemantics.Scalars.literal k' n = number .IInt m →
      typeOf W.env ρ (.CONSTANT (.CONST_CHAR .EncNone [c])) = W.names.type ty →
      TypedExpr ρ (.CONSTANT (.CONST_CHAR .EncNone [c])) (.mk (.EConst (.CInt n k' s')) ty)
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
  | sizeofExpr {a u ty} : typeOf W.env ρ a = W.names.type u →
      typeOf W.env ρ (.EXPR_SIZEOF a) = W.names.type ty →
      TypedExpr ρ (.EXPR_SIZEOF a) (.mk (.ESizeof u) ty)
  | sizeofType {n u ty} : typeName ρ n = W.names.type u →
      typeOf W.env ρ (.TYPE_SIZEOF n) = W.names.type ty →
      TypedExpr ρ (.TYPE_SIZEOF n) (.mk (.ESizeof u) ty)
  | alignof {n u ty} : typeName ρ n = W.names.type u →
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
  | member {a a' f ty} : TypedExpr ρ a a' →
      typeOf W.env ρ (.MEMBEROF a f) = W.names.type ty →
      TypedExpr ρ (.MEMBEROF a f) (.mk (.EUnop (.Odot f) a') ty)
  | arrow {a a' f ty} : TypedExpr ρ a a' →
      typeOf W.env ρ (.MEMBEROFPTR a f) = W.names.type ty →
      TypedExpr ρ (.MEMBEROFPTR a f) (.mk (.EUnop (.Oarrow f) a') ty)
  | cond {c a b c' a' b' s t r ty} : typeOf W.env ρ a = some s → typeOf W.env ρ b = some t →
      branchType s t a b = some r → W.names.type ty = some r →
      TypedExpr ρ c c' → TypedOperand ρ (isNull t a) a a' → TypedOperand ρ (isNull s b) b b' →
      TypedExpr ρ (.QUESTION c a b) (.mk (.EConditional c' a' b') ty)
  | cast {n a a' u ty} : typeName ρ n = W.names.type u → TypedExpr ρ a a' →
      typeOf W.env ρ (.CAST n (.SINGLE_INIT a)) = W.names.type ty →
      TypedExpr ρ (.CAST n (.SINGLE_INIT a)) (.mk (.ECast u a') ty)
  | call {f f' as as' ty} : TypedExpr ρ f f' → TypedArgs ρ as as' →
      typeOf W.env ρ (.CALL f as) = W.names.type ty →
      TypedExpr ρ (.CALL f as) (.mk (.ECall f' as') ty)

/-- An operand, or the null pointer that Elab puts in its place. -/
inductive TypedOperand (ρ : Scope) : Bool → expression → C.exp → Prop where
  | null {e} : TypedOperand ρ true e CSemantics.Objects.null
  | expr {e t} : TypedExpr ρ e t → TypedOperand ρ false e t

inductive TypedArgs (ρ : Scope) : List expression → List C.exp → Prop where
  | nil : TypedArgs ρ [] []
  | cons {e t es ts} : TypedExpr ρ e t → TypedArgs ρ es ts → TypedArgs ρ (e :: es) (t :: ts)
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
  | .CONSTANT (.CONST_CHAR .EncNone [c]), .mk (.EConst (.CInt n k' _)) ty =>
      match hl : Scalars.character c with
      | none => none
      | some m =>
          verify (P := CSemantics.Scalars.literal k' n = number .IInt m) >>= fun h =>
          verify (P := typeOf W.env ρ (.CONSTANT (.CONST_CHAR .EncNone [c])) = W.names.type ty)
            >>= fun hy =>
          some ⟨.char hl h.down hy.down⟩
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
      verify (P := typeOf W.env ρ a = W.names.type u) >>= fun h =>
      verify (P := typeOf W.env ρ (.EXPR_SIZEOF a) = W.names.type ty) >>= fun hy =>
      some ⟨.sizeofExpr h.down hy.down⟩
  | .TYPE_SIZEOF n, .mk (.ESizeof u) ty =>
      verify (P := typeName ρ n = W.names.type u) >>= fun h =>
      verify (P := typeOf W.env ρ (.TYPE_SIZEOF n) = W.names.type ty) >>= fun hy =>
      some ⟨.sizeofType h.down hy.down⟩
  | .ALIGNOF n, .mk (.EAlignof u) ty =>
      verify (P := typeName ρ n = W.names.type u) >>= fun h =>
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
  | .MEMBEROF a f, .mk (.EUnop (.Odot g) a') ty =>
      if hf : g = f then
        checkExpr ρ a a' >>= fun ha =>
        verify (P := typeOf W.env ρ (.MEMBEROF a f) = W.names.type ty) >>= fun hy =>
        some ⟨by subst hf; exact .member ha.down hy.down⟩
      else none
  | .MEMBEROFPTR a f, .mk (.EUnop (.Oarrow g) a') ty =>
      if hf : g = f then
        checkExpr ρ a a' >>= fun ha =>
        verify (P := typeOf W.env ρ (.MEMBEROFPTR a f) = W.names.type ty) >>= fun hy =>
        some ⟨by subst hf; exact .arrow ha.down hy.down⟩
      else none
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
  | .CALL f as, .mk (.ECall f' as') ty =>
      checkExpr ρ f f' >>= fun hf =>
      checkArgs ρ as as' >>= fun hs =>
      verify (P := typeOf W.env ρ (.CALL f as) = W.names.type ty) >>= fun hy =>
      some ⟨.call hf.down hs.down hy.down⟩
  | _, _ => none
termination_by (sizeOf e, 0)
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
end

end LCC.Cparser.ElabProof.Objects
