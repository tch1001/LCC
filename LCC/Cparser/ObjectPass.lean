/-
  The normal form of a unit from Elab in the semantics of ObjectRun. Each
  call with a structure result gets a local object, whose address is the
  first argument. The new objects come after all others, in the order in
  which StructPassing makes them: it goes through the function backwards.
  So the check compares the result with the output of the driver.
-/
import LCC.Cparser.ObjectHide
import LCC.Cparser.ObjectTransform

namespace LCC.Cparser.CSemantics.Objects.Temp
open Scalars (here asBlock)

variable (N : Names)

/-- A call with a structure result. -/
def isResult : C.exp → Bool
  | .mk (.ECall f _) _ => ((N.type f.etyp).bind result).isSome
  | _ => false

/-- An object at a fixed place. -/
def fixed : C.exp → Bool
  | .mk (.EVar _) _ => true
  | .mk (.EUnop (.Odot _) e) _ => fixed e
  | _ => false

/-! ## The new objects -/

/-- A type without a size, for an object that this pass does not make. -/
def unsized : C.typ := .TFun (.TVoid []) none false []

mutual
/-- The types of the objects for the results of calls. -/
def temps : C.exp → List C.typ
  | .mk (.EUnop _ e) _ | .mk (.ECast _ e) _ => temps e
  | .mk (.EBinop _ a b _) _ => temps b ++ temps a
  | .mk (.EConditional c a b) _ => temps b ++ (temps a ++ temps c)
  | .mk (.ECall f as) t =>
      temps f ++ (tempsList as ++ if isResult N (.mk (.ECall f as) t) then [t] else [])
  | .mk (.ECompound ..) _ => [unsized]
  | _ => []

def tempsList : List C.exp → List C.typ
  | [] => []
  | e :: es => tempsList es ++ temps e
end

mutual
def stmtTemps : C.stmt → List C.typ
  | .mk (.Sdo e) _ | .mk (.Sreturn (some e)) _ => temps N e
  | .mk (.Sdecl (.mk _ id t (some i))) _ =>
      match steps N true (.mk (.EVar id) t) i with
      | some es => tempsList N es
      | none => []
  | .mk (.Slabeled _ s) _ => stmtTemps s
  | .mk (.Sseq a b) _ => stmtTemps b ++ stmtTemps a
  | .mk (.Sif e a b) _ => stmtTemps b ++ (stmtTemps a ++ temps N e)
  | .mk (.Swhile e b) _ | .mk (.Sswitch e b) _ => stmtTemps b ++ temps N e
  | .mk (.Sdowhile b e) _ => temps N e ++ stmtTemps b
  | .mk (.Sfor i e j b) _ => stmtTemps b ++ (stmtTemps j ++ (temps N e ++ stmtTemps i))
  | .mk (.Sblock ss) _ => listTemps ss
  | _ => []

def listTemps : List C.stmt → List C.typ
  | [] => []
  | s :: ss => listTemps ss ++ stmtTemps s
end

/-! ## Expressions -/

variable (base : Nat)

/-- The new objects have the stamps from `base` on. -/
def site (k : Nat) : C.ident := ⟨"_res", base + k⟩

/-- StructPassing groups commas to the left. -/
def commas (a : C.exp) : C.exp → C.exp
  | .mk (.EBinop .Ocomma b c _) _ => commas (commas a b) c
  | b => .mk (.EBinop .Ocomma a b b.etyp) b.etyp

/-- A call with the address of the object for its result. -/
def withResult (k : Nat) (t : C.typ) (f : C.exp) (as : List C.exp) : C.exp :=
  .mk (.ECall f (.mk (.EUnop .Oaddrof (.mk (.EVar (site base k)) t)) (.TPtr t []) :: as)) (.TVoid [])

/-- Without the value of the result. -/
def effect (e e' : C.exp) : C.exp :=
  if isResult N e then
    match e' with
    | .mk (.EBinop .Ocomma c _ _) _ => c
    | e' => e'
  else e'

/-- An assignment from a call reads the object after the call. -/
def assignment (a b a' b' : C.exp) (u t : C.typ) : C.exp :=
  match isResult N b && fixed a, b' with
  | true, .mk (.EBinop .Ocomma c x _) _ => .mk (.EBinop .Ocomma c (.mk (.EBinop .Oassign a' x u) t) t) t
  | _, b' => .mk (.EBinop .Oassign a' b' u) t

mutual
/-- `k` objects are in use after the expression. -/
def pass (k : Nat) : C.exp → C.exp
  | .mk (.EUnop op e) t => .mk (.EUnop op (pass k e)) t
  | .mk (.ECast u e) t => .mk (.ECast u (pass k e)) t
  | .mk (.EBinop op a b u) t =>
      let a' := pass (k + (temps N b).length) a
      let b' := pass k b
      match op with
      | .Oassign => assignment N a b a' b' u t
      | .Ocomma => .mk (.EBinop .Ocomma (effect N a a') b' u) t
      | op => .mk (.EBinop op a' b' u) t
  | .mk (.EConditional c a b) t =>
      .mk (.EConditional (pass (k + (temps N b).length + (temps N a).length) c)
        (pass (k + (temps N b).length) a) (pass k b)) t
  | .mk (.ECall f as) t =>
      let f' := pass k f
      let as' := passList (k + (temps N f).length) as
      if isResult N (.mk (.ECall f as) t) then
        let i := k + (temps N f).length + (tempsList N as).length
        .mk (.EBinop .Ocomma (withResult base i t f' as') (.mk (.EVar (site base i)) t) t) t
      else .mk (.ECall f' as') t
  | e => e

def passList (k : Nat) : List C.exp → List C.exp
  | [] => []
  | e :: es => pass (k + (tempsList N es).length) e :: passList k es
end

/-! ## Statements -/

/-- A full expression whose value is not used. -/
def passDo (k : Nat) (e : C.exp) : C.stmt := here (.Sdo (effect N e (pass N base k e)))

def passDos (k : Nat) : List C.exp → List C.stmt
  | [] => []
  | e :: es => passDo N base (k + (tempsList N es).length) e :: passDos k es

def passDecl (k : Nat) : C.decl → List C.stmt
  | .mk s id ty i =>
    if automatic s then
      match i with
      | none => []
      | some i =>
        match steps N true (.mk (.EVar id) ty) i with
        | some es => passDos N base k es
        | none => [noStep]
    else [noStep]

/-- The clauses of a for loop. -/
def passAction (k : Nat) : C.stmt → C.stmt
  | .mk (.Sdo e) _ => passDo N base k e
  | s => s

mutual
def passStmt (k : Nat) : C.stmt → List C.stmt
  | .mk .Sskip _ => []
  | .mk (.Sdo e) _ => [passDo N base k e]
  | .mk (.Sdecl d) _ => passDecl N base k d
  | .mk (.Sreturn (some e)) _ => [here (.Sreturn (some (pass N base k e)))]
  | .mk (.Slabeled l s) _ => here (.Slabeled l (here .Sskip)) :: passStmt k s
  | .mk (.Sseq a b) _ => passStmt (k + (stmtTemps N b).length) a ++ passStmt k b
  | .mk (.Sif e a b) _ =>
      let kb := k + (stmtTemps N b).length
      [here (.Sif (pass N base (kb + (stmtTemps N a).length) e) (asBlock (passStmt kb a))
        (asBlock (passStmt k b)))]
  | .mk (.Swhile e b) _ =>
      [here (.Swhile (pass N base (k + (stmtTemps N b).length) e) (asBlock (passStmt k b)))]
  | .mk (.Sdowhile b e) _ =>
      [here (.Sdowhile (asBlock (passStmt (k + (temps N e).length) b)) (pass N base k e))]
  | .mk (.Sfor i e j b) _ =>
      let kb := k + (stmtTemps N b).length
      let kj := kb + (stmtTemps N j).length
      [here (.Sfor (passAction N base (kj + (temps N e).length) i) (pass N base kj e)
        (passAction N base kb j) (asBlock (passStmt k b)))]
  | .mk (.Sswitch e b) _ =>
      [here (.Sswitch (pass N base (k + (stmtTemps N b).length) e) (asBlock (passStmt k b)))]
  | .mk (.Sblock ss) _ => passStmts k ss
  | .mk d _ => [here d]

def passStmts (k : Nat) : List C.stmt → List C.stmt
  | [] => []
  | s :: ss => passStmt (k + (listTemps N ss).length) s ++ passStmts k ss
end

/-! ## Units -/

def sites (k : Nat) : List C.typ → List C.decl
  | [] => []
  | t :: ts => .mk .Storage_auto (site base k) t none :: sites (k + 1) ts

/-- As `Objects.lower`. -/
def lower (f : C.fundef) : C.fundef :=
  { f with
    fd_locals := f.fd_locals ++ (nested f.fd_body).map declared ++ sites base 0 (stmtTemps N f.fd_body)
    fd_body := asBlock (passStmt N base 0 f.fd_body) }

def lowerProgram (p : C.program) : C.program := p.map fun g => match g.gdesc with
  | .Gfundef f => { g with gdesc := .Gfundef (lower N base f) }
  | _ => g

/-- The objects of the function are below `base`, and those for the results
    have a size. -/
def placed (f : C.fundef) : Bool :=
  (frame f ++ nested f.fd_body).all (fun p => decide (p.1.stamp < base)) &&
    (stmtTemps N f.fd_body).all fun t => (N.type t).isSome

def lowerObject : Object → Object
  | .function f => .function (lower N base f)
  | o => o

/-- The stamps in the declarations of a unit. -/
def declarations (p : C.program) : List Nat := p.filterMap fun g => match g.gdesc with
  | .Gdecl d => some d.id.stamp
  | _ => none

mutual
/-- The same type, letter by letter. -/
def equal : C.typ → C.typ → Bool
  | .TVoid a, .TVoid b => a == b
  | .TInt k a, .TInt l b => k == l && a == b
  | .TFloat k a, .TFloat l b => k == l && a == b
  | .TPtr t a, .TPtr u b => equal t u && a == b
  | .TArray t n a, .TArray u m b => equal t u && n == m && a == b
  | .TFun r none v a, .TFun s none w b => equal r s && v == w && a == b
  | .TFun r (some ps) v a, .TFun s (some qs) w b => equal r s && equalParams ps qs && v == w && a == b
  | .TNamed i a, .TNamed j b | .TStruct i a, .TStruct j b | .TUnion i a, .TUnion j b
  | .TEnum i a, .TEnum j b => i == j && a == b
  | _, _ => false

def equalParams : List (C.ident × C.typ) → List (C.ident × C.typ) → Bool
  | [], [] => true
  | (i, t) :: ps, (j, u) :: qs => i == j && equal t u && equalParams ps qs
  | _, _ => false
end

mutual
theorem equal_eq : ∀ {t u : C.typ}, equal t u → t = u
  | .TVoid a, u, h | .TInt k a, u, h | .TFloat k a, u, h | .TNamed i a, u, h | .TStruct i a, u, h
  | .TUnion i a, u, h | .TEnum i a, u, h => by cases u <;> simp_all [equal]
  | .TPtr t a, u, h => by
      cases u <;> simp only [equal, Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true] at h
      rw [equal_eq h.1, h.2]
  | .TArray t n a, u, h => by
      cases u <;> simp only [equal, Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true] at h
      rw [equal_eq h.1.1, h.1.2, h.2]
  | .TFun r none v a, u, h => by
      rcases u with _ | _ | _ | _ | _ | ⟨s, _ | qs, w, b⟩ | _ | _ | _ | _ <;>
        simp only [equal, Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true] at h
      rw [equal_eq h.1.1, h.1.2, h.2]
  | .TFun r (some ps) v a, u, h => by
      rcases u with _ | _ | _ | _ | _ | ⟨s, _ | qs, w, b⟩ | _ | _ | _ | _ <;>
        simp only [equal, Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true] at h
      rw [equal_eq h.1.1.1, equalParams_eq h.1.1.2, h.1.2, h.2]

theorem equalParams_eq : ∀ {ps qs : List (C.ident × C.typ)}, equalParams ps qs → ps = qs
  | [], [], _ => rfl
  | [], _ :: _, h | _ :: _, [], h => by simp [equalParams] at h
  | (i, t) :: ps, (j, u) :: qs, h => by
      simp only [equalParams, Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1.1, equal_eq h.1.2, equalParams_eq h.2]
end

def equalUses : List (Option (C.ident × C.typ)) → List (Option (C.ident × C.typ)) → Bool
  | [], [] => true
  | none :: us, none :: vs => equalUses us vs
  | some (i, t) :: us, some (j, u) :: vs => i == j && equal t u && equalUses us vs
  | _, _ => false

theorem equalUses_eq : ∀ {us vs : List (Option (C.ident × C.typ))}, equalUses us vs → us = vs
  | [], [], _ => rfl
  | none :: us, none :: vs, h => by rw [equalUses_eq (us := us) (vs := vs) h]
  | some (i, t) :: us, some (j, u) :: vs, h => by
      simp only [equalUses, Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1.1, equal_eq h.1.2, equalUses_eq h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [equalUses] at h
  | none :: _, some _ :: _, h | some _ :: _, none :: _, h => by simp [equalUses] at h

/-- The mentions of builtin functions without a declaration, as in `builtins`. -/
def builtinUses (used : List (C.ident × C.typ)) (seen : List Nat) : List (Option (C.ident × C.typ)) :=
  builtinNames.map fun x => used.find? fun (id, _) => id.name == x && !seen.contains id.stamp

/-- The normal form has the same names, literals and external functions, and
    the new objects have stamps and sizes. `os` are the definitions of `p`. -/
def fits (p : C.program) (os : List Object) : Bool :=
  let all := os ++ externals p os
  let used := os.flatMap Object.mentions
  let used' := (os.map (lowerObject N base)).flatMap Object.mentions
  all.all (fun o => decide (o.stamp < base)) && (functions p).all (placed N base) &&
    ((all.map (lowerObject N base)).flatMap objectLiterals).eraseDups ==
      (all.flatMap objectLiterals).eraseDups &&
    ((declarations p).all fun i =>
      (used'.map (·.1.stamp)).contains i == (used.map (·.1.stamp)).contains i) &&
    let seen := (os ++ imported (used.map (·.1.stamp)) (os.map Object.stamp) p).map Object.stamp
    equalUses (builtinUses used' seen) (builtinUses used seen)

/-- The unit from Elab in normal form. -/
def normal (p : C.program) (N₀ : Names := {}) : Option C.program := do
  let q := hide (← names p N₀) p
  let N ← names q N₀
  guard (fits N (top q) q (← objects q))
  return lowerProgram N (top q) q

/-- The driver's output is this normal form, up to the differences that
    `Objects.validate` allows. -/
def validate (p q : C.program) (N₀ : Names := {}) : Bool :=
  match normal p N₀ with
  | some r => Objects.validate r q N₀
  | none => false

end LCC.Cparser.CSemantics.Objects.Temp
