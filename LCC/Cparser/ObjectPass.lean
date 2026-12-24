/-
  The normal form of a unit from Elab in the semantics of ObjectRun. Each
  call with a structure result gets a local object, whose address is the
  first argument. Each compound literal gets a local object too, and the
  assignments to it go to the start of the full expression (ObjectHoist).

  The driver goes through the function backwards. The objects of literals are
  among those of the blocks, the ones for results come after all others. The
  check compares the normal form with the output of the driver.
-/
import LCC.Cparser.ObjectHide
import LCC.Cparser.ObjectTransform
import LCC.Cparser.ObjectHoist
import LCC.Cparser.ObjectReading
import LCC.Cparser.ObjectScatter

namespace LCC.Cparser.CSemantics.Objects.Temp
open Scalars (here asBlock)

variable (N : Names)

/-- A call with a structure result. -/
def isResult : C.exp → Bool
  | .mk (.ECall f _) _ => ((N.type f.etyp).bind result).isSome
  | _ => false

/-! ## The new objects -/

/-- A type without a size, for an object that this pass does not make. -/
def unsized : C.typ := .TFun (.TVoid []) none false []

/-- The name of a new object in the assignments to it, before it has a stamp. -/
def isOrigin (id : C.ident) : Bool := id.stamp == origin.stamp

/-- An expression about the new object only. -/
def parts : C.exp → Bool
  | .mk (.EVar id) _ => isOrigin id
  | .mk (.EConst (.CInt ..)) _ | .mk (.EConst (.CFloat ..)) _ | .mk (.EConst (.CEnum ..)) _ => true
  | .mk (.EUnop _ e) _ | .mk (.ECast _ e) _ => parts e
  | .mk (.EBinop _ a b _) _ => parts a && parts b
  | _ => false

/-- The same about the object `σ`. -/
def into (σ : C.ident) : C.exp → C.exp
  | .mk (.EVar _) t => .mk (.EVar σ) t
  | .mk (.EUnop op e) t => .mk (.EUnop op (into σ e)) t
  | .mk (.ECast u e) t => .mk (.ECast u (into σ e)) t
  | .mk (.EBinop op a b u) t => .mk (.EBinop op (into σ a) (into σ b) u) t
  | e => e

/-- An assignment of `scatter` with another place. -/
def redirect (g : C.exp → C.exp) : C.exp → C.exp
  | .mk (.EBinop op p e u) t => .mk (.EBinop op (g p) e u) t
  | e => e

/-- A literal in the initializer of a literal: the driver makes no object for it. -/
def inner (path e : C.exp) : Option (List C.exp) := scatter N origin.stamp (gets path e)

/-- The elements from `j` on become zero. -/
def zeros (path : C.exp) (t : C.typ) (n j : Nat) : List C.exp :=
  match (List.range (n - j)).mapM fun i => N.zero t (index path (j + i) t) with
  | some zs => zs.flatten
  | none => []

mutual
/-- The types of the new objects. -/
def temps : C.exp → List C.typ
  | .mk (.EUnop _ e) _ | .mk (.ECast _ e) _ => temps e
  | .mk (.EBinop _ a b _) _ => temps b ++ temps a
  | .mk (.EConditional c a b) _ => temps b ++ (temps a ++ temps c)
  | .mk (.ECall f as) t =>
      temps f ++ (tempsList as ++ if isResult N (.mk (.ECall f as) t) then [t] else [])
  | .mk (.ECompound t i) _ => initTemps (.mk (.EVar origin) t) i ++ [t]
  | _ => []

def tempsList : List C.exp → List C.typ
  | [] => []
  | e :: es => tempsList es ++ temps e

def initTemps (path : C.exp) : C.init → List C.typ
  | .Init_single e => if (inner N path e).isSome then [] else temps e
  | .Init_array is =>
      match N.unroll path.etyp with
      | .TArray t (some n) _ => elementsTemps path t n.toNat 0 is
      | _ => []
  | .Init_struct _ fs => fieldsTemps path fs
  | .Init_union _ f i => initTemps (dot path f) i

def elementsTemps (path : C.exp) (t : C.typ) (n j : Nat) : List C.init → List C.typ
  | [] => if (zeros N path t n j).all parts then [] else [unsized]
  | i :: is => elementsTemps path t n (j + 1) is ++ initTemps (index path j t) i

def fieldsTemps (path : C.exp) : List (C.field × C.init) → List C.typ
  | [] => []
  | (f, i) :: fs => fieldsTemps path fs ++ initTemps (dot path f) i
end

/-- The steps of an initializer of `x`. The driver initializes `x` directly
    from a literal, without an object for it. -/
def stepsTemps (x : Nat) : List C.exp → List C.typ
  | [] => []
  | e :: es => stepsTemps x es ++ if (scatter N x e).isSome then [] else temps N e

mutual
def stmtTemps : C.stmt → List C.typ
  | .mk (.Sdo e) _ | .mk (.Sreturn (some e)) _ => temps N e
  | .mk (.Sdecl (.mk _ id t (some i))) _ =>
      match steps N true (.mk (.EVar id) t) i with
      | some es => stepsTemps N id.stamp es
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

/-- A call with the address of the object for its result. -/
def withResult (k : Nat) (t : C.typ) (f : C.exp) (as : List C.exp) : C.exp :=
  .mk (.ECall f (.mk (.EUnop .Oaddrof (.mk (.EVar (site base k)) t)) (.TPtr t []) :: as)) (.TVoid [])

/-- The last operand of the commas is a call with a structure result. -/
def ends : C.exp → Bool
  | .mk (.EBinop .Ocomma _ b _) _ => ends b
  | e => isResult N e

/-- Without the value of the result. -/
def effect : C.exp → C.exp → C.exp
  | .mk (.EBinop .Ocomma _ b _) _, e' =>
      if ends N b then
        match e' with
        | .mk (.EBinop .Ocomma a' b' _) _ =>
            .mk (.EBinop .Ocomma a' (effect b b') (.TVoid [])) (.TVoid [])
        | e' => e'
      else e'
  | e, e' =>
      if isResult N e then
        match e' with
        | .mk (.EBinop .Ocomma c _ _) _ => c
        | e' => e'
      else e'

/-- An expression that `effect` does not change. -/
theorem effect_same {N : Names} {e : C.exp} (h : ends N e = false) (e' : C.exp) : effect N e e' = e' := by
  unfold effect
  split
  · simp only [ends] at h; simp only [h, Bool.false_eq_true, if_false]
  · rename_i hn
    have : isResult N e = false := by
      unfold ends at h
      split at h
      · exact absurd rfl (hn _ _ _ _)
      · exact h
    simp only [this, Bool.false_eq_true, if_false]

theorem effect_result {N : Names} {e : C.exp} (h : isResult N e) (c x : C.exp) (u t : C.typ) :
    effect N e (.mk (.EBinop .Ocomma c x u) t) = c := by
  unfold effect
  split
  · cases h
  · simp only [h, if_true]

/-- The stamp of the first new object. If `late` holds, the pass uses that calls
    are local: they change memory only where their log says so. -/
structure Plan where
  base : Nat
  late : Bool := false

instance : Coe Plan Nat := ⟨Plan.base⟩

/-- The place that `hide` makes for the result of a function. The driver puts
    a returned call into the assignment to it. -/
def returned : C.exp → Bool
  | .mk (.EUnop .Oderef (.mk (.EVar r) _)) _ => r.name == "_res"
  | _ => false

/-- A place that the driver finds after a call on the right. -/
def computed (a : C.exp) : Bool := reading a && !returned a

theorem computed.reads {a : C.exp} (h : computed a) : reading a := (Bool.and_eq_true_iff.mp h).1

/-- An assignment from a call reads the object after the call. The place is
    also found after the call, as the driver does it. -/
def assignment (late : Bool) (a b a' b' : C.exp) (u t : C.typ) : C.exp :=
  match isResult N b && (fixed a || (late && computed a)), b' with
  | true, .mk (.EBinop .Ocomma c x _) _ => .mk (.EBinop .Ocomma c (.mk (.EBinop .Oassign a' x u) t) t) t
  | _, b' => .mk (.EBinop .Oassign a' b' u) t

mutual
/-- There is a compound literal in the expression. -/
def withLiteral : C.exp → Bool
  | .mk (.EUnop _ e) _ | .mk (.ECast _ e) _ => withLiteral e
  | .mk (.EBinop _ a b _) _ => withLiteral a || withLiteral b
  | .mk (.EConditional c a b) _ => withLiteral c || (withLiteral a || withLiteral b)
  | .mk (.ECall f as) _ => withLiteral f || withLiterals as
  | .mk (.ECompound _ _) _ => true
  | _ => false

def withLiterals : List C.exp → Bool
  | [] => false
  | e :: es => withLiteral e || withLiterals es
end

/-- An assignment of an initializer. If the driver puts other assignments
    before the call, it does not see that the value is a call. -/
def setting (late : Bool) (a b a' b' : C.exp) (u t : C.typ) : C.exp :=
  if withLiteral b then .mk (.EBinop .Oassign a' b' u) t else assignment N late a b a' b' u t

/-- The address of the object `σ` after the assignments to it. -/
def chain (σ : C.ident) (t : C.typ) : List C.exp → C.exp
  | [] => .mk (.EUnop .Oaddrof (.mk (.EVar σ) t)) (.TPtr t [])
  | e :: es => .mk (.EBinop .Ocomma e (chain σ t es) tag) (.TPtr t [])

variable (base : Plan)

mutual
/-- `k` objects are in use after the expression. -/
def pass (k : Nat) : C.exp → C.exp
  | .mk (.EUnop op e) t => .mk (.EUnop op (pass k e)) t
  | .mk (.ECast u e) t => .mk (.ECast u (pass k e)) t
  | .mk (.EBinop op a b u) t =>
      let a' := pass (k + (temps N b).length) a
      let b' := pass k b
      match op with
      | .Oassign => assignment N base.late a b a' b' u t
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
  | .mk (.ECompound u i) t =>
      let σ := site base (k + (initTemps N (.mk (.EVar origin) u) i).length)
      .mk (.EUnop .Oderef (chain σ u (passInit k σ (.mk (.EVar origin) u) i))) t
  | .mk (.EConst c) t => .mk (.EConst c) t
  | .mk (.ESizeof u) t => .mk (.ESizeof u) t
  | .mk (.EAlignof u) t => .mk (.EAlignof u) t
  | .mk (.EVar id) t => .mk (.EVar id) t

def passList (k : Nat) : List C.exp → List C.exp
  | [] => []
  | e :: es => pass (k + (tempsList N es).length) e :: passList k es

/-- The assignments of an initializer to the object `σ`. -/
def passInit (k : Nat) (σ : C.ident) (path : C.exp) : C.init → List C.exp
  | .Init_single e => match inner N path e with
      | some es => es.map (redirect (into σ))
      | none => [setting N base.late path e (into σ path) (pass k e) path.etyp path.etyp]
  | .Init_array is =>
      match N.unroll path.etyp with
      | .TArray t (some n) _ => passElements k σ path t n.toNat 0 is
      | _ => []
  | .Init_struct _ fs => passFields k σ path fs
  | .Init_union _ f i => passInit k σ (dot path f) i

def passElements (k : Nat) (σ : C.ident) (path : C.exp) (t : C.typ) (n j : Nat) : List C.init → List C.exp
  | [] => (zeros N path t n j).map (into σ)
  | i :: is => passInit (k + (elementsTemps N path t n (j + 1) is).length) σ (index path j t) i ++
      passElements k σ path t n (j + 1) is

def passFields (k : Nat) (σ : C.ident) (path : C.exp) : List (C.field × C.init) → List C.exp
  | [] => []
  | (f, i) :: fs => passInit (k + (fieldsTemps N path fs).length) σ (dot path f) i ++ passFields k σ path fs
end

/-! ## Full expressions -/

/-- An expression in the form of the driver. -/
def passFull (k : Nat) (e : C.exp) : C.exp := full N (pass N base k e)

/-- A step of an initializer. -/
def passStep (k : Nat) (e : C.exp) : C.exp :=
  match e with
  | .mk (.EBinop .Oassign a b u) t =>
      setting N base.late a b (pass N base (k + (temps N b).length) a) (pass N base k b) u t
  | e => effect N e (pass N base k e)

/-- An assignment of an initializer. The right side is an expression of its own. -/
def step (e : C.exp) : C.exp :=
  match e with
  | .mk (.EBinop .Oassign _ _ _) _ => edge N e
  | _ => full N e

/-! ## Statements -/

/-- A full expression whose value is not used. -/
def passDo (k : Nat) (e : C.exp) : C.stmt := here (.Sdo (full N (effect N e (pass N base k e))))

def passDos (x k : Nat) : List C.exp → List C.stmt
  | [] => []
  | e :: es => (match scatter N x e with
      | some es' => es'.map fun e => here (.Sdo (step N e))
      | none => [here (.Sdo (step N (passStep N base (k + (stepsTemps N x es).length) e)))]) ++ passDos x k es

def passDecl (k : Nat) : C.decl → List C.stmt
  | .mk s id ty i =>
    if automatic s then
      match i with
      | none => []
      | some i =>
        match steps N true (.mk (.EVar id) ty) i with
        | some es => passDos N base id.stamp k es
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
  | .mk (.Sreturn (some e)) _ => [here (.Sreturn (some (passFull N base k e)))]
  | .mk (.Slabeled l s) _ => here (.Slabeled l (here .Sskip)) :: passStmt k s
  | .mk (.Sseq a b) _ => passStmt (k + (stmtTemps N b).length) a ++ passStmt k b
  | .mk (.Sif e a b) _ =>
      let kb := k + (stmtTemps N b).length
      [here (.Sif (passFull N base (kb + (stmtTemps N a).length) e) (asBlock (passStmt kb a))
        (asBlock (passStmt k b)))]
  | .mk (.Swhile e b) _ =>
      [here (.Swhile (passFull N base (k + (stmtTemps N b).length) e) (asBlock (passStmt k b)))]
  | .mk (.Sdowhile b e) _ =>
      [here (.Sdowhile (asBlock (passStmt (k + (temps N e).length) b)) (passFull N base k e))]
  | .mk (.Sfor i e j b) _ =>
      let kb := k + (stmtTemps N b).length
      let kj := kb + (stmtTemps N j).length
      [here (.Sfor (passAction N base (kj + (temps N e).length) i) (passFull N base kj e)
        (passAction N base kb j) (asBlock (passStmt k b)))]
  | .mk (.Sswitch e b) _ =>
      [here (.Sswitch (passFull N base (k + (stmtTemps N b).length) e) (asBlock (passStmt k b)))]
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

mutual
/-- The objects of literals in the order of the driver. -/
def literalSites (k : Nat) : C.exp → List C.decl
  | .mk (.EUnop _ e) _ | .mk (.ECast _ e) _ => literalSites k e
  | .mk (.EBinop _ a b _) _ => literalSites k b ++ literalSites (k + (temps N b).length) a
  | .mk (.EConditional c a b) _ =>
      literalSites (k + (temps N b).length + (temps N a).length) c ++
        (literalSites (k + (temps N b).length) a ++ literalSites k b)
  | .mk (.ECall f as) _ => literalSites k f ++ listSites (k + (temps N f).length) as
  | .mk (.ECompound t i) _ =>
      .mk .Storage_auto (site base (k + (initTemps N (.mk (.EVar origin) t) i).length)) t none ::
        initSites k (.mk (.EVar origin) t) i
  | _ => []

def listSites (k : Nat) : List C.exp → List C.decl
  | [] => []
  | e :: es => listSites k es ++ literalSites (k + (tempsList N es).length) e

def initSites (k : Nat) (path : C.exp) : C.init → List C.decl
  | .Init_single e => if (inner N path e).isSome then [] else literalSites k e
  | .Init_array is =>
      match N.unroll path.etyp with
      | .TArray t (some n) _ => elementsSites k path t n.toNat 0 is
      | _ => []
  | .Init_struct _ fs => fieldsSites k path fs
  | .Init_union _ f i => initSites k (dot path f) i

def elementsSites (k : Nat) (path : C.exp) (t : C.typ) (n j : Nat) : List C.init → List C.decl
  | [] => []
  | i :: is => elementsSites k path t n (j + 1) is ++
      initSites (k + (elementsTemps N path t n (j + 1) is).length) (index path j t) i

def fieldsSites (k : Nat) (path : C.exp) : List (C.field × C.init) → List C.decl
  | [] => []
  | (f, i) :: fs => fieldsSites k path fs ++ initSites (k + (fieldsTemps N path fs).length) (dot path f) i
end

def stepsSites (x k : Nat) : List C.exp → List C.decl
  | [] => []
  | e :: es => stepsSites x k es ++
      if (scatter N x e).isSome then [] else literalSites N base (k + (stepsTemps N x es).length) e

mutual
/-- The objects of blocks and literals in the order of the driver. -/
def stmtSites (k : Nat) : C.stmt → List C.decl
  | .mk (.Sdo e) _ | .mk (.Sreturn (some e)) _ => literalSites N base k e
  | .mk (.Sdecl d) _ =>
      (match d with
        | .mk _ id t (some i) =>
            match steps N true (.mk (.EVar id) t) i with
            | some es => stepsSites N base id.stamp k es
            | none => []
        | _ => []) ++ [declared (d.id, d.ty)]
  | .mk (.Slabeled _ s) _ => stmtSites k s
  | .mk (.Sseq a b) _ => stmtSites (k + (stmtTemps N b).length) a ++ stmtSites k b
  | .mk (.Sif e a b) _ =>
      let kb := k + (stmtTemps N b).length
      literalSites N base (kb + (stmtTemps N a).length) e ++ (stmtSites kb a ++ stmtSites k b)
  | .mk (.Swhile e b) _ | .mk (.Sswitch e b) _ =>
      literalSites N base (k + (stmtTemps N b).length) e ++ stmtSites k b
  | .mk (.Sdowhile b e) _ => stmtSites (k + (temps N e).length) b ++ literalSites N base k e
  | .mk (.Sfor i e j b) _ =>
      let kb := k + (stmtTemps N b).length
      let kj := kb + (stmtTemps N j).length
      stmtSites (kj + (temps N e).length) i ++ (literalSites N base kj e ++
        (stmtSites kb j ++ stmtSites k b))
  | .mk (.Sblock ss) _ => listStmtSites k ss
  | _ => []

def listStmtSites (k : Nat) : List C.stmt → List C.decl
  | [] => []
  | s :: ss => stmtSites (k + (listTemps N ss).length) s ++ listStmtSites k ss
end

/-- As `Objects.lower`. -/
def lower (f : C.fundef) : C.fundef :=
  let ds := stmtSites N base 0 f.fd_body
  { f with
    fd_locals := f.fd_locals ++ ds ++ (sites base 0 (stmtTemps N f.fd_body)).filter
      fun d => !(ds.map (·.id.stamp)).contains d.id.stamp
    fd_body := asBlock (passStmt N base 0 f.fd_body) }

def lowerProgram (p : C.program) : C.program := p.map fun g => match g.gdesc with
  | .Gfundef f => { g with gdesc := .Gfundef (lower N base f) }
  | _ => g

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

/-- An object of the function itself. -/
def former (p : C.ident × C.typ) : Bool := decide (p.1.stamp < base)

/-- There is an object for each of the types. -/
def supplied (F : List (C.ident × C.typ)) (k : Nat) : List C.typ → Bool
  | [] => true
  | t :: ts =>
      (match F.find? fun p => p.1.stamp == base + k with
        | some p => (N.type t).isSome && N.type p.2 == N.type t
        | none => false) && supplied F (k + 1) ts

/-- The objects of the function itself are below `base` and in the same order.
    There is an object of the right size for each literal and result. -/
def placed (f : C.fundef) : Bool :=
  let F := frame (lower N base f)
  (frame f ++ nested f.fd_body).all (former base) &&
    equalParams (F.filter (former base)) (frame f ++ nested f.fd_body) &&
    (F.all fun p => (N.type p.2).isSome) && supplied N base F 0 (stmtTemps N f.fd_body)

def lowerObject : Object → Object
  | .function f => .function (lower N base f)
  | o => o

/-- The stamps in the declarations of a unit. -/
def declarations (p : C.program) : List Nat := p.filterMap fun g => match g.gdesc with
  | .Gdecl d => some d.id.stamp
  | _ => none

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
def normal (p : C.program) (N₀ : Names := {}) (late : Bool := false) : Option C.program := do
  let q := hide (← names p N₀) p
  let N ← names q N₀
  guard (fits N ⟨top q, late⟩ q (← objects q))
  return lowerProgram N ⟨top q, late⟩ q

/-- The driver's output is this normal form, up to the differences that
    `Objects.validate` allows. -/
def validate (p q : C.program) (N₀ : Names := {}) (late : Bool := false) : Bool :=
  match normal p N₀ late with
  | some r => Objects.validate r q N₀
  | none => false

end LCC.Cparser.CSemantics.Objects.Temp
