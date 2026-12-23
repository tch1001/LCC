/-
  The static fragment of ScalarSemantics. The check depends on syntax
  alone and also covers untaken branches and uncalled functions. It
  requires the type of every node to be the one that CompCert's Ctyping
  computes for the converted operands, so C2C, which recomputes types,
  gets the same. It makes no claim about definedness.
-/
import LCC.Cparser.ScalarSemantics
import LCC.Cfrontend.Ctyping

namespace LCC.Cparser.CSemantics.Scalars

/-- The variables in scope with their kinds. -/
abbrev Vars := List (C.ident × C.ikind)

/-- The callable functions with their results and parameters, latest first. -/
abbrev Sigs := List (C.ident × (C.ikind × List C.ikind))

def kind : C.typ → Option C.ikind
  | .TInt k [] => some k
  | _ => none

theorem ctype_eq (t : C.typ) : ctype t = (kind t).map kindType := by
  cases t with
  | TInt k a => cases a <;> rfl
  | _ => rfl

/-- The node has the converted type `t`. -/
def hasType (ty : C.typ) (t : Res Ctypes.type) : Bool :=
  match ctype ty, t with
  | some u, .ok t => u == t
  | _, _ => false

/-- The converted type of an operand, as an input of Ctyping. -/
def operand (ty : C.typ) : Res Ctypes.type :=
  match ctype ty with
  | some t => .ok t
  | none => .error []

def intType : Res Ctypes.type := .ok (.Tint .I32 .Signed Ctypes.noattr)

/-- Constants of the narrow kinds do not occur. -/
def constantKind : C.ikind → Bool
  | .IInt | .IUInt | .ILong | .IULong | .ILongLong | .IULongLong => true
  | _ => false

def isPlace (e : C.exp) : Bool := (place e).isSome

mutual
def expOk (Γ : Sigs) (ids : Vars) : C.exp → Bool
  | .mk (.EConst (.CInt _ k _)) ty => constantKind k && hasType ty (.ok (kindType k))
  | .mk (.EVar id) ty => (kind ty).any fun k => ids.contains (id, k)
  | .mk (.EUnop op e) ty =>
      expOk Γ ids e &&
      match unary op with
      | .value u => hasType ty (do Ctyping.type_unop u (← operand e.etyp))
      | .same => hasType ty (operand e.etyp)
      | .step _ _ => isPlace e && hasType ty (operand e.etyp)
      | .none => false
  | .mk (.EBinop op a b tyop) ty =>
      expOk Γ ids a && expOk Γ ids b &&
      match binary op with
      | .value o =>
          hasType ty (do Ctyping.type_binop o (← operand a.etyp) (← operand b.etyp))
      | .comma => hasType ty (operand b.etyp)
      | .both | .either => hasType ty intType
      | .assign => isPlace a && hasType ty (operand a.etyp)
      | .update o =>
          isPlace a && hasType ty (operand a.etyp) &&
            hasType tyop (do Ctyping.type_binop o (← operand a.etyp) (← operand b.etyp))
      | .none => false
  | .mk (.EConditional c t f) ty =>
      expOk Γ ids c && expOk Γ ids t && expOk Γ ids f &&
        hasType ty (do Ctyping.type_conditional (← operand t.etyp) (← operand f.etyp))
  | .mk (.ECast u e) ty => expOk Γ ids e && hasType ty (operand u)
  | .mk (.ECall (.mk (.EVar id) (.TFun r (some ps) false [])) args) ty =>
      argsOk Γ ids args && args.length == ps.length && hasType ty (operand r) &&
        match kind r, ps.mapM (fun p => kind p.2) with
        | some k, some ks => Γ.lookup id == some (k, ks)
        | _, _ => false
  | _ => false

def argsOk (Γ : Sigs) (ids : Vars) : List C.exp → Bool
  | [] => true
  | a :: as => expOk Γ ids a && argsOk Γ ids as
end

def declOk (Γ : Sigs) (ids : Vars) : C.decl → Bool
  | .mk .Storage_auto _ ty none => (kind ty).isSome
  | .mk .Storage_auto _ ty (some (.Init_single e)) => (kind ty).isSome && expOk Γ ids e
  | _ => false

def clauseOk (Γ : Sigs) (ids : Vars) : C.stmt → Bool
  | .mk .Sskip _ => true
  | .mk (.Sdo e) _ => expOk Γ ids e
  | _ => false

/-- A declaration brings its variable into scope. -/
def extend (ids : Vars) (d : C.decl) : Vars :=
  match kind d.ty with
  | some k => (d.id, k) :: ids
  | none => ids

mutual
/-- `ls` has the labels of the function. -/
def stmtOk (Γ : Sigs) (ls : List String) (ids : Vars) : C.stmt → Bool
  | .mk .Sskip _ | .mk .Sbreak _ | .mk .Scontinue _ => true
  | .mk (.Sdo e) _ | .mk (.Sreturn (some e)) _ => expOk Γ ids e
  | .mk (.Sgoto l) _ => ls.contains l
  | .mk (.Slabeled _ s) _ => stmtOk Γ ls ids s
  | .mk (.Sseq s t) _ => stmtOk Γ ls ids s && stmtOk Γ ls ids t
  | .mk (.Sif a s t) _ => expOk Γ ids a && stmtOk Γ ls ids s && stmtOk Γ ls ids t
  | .mk (.Swhile a b) _ | .mk (.Sdowhile b a) _ | .mk (.Sswitch a b) _ =>
      expOk Γ ids a && stmtOk Γ ls ids b
  | .mk (.Sfor i a j b) _ =>
      clauseOk Γ ids i && expOk Γ ids a && clauseOk Γ ids j && stmtOk Γ ls ids b
  | .mk (.Sblock ss) _ => blockOk Γ ls ids ss
  | _ => false

/-- A declaration is in scope in its own initializer and in the rest of
    its block. -/
def blockOk (Γ : Sigs) (ls : List String) (ids : Vars) : List C.stmt → Bool
  | [] => true
  | .mk (.Sdecl d) _ :: ss => declOk Γ (extend ids d) d && blockOk Γ ls (extend ids d) ss
  | s :: ss => stmtOk Γ ls ids s && blockOk Γ ls ids ss
end

mutual
/-- The goto labels of a statement. -/
def labels : C.stmt → List String
  | .mk (.Slabeled (.Slabel l) s) _ => l :: labels s
  | .mk (.Slabeled _ s) _ => labels s
  | .mk (.Sseq a b) _ | .mk (.Sif _ a b) _ => labels a ++ labels b
  | .mk (.Swhile _ b) _ | .mk (.Sdowhile b _) _ | .mk (.Sfor _ _ _ b) _
  | .mk (.Sswitch _ b) _ => labels b
  | .mk (.Sblock ss) _ => labelsList ss
  | _ => []

def labelsList : List C.stmt → List String
  | [] => []
  | s :: ss => labels s ++ labelsList ss
end

/-- The variables bound on entry with their types, the parameters first. -/
def frame (f : C.fundef) : List (C.ident × C.typ) :=
  f.fd_params ++ f.fd_locals.map fun d => (d.id, d.ty)

/-- A local declared by the function header has no initializer. -/
def slotOk (d : C.decl) : Bool := d.sto == .Storage_auto && d.init.isNone

def funOk (Γ : Sigs) (f : C.fundef) : Bool :=
  header f && f.fd_locals.all slotOk && (labels f.fd_body).Nodup &&
    decide ((frame f).map (·.1.name)).Nodup && decide ((frame f).map (·.1.stamp)).Nodup &&
    match (frame f).mapM fun p => (kind p.2).map (p.1, ·) with
    | some ids => stmtOk Γ (labels f.fd_body) ids f.fd_body
    | none => false

def signature (f : C.fundef) : Option (C.ikind × List C.ikind) := do
  return (← kind f.fd_ret, ← f.fd_params.mapM fun p => kind p.2)

def fresh (Γ : Sigs) (id : C.ident) : Bool :=
  Γ.all fun p => p.1.name != id.name && p.1.stamp != id.stamp

/-- A function may call itself and the functions defined before it. The
    declaration of a builtin added by Unblock is not callable. -/
def unitOk (Γ : Sigs) : C.program → Bool
  | [] => Γ.any fun p => p.1.name == "main" && p.2 == (.IInt, [])
  | ⟨.Gfundef f, _⟩ :: gs =>
      match signature f with
      | some s =>
          let Γ' := (f.fd_name, s) :: Γ
          fresh Γ f.fd_name && funOk Γ' f && unitOk Γ' gs
      | none => false
  | ⟨.Gdecl (.mk .Storage_extern id _ none), _⟩ :: gs =>
      fresh Γ id && id.name != "main" && unitOk Γ gs
  | _ => false

/-- The supported units, with functions defined before use and one main. -/
def shape (p : C.program) : Bool := unitOk [] p

end LCC.Cparser.CSemantics.Scalars
