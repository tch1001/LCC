/-
  Cabs source semantics and declarative typing for function bodies.
  This fragment has mutable locals, lexically scoped declarations,
  nested blocks, conditionals and structured switches. The expression
  evaluator fixes the order of evaluation only for pure expressions.
-/
import LCC.Cparser.ElabSwitch

namespace LCC.Cparser.ElabProof

def seq (o : Option Outcome) (k : SourceStore → Option Outcome) : Option Outcome :=
  match o with
  | none => none
  | some (.normal ρ) => k ρ
  | some (.returned v) => some (.returned v)

def evalName (ρ : SourceStore) : init_name → Option SourceStore
  | .Init_name (.Name x .JUSTBASE [] _) init => do
      let v ← match init with
        | .NO_INIT => some none
        | .SINGLE_INIT e => some <$> evalExpr (sourceEnv ((x, none) :: ρ)) e
        | _ => none
      return (x, v) :: ρ
  | _ => none

/-- Each initializer sees the preceding declarators of the same declaration. -/
def evalDecl (ρ : SourceStore) : definition → Option SourceStore
  | .DECDEF ([.SpecType .Tint], ns) _ => ns.foldlM evalName ρ
  | _ => none

/-- Discard exactly those bindings introduced by the block. Updates made
    to outer bindings before or after an inner declaration remain visible. -/
def exitScope (initial : SourceStore) : Option Outcome → Option Outcome
  | some (.normal ρ) => some (.normal (ρ.drop (ρ.length - initial.length)))
  | out => out

mutual
  def evalStmt (ρ : SourceStore) : statement → Option Outcome
    | .NOP _ => some (.normal ρ)
    | .COMPUTATION e _ => .normal <$> evalComputation ρ e
    | .DEFINITION d => .normal <$> evalDecl ρ d
    | .RETURN (some e) _ => .returned <$> evalExpr (sourceEnv ρ) e
    | .If c t f _ => do
        if (← evalExpr (sourceEnv ρ) c) == I32.zero then
          match f with
          | some s => evalStmt ρ s
          | none => some (.normal ρ)
        else evalStmt ρ t
    | .BLOCK ss _ => exitScope ρ (evalBlock ρ ss)
    | .SWITCH c b _ => evalSwitch ρ c b
    | _ => none
  termination_by s => sizeOf s
  decreasing_by all_goals simp_wf; omega

  def evalBlock (ρ : SourceStore) : List statement → Option Outcome
    | [] => some (.normal ρ)
    | s :: ss => seq (evalStmt ρ s) (fun σ => evalBlock σ ss)
  termination_by ss => sizeOf ss
  decreasing_by all_goals simp_wf; omega
end

def singletonDecl (l : loc) (n : init_name) : statement :=
  .DEFINITION (.DECDEF ([.SpecType .Tint], [n]) l)

/-- Elab emits one Sdecl per declarator. Reject empty groups by leaving
    them intact, since there is no typing rule for them. -/
def expandDecls : List statement → List statement
  | [] => []
  | .DEFINITION (.DECDEF ([.SpecType .Tint], n :: ns) l) :: ss =>
      (n :: ns).map (singletonDecl l) ++ expandDecls ss
  | s :: ss => s :: expandDecls ss

inductive TypedInit (Γ : Scope) : init_expression → Option C.init → Prop where
  | uninitialized : TypedInit Γ .NO_INIT none
  | single {e e'} : IntExpr Γ e e' → TypedInit Γ (.SINGLE_INIT e) (some (.Init_single e'))

mutual
  /-- The final index is the scope available to the next statement.
      Both branches and nested blocks must preserve the scope. -/
  inductive TypedStmt : Context → statement → C.stmt → Context → Prop where
    | skip {l k} : TypedStmt Γ (.NOP l) (.mk .Sskip k) Γ
    | ret {e e' l k} : IntExpr Γ.ids e e' →
        TypedStmt Γ (.RETURN (some e) l) (.mk (.Sreturn (some e')) k) Γ
    | pure {e e' l k} : IntExpr Γ.ids e e' →
        TypedStmt Γ (.COMPUTATION e l) (.mk (.Sdo e') k) Γ
    | update {e e' l k} : Update Γ.ids e e' →
        TypedStmt Γ (.COMPUTATION e l) (.mk (.Sdo e') k) Γ
    | decl {x i init init' l k m} : x = i.name → Γ.next ≤ i.stamp →
        TypedInit (i :: Γ.ids) init init' →
        TypedStmt Γ
          (.DEFINITION (.DECDEF ([.SpecType .Tint], [.Init_name (.Name x .JUSTBASE [] m) init]) l))
          (.mk (.Sdecl (.mk .Storage_auto i intTy init')) k) (Γ.push i)
    | ite {Δ Ξ e e' a a' b b' l k} : IntExpr Γ.ids e e' →
        TypedStmt Γ a a' Δ → Extends Γ Δ → TypedStmt Δ b b' Ξ → Extends Δ Ξ →
        TypedStmt Γ (.If e a (some b) l) (.mk (.Sif e' a' b') k) Ξ
    | ifOnly {Δ e e' a a' l k m} : IntExpr Γ.ids e e' → TypedStmt Γ a a' Δ → Extends Γ Δ →
        TypedStmt Γ (.If e a none l) (.mk (.Sif e' a' (.mk .Sskip m)) k) Δ
    | switch {e e' b b' l k} : IntExpr Γ.ids e e' → uniqueLabels b = true → TypedArm Γ.ids b b' →
        TypedStmt Γ (.SWITCH e b l) (.mk (.Sswitch e' b') k) Γ
    | block {ss ts l k Δ} : TypedBlock Γ (expandDecls ss) ts Δ → BlockScope Γ Δ →
        TypedStmt Γ (.BLOCK ss l) (.mk (.Sblock ts) k) (Γ.close Δ)

  inductive TypedBlock : Context → List statement → List C.stmt → Context → Prop where
    | nil : TypedBlock Γ [] [] Γ
    | cons {s t ss ts Δ Ξ} : TypedStmt Γ s t Δ → TypedBlock Δ ss ts Ξ →
        TypedBlock Γ (s :: ss) (t :: ts) Ξ
end

def checkInit (Γ : Scope) (s : init_expression) (t : Option C.init) : Checked (TypedInit Γ s t) :=
  match s, t with
  | .NO_INIT, none => some ⟨.uninitialized⟩
  | .SINGLE_INIT e, some (.Init_single e') =>
      checkExpr Γ e e' >>= fun h => some ⟨.single h.down⟩
  | _, _ => none

mutual
  def checkStmt (Γ : Context) (s : statement) (t : C.stmt) :
      Option {Δ : Context // TypedStmt Γ s t Δ} :=
    match s, t with
    | .NOP _, .mk .Sskip _ => some ⟨Γ, .skip⟩
    | .RETURN (some e) _, .mk (.Sreturn (some e')) _ =>
        checkExpr Γ.ids e e' >>= fun h => some ⟨Γ, .ret h.down⟩
    | .COMPUTATION e _, .mk (.Sdo e') _ =>
        match checkUpdate Γ.ids e e' with
        | some h => some ⟨Γ, .update h.down⟩
        | none => checkExpr Γ.ids e e' >>= fun h => some ⟨Γ, .pure h.down⟩
    | .DEFINITION (.DECDEF ([.SpecType .Tint], [.Init_name (.Name x .JUSTBASE [] _) init]) _),
        .mk (.Sdecl (.mk .Storage_auto i (.TInt .IInt []) init')) _ =>
        verify (P := x = i.name) >>= fun same =>
        verify (P := Γ.next ≤ i.stamp) >>= fun fresh =>
        checkInit (i :: Γ.ids) init init' >>= fun h =>
        some ⟨Γ.push i, .decl same.down fresh.down h.down⟩
    | .If e a (some b) _, .mk (.Sif e' a' b') _ =>
        checkExpr Γ.ids e e' >>= fun h =>
        checkStmt Γ a a' >>= fun ha =>
        verify (P := Extends Γ ha.val) >>= fun ea =>
        checkStmt ha.val b b' >>= fun hb =>
        verify (P := Extends ha.val hb.val) >>= fun eb =>
        some ⟨hb.val, .ite h.down ha.property ea.down hb.property eb.down⟩
    | .If e a none _, .mk (.Sif e' a' (.mk .Sskip _)) _ =>
        checkExpr Γ.ids e e' >>= fun h =>
        checkStmt Γ a a' >>= fun ha =>
        verify (P := Extends Γ ha.val) >>= fun ea =>
        some ⟨ha.val, .ifOnly h.down ha.property ea.down⟩
    | .SWITCH e b _, .mk (.Sswitch e' b') _ =>
        checkExpr Γ.ids e e' >>= fun he =>
        verify (P := uniqueLabels b = true) >>= fun labels =>
        checkArm Γ.ids b b' >>= fun hb =>
        some ⟨Γ, .switch he.down labels.down hb.down⟩
    | .BLOCK ss _, .mk (.Sblock ts) _ =>
        checkBlock Γ (expandDecls ss) ts >>= fun hs =>
        verify (P := BlockScope Γ hs.val) >>= fun valid =>
        some ⟨Γ.close hs.val, .block hs.property valid.down⟩
    | _, _ => none
  termination_by sizeOf t
  decreasing_by all_goals simp_wf; omega

  def checkBlock (Γ : Context) (ss : List statement) (ts : List C.stmt) :
      Option {Δ : Context // TypedBlock Γ ss ts Δ} :=
    match ss, ts with
    | [], [] => some ⟨Γ, .nil⟩
    | s :: ss, t :: ts =>
        checkStmt Γ s t >>= fun h =>
        checkBlock h.val ss ts >>= fun hs =>
        some ⟨hs.val, .cons h.property hs.property⟩
    | _, _ => none
  termination_by sizeOf ts
  decreasing_by all_goals simp_wf; omega
end

end LCC.Cparser.ElabProof
