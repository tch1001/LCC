/-
  A typed relation between Cabs and the actual pre-Unblock Elab tree.
  It checks all branches and bodies, even when they do not execute.
-/
import LCC.Cparser.ElabLoopSemantics

namespace LCC.Cparser.ElabProof.Loops

/-- The initializer and increment of a for statement are either empty
    or expression statements with a checked pure expression or write. -/
inductive Action (Γ : Scope) : Option expression → C.stmt → Prop where
  | skip {k} : Action Γ none (.mk .Sskip k)
  | pure {e t k} : IntExpr Γ e t → Action Γ (some e) (.mk (.Sdo t) k)
  | update {e t k} : Update Γ e t → Action Γ (some e) (.mk (.Sdo t) k)

inductive Test (Γ : Scope) : Option expression → C.exp → Prop where
  | always : Test Γ none (.mk (.EConst (.CInt 1 .IInt "")) intTy)
  | expr {e t} : IntExpr Γ e t → Test Γ (some e) t

/- The first index is true inside a loop. It permits break and continue.
   Since typed declarations require fresh stamps, an iterated body may
   only read or update existing bindings. A for declaration is introduced
   once, in its surrounding scope. -/
mutual
  inductive TypedStmt : Bool → Context → statement → C.stmt → Context → Prop where
    | skip {l k} : TypedStmt j Γ (.NOP l) (.mk .Sskip k) Γ
    | ret {e t l k} : IntExpr Γ.ids e t →
        TypedStmt j Γ (.RETURN (some e) l) (.mk (.Sreturn (some t)) k) Γ
    | computation {e t l} : Action Γ.ids (some e) t →
        TypedStmt j Γ (.COMPUTATION e l) t Γ
    | decl {x i init init' l k m} : x = i.name → Γ.next ≤ i.stamp →
        TypedInit (i :: Γ.ids) init init' →
        TypedStmt false Γ
          (.DEFINITION (.DECDEF ([.SpecType .Tint], [.Init_name (.Name x .JUSTBASE [] m) init]) l))
          (.mk (.Sdecl (.mk .Storage_auto i intTy init')) k) (Γ.push i)
    | breakLoop {l k} : TypedStmt true Γ (.BREAK l) (.mk .Sbreak k) Γ
    | cont {l k} : TypedStmt true Γ (.CONTINUE l) (.mk .Scontinue k) Γ
    | ite {Δ Ξ c c' a a' b b' l k} : IntExpr Γ.ids c c' →
        TypedStmt j Γ a a' Δ → Extends Γ Δ →
        TypedStmt j Δ (b.getD (.NOP l)) b' Ξ → Extends Δ Ξ →
        TypedStmt j Γ (.If c a b l) (.mk (.Sif c' a' b') k) Ξ
    | block {ss ts l k Δ} : TypedBlock j Γ (expandDecls ss) ts Δ → BlockScope Γ Δ →
        TypedStmt j Γ (.BLOCK ss l) (.mk (.Sblock ts) k) (Γ.close Δ)
    | whileLoop {c c' b b' l k} : IntExpr Γ.ids c c' → TypedStmt true Γ b b' Γ →
        TypedStmt j Γ (.WHILE c b l) (.mk (.Swhile c' b') k) Γ
    | doLoop {c c' b b' l k} : IntExpr Γ.ids c c' → TypedStmt true Γ b b' Γ →
        TypedStmt j Γ (.DOWHILE c b l) (.mk (.Sdowhile b' c') k) Γ
    | forLoop {i c step b i' c' step' b' l k} : Action Γ.ids i i' → Test Γ.ids c c' →
        Action Γ.ids step step' → TypedStmt true Γ b b' Γ →
        TypedStmt j Γ (.FOR (i.map for_clause.FC_EXP) c step b l)
          (.mk (.Sfor i' c' step' b') k) Γ
    | forDecl {d c step b l k ts Δ} :
        TypedBlock false Γ (expandDecls (forBlock d c step b l)) ts Δ → BlockScope Γ Δ →
        TypedStmt false Γ (.FOR (some (.FC_DECL d)) c step b l)
          (.mk (.Sblock ts) k) (Γ.close Δ)

  inductive TypedBlock : Bool → Context → List statement → List C.stmt → Context → Prop where
    | nil : TypedBlock j Γ [] [] Γ
    | cons {s t ss ts Δ Ξ} : TypedStmt j Γ s t Δ → TypedBlock j Δ ss ts Ξ →
        TypedBlock j Γ (s :: ss) (t :: ts) Ξ
end

def checkAction (Γ : Scope) (a : Option expression) (s : C.stmt) : Checked (Action Γ a s) :=
  match a, s with
  | none, .mk .Sskip _ => some ⟨.skip⟩
  | some e, .mk (.Sdo t) _ =>
      match checkUpdate Γ e t with
      | some h => some ⟨.update h.down⟩
      | none => checkExpr Γ e t >>= fun h => some ⟨.pure h.down⟩
  | _, _ => none

def checkTest (Γ : Scope) (a : Option expression) (t : C.exp) : Checked (Test Γ a t) :=
  match a, t with
  | none, .mk (.EConst (.CInt 1 .IInt "")) (.TInt .IInt []) => some ⟨.always⟩
  | some e, t => checkExpr Γ e t >>= fun h => some ⟨.expr h.down⟩
  | _, _ => none

mutual
  def checkStmt (j : Bool) (Γ : Context) (s : statement) (t : C.stmt) :
      Option {Δ : Context // TypedStmt j Γ s t Δ} :=
    match j, s, t with
    | _, .NOP _, .mk .Sskip _ => some ⟨Γ, .skip⟩
    | _, .RETURN (some e) _, .mk (.Sreturn (some t)) _ =>
        checkExpr Γ.ids e t >>= fun h => some ⟨Γ, .ret h.down⟩
    | _, .COMPUTATION e _, t =>
        checkAction Γ.ids (some e) t >>= fun h => some ⟨Γ, .computation h.down⟩
    | false, .DEFINITION (.DECDEF ([.SpecType .Tint],
        [.Init_name (.Name x .JUSTBASE [] _) init]) _),
        .mk (.Sdecl (.mk .Storage_auto i (.TInt .IInt []) init')) _ =>
        verify (P := x = i.name) >>= fun same =>
        verify (P := Γ.next ≤ i.stamp) >>= fun fresh =>
        checkInit (i :: Γ.ids) init init' >>= fun h =>
        some ⟨Γ.push i, .decl same.down fresh.down h.down⟩
    | true, .BREAK _, .mk .Sbreak _ => some ⟨Γ, .breakLoop⟩
    | true, .CONTINUE _, .mk .Scontinue _ => some ⟨Γ, .cont⟩
    | j, .If e a b l, .mk (.Sif e' a' b') _ =>
        checkExpr Γ.ids e e' >>= fun h =>
        checkStmt j Γ a a' >>= fun ha =>
        verify (P := Extends Γ ha.val) >>= fun ea =>
        checkStmt j ha.val (b.getD (.NOP l)) b' >>= fun hb =>
        verify (P := Extends ha.val hb.val) >>= fun eb =>
        some ⟨hb.val, .ite h.down ha.property ea.down hb.property eb.down⟩
    | j, .BLOCK ss _, .mk (.Sblock ts) _ =>
        checkBlock j Γ (expandDecls ss) ts >>= fun hs =>
        verify (P := BlockScope Γ hs.val) >>= fun valid =>
        some ⟨Γ.close hs.val, .block hs.property valid.down⟩
    | _, .WHILE c b _, .mk (.Swhile c' b') _ =>
        checkExpr Γ.ids c c' >>= fun hc =>
        checkStmt true Γ b b' >>= fun hb =>
        verify (P := hb.val = Γ) >>= fun same =>
        some ⟨Γ, .whileLoop hc.down (Eq.mp (congrArg (TypedStmt true Γ b b') same.down) hb.property)⟩
    | _, .DOWHILE c b _, .mk (.Sdowhile b' c') _ =>
        checkExpr Γ.ids c c' >>= fun hc =>
        checkStmt true Γ b b' >>= fun hb =>
        verify (P := hb.val = Γ) >>= fun same =>
        some ⟨Γ, .doLoop hc.down (Eq.mp (congrArg (TypedStmt true Γ b b') same.down) hb.property)⟩
    | _, .FOR none c step b _, .mk (.Sfor i' c' step' b') _ =>
        checkAction Γ.ids none i' >>= fun hi =>
        checkTest Γ.ids c c' >>= fun hc =>
        checkAction Γ.ids step step' >>= fun hj =>
        checkStmt true Γ b b' >>= fun hb =>
        verify (P := hb.val = Γ) >>= fun same =>
        some ⟨Γ, .forLoop (i := none) hi.down hc.down hj.down (Eq.mp (congrArg (TypedStmt true Γ b b') same.down) hb.property)⟩
    | _, .FOR (some (.FC_EXP i)) c step b _, .mk (.Sfor i' c' step' b') _ =>
        checkAction Γ.ids (some i) i' >>= fun hi =>
        checkTest Γ.ids c c' >>= fun hc =>
        checkAction Γ.ids step step' >>= fun hj =>
        checkStmt true Γ b b' >>= fun hb =>
        verify (P := hb.val = Γ) >>= fun same =>
        some ⟨Γ, .forLoop (i := some i) hi.down hc.down hj.down (Eq.mp (congrArg (TypedStmt true Γ b b') same.down) hb.property)⟩
    | false, .FOR (some (.FC_DECL d)) c step b l, .mk (.Sblock ts) _ =>
        checkBlock false Γ (expandDecls (forBlock d c step b l)) ts >>= fun hs =>
        verify (P := BlockScope Γ hs.val) >>= fun valid =>
        some ⟨Γ.close hs.val, .forDecl hs.property valid.down⟩
    | _, _, _ => none
  termination_by sizeOf t
  decreasing_by all_goals simp_wf; omega

  def checkBlock (j : Bool) (Γ : Context) (ss : List statement) (ts : List C.stmt) :
      Option {Δ : Context // TypedBlock j Γ ss ts Δ} :=
    match ss, ts with
    | [], [] => some ⟨Γ, .nil⟩
    | s :: ss, t :: ts =>
        checkStmt j Γ s t >>= fun h =>
        checkBlock j h.val ss ts >>= fun hs =>
        some ⟨hs.val, .cons h.property hs.property⟩
    | _, _ => none
  termination_by sizeOf ts
  decreasing_by all_goals simp_wf; omega
end

inductive TypedProgram (src : List definition) (p : C.program) : Prop where
  | main {ss ts Γ} : sourceBody src = some ss → targetBody p = some ts →
      TypedBlock false .empty (expandDecls ss) ts Γ → BlockScope .empty Γ → TypedProgram src p

def checkProgram (src : List definition) (p : C.program) : Checked (TypedProgram src p) :=
  match hs : sourceBody src, ht : targetBody p with
  | some ss, some ts =>
      checkBlock false .empty (expandDecls ss) ts >>= fun h =>
      verify (P := BlockScope .empty h.val) >>= fun valid =>
      some ⟨.main hs ht h.property valid.down⟩
  | _, _ => none

def validate (src : List definition) (p : C.program) : Bool :=
  (checkProgram src p).isSome

theorem validate_typed {src p} (ok : validate src p = true) : TypedProgram src p :=
  checked_sound (c := checkProgram src p) ok

end LCC.Cparser.ElabProof.Loops
