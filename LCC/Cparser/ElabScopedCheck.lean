/-
  A separate validator for typed blocks with lexical lifetimes.
  Declarations extend the remainder of a block, including blocks in
  loop bodies. No statement may leak a binding into its siblings.
-/
import LCC.Cparser.ElabLoopCheck

namespace LCC.Cparser.ElabProof.Loops.Scoped

/-- Track names declared here separately from the active environment.
    The same spelling can shadow a variable from an outer block. -/
inductive Declaration (Γ : Context) (names : List String) :
    statement → C.stmt → C.ident → Prop where
  | localInt {x i init init' l k m} : x ∉ names → x = i.name → Γ.next ≤ i.stamp →
      TypedInit (i :: Γ.ids) init init' →
      Declaration Γ names
        (.DEFINITION (.DECDEF ([.SpecType .Tint], [.Init_name (.Name x .JUSTBASE [] m) init]) l))
        (.mk (.Sdecl (.mk .Storage_auto i intTy init')) k) i

mutual
  inductive TypedStmt : Bool → Context → statement → C.stmt → Prop where
    | skip {l k} : TypedStmt j Γ (.NOP l) (.mk .Sskip k)
    | ret {e t l k} : IntExpr Γ.ids e t →
        TypedStmt j Γ (.RETURN (some e) l) (.mk (.Sreturn (some t)) k)
    | computation {e t l} : Action Γ.ids (some e) t → TypedStmt j Γ (.COMPUTATION e l) t
    | breakLoop {l k} : TypedStmt true Γ (.BREAK l) (.mk .Sbreak k)
    | cont {l k} : TypedStmt true Γ (.CONTINUE l) (.mk .Scontinue k)
    | ite {c c' a a' b b' l k} : IntExpr Γ.ids c c' →
        TypedStmt j Γ a a' → TypedStmt j Γ (b.getD (.NOP l)) b' →
        TypedStmt j Γ (.If c a b l) (.mk (.Sif c' a' b') k)
    | block {ss ts l k} : TypedBlock j Γ [] (expandDecls ss) ts →
        TypedStmt j Γ (.BLOCK ss l) (.mk (.Sblock ts) k)
    | whileLoop {c c' b b' l k} : IntExpr Γ.ids c c' → TypedStmt true Γ b b' →
        TypedStmt j Γ (.WHILE c b l) (.mk (.Swhile c' b') k)
    | doLoop {c c' b b' l k} : IntExpr Γ.ids c c' → TypedStmt true Γ b b' →
        TypedStmt j Γ (.DOWHILE c b l) (.mk (.Sdowhile b' c') k)
    | forLoop {i c step b i' c' step' b' l k} : Action Γ.ids i i' → Test Γ.ids c c' →
        Action Γ.ids step step' → TypedStmt true Γ b b' →
        TypedStmt j Γ (.FOR (i.map for_clause.FC_EXP) c step b l)
          (.mk (.Sfor i' c' step' b') k)
    | forDecl {d c step b l k ts} :
        TypedBlock j Γ [] (expandDecls (forBlock d c step b l)) ts →
        TypedStmt j Γ (.FOR (some (.FC_DECL d)) c step b l) (.mk (.Sblock ts) k)

  inductive TypedBlock : Bool → Context → List String → List statement → List C.stmt → Prop where
    | nil : TypedBlock j Γ names [] []
    | cons {s t ss ts} : TypedStmt j Γ s t → TypedBlock j Γ names ss ts →
        TypedBlock j Γ names (s :: ss) (t :: ts)
    | decl {s t i ss ts} : Declaration Γ names s t i →
        TypedBlock j (Γ.push i) (i.name :: names) ss ts →
        TypedBlock j Γ names (s :: ss) (t :: ts)
end

def checkDecl (Γ : Context) (names : List String) (s : statement) (t : C.stmt) :
    Option {i : C.ident // Declaration Γ names s t i} :=
  match s, t with
  | .DEFINITION (.DECDEF ([.SpecType .Tint], [.Init_name (.Name x .JUSTBASE [] _) init]) _),
      .mk (.Sdecl (.mk .Storage_auto i (.TInt .IInt []) init')) _ =>
    verify (P := x ∉ names) >>= fun newName =>
    verify (P := x = i.name) >>= fun same =>
    verify (P := Γ.next ≤ i.stamp) >>= fun fresh =>
    checkInit (i :: Γ.ids) init init' >>= fun h =>
    some ⟨i, .localInt newName.down same.down fresh.down h.down⟩
  | _, _ => none

mutual
  def checkStmt (j : Bool) (Γ : Context) (s : statement) (t : C.stmt) :
      Checked (TypedStmt j Γ s t) :=
    match j, s, t with
    | _, .NOP _, .mk .Sskip _ => some ⟨.skip⟩
    | _, .RETURN (some e) _, .mk (.Sreturn (some t)) _ =>
        checkExpr Γ.ids e t >>= fun h => some ⟨.ret h.down⟩
    | _, .COMPUTATION e _, t =>
        checkAction Γ.ids (some e) t >>= fun h => some ⟨.computation h.down⟩
    | true, .BREAK _, .mk .Sbreak _ => some ⟨.breakLoop⟩
    | true, .CONTINUE _, .mk .Scontinue _ => some ⟨.cont⟩
    | j, .If e a b l, .mk (.Sif e' a' b') _ =>
        checkExpr Γ.ids e e' >>= fun h =>
        checkStmt j Γ a a' >>= fun ha =>
        checkStmt j Γ (b.getD (.NOP l)) b' >>= fun hb =>
        some ⟨.ite h.down ha.down hb.down⟩
    | j, .BLOCK ss _, .mk (.Sblock ts) _ =>
        checkBlock j Γ [] (expandDecls ss) ts >>= fun hs =>
        some ⟨.block hs.down⟩
    | _, .WHILE c b _, .mk (.Swhile c' b') _ =>
        checkExpr Γ.ids c c' >>= fun hc =>
        checkStmt true Γ b b' >>= fun hb =>
        some ⟨.whileLoop hc.down hb.down⟩
    | _, .DOWHILE c b _, .mk (.Sdowhile b' c') _ =>
        checkExpr Γ.ids c c' >>= fun hc =>
        checkStmt true Γ b b' >>= fun hb =>
        some ⟨.doLoop hc.down hb.down⟩
    | _, .FOR none c step b _, .mk (.Sfor i' c' step' b') _ =>
        checkAction Γ.ids none i' >>= fun hi =>
        checkTest Γ.ids c c' >>= fun hc =>
        checkAction Γ.ids step step' >>= fun hj =>
        checkStmt true Γ b b' >>= fun hb =>
        some ⟨.forLoop (i := none) hi.down hc.down hj.down hb.down⟩
    | _, .FOR (some (.FC_EXP i)) c step b _, .mk (.Sfor i' c' step' b') _ =>
        checkAction Γ.ids (some i) i' >>= fun hi =>
        checkTest Γ.ids c c' >>= fun hc =>
        checkAction Γ.ids step step' >>= fun hj =>
        checkStmt true Γ b b' >>= fun hb =>
        some ⟨.forLoop (i := some i) hi.down hc.down hj.down hb.down⟩
    | j, .FOR (some (.FC_DECL d)) c step b l, .mk (.Sblock ts) _ =>
        checkBlock j Γ [] (expandDecls (forBlock d c step b l)) ts >>= fun hs =>
        some ⟨.forDecl hs.down⟩
    | _, _, _ => none
  termination_by sizeOf t
  decreasing_by all_goals simp_wf; omega

  def checkBlock (j : Bool) (Γ : Context) (names : List String)
      (ss : List statement) (ts : List C.stmt) : Checked (TypedBlock j Γ names ss ts) :=
    match ss, ts with
    | [], [] => some ⟨.nil⟩
    | s :: ss, t :: ts =>
        match checkDecl Γ names s t with
        | some h =>
            checkBlock j (Γ.push h.val) (h.val.name :: names) ss ts >>= fun hs =>
            some ⟨.decl h.property hs.down⟩
        | none =>
            checkStmt j Γ s t >>= fun h =>
            checkBlock j Γ names ss ts >>= fun hs =>
            some ⟨.cons h.down hs.down⟩
    | _, _ => none
  termination_by sizeOf ts
  decreasing_by all_goals simp_wf; omega
end

inductive TypedProgram (src : List definition) (p : C.program) : Prop where
  | main {ss ts} : sourceBody src = some ss → targetBody p = some ts →
      TypedBlock false .empty [] (expandDecls ss) ts → TypedProgram src p

def checkProgram (src : List definition) (p : C.program) : Checked (TypedProgram src p) :=
  match hs : sourceBody src, ht : targetBody p with
  | some ss, some ts =>
      checkBlock false .empty [] (expandDecls ss) ts >>= fun h =>
      some ⟨.main hs ht h.down⟩
  | _, _ => none

def validate (src : List definition) (p : C.program) : Bool :=
  (checkProgram src p).isSome

theorem validate_typed {src p} (ok : validate src p = true) : TypedProgram src p :=
  checked_sound (c := checkProgram src p) ok

end LCC.Cparser.ElabProof.Loops.Scoped
