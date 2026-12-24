/-
  Typing of a unit of int functions between Cabs and the tree from Elab,
  with a checker that returns the derivation. All functions and branches
  are checked, including those that are never executed. A call names a
  function defined earlier or the enclosing one, with the right arity.
-/
import LCC.Cparser.ElabFunSemantics
import LCC.Cparser.ElabScopedCheck
import LCC.Cparser.CallSemantics

namespace LCC.Cparser.ElabProof.Functions

open Loops (forBlock)
open CSemantics.Calls (Sigs funTy intParam header functions)

/-- The callable function with a given source name, latest first. -/
def callee (Δ : Sigs) (x : String) : Option (C.ident × Nat) := Δ.find? (·.1.name == x)

mutual
  /-- The rules for `IntExpr`, and calls. The name of the callee must not
      be that of a variable in scope. -/
  inductive TypedExpr (Δ : Sigs) (Γ : Scope) : expression → C.exp → Prop where
    | const {s n} : literal s = some n →
        TypedExpr Δ Γ (.CONSTANT (.CONST_INT s)) (.mk (.EConst (.CInt n .IInt s)) intTy)
    | var {x i} : resolve Γ x = some i →
        TypedExpr Δ Γ (.VARIABLE x) (.mk (.EVar i) intTy)
    | unary {op op' a a'} : unaryOp op = some op' → TypedExpr Δ Γ a a' →
        TypedExpr Δ Γ (.UNARY op a) (.mk (.EUnop op' a') intTy)
    | binary {op op' a b a' b'} : binaryOp op = some op' →
        TypedExpr Δ Γ a a' → TypedExpr Δ Γ b b' →
        TypedExpr Δ Γ (.BINARY op a b) (.mk (.EBinop op' a' b' intTy) intTy)
    | cond {c a b c' a' b'} : TypedExpr Δ Γ c c' → TypedExpr Δ Γ a a' → TypedExpr Δ Γ b b' →
        TypedExpr Δ Γ (.QUESTION c a b) (.mk (.EConditional c' a' b') intTy)
    | cast {a a'} : TypedExpr Δ Γ a a' →
        TypedExpr Δ Γ (.CAST ([.SpecType .Tint], .JUSTBASE) (.SINGLE_INIT a))
          (.mk (.ECast intTy a') intTy)
    | call {f g ps es ts} : resolve Γ f = none → callee Δ f = some (g, ts.length) →
        ps.length = ts.length → ps.all intParam = true → TypedArgs Δ Γ es ts →
        TypedExpr Δ Γ (.CALL (.VARIABLE f) es) (.mk (.ECall (.mk (.EVar g) (funTy ps)) ts) intTy)

  inductive TypedArgs (Δ : Sigs) (Γ : Scope) : List expression → List C.exp → Prop where
    | nil : TypedArgs Δ Γ [] []
    | cons {e t es ts} : TypedExpr Δ Γ e t → TypedArgs Δ Γ es ts →
        TypedArgs Δ Γ (e :: es) (t :: ts)
end

mutual
  def checkExpr (Δ : Sigs) (Γ : Scope) (s : expression) (t : C.exp) :
      Checked (TypedExpr Δ Γ s t) :=
    match s, t with
    | .CONSTANT (.CONST_INT str), .mk (.EConst (.CInt n .IInt txt)) (.TInt .IInt []) =>
        if h : str = txt then
          verify (P := literal str = some n) >>= fun hl =>
          some ⟨h ▸ TypedExpr.const hl.down⟩
        else none
    | .VARIABLE x, .mk (.EVar id) (.TInt .IInt []) =>
        verify (P := resolve Γ x = some id) >>= fun h => some ⟨.var h.down⟩
    | .UNARY op a, .mk (.EUnop op' a') (.TInt .IInt []) =>
        verify (P := unaryOp op = some op') >>= fun h =>
        checkExpr Δ Γ a a' >>= fun ha => some ⟨.unary h.down ha.down⟩
    | .BINARY op a b, .mk (.EBinop op' a' b' (.TInt .IInt [])) (.TInt .IInt []) =>
        verify (P := binaryOp op = some op') >>= fun h =>
        checkExpr Δ Γ a a' >>= fun ha =>
        checkExpr Δ Γ b b' >>= fun hb => some ⟨.binary h.down ha.down hb.down⟩
    | .QUESTION c a b, .mk (.EConditional c' a' b') (.TInt .IInt []) =>
        checkExpr Δ Γ c c' >>= fun hc =>
        checkExpr Δ Γ a a' >>= fun ha =>
        checkExpr Δ Γ b b' >>= fun hb => some ⟨.cond hc.down ha.down hb.down⟩
    | .CAST ([.SpecType .Tint], .JUSTBASE) (.SINGLE_INIT a),
        .mk (.ECast (.TInt .IInt []) a') (.TInt .IInt []) =>
        checkExpr Δ Γ a a' >>= fun ha => some ⟨.cast ha.down⟩
    | .CALL (.VARIABLE f) es,
        .mk (.ECall (.mk (.EVar g) (.TFun (.TInt .IInt []) (some ps) false [])) ts)
          (.TInt .IInt []) =>
        verify (P := resolve Γ f = none) >>= fun free =>
        verify (P := callee Δ f = some (g, ts.length)) >>= fun known =>
        verify (P := ps.length = ts.length) >>= fun arity =>
        verify (P := ps.all intParam = true) >>= fun ints =>
        checkArgs Δ Γ es ts >>= fun h =>
        some ⟨.call free.down known.down arity.down ints.down h.down⟩
    | _, _ => none
  termination_by sizeOf t
  decreasing_by all_goals simp_wf; omega

  def checkArgs (Δ : Sigs) (Γ : Scope) (ss : List expression) (ts : List C.exp) :
      Checked (TypedArgs Δ Γ ss ts) :=
    match ss, ts with
    | [], [] => some ⟨.nil⟩
    | s :: ss, t :: ts =>
        checkExpr Δ Γ s t >>= fun h =>
        checkArgs Δ Γ ss ts >>= fun hs => some ⟨.cons h.down hs.down⟩
    | _, _ => none
  termination_by sizeOf ts
  decreasing_by all_goals simp_wf; omega
end

/-- Only a variable can be assigned, in an expression statement. -/
inductive TypedUpdate (Δ : Sigs) (Γ : Scope) : expression → C.exp → Prop where
  | assignment {op op' x i e e'} : updateOp op = some op' →
      resolve Γ x = some i → TypedExpr Δ Γ e e' →
      TypedUpdate Δ Γ (.BINARY op (.VARIABLE x) e)
        (.mk (.EBinop op' (.mk (.EVar i) intTy) e' intTy) intTy)
  | step {op op' x i} : stepOp op = some op' → resolve Γ x = some i →
      TypedUpdate Δ Γ (.UNARY op (.VARIABLE x)) (.mk (.EUnop op' (.mk (.EVar i) intTy)) intTy)

def checkUpdate (Δ : Sigs) (Γ : Scope) (s : expression) (t : C.exp) :
    Checked (TypedUpdate Δ Γ s t) :=
  match s, t with
  | .BINARY op (.VARIABLE x) e,
      .mk (.EBinop op' (.mk (.EVar i) (.TInt .IInt [])) e' (.TInt .IInt [])) (.TInt .IInt []) =>
      verify (P := updateOp op = some op') >>= fun hop =>
      verify (P := resolve Γ x = some i) >>= fun bound =>
      checkExpr Δ Γ e e' >>= fun h => some ⟨.assignment hop.down bound.down h.down⟩
  | .UNARY op (.VARIABLE x), .mk (.EUnop op' (.mk (.EVar i) (.TInt .IInt []))) (.TInt .IInt []) =>
      verify (P := stepOp op = some op') >>= fun hop =>
      verify (P := resolve Γ x = some i) >>= fun bound =>
      some ⟨.step hop.down bound.down⟩
  | _, _ => none

/-- An expression statement or an omitted clause of a for loop. -/
inductive TypedAction (Δ : Sigs) (Γ : Scope) : Option expression → C.stmt → Prop where
  | skip {k} : TypedAction Δ Γ none (.mk .Sskip k)
  | pure {e t k} : TypedExpr Δ Γ e t → TypedAction Δ Γ (some e) (.mk (.Sdo t) k)
  | update {e t k} : TypedUpdate Δ Γ e t → TypedAction Δ Γ (some e) (.mk (.Sdo t) k)

def checkAction (Δ : Sigs) (Γ : Scope) (a : Option expression) (s : C.stmt) :
    Checked (TypedAction Δ Γ a s) :=
  match a, s with
  | none, .mk .Sskip _ => some ⟨.skip⟩
  | some e, .mk (.Sdo t) _ =>
      match checkUpdate Δ Γ e t with
      | some h => some ⟨.update h.down⟩
      | none => checkExpr Δ Γ e t >>= fun h => some ⟨.pure h.down⟩
  | _, _ => none

inductive TypedTest (Δ : Sigs) (Γ : Scope) : Option expression → C.exp → Prop where
  | always : TypedTest Δ Γ none (.mk (.EConst (.CInt 1 .IInt "")) intTy)
  | expr {e t} : TypedExpr Δ Γ e t → TypedTest Δ Γ (some e) t

def checkTest (Δ : Sigs) (Γ : Scope) (a : Option expression) (t : C.exp) :
    Checked (TypedTest Δ Γ a t) :=
  match a, t with
  | none, .mk (.EConst (.CInt 1 .IInt "")) (.TInt .IInt []) => some ⟨.always⟩
  | some e, t => checkExpr Δ Γ e t >>= fun h => some ⟨.expr h.down⟩
  | _, _ => none

inductive TypedInit (Δ : Sigs) (Γ : Scope) : init_expression → Option C.init → Prop where
  | uninitialized : TypedInit Δ Γ .NO_INIT none
  | single {e e'} : TypedExpr Δ Γ e e' →
      TypedInit Δ Γ (.SINGLE_INIT e) (some (.Init_single e'))

def checkInit (Δ : Sigs) (Γ : Scope) (s : init_expression) (t : Option C.init) :
    Checked (TypedInit Δ Γ s t) :=
  match s, t with
  | .NO_INIT, none => some ⟨.uninitialized⟩
  | .SINGLE_INIT e, some (.Init_single e') =>
      checkExpr Δ Γ e e' >>= fun h => some ⟨.single h.down⟩
  | _, _ => none

/-- `names` has the names declared so far in the same block. For the outer
    block of a function it starts with the parameters. -/
inductive Declaration (Δ : Sigs) (Γ : Context) (names : List String) :
    statement → C.stmt → C.ident → Prop where
  | localInt {x i init init' l k m} : x ∉ names → x = i.name → Γ.next ≤ i.stamp →
      TypedInit Δ (i :: Γ.ids) init init' →
      Declaration Δ Γ names
        (.DEFINITION (.DECDEF ([.SpecType .Tint], [.Init_name (.Name x .JUSTBASE [] m) init]) l))
        (.mk (.Sdecl (.mk .Storage_auto i intTy init')) k) i

def checkDecl (Δ : Sigs) (Γ : Context) (names : List String) (s : statement) (t : C.stmt) :
    Option {i : C.ident // Declaration Δ Γ names s t i} :=
  match s, t with
  | .DEFINITION (.DECDEF ([.SpecType .Tint], [.Init_name (.Name x .JUSTBASE [] _) init]) _),
      .mk (.Sdecl (.mk .Storage_auto i (.TInt .IInt []) init')) _ =>
    verify (P := x ∉ names) >>= fun newName =>
    verify (P := x = i.name) >>= fun same =>
    verify (P := Γ.next ≤ i.stamp) >>= fun fresh =>
    checkInit Δ (i :: Γ.ids) init init' >>= fun h =>
    some ⟨i, .localInt newName.down same.down fresh.down h.down⟩
  | _, _ => none

mutual
  /-- Labels are constants, checked against the value recorded by Elab. -/
  inductive TypedArm (Δ : Sigs) (Γ : Scope) : statement → C.stmt → Prop where
    | skip {l k} : TypedArm Δ Γ (.NOP l) (.mk .Sskip k)
    | stop {l k} : TypedArm Δ Γ (.BREAK l) (.mk .Sbreak k)
    | ret {l k e e'} : TypedExpr Δ Γ e e' →
        TypedArm Δ Γ (.RETURN (some e) l) (.mk (.Sreturn (some e')) k)
    | computation {l e t} : TypedAction Δ Γ (some e) t → TypedArm Δ Γ (.COMPUTATION e l) t
    | block {l k ss ts} : TypedArms Δ Γ ss ts →
        TypedArm Δ Γ (.BLOCK ss l) (.mk (.Sblock ts) k)
    | label {l k e e' s t n} : TypedExpr [] [] e e' →
        ElabProof.evalExpr (fun _ => none) e = some (I32.repr n) →
        I32.signed (I32.repr n) = n → TypedArm Δ Γ s t →
        TypedArm Δ Γ (.CASE e s l)
          (.mk (.Slabeled (.Scase (.mk (.ECast intTy e') intTy) n) t) k)
    | fallback {l k s t} : TypedArm Δ Γ s t →
        TypedArm Δ Γ (.DEFAULT s l) (.mk (.Slabeled .Sdefault t) k)

  inductive TypedArms (Δ : Sigs) (Γ : Scope) : List statement → List C.stmt → Prop where
    | nil : TypedArms Δ Γ [] []
    | cons {s t ss ts} : TypedArm Δ Γ s t → TypedArms Δ Γ ss ts →
        TypedArms Δ Γ (s :: ss) (t :: ts)
end

mutual
  def checkArm (Δ : Sigs) (Γ : Scope) (s : statement) (t : C.stmt) :
      Checked (TypedArm Δ Γ s t) :=
    match s, t with
    | .NOP _, .mk .Sskip _ => some ⟨.skip⟩
    | .BREAK _, .mk .Sbreak _ => some ⟨.stop⟩
    | .RETURN (some e) _, .mk (.Sreturn (some e')) _ =>
        checkExpr Δ Γ e e' >>= fun he => some ⟨.ret he.down⟩
    | .COMPUTATION e _, t =>
        checkAction Δ Γ (some e) t >>= fun h => some ⟨.computation h.down⟩
    | .BLOCK ss _, .mk (.Sblock ts) _ =>
        checkArms Δ Γ ss ts >>= fun h => some ⟨.block h.down⟩
    | .CASE e s _, .mk (.Slabeled (.Scase
        (.mk (.ECast (.TInt .IInt []) e') (.TInt .IInt [])) n) t) _ =>
        checkExpr [] [] e e' >>= fun he =>
        verify (P := ElabProof.evalExpr (fun _ => none) e = some (I32.repr n)) >>= fun value =>
        verify (P := I32.signed (I32.repr n) = n) >>= fun range =>
        checkArm Δ Γ s t >>= fun h => some ⟨.label he.down value.down range.down h.down⟩
    | .DEFAULT s _, .mk (.Slabeled .Sdefault t) _ =>
        checkArm Δ Γ s t >>= fun h => some ⟨.fallback h.down⟩
    | _, _ => none
  termination_by sizeOf s
  decreasing_by all_goals simp_wf; omega

  def checkArms (Δ : Sigs) (Γ : Scope) (ss : List statement) (ts : List C.stmt) :
      Checked (TypedArms Δ Γ ss ts) :=
    match ss, ts with
    | [], [] => some ⟨.nil⟩
    | s :: ss, t :: ts =>
        checkArm Δ Γ s t >>= fun h =>
        checkArms Δ Γ ss ts >>= fun hs => some ⟨.cons h.down hs.down⟩
    | _, _ => none
  termination_by sizeOf ss
  decreasing_by all_goals simp_wf; omega
end

mutual
  /-- The Bool is true inside a loop, where break and continue are allowed. -/
  inductive TypedStmt (Δ : Sigs) : Bool → Context → statement → C.stmt → Prop where
    | skip {l k} : TypedStmt Δ j Γ (.NOP l) (.mk .Sskip k)
    | ret {e t l k} : TypedExpr Δ Γ.ids e t →
        TypedStmt Δ j Γ (.RETURN (some e) l) (.mk (.Sreturn (some t)) k)
    | computation {e t l} : TypedAction Δ Γ.ids (some e) t →
        TypedStmt Δ j Γ (.COMPUTATION e l) t
    | breakLoop {l k} : TypedStmt Δ true Γ (.BREAK l) (.mk .Sbreak k)
    | cont {l k} : TypedStmt Δ true Γ (.CONTINUE l) (.mk .Scontinue k)
    | ite {c c' a a' b b' l k} : TypedExpr Δ Γ.ids c c' →
        TypedStmt Δ j Γ a a' → TypedStmt Δ j Γ (b.getD (.NOP l)) b' →
        TypedStmt Δ j Γ (.If c a b l) (.mk (.Sif c' a' b') k)
    | switch {e e' b b' l k} : TypedExpr Δ Γ.ids e e' → uniqueLabels b = true →
        TypedArm Δ Γ.ids b b' → TypedStmt Δ j Γ (.SWITCH e b l) (.mk (.Sswitch e' b') k)
    | block {ss ts l k} : TypedBlock Δ j Γ [] (expandDecls ss) ts →
        TypedStmt Δ j Γ (.BLOCK ss l) (.mk (.Sblock ts) k)
    | whileLoop {c c' b b' l k} : TypedExpr Δ Γ.ids c c' → TypedStmt Δ true Γ b b' →
        TypedStmt Δ j Γ (.WHILE c b l) (.mk (.Swhile c' b') k)
    | doLoop {c c' b b' l k} : TypedExpr Δ Γ.ids c c' → TypedStmt Δ true Γ b b' →
        TypedStmt Δ j Γ (.DOWHILE c b l) (.mk (.Sdowhile b' c') k)
    | forLoop {i c step b i' c' step' b' l k} : TypedAction Δ Γ.ids i i' →
        TypedTest Δ Γ.ids c c' → TypedAction Δ Γ.ids step step' → TypedStmt Δ true Γ b b' →
        TypedStmt Δ j Γ (.FOR (i.map for_clause.FC_EXP) c step b l)
          (.mk (.Sfor i' c' step' b') k)
    | forDecl {d c step b l k ts} :
        TypedBlock Δ j Γ [] (expandDecls (forBlock d c step b l)) ts →
        TypedStmt Δ j Γ (.FOR (some (.FC_DECL d)) c step b l) (.mk (.Sblock ts) k)

  inductive TypedBlock (Δ : Sigs) :
      Bool → Context → List String → List statement → List C.stmt → Prop where
    | nil : TypedBlock Δ j Γ names [] []
    | cons {s t ss ts} : TypedStmt Δ j Γ s t → TypedBlock Δ j Γ names ss ts →
        TypedBlock Δ j Γ names (s :: ss) (t :: ts)
    | decl {s t i ss ts} : Declaration Δ Γ names s t i →
        TypedBlock Δ j (Γ.push i) (i.name :: names) ss ts →
        TypedBlock Δ j Γ names (s :: ss) (t :: ts)
end

mutual
  def checkStmt (Δ : Sigs) (j : Bool) (Γ : Context) (s : statement) (t : C.stmt) :
      Checked (TypedStmt Δ j Γ s t) :=
    match j, s, t with
    | _, .NOP _, .mk .Sskip _ => some ⟨.skip⟩
    | _, .RETURN (some e) _, .mk (.Sreturn (some t)) _ =>
        checkExpr Δ Γ.ids e t >>= fun h => some ⟨.ret h.down⟩
    | _, .COMPUTATION e _, t =>
        checkAction Δ Γ.ids (some e) t >>= fun h => some ⟨.computation h.down⟩
    | true, .BREAK _, .mk .Sbreak _ => some ⟨.breakLoop⟩
    | true, .CONTINUE _, .mk .Scontinue _ => some ⟨.cont⟩
    | j, .If e a b l, .mk (.Sif e' a' b') _ =>
        checkExpr Δ Γ.ids e e' >>= fun h =>
        checkStmt Δ j Γ a a' >>= fun ha =>
        checkStmt Δ j Γ (b.getD (.NOP l)) b' >>= fun hb =>
        some ⟨.ite h.down ha.down hb.down⟩
    | _, .SWITCH e b _, .mk (.Sswitch e' b') _ =>
        checkExpr Δ Γ.ids e e' >>= fun he =>
        verify (P := uniqueLabels b = true) >>= fun labels =>
        checkArm Δ Γ.ids b b' >>= fun hb =>
        some ⟨.switch he.down labels.down hb.down⟩
    | j, .BLOCK ss _, .mk (.Sblock ts) _ =>
        checkBlock Δ j Γ [] (expandDecls ss) ts >>= fun hs =>
        some ⟨.block hs.down⟩
    | _, .WHILE c b _, .mk (.Swhile c' b') _ =>
        checkExpr Δ Γ.ids c c' >>= fun hc =>
        checkStmt Δ true Γ b b' >>= fun hb =>
        some ⟨.whileLoop hc.down hb.down⟩
    | _, .DOWHILE c b _, .mk (.Sdowhile b' c') _ =>
        checkExpr Δ Γ.ids c c' >>= fun hc =>
        checkStmt Δ true Γ b b' >>= fun hb =>
        some ⟨.doLoop hc.down hb.down⟩
    | _, .FOR none c step b _, .mk (.Sfor i' c' step' b') _ =>
        checkAction Δ Γ.ids none i' >>= fun hi =>
        checkTest Δ Γ.ids c c' >>= fun hc =>
        checkAction Δ Γ.ids step step' >>= fun hj =>
        checkStmt Δ true Γ b b' >>= fun hb =>
        some ⟨.forLoop (i := none) hi.down hc.down hj.down hb.down⟩
    | _, .FOR (some (.FC_EXP i)) c step b _, .mk (.Sfor i' c' step' b') _ =>
        checkAction Δ Γ.ids (some i) i' >>= fun hi =>
        checkTest Δ Γ.ids c c' >>= fun hc =>
        checkAction Δ Γ.ids step step' >>= fun hj =>
        checkStmt Δ true Γ b b' >>= fun hb =>
        some ⟨.forLoop (i := some i) hi.down hc.down hj.down hb.down⟩
    | j, .FOR (some (.FC_DECL d)) c step b l, .mk (.Sblock ts) _ =>
        checkBlock Δ j Γ [] (expandDecls (forBlock d c step b l)) ts >>= fun hs =>
        some ⟨.forDecl hs.down⟩
    | _, _, _ => none
  termination_by sizeOf t
  decreasing_by all_goals simp_wf; omega

  def checkBlock (Δ : Sigs) (j : Bool) (Γ : Context) (names : List String)
      (ss : List statement) (ts : List C.stmt) : Checked (TypedBlock Δ j Γ names ss ts) :=
    match ss, ts with
    | [], [] => some ⟨.nil⟩
    | s :: ss, t :: ts =>
        match checkDecl Δ Γ names s t with
        | some h =>
            checkBlock Δ j (Γ.push h.val) (h.val.name :: names) ss ts >>= fun hs =>
            some ⟨.decl h.property hs.down⟩
        | none =>
            checkStmt Δ j Γ s t >>= fun h =>
            checkBlock Δ j Γ names ss ts >>= fun hs =>
            some ⟨.cons h.down hs.down⟩
    | _, _ => none
  termination_by sizeOf ts
  decreasing_by all_goals simp_wf; omega
end

/-- Parameters are declared in order with increasing stamps. -/
inductive TypedParams : Context → List String → List (C.ident × C.typ) → Context → Prop where
  | nil : TypedParams Γ [] [] Γ
  | cons {i xs ps Ξ} : Γ.next ≤ i.stamp → TypedParams (Γ.push i) xs ps Ξ →
      TypedParams Γ (i.name :: xs) ((i, intTy) :: ps) Ξ

def checkParams (Γ : Context) (xs : List String) (ps : List (C.ident × C.typ)) :
    Option {Ξ : Context // TypedParams Γ xs ps Ξ} :=
  match xs, ps with
  | [], [] => some ⟨Γ, .nil⟩
  | x :: xs, (i, .TInt .IInt []) :: ps =>
      if h : i.name = x then
        verify (P := Γ.next ≤ i.stamp) >>= fun fresh =>
        checkParams (Γ.push i) xs ps >>= fun hs =>
        some ⟨hs.val, h ▸ .cons fresh.down hs.property⟩
      else none
  | _, _ => none

/-- A function is in scope in its own body. The body's outer block shares
    the scope of the parameters, so it cannot declare their names again. -/
inductive TypedFunction (Δ : Sigs) (d : Function) (f : C.fundef) : Prop where
  | mk {Γ ss ts l k} : header f = true → f.fd_name.name = d.name → f.fd_locals = [] →
      TypedParams .empty d.params f.fd_params Γ →
      d.body = .BLOCK ss l → f.fd_body = .mk (.Sblock ts) k →
      TypedBlock ((f.fd_name, d.params.length) :: Δ) false Γ d.params (expandDecls ss) ts →
      TypedFunction Δ d f

def checkFunction (Δ : Sigs) (d : Function) (f : C.fundef) : Checked (TypedFunction Δ d f) :=
  match hb : d.body, ht : f.fd_body with
  | .BLOCK ss _, .mk (.Sblock ts) _ =>
      verify (P := header f = true) >>= fun hh =>
      verify (P := f.fd_name.name = d.name) >>= fun name =>
      if hl : f.fd_locals.isEmpty then
        checkParams .empty d.params f.fd_params >>= fun ps =>
        checkBlock ((f.fd_name, d.params.length) :: Δ) false ps.val d.params (expandDecls ss) ts
          >>= fun body =>
        some ⟨.mk hh.down name.down (List.isEmpty_iff.mp hl) ps.property hb ht body.down⟩
      else none
  | _, _ => none

/-- The definitions in source order, each checked with those before it.
    The last one is main, with the return of zero that Elab appends. -/
inductive TypedUnit (ss : List statement) : Sigs → List Function → C.program → Prop where
  | main {Δ ts p} : targetBody p = some ts →
      TypedBlock Δ false .empty [] (expandDecls ss) ts → TypedUnit ss Δ [] p
  | define {Δ d ds f p k} : TypedFunction Δ d f →
      TypedUnit ss ((f.fd_name, d.params.length) :: Δ) ds p →
      TypedUnit ss Δ (d :: ds) (⟨.Gfundef f, k⟩ :: p)

def checkUnit (ss : List statement) (Δ : Sigs) (ds : List Function) (p : C.program) :
    Checked (TypedUnit ss Δ ds p) :=
  match ds with
  | [] =>
      match ht : targetBody p with
      | some ts => checkBlock Δ false .empty [] (expandDecls ss) ts >>= fun h =>
          some ⟨.main ht h.down⟩
      | none => none
  | d :: ds =>
      match p with
      | ⟨.Gfundef f, _⟩ :: p =>
          checkFunction Δ d f >>= fun h =>
          checkUnit ss ((f.fd_name, d.params.length) :: Δ) ds p >>= fun hs =>
          some ⟨.define h.down hs.down⟩
      | _ => none

/-- Functions are identified by stamps in the typed tree, so these have to
    be distinct. Their source names are distinct by `sourceUnit`. -/
inductive TypedProgram (src : List definition) (p : C.program) : Prop where
  | mk {ds ss} : sourceUnit src = some (ds, ss) → TypedUnit ss [] ds p →
      ((functions p).map Prod.fst).Nodup → TypedProgram src p

def checkProgram (src : List definition) (p : C.program) : Checked (TypedProgram src p) :=
  match hs : sourceUnit src with
  | some (ds, ss) =>
      checkUnit ss [] ds p >>= fun h =>
      verify (P := ((functions p).map Prod.fst).Nodup) >>= fun distinct =>
      some ⟨.mk hs h.down distinct.down⟩
  | none => none

def validate (src : List definition) (p : C.program) : Bool :=
  (checkProgram src p).isSome

theorem validate_typed {src p} (ok : validate src p = true) : TypedProgram src p :=
  checked_sound (c := checkProgram src p) ok

end LCC.Cparser.ElabProof.Functions
