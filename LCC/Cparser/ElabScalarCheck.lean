/-
  Typing of a unit between Cabs and the tree from Elab, for all integer
  types, with a checker that returns the derivation. All functions and
  branches are checked, including those that are never executed. The types
  that Elab writes on the nodes are compared with the ISO rules of
  `ElabScalarTypes`, and stamps with the names in scope.
-/
import LCC.Cparser.ElabLoopCheck
import LCC.Cparser.ElabScalarSemantics
import LCC.Cparser.ScalarSemantics

namespace LCC.Cparser.ElabProof.Scalars

abbrev ty (k : Kind) : C.typ := .TInt k []

/-- The integer type of a parameter without qualifiers. -/
def paramKind : C.ident × C.typ → Option Kind
  | (_, .TInt k []) => some k
  | _ => none

/-! ## Scopes -/

/-- A variable in scope, in the source and in the typed tree. -/
structure Entry where
  name : String
  kind : Kind
  loc : Nat
  id : C.ident

/-- The names in scope, latest first, and the declarations so far. -/
structure Ctx where
  entries : List Entry := []
  next : Nat := 0

def Ctx.env (Θ : Ctx) : Env := ⟨Θ.entries.map fun e => (e.name, ⟨e.kind, e.loc⟩), Θ.next⟩
def Ctx.find (Θ : Ctx) (x : String) : Option Entry := Θ.entries.find? (·.name == x)
def Ctx.declare (Θ : Ctx) (k : Kind) (i : C.ident) : Ctx :=
  ⟨⟨i.name, k, Θ.next, i⟩ :: Θ.entries, Θ.next + 1⟩
def Ctx.past (Θ : Ctx) (n : Nat) : Ctx := ⟨Θ.entries, Θ.next + n⟩

/-- Functions in scope, latest first. -/
structure Callable where
  name : String
  id : Option C.ident
  sig : Sig
  deriving DecidableEq

abbrev Globals := List Callable

def Globals.find (Δ : Globals) (f : String) : Option Callable := Δ.find? (·.name == f)
def Globals.sigs (Δ : Globals) : Sigs := Δ.map fun g => (g.name, g.sig)

/-! ## Operators -/

def unaryTo : unary_operator → Option C.unary_operator
  | .MINUS => some .Ominus | .PLUS => some .Oplus | .NOT => some .Olognot | .BNOT => some .Onot
  | .PREINCR => some .Opreincr | .POSINCR => some .Opostincr
  | .PREDECR => some .Opredecr | .POSDECR => some .Opostdecr
  | .MEMOF | .ADDROF => none

def binaryTo : binary_operator → C.binary_operator
  | .ADD => .Oadd | .SUB => .Osub | .MUL => .Omul | .DIV => .Odiv | .MOD => .Omod
  | .AND => .Ologand | .OR => .Ologor | .BAND => .Oand | .BOR => .Oor | .XOR => .Oxor
  | .SHL => .Oshl | .SHR => .Oshr
  | .EQ => .Oeq | .NE => .One | .LT => .Olt | .GT => .Ogt | .LE => .Ole | .GE => .Oge
  | .ASSIGN => .Oassign
  | .ADD_ASSIGN => .Oadd_assign | .SUB_ASSIGN => .Osub_assign | .MUL_ASSIGN => .Omul_assign
  | .DIV_ASSIGN => .Odiv_assign | .MOD_ASSIGN => .Omod_assign | .BAND_ASSIGN => .Oand_assign
  | .BOR_ASSIGN => .Oor_assign | .XOR_ASSIGN => .Oxor_assign | .SHL_ASSIGN => .Oshl_assign
  | .SHR_ASSIGN => .Oshr_assign
  | .COMMA => .Ocomma

/-- The type of a unary expression. A step needs a variable. -/
def unaryKind (op : unary_operator) (a : expression) (k : Kind) : Option Kind :=
  match unary op with
  | .value .Onotbool => some .IInt
  | .value _ | .plus => some (promote k)
  | .step _ _ => if (place a).isSome then some k else none
  | .none => none

/-- The type at which an operator computes, and the type of the result. An
    assignment needs a variable on its left. -/
def binaryKinds (op : binary_operator) (a : expression) (k l : Kind) : Option (Kind × Kind) :=
  match binary op with
  | .value o => some (if isComparison o then usual k l else binaryKind o k l, binaryKind o k l)
  | .comma => some (l, l)
  | .both | .either => some (.IInt, .IInt)
  | .assign => if (place a).isSome then some (k, k) else none
  | .update o => if (place a).isSome then some (binaryKind o k l, k) else none

/-! ## Expressions -/

mutual
  /-- `TypedExpr Δ Θ e t k`: t is the elaborated e, and k is its type. -/
  inductive TypedExpr (Δ : Globals) (Θ : Ctx) : expression → C.exp → Kind → Prop where
    | const {s m k n} : literal s = some (m, k) → CSemantics.Scalars.literal k n = number k m →
        TypedExpr Δ Θ (.CONSTANT (.CONST_INT s)) (.mk (.EConst (.CInt n k s)) (ty k)) k
    | char {c m n} : character c = some m →
        CSemantics.Scalars.literal .IInt n = number .IInt m →
        TypedExpr Δ Θ (.CONSTANT (.CONST_CHAR .EncNone [c]))
          (.mk (.EConst (.CInt n .IInt "")) (ty .IInt)) .IInt
    | var {x e} : Θ.find x = some e →
        TypedExpr Δ Θ (.VARIABLE x) (.mk (.EVar e.id) (ty e.kind)) e.kind
    | unary {op op' a a' k r} : unaryTo op = some op' → unaryKind op a k = some r →
        TypedExpr Δ Θ a a' k →
        TypedExpr Δ Θ (.UNARY op a) (.mk (.EUnop op' a') (ty r)) r
    | binary {op a b a' b' k l c r} : binaryKinds op a k l = some (c, r) →
        TypedExpr Δ Θ a a' k → TypedExpr Δ Θ b b' l →
        TypedExpr Δ Θ (.BINARY op a b) (.mk (.EBinop (binaryTo op) a' b' (ty c)) (ty r)) r
    | cond {c a b c' a' b' j k l} : TypedExpr Δ Θ c c' j →
        TypedExpr Δ Θ a a' k → TypedExpr Δ Θ b b' l →
        TypedExpr Δ Θ (.QUESTION c a b) (.mk (.EConditional c' a' b') (ty (usual k l))) (usual k l)
    | cast {ss a a' j k} : specified ss = some k → TypedExpr Δ Θ a a' j →
        TypedExpr Δ Θ (.CAST (ss, .JUSTBASE) (.SINGLE_INIT a)) (.mk (.ECast (ty k) a') (ty k)) k
    | call {f g i ps es ts} : Θ.find f = none → Δ.find f = some g → g.id = some i →
        ps.map paramKind = g.sig.params.map some → TypedArgs Δ Θ es ts g.sig.params.length →
        TypedExpr Δ Θ (.CALL (.VARIABLE f) es)
          (.mk (.ECall (.mk (.EVar i) (.TFun (ty g.sig.ret) (some ps) false [])) ts)
            (ty g.sig.ret)) g.sig.ret

  /-- The last index is the number of arguments. -/
  inductive TypedArgs (Δ : Globals) (Θ : Ctx) : List expression → List C.exp → Nat → Prop where
    | nil : TypedArgs Δ Θ [] [] 0
    | cons {e t k es ts n} : TypedExpr Δ Θ e t k → TypedArgs Δ Θ es ts n →
        TypedArgs Δ Θ (e :: es) (t :: ts) (n+1)
end

/-- A type with the derivation that the expression has it. -/
abbrev Typed (P : Kind → Prop) := Option {k : Kind // P k}

mutual
  def checkExpr (Δ : Globals) (Θ : Ctx) (s : expression) (t : C.exp) :
      Typed (TypedExpr Δ Θ s t) :=
    match s, t with
    | .CONSTANT (.CONST_INT s), .mk (.EConst (.CInt n k s')) (.TInt k' []) =>
        if h : s' = s ∧ k' = k then
          match hl : literal s with
          | some (m, j) =>
              if hj : j = k ∧ CSemantics.Scalars.literal k n = number k m then
                some ⟨k, by obtain ⟨rfl, rfl⟩ := h; obtain ⟨rfl, eq⟩ := hj; exact .const hl eq⟩
              else none
          | none => none
        else none
    | .CONSTANT (.CONST_CHAR .EncNone [c]), .mk (.EConst (.CInt n .IInt "")) (.TInt .IInt []) =>
        match hc : character c with
        | some m =>
            if h : CSemantics.Scalars.literal .IInt n = number .IInt m then
              some ⟨.IInt, .char hc h⟩
            else none
        | none => none
    | .VARIABLE x, .mk (.EVar i) (.TInt k []) =>
        match hx : Θ.find x with
        | some e =>
            if h : e.id = i ∧ e.kind = k then
              some ⟨e.kind, by obtain ⟨rfl, rfl⟩ := h; exact .var hx⟩
            else none
        | none => none
    | .UNARY op a, .mk (.EUnop op' a') (.TInt r []) =>
        verify (P := unaryTo op = some op') >>= fun h =>
        checkExpr Δ Θ a a' >>= fun ha =>
        verify (P := unaryKind op a ha.val = some r) >>= fun hr =>
        some ⟨r, .unary h.down hr.down ha.property⟩
    | .BINARY op a b, .mk (.EBinop op' a' b' (.TInt c [])) (.TInt r []) =>
        if h : op' = binaryTo op then
          checkExpr Δ Θ a a' >>= fun ha =>
          checkExpr Δ Θ b b' >>= fun hb =>
          verify (P := binaryKinds op a ha.val hb.val = some (c, r)) >>= fun hr =>
          some ⟨r, h ▸ .binary hr.down ha.property hb.property⟩
        else none
    | .QUESTION c a b, .mk (.EConditional c' a' b') (.TInt r []) =>
        checkExpr Δ Θ c c' >>= fun hc =>
        checkExpr Δ Θ a a' >>= fun ha =>
        checkExpr Δ Θ b b' >>= fun hb =>
        if h : usual ha.val hb.val = r then
          some ⟨r, h ▸ .cond hc.property ha.property hb.property⟩
        else none
    | .CAST (ss, .JUSTBASE) (.SINGLE_INIT a), .mk (.ECast (.TInt k []) a') (.TInt r []) =>
        if h : k = r then
          verify (P := specified ss = some k) >>= fun hs =>
          checkExpr Δ Θ a a' >>= fun ha =>
          some ⟨k, h ▸ .cast hs.down ha.property⟩
        else none
    | .CALL (.VARIABLE f) es,
        .mk (.ECall (.mk (.EVar i) (.TFun (.TInt r []) (some ps) false [])) ts) (.TInt r' []) =>
        match hf : Θ.find f, hg : Δ.find f with
        | none, some g =>
            if h : g.id = some i ∧ r = g.sig.ret ∧ r' = r then
              verify (P := ps.map paramKind = g.sig.params.map some) >>= fun hp =>
              checkArgs Δ Θ es ts g.sig.params.length >>= fun hs =>
              some ⟨g.sig.ret, by
                obtain ⟨hi, rfl, rfl⟩ := h; exact .call hf hg hi hp.down hs.down⟩
            else none
        | _, _ => none
    | _, _ => none
  termination_by sizeOf t
  decreasing_by all_goals simp_wf; omega

  def checkArgs (Δ : Globals) (Θ : Ctx) (ss : List expression) (ts : List C.exp) (n : Nat) :
      Checked (TypedArgs Δ Θ ss ts n) :=
    match ss, ts, n with
    | [], [], 0 => some ⟨.nil⟩
    | s :: ss, t :: ts, n+1 =>
        checkExpr Δ Θ s t >>= fun h =>
        checkArgs Δ Θ ss ts n >>= fun hs => some ⟨.cons h.property hs.down⟩
    | _, _, _ => none
  termination_by sizeOf ts
  decreasing_by all_goals simp_wf; omega
end

/-! ## Declarations -/

/-- A variable is in scope in its own initializer. -/
inductive TypedName (Δ : Globals) (Θ : Ctx) (k : Kind) :
    init_name → C.stmt → C.ident → Prop where
  | plain {i m l} : TypedName Δ Θ k (.Init_name (.Name i.name .JUSTBASE [] m) .NO_INIT)
      (.mk (.Sdecl (.mk .Storage_auto i (ty k) none)) l) i
  | init {i m l e t j} : TypedExpr Δ (Θ.declare k i) e t j →
      TypedName Δ Θ k (.Init_name (.Name i.name .JUSTBASE [] m) (.SINGLE_INIT e))
        (.mk (.Sdecl (.mk .Storage_auto i (ty k) (some (.Init_single t)))) l) i

def checkName (Δ : Globals) (Θ : Ctx) (k : Kind) (s : init_name) (t : C.stmt) :
    Option {i : C.ident // TypedName Δ Θ k s t i} :=
  match s, t with
  | .Init_name (.Name x .JUSTBASE [] _) .NO_INIT,
      .mk (.Sdecl (.mk .Storage_auto i (.TInt k' []) none)) _ =>
      if h : x = i.name ∧ k' = k then
        some ⟨i, by obtain ⟨rfl, rfl⟩ := h; exact .plain⟩
      else none
  | .Init_name (.Name x .JUSTBASE [] _) (.SINGLE_INIT e),
      .mk (.Sdecl (.mk .Storage_auto i (.TInt k' []) (some (.Init_single t)))) _ =>
      if h : x = i.name ∧ k' = k then
        checkExpr Δ (Θ.declare k i) e t >>= fun he =>
        some ⟨i, by obtain ⟨rfl, rfl⟩ := h; exact .init he.property⟩
      else none
  | _, _ => none

/-- Elab makes one declaration of each name in a group, in order. -/
inductive TypedNames (Δ : Globals) (k : Kind) :
    Ctx → List init_name → List C.stmt → Ctx → Prop where
  | nil {Θ} : TypedNames Δ k Θ [] [] Θ
  | cons {Θ n ns t ts i Ξ} : TypedName Δ Θ k n t i → TypedNames Δ k (Θ.declare k i) ns ts Ξ →
      TypedNames Δ k Θ (n :: ns) (t :: ts) Ξ

/-- The declarations of a group and the statements after them. -/
structure Split (Δ : Globals) (k : Kind) (Θ : Ctx) (ns : List init_name) (ts : List C.stmt) where
  ds : List C.stmt
  rest : List C.stmt
  scope : Ctx
  eq : ds ++ rest = ts
  typed : TypedNames Δ k Θ ns ds scope

def checkNames (Δ : Globals) (k : Kind) (Θ : Ctx) :
    (ns : List init_name) → (ts : List C.stmt) → Option (Split Δ k Θ ns ts)
  | [], ts => some ⟨[], ts, Θ, rfl, .nil⟩
  | n :: ns, t :: ts =>
      checkName Δ Θ k n t >>= fun i =>
      checkNames Δ k (Θ.declare k i.val) ns ts >>= fun r =>
      some ⟨t :: r.ds, r.rest, r.scope, congrArg (t :: ·) r.eq, .cons i.property r.typed⟩
  | _ :: _, [] => none

/-! ## Statements -/

/-- An expression statement or an omitted clause of a for loop. -/
inductive TypedAction (Δ : Globals) (Θ : Ctx) : Option expression → C.stmt → Prop where
  | skip {l} : TypedAction Δ Θ none (.mk .Sskip l)
  | expr {e t k l} : TypedExpr Δ Θ e t k → TypedAction Δ Θ (some e) (.mk (.Sdo t) l)

def checkAction (Δ : Globals) (Θ : Ctx) (a : Option expression) (t : C.stmt) :
    Checked (TypedAction Δ Θ a t) :=
  match a, t with
  | none, .mk .Sskip _ => some ⟨.skip⟩
  | some e, .mk (.Sdo t) _ => checkExpr Δ Θ e t >>= fun h => some ⟨.expr h.property⟩
  | _, _ => none

/-- An omitted test is the constant one. -/
inductive TypedTest (Δ : Globals) (Θ : Ctx) : Option expression → C.exp → Prop where
  | always : TypedTest Δ Θ none (.mk (.EConst (.CInt 1 .IInt "")) (ty .IInt))
  | expr {e t k} : TypedExpr Δ Θ e t k → TypedTest Δ Θ (some e) t

def checkTest (Δ : Globals) (Θ : Ctx) (a : Option expression) (t : C.exp) :
    Checked (TypedTest Δ Θ a t) :=
  match a, t with
  | none, .mk (.EConst (.CInt 1 .IInt "")) (.TInt .IInt []) => some ⟨.always⟩
  | some e, t => checkExpr Δ Θ e t >>= fun h => some ⟨.expr h.property⟩
  | _, _ => none

mutual
  /-- `sw` is the width of the selector of the nearest enclosing switch.
      A case label has the number that Elab computed, which must be that of
      the source expression at this width. -/
  inductive TypedStmt (Δ : Globals) : Option Bool → Ctx → statement → C.stmt → Prop where
    | skip {sw Θ l m} : TypedStmt Δ sw Θ (.NOP l) (.mk .Sskip m)
    | computation {sw Θ e t k l m} : TypedExpr Δ Θ e t k →
        TypedStmt Δ sw Θ (.COMPUTATION e l) (.mk (.Sdo t) m)
    | ret {sw Θ e t k l m} : TypedExpr Δ Θ e t k →
        TypedStmt Δ sw Θ (.RETURN (some e) l) (.mk (.Sreturn (some t)) m)
    | stop {sw Θ l m} : TypedStmt Δ sw Θ (.BREAK l) (.mk .Sbreak m)
    | next {sw Θ l m} : TypedStmt Δ sw Θ (.CONTINUE l) (.mk .Scontinue m)
    | goto {sw Θ x l m} : TypedStmt Δ sw Θ (.GOTO x l) (.mk (.Sgoto x) m)
    | label {sw Θ x s t l m} : TypedStmt Δ sw Θ s t →
        TypedStmt Δ sw Θ (.LABEL x s l) (.mk (.Slabeled (.Slabel x) t) m)
    | case {w Θ e e' n s t l m} :
        caseValue w e = some (CSemantics.Scalars.caseValue w n) → TypedStmt Δ (some w) Θ s t →
        TypedStmt Δ (some w) Θ (.CASE e s l) (.mk (.Slabeled (.Scase e' n) t) m)
    | default {w Θ s t l m} : TypedStmt Δ (some w) Θ s t →
        TypedStmt Δ (some w) Θ (.DEFAULT s l) (.mk (.Slabeled .Sdefault t) m)
    | ifThen {sw Θ c c' k a a' l m m'} : TypedExpr Δ Θ c c' k → TypedStmt Δ sw Θ a a' →
        TypedStmt Δ sw Θ (.If c a none l) (.mk (.Sif c' a' (.mk .Sskip m')) m)
    | ifElse {sw Θ c c' k a a' b b' l m} : TypedExpr Δ Θ c c' k → TypedStmt Δ sw Θ a a' →
        TypedStmt Δ sw (Θ.past (size a)) b b' →
        TypedStmt Δ sw Θ (.If c a (some b) l) (.mk (.Sif c' a' b') m)
    | while {sw Θ c c' k b b' l m} : TypedExpr Δ Θ c c' k → TypedStmt Δ sw Θ b b' →
        TypedStmt Δ sw Θ (.WHILE c b l) (.mk (.Swhile c' b') m)
    | doWhile {sw Θ c c' k b b' l m} : TypedExpr Δ Θ c c' k → TypedStmt Δ sw Θ b b' →
        TypedStmt Δ sw Θ (.DOWHILE c b l) (.mk (.Sdowhile b' c') m)
    | for {sw Θ i i' c c' j j' b b' l m} : TypedAction Δ Θ i i' → TypedTest Δ Θ c c' →
        TypedAction Δ Θ j j' → TypedStmt Δ sw Θ b b' →
        TypedStmt Δ sw Θ (.FOR (i.map for_clause.FC_EXP) c j b l) (.mk (.Sfor i' c' j' b') m)
    | forDecl {sw Θ Ξ ss k ns l' ds c c' j j' b b' l m m' m''} : specified ss = some k →
        TypedNames Δ k Θ ns ds Ξ → TypedTest Δ Ξ c c' → TypedAction Δ Ξ j j' →
        TypedStmt Δ sw Ξ b b' →
        TypedStmt Δ sw Θ (.FOR (some (.FC_DECL (.DECDEF (ss, ns) l'))) c j b l)
          (.mk (.Sblock (ds ++ [.mk (.Sfor (.mk .Sskip m') c' j' b') m''])) m)
    | switch {sw Θ e e' k b b' l m} : TypedExpr Δ Θ e e' k → TypedStmt Δ (some (wide k)) Θ b b' →
        TypedStmt Δ sw Θ (.SWITCH e b l) (.mk (.Sswitch e' b') m)
    | block {sw Θ ss ts l m} : TypedList Δ sw Θ ss ts →
        TypedStmt Δ sw Θ (.BLOCK ss l) (.mk (.Sblock ts) m)

  inductive TypedList (Δ : Globals) :
      Option Bool → Ctx → List statement → List C.stmt → Prop where
    | nil {sw Θ} : TypedList Δ sw Θ [] []
    | decl {sw Θ Ξ ws k ns l ds ss ts} : specified ws = some k → TypedNames Δ k Θ ns ds Ξ →
        TypedList Δ sw Ξ ss ts →
        TypedList Δ sw Θ (.DEFINITION (.DECDEF (ws, ns) l) :: ss) (ds ++ ts)
    | cons {sw Θ s t ss ts} : TypedStmt Δ sw Θ s t → TypedList Δ sw (Θ.past (size s)) ss ts →
        TypedList Δ sw Θ (s :: ss) (t :: ts)
end

mutual
  def checkStmt (Δ : Globals) (sw : Option Bool) (Θ : Ctx) (s : statement) (t : C.stmt) :
      Checked (TypedStmt Δ sw Θ s t) :=
    match sw, s, t with
    | _, .NOP _, .mk .Sskip _ => some ⟨.skip⟩
    | _, .COMPUTATION e _, .mk (.Sdo t) _ =>
        checkExpr Δ Θ e t >>= fun h => some ⟨.computation h.property⟩
    | _, .RETURN (some e) _, .mk (.Sreturn (some t)) _ =>
        checkExpr Δ Θ e t >>= fun h => some ⟨.ret h.property⟩
    | _, .BREAK _, .mk .Sbreak _ => some ⟨.stop⟩
    | _, .CONTINUE _, .mk .Scontinue _ => some ⟨.next⟩
    | _, .GOTO x _, .mk (.Sgoto y) _ => if h : x = y then some ⟨h ▸ .goto⟩ else none
    | sw, .LABEL x s _, .mk (.Slabeled (.Slabel y) t) _ =>
        if h : x = y then checkStmt Δ sw Θ s t >>= fun hs => some ⟨h ▸ .label hs.down⟩ else none
    | some w, .CASE e s _, .mk (.Slabeled (.Scase _ n) t) _ =>
        verify (P := caseValue w e = some (CSemantics.Scalars.caseValue w n)) >>= fun h =>
        checkStmt Δ (some w) Θ s t >>= fun hs => some ⟨.case h.down hs.down⟩
    | some w, .DEFAULT s _, .mk (.Slabeled .Sdefault t) _ =>
        checkStmt Δ (some w) Θ s t >>= fun hs => some ⟨.default hs.down⟩
    | sw, .If c a none _, .mk (.Sif c' a' (.mk .Sskip _)) _ =>
        checkExpr Δ Θ c c' >>= fun hc =>
        checkStmt Δ sw Θ a a' >>= fun ha => some ⟨.ifThen hc.property ha.down⟩
    | sw, .If c a (some b) _, .mk (.Sif c' a' b') _ =>
        checkExpr Δ Θ c c' >>= fun hc =>
        checkStmt Δ sw Θ a a' >>= fun ha =>
        checkStmt Δ sw (Θ.past (size a)) b b' >>= fun hb =>
        some ⟨.ifElse hc.property ha.down hb.down⟩
    | sw, .WHILE c b _, .mk (.Swhile c' b') _ =>
        checkExpr Δ Θ c c' >>= fun hc =>
        checkStmt Δ sw Θ b b' >>= fun hb => some ⟨.while hc.property hb.down⟩
    | sw, .DOWHILE c b _, .mk (.Sdowhile b' c') _ =>
        checkExpr Δ Θ c c' >>= fun hc =>
        checkStmt Δ sw Θ b b' >>= fun hb => some ⟨.doWhile hc.property hb.down⟩
    | sw, .FOR none c j b _, .mk (.Sfor i' c' j' b') _ =>
        checkAction Δ Θ none i' >>= fun hi =>
        checkTest Δ Θ c c' >>= fun hc =>
        checkAction Δ Θ j j' >>= fun hj =>
        checkStmt Δ sw Θ b b' >>= fun hb =>
        some ⟨.for (i := none) hi.down hc.down hj.down hb.down⟩
    | sw, .FOR (some (.FC_EXP i)) c j b _, .mk (.Sfor i' c' j' b') _ =>
        checkAction Δ Θ (some i) i' >>= fun hi =>
        checkTest Δ Θ c c' >>= fun hc =>
        checkAction Δ Θ j j' >>= fun hj =>
        checkStmt Δ sw Θ b b' >>= fun hb =>
        some ⟨.for (i := some i) hi.down hc.down hj.down hb.down⟩
    | sw, .FOR (some (.FC_DECL (.DECDEF (ws, ns) _))) c j b _, .mk (.Sblock ts) _ =>
        match hk : specified ws with
        | none => none
        | some k =>
          checkNames Δ k Θ ns ts >>= fun r =>
          match hr : r.rest with
          | [.mk (.Sfor (.mk .Sskip _) c' j' b') _] =>
              checkTest Δ r.scope c c' >>= fun hc =>
              checkAction Δ r.scope j j' >>= fun hj =>
              checkStmt Δ sw r.scope b b' >>= fun hb =>
              some ⟨by
                have eq := r.eq
                rw [hr] at eq
                exact eq ▸ .forDecl hk r.typed hc.down hj.down hb.down⟩
          | _ => none
    | _, .SWITCH e b _, .mk (.Sswitch e' b') _ =>
        checkExpr Δ Θ e e' >>= fun he =>
        checkStmt Δ (some (wide he.val)) Θ b b' >>= fun hb =>
        some ⟨.switch he.property hb.down⟩
    | sw, .BLOCK ss _, .mk (.Sblock ts) _ =>
        checkList Δ sw Θ ss ts >>= fun hs => some ⟨.block hs.down⟩
    | _, _, _ => none
  termination_by sizeOf s
  decreasing_by all_goals simp_wf; omega

  def checkList (Δ : Globals) (sw : Option Bool) (Θ : Ctx) (ss : List statement)
      (ts : List C.stmt) : Checked (TypedList Δ sw Θ ss ts) :=
    match ss, ts with
    | [], [] => some ⟨.nil⟩
    | .DEFINITION (.DECDEF (ws, ns) _) :: ss, ts =>
        match hk : specified ws with
        | none => none
        | some k =>
          checkNames Δ k Θ ns ts >>= fun r =>
          checkList Δ sw r.scope ss r.rest >>= fun hs =>
          some ⟨r.eq ▸ .decl hk r.typed hs.down⟩
    | s :: ss, t :: ts =>
        checkStmt Δ sw Θ s t >>= fun h =>
        checkList Δ sw (Θ.past (size s)) ss ts >>= fun hs => some ⟨.cons h.down hs.down⟩
    | _, _ => none
  termination_by sizeOf ss
  decreasing_by all_goals simp_wf; omega
end

/-! ## Functions and units -/

mutual
/-- The stamps of the declarations in the text of a statement, in order. -/
def stamps : C.stmt → List Nat
  | .mk (.Sdecl d) _ => [d.id.stamp]
  | .mk (.Slabeled _ s) _ | .mk (.Swhile _ s) _ | .mk (.Sdowhile s _) _
  | .mk (.Sfor _ _ _ s) _ | .mk (.Sswitch _ s) _ => stamps s
  | .mk (.Sseq a b) _ | .mk (.Sif _ a b) _ => stamps a ++ stamps b
  | .mk (.Sblock ss) _ => stampsList ss
  | _ => []

def stampsList : List C.stmt → List Nat
  | [] => []
  | s :: ss => stamps s ++ stampsList ss
end

inductive TypedParams : Ctx → List (String × Kind) → List (C.ident × C.typ) → Ctx → Prop where
  | nil {Θ} : TypedParams Θ [] [] Θ
  | cons {Θ i k ps qs Ξ} : TypedParams (Θ.declare k i) ps qs Ξ →
      TypedParams Θ ((i.name, k) :: ps) ((i, ty k) :: qs) Ξ

def checkParams (Θ : Ctx) (ps : List (String × Kind)) (qs : List (C.ident × C.typ)) :
    Option {Ξ : Ctx // TypedParams Θ ps qs Ξ} :=
  match ps, qs with
  | [], [] => some ⟨Θ, .nil⟩
  | (x, k) :: ps, (i, .TInt k' []) :: qs =>
      if h : i.name = x ∧ k' = k then
        checkParams (Θ.declare k i) ps qs >>= fun hs =>
        some ⟨hs.val, by obtain ⟨rfl, rfl⟩ := h; exact .cons hs.property⟩
      else none
  | _, _ => none

/-- Elab adds `return 0` at the end of main, whose result is an int. -/
inductive TypedBody : String → Kind → C.stmt → C.stmt → Prop where
  | other {x k t} : x ≠ "main" → TypedBody x k t t
  | main {t l m} : TypedBody "main" .IInt t
      (.mk (.Sseq t (.mk (.Sreturn (some (.mk (.EConst (.CInt 0 .IInt "")) (ty .IInt)))) l)) m)

/-- The declared variables of a function, with its parameters, have
    distinct stamps. The functions in scope include the function itself. -/
inductive TypedFunction (Δ : Globals) (d : Function) (f : C.fundef) : Prop where
  | mk {Θ t} : CSemantics.Scalars.header f = true → f.fd_name.name = d.name →
      f.fd_ret = ty d.ret → f.fd_locals = [] → TypedParams {} d.params f.fd_params Θ →
      TypedBody d.name d.ret t f.fd_body → TypedStmt Δ none Θ d.body t →
      (f.fd_params.map (·.1.stamp) ++ stamps t).Nodup → TypedFunction Δ d f

def checkBody (x : String) (k : Kind) (b : C.stmt) :
    Option {t : C.stmt // TypedBody x k t b} :=
  if h : x = "main" then
    match k, b with
    | .IInt, .mk (.Sseq t (.mk (.Sreturn (some
        (.mk (.EConst (.CInt 0 .IInt "")) (.TInt .IInt [])))) _)) _ => some ⟨t, h ▸ .main⟩
    | _, _ => none
  else some ⟨b, .other h⟩

def isKind (k : Kind) : (t : C.typ) → Checked (t = ty k)
  | .TInt k' [] => if h : k' = k then some ⟨h ▸ rfl⟩ else none
  | _ => none

def checkFunction (Δ : Globals) (d : Function) (f : C.fundef) : Checked (TypedFunction Δ d f) :=
  verify (P := CSemantics.Scalars.header f = true) >>= fun header =>
  verify (P := f.fd_name.name = d.name) >>= fun name =>
  isKind d.ret f.fd_ret >>= fun ret =>
  if locals : f.fd_locals.isEmpty then
    checkParams {} d.params f.fd_params >>= fun ps =>
    checkBody d.name d.ret f.fd_body >>= fun b =>
    verify (P := (f.fd_params.map (·.1.stamp) ++ stamps b.val).Nodup) >>= fun distinct =>
    checkStmt Δ none ps.val d.body b.val >>= fun body =>
    some ⟨.mk header.down name.down ret.down (List.isEmpty_iff.mp locals) ps.property b.property
      body.down distinct.down⟩
  else none

/-- All declarations of a function have one type, and one identifier
    unless Elab drops them. -/
def Globals.enter (Δ : Globals) (x : String) (i : Option C.ident) (s : Sig) : Option Globals :=
  match Δ.find x with
  | none => some (⟨x, i, s⟩ :: Δ)
  | some g =>
      if g.sig = s ∧ (g.id = none ∨ i = none ∨ g.id = i) then
        some (⟨x, i.or g.id, s⟩ :: Δ)
      else none

/-- The storage class of a prototype does not matter. -/
inductive TypedProto (x : String) (s : Sig) : C.decl → C.ident → Prop where
  | mk {i ps sto} : i.name = x → sto = .Storage_extern ∨ sto = .Storage_default →
      ps.map paramKind = s.params.map some →
      TypedProto x s (.mk sto i (.TFun (ty s.ret) (some ps) false []) none) i

/-- The next definition is a declaration of x. -/
def declares (x : String) : C.program → Bool
  | ⟨.Gdecl d, _⟩ :: _ => d.id.name == x
  | _ => false

/-- The items in source order. The last index has all functions. Elab
    drops declarations of functions that no expression refers to. -/
inductive TypedUnit : Globals → List Item → C.program → Globals → Prop where
  | nil {Δ} : TypedUnit Δ [] [] Δ
  | declare {Δ Δ' Ξ x s is d i p l} : declares x (⟨.Gdecl d, l⟩ :: p) = true →
      TypedProto x s d i → Δ.enter x (some i) s = some Δ' → TypedUnit Δ' is p Ξ →
      TypedUnit Δ (.declare x s :: is) (⟨.Gdecl d, l⟩ :: p) Ξ
  | drop {Δ Δ' Ξ x s is p} : declares x p = false → Δ.enter x none s = some Δ' →
      TypedUnit Δ' is p Ξ → TypedUnit Δ (.declare x s :: is) p Ξ
  | define {Δ Δ' Ξ d is f p l} : Δ.enter d.name (some f.fd_name) d.sig = some Δ' →
      TypedFunction Δ' d f → TypedUnit Δ' is p Ξ →
      TypedUnit Δ (.define d :: is) (⟨.Gfundef f, l⟩ :: p) Ξ

/-- The typed semantics finds functions by stamp, so different functions
    have different stamps. -/
def Globals.Distinct (Δ : Globals) : Prop :=
  ∀ g ∈ Δ, ∀ h ∈ Δ, ∀ i ∈ g.id, ∀ j ∈ h.id, i.stamp = j.stamp → g.name = h.name

instance {Δ : Globals} : Decidable Δ.Distinct := by unfold Globals.Distinct; infer_instance

def checkProto (x : String) (s : Sig) (d : C.decl) :
    Option {i : C.ident // TypedProto x s d i} :=
  match d with
  | .mk sto i (.TFun (.TInt k []) (some ps) false []) none =>
      if h : k = s.ret ∧ i.name = x ∧ (sto = .Storage_extern ∨ sto = .Storage_default) ∧
          ps.map paramKind = s.params.map some then
        some ⟨i, by obtain ⟨rfl, name, sto, ps⟩ := h; exact .mk name sto ps⟩
      else none
  | _ => none

def checkUnit (Δ : Globals) (is : List Item) (p : C.program) :
    Option {Ξ : Globals // TypedUnit Δ is p Ξ} :=
  match is, p with
  | [], [] => some ⟨Δ, .nil⟩
  | .declare x s :: is, p =>
      if h : declares x p = true then
        match p with
        | ⟨.Gdecl d, _⟩ :: p =>
            checkProto x s d >>= fun i =>
            match he : Δ.enter x (some i.val) s with
            | none => none
            | some Δ' =>
                checkUnit Δ' is p >>= fun r =>
                some ⟨r.val, .declare h i.property he r.property⟩
        | _ => none
      else
        match he : Δ.enter x none s with
        | none => none
        | some Δ' =>
            checkUnit Δ' is p >>= fun r =>
            some ⟨r.val, .drop (Bool.eq_false_iff.mpr h) he r.property⟩
  | .define d :: is, ⟨.Gfundef f, _⟩ :: p =>
      match he : Δ.enter d.name (some f.fd_name) d.sig with
      | none => none
      | some Δ' =>
          checkFunction Δ' d f >>= fun h =>
          checkUnit Δ' is p >>= fun r =>
          some ⟨r.val, .define he h.down r.property⟩
  | _, _ => none

/-- The rules of C in `sourceUnit` are part of this. -/
inductive TypedProgram (src : List definition) (p : C.program) : Prop where
  | mk {is G Δ} : sourceItems src = some is → sourceUnit src = some G → TypedUnit [] is p Δ →
      Δ.Distinct → TypedProgram src p

def checkProgram (src : List definition) (p : C.program) : Checked (TypedProgram src p) :=
  match hs : sourceItems src, hu : sourceUnit src with
  | some is, some _ =>
      checkUnit [] is p >>= fun h =>
      verify (P := h.val.Distinct) >>= fun distinct =>
      some ⟨.mk hs hu h.property distinct.down⟩
  | _, _ => none

def validate (src : List definition) (p : C.program) : Bool := (checkProgram src p).isSome

theorem validate_typed {src p} (ok : validate src p = true) : TypedProgram src p :=
  checked_sound (c := checkProgram src p) ok

end LCC.Cparser.ElabProof.Scalars
