/-
  LCC — Lean C Compiler

  A translation validator for elaborated C and the C-to-C emulation passes.
  The certificate compares symbolic terms, never the concrete result of
  evaluating main. Terms preserve evaluation of discarded expressions,
  short-circuiting, conditional control flow and uninitialised reads.
-/
import LCC.Cparser.CSemantics

namespace LCC.Cparser.TransformProof
open CSemantics

inductive Expr where
  | invalid
  | const (n : Int)
  | unop (op : C.unary_operator) (a : Expr)
  | binop (op : C.binary_operator) (a b : Expr)
  | cond (c a b : Expr)
  deriving DecidableEq, Repr

def Expr.value : Expr → Option Int32
  | .invalid => none
  | .const n => some (I32.repr n)
  | .unop op a => do unary op (← a.value)
  | .binop op a b => do binary op (← a.value) (fun _ => b.value)
  | .cond c a b => do if (← c.value) == I32.zero then b.value else a.value

/-- The map retains a key even for an uninitialised declaration. An invalid
    expression denotes an uninitialised or undeclared read. -/
abbrev Env := List (Nat × Expr)

def realize (σ : Env) : Store := σ.map fun p => (p.1, p.2.value)

theorem realize_cons (σ : Env) (i : Nat) (e : Expr) :
    realize ((i, e) :: σ) = (i, e.value) :: realize σ := rfl

theorem lookup_realize (σ : Env) (i : Nat) :
    (realize σ).lookup i = (σ.lookup i).map Expr.value := by
  induction σ with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨k, e⟩
    rw [realize_cons, List.lookup_cons, List.lookup_cons]
    cases i == k <;> simp [ih]

/-- Resolve variables by stamp. The textual spelling of integer constants
    and identifiers has no effect, and an int-to-int cast is the identity. -/
def reifyExp (σ : Env) : C.exp → Expr
  | .mk (.EConst (.CInt n .IInt _)) (.TInt .IInt []) => .const n
  | .mk (.EVar id) (.TInt .IInt []) => (σ.lookup id.stamp).getD .invalid
  | .mk (.EUnop op e) (.TInt .IInt []) => .unop op (reifyExp σ e)
  | .mk (.EBinop op a b (.TInt .IInt [])) (.TInt .IInt []) =>
      .binop op (reifyExp σ a) (reifyExp σ b)
  | .mk (.EConditional c t f) (.TInt .IInt []) =>
      .cond (reifyExp σ c) (reifyExp σ t) (reifyExp σ f)
  | .mk (.ECast (.TInt .IInt []) e) (.TInt .IInt []) => reifyExp σ e
  | _ => .invalid

theorem reifyExp_correct (σ : Env) (e : C.exp) :
    (reifyExp σ e).value = evalExp (read (realize σ)) e := by
  induction e using evalExp.induct with
  | case2 i =>
    rw [reifyExp, evalExp, CSemantics.read, lookup_realize]
    cases σ.lookup i.stamp <;> rfl
  | _ => simp_all [reifyExp, Expr.value, evalExp]

/-- A symbolic execution tree. 'demand' forces even an unused right-hand
    side to be defined, before executing its continuation. -/
inductive Code where
  | reject
  | ret (value : Expr)
  | demand (value : Expr) (next : Code)
  | branch (test : Expr) (t f : Code)
  | caseOf (test : Expr) (n : Int) (t f : Code)
  deriving DecidableEq, Repr

def Code.run : Code → Option Int32
  | .reject => none
  | .ret e => e.value
  | .demand e k => e.value >>= fun _ => k.run
  | .branch e t f => do if (← e.value) == I32.zero then f.run else t.run
  | .caseOf e n t f => do if (← e.value) == I32.repr n then t.run else f.run

abbrev Kont := Env → Code

def reifyCore (σ : Env) (k : Kont) : C.exp → Code
  | .mk (.EBinop .Oassign (.mk (.EVar id) (.TInt .IInt [])) rhs (.TInt .IInt []))
      (.TInt .IInt []) =>
      if (σ.lookup id.stamp).isSome then
        let e := reifyExp σ rhs
        .demand e (k ((id.stamp, e) :: σ))
      else .reject
  | e => .demand (reifyExp σ e) (k σ)

def reifyDo (σ : Env) (k : Kont) (e : C.exp) : Code :=
  reifyCore σ k (lowerEffect e)

def reifyDecl (σ : Env) (k : Kont) : C.decl → Code
  | .mk .Storage_auto id (.TInt .IInt []) init =>
      if (σ.lookup id.stamp).isNone then
        match init with
        | none => k ((id.stamp, .invalid) :: σ)
        | some (.Init_single e) =>
            let rhs := reifyExp σ e
            .demand rhs (k ((id.stamp, rhs) :: σ))
        | _ => .reject
      else .reject
  | _ => .reject

def finish (K : Store → Option Int32) : Option Outcome → Option Int32
  | some (.normal ρ) => K ρ
  | some (.returned n) => some n
  | none => none

def Agree (k : Kont) (K : Store → Option Int32) : Prop :=
  ∀ σ, (k σ).run = K (realize σ)

theorem reifyCore_correct (σ : Env) (k : Kont) (K : Store → Option Int32)
    (h : Agree k K) (e : C.exp) :
    (reifyCore σ k e).run = finish K (.normal <$> execCore (realize σ) e) := by
  unfold Agree at h
  unfold reifyCore execCore
  split
  · rename_i id rhs
    cases h1 : σ.lookup id.stamp <;> cases h2 : evalExp (read (realize σ)) rhs <;>
      simp [Code.run, reifyExp_correct, write, lookup_realize, h1, h2, finish, h,
        realize_cons]
  · cases h1 : evalExp (read (realize σ)) e <;>
      simp [Code.run, reifyExp_correct, h1, finish, h]

theorem reifyDo_correct (σ : Env) (k : Kont) (K : Store → Option Int32)
    (h : Agree k K) (e : C.exp) :
    (reifyDo σ k e).run = finish K (.normal <$> execExp (realize σ) e) :=
  reifyCore_correct σ k K h (lowerEffect e)

theorem reifyDecl_correct (σ : Env) (k : Kont) (K : Store → Option Int32)
    (h : Agree k K) (d : C.decl) :
    (reifyDecl σ k d).run = finish K (.normal <$> declare (realize σ) d) := by
  unfold Agree at h
  unfold reifyDecl declare
  split
  · rename_i id init
    cases h1 : σ.lookup id.stamp with
    | some e =>
      simp [Code.run, lookup_realize, h1, guard, finish]
      rfl
    | none =>
      cases init with
      | none =>
        simp [lookup_realize, h1, guard, finish, h]
        rfl
      | some i =>
        cases i with
        | Init_single e =>
          cases h2 : evalExp (read (realize σ)) e <;>
            simp [Code.run, reifyExp_correct, lookup_realize, h1, h2, guard, finish, h, realize_cons]
        | _ => simp [Code.run, lookup_realize, h1, guard, finish]
  · split
    · grind
    · rfl

/-- Reify an arm, including all subsequent fall-through statements. -/
def reifyArm (σ : Env) (k : Kont) : List SwitchOp → Code
  | [] | .stop :: _ => k σ
  | .caseOf _ :: rest | .fallback :: rest => reifyArm σ k rest
  | .ret e :: _ => .ret (reifyExp σ e)
  | .effect e :: rest => reifyDo σ (fun τ => reifyArm τ k rest) e

theorem reifyArm_correct (σ : Env) (k : Kont) (K : Store → Option Int32)
    (h : Agree k K) (ops : List SwitchOp) :
    (reifyArm σ k ops).run = finish K (runArm (realize σ) ops) := by
  induction ops generalizing σ with
  | nil => exact h σ
  | cons op ops ih =>
    cases op with
    | stop => exact h σ
    | caseOf | fallback => exact ih σ
    | ret e =>
      rw [reifyArm, Code.run, reifyExp_correct, runArm]
      cases evalExp (read (realize σ)) e <;> rfl
    | effect e =>
      rw [reifyArm, runArm, reifyDo_correct _ _
        (fun ρ => finish K (runArm ρ ops)) (fun τ => ih τ)]
      cases execExp (realize σ) e <;> rfl

/-- Emit tests against *every* case, leaving default for the unmatched path. -/
def reifyCases (σ : Env) (k : Kont) (test : Expr) (fallback : Code) :
    List SwitchOp → Code
  | [] => fallback
  | .caseOf n :: ops => .caseOf test n (reifyArm σ k ops) (reifyCases σ k test fallback ops)
  | _ :: ops => reifyCases σ k test fallback ops

theorem reifyCases_correct (σ : Env) (k : Kont) (K : Store → Option Int32)
    (h : Agree k K) (test : Expr) {v : Int32} (ht : test.value = some v)
    (fallback ops : List SwitchOp) :
    (reifyCases σ k test (reifyArm σ k fallback) ops).run =
      finish K (runArm (realize σ) (selectTarget v fallback ops)) := by
  induction ops with
  | nil => exact reifyArm_correct σ k K h _
  | cons op ops ih =>
    cases op with
    | caseOf n =>
      cases he : v == I32.repr n <;>
        simp [reifyCases, Code.run, ht, he, ih, -beq_iff_eq, selectTarget, reifyArm_correct σ k K h]
    | _ => exact ih

def reifySwitch (σ : Env) (k : Kont) (e : C.exp) (body : C.stmt) : Code :=
  match switchOps body with
  | none => .reject
  | some ops =>
    let test := reifyExp σ e
    .demand test (reifyCases σ k test (reifyArm σ k (defaultTarget ops)) ops)

theorem reifySwitch_correct (σ : Env) (k : Kont) (K : Store → Option Int32)
    (h : Agree k K) (e : C.exp) (body : C.stmt) :
    (reifySwitch σ k e body).run = finish K (evalSwitch (realize σ) e body) := by
  unfold reifySwitch evalSwitch
  rw [← reifyExp_correct]
  cases hv : (reifyExp σ e).value <;> cases ho : switchOps body <;>
    simp [Code.run, finish, hv]
  exact reifyCases_correct σ k K h _ hv _ _

mutual
  def reifyStmt (σ : Env) (k : Kont) : C.stmt → Code
    | .mk .Sskip _ => k σ
    | .mk (.Sdo e) _ => reifyDo σ k e
    | .mk (.Sdecl d) _ => reifyDecl σ k d
    | .mk (.Sreturn (some e)) _ => .ret (reifyExp σ e)
    | .mk (.Sseq a b) _ => reifyStmt σ (fun τ => reifyStmt τ k b) a
    | .mk (.Sif c t f) _ => .branch (reifyExp σ c) (reifyStmt σ k t) (reifyStmt σ k f)
    | .mk (.Sblock ss) _ => reifyBlock σ k ss
    | .mk (.Sswitch e body) _ => reifySwitch σ k e body
    | _ => .reject
  termination_by s => sizeOf s
  decreasing_by all_goals simp_wf; omega

  def reifyBlock (σ : Env) (k : Kont) : List C.stmt → Code
    | [] => k σ
    | s :: ss => reifyStmt σ (fun τ => reifyBlock τ k ss) s
  termination_by ss => sizeOf ss
  decreasing_by all_goals simp_wf; omega
end

theorem finish_seq (a : Option Outcome) (b : Store → Option Outcome)
    (K : Store → Option Int32) :
    finish K (seq a b) = finish (fun ρ => finish K (b ρ)) a := by
  cases a with
  | none => rfl
  | some o => cases o <;> rfl

def StatementSound (s : C.stmt) : Prop := ∀ σ k K, Agree k K →
    (reifyStmt σ k s).run = finish K (evalStmt (realize σ) s)

def BlockSound (ss : List C.stmt) : Prop := ∀ σ k K, Agree k K →
    (reifyBlock σ k ss).run = finish K (evalBlock (realize σ) ss)

theorem reifyStmt_correct (s : C.stmt) : StatementSound s := by
  suffices ∀ (ρ : Store) (s : C.stmt), StatementSound s from this [] s
  intro ρ s
  induction ρ, s using evalStmt.induct (motive2 := fun _ ss => BlockSound ss) with
  | case1 => intro σ k K h; rw [reifyStmt, evalStmt]; exact h σ
  | case2 => intro σ k K h; rw [reifyStmt, evalStmt]; exact reifyDo_correct σ k K h _
  | case3 => intro σ k K h; rw [reifyStmt, evalStmt]; exact reifyDecl_correct σ k K h _
  | case4 ρ e =>
    intro σ k K h
    rw [reifyStmt, evalStmt, Code.run, reifyExp_correct]
    cases evalExp (read (realize σ)) e <;> rfl
  | case5 _ a b _ ha hb =>
    intro σ k K h
    rw [reifyStmt, evalStmt, finish_seq]
    exact ha _ _ _ (fun τ => hb [] τ k K h)
  | case6 ρ c t f _ hf ht =>
    intro σ k K h
    rw [reifyStmt, evalStmt, Code.run, reifyExp_correct, ht σ k K h, hf σ k K h]
    cases evalExp (read (realize σ)) c with
    | none => rfl
    | some n => simp; split <;> rfl
  | case7 _ _ _ ih =>
    intro σ k K h
    rw [reifyStmt, evalStmt]
    exact ih σ k K h
  | case8 =>
    intro σ k K h
    rw [reifyStmt, evalStmt]
    exact reifySwitch_correct σ k K h _ _
  | case9 =>
    intro σ k K h
    simp_all only [reifyStmt, evalStmt, Code.run, finish]
  | case10 => intro σ k K h; rw [reifyBlock, evalBlock]; exact h σ
  | case11 _ s ss hs hss =>
    intro σ k K h
    rw [reifyBlock, evalBlock, finish_seq]
    exact hs _ _ _ (fun τ => hss [] τ k K h)

def reifyLocal (σ : Env) : C.decl → Option Env
  | .mk .Storage_auto id (.TInt .IInt []) none =>
      if (σ.lookup id.stamp).isNone then some ((id.stamp, .invalid) :: σ) else none
  | _ => none

theorem reifyLocal_correct (σ : Env) (d : C.decl) :
    (reifyLocal σ d).map realize = enterLocal (realize σ) d := by
  rcases d with ⟨sto, id, ty, init⟩
  cases init with
  | some i => simp [reifyLocal, enterLocal]
  | none =>
    simp only [enterLocal, C.decl.init, Option.isNone_none, if_true]
    cases sto <;> try rfl
    cases ty <;> try rfl
    rename_i ik attrs
    cases ik <;> try rfl
    cases attrs <;> try rfl
    cases h : σ.lookup id.stamp <;> simp [reifyLocal, declare, lookup_realize, h, guard] <;> rfl

theorem reifyLocals_correct (ds : List C.decl) (σ : Env) :
    (ds.foldlM reifyLocal σ).map realize = ds.foldlM enterLocal (realize σ) := by
  induction ds generalizing σ with
  | nil => rfl
  | cons d ds ih =>
    rw [List.foldlM_cons, List.foldlM_cons, ← reifyLocal_correct]
    cases reifyLocal σ d with
    | none => rfl
    | some τ => exact ih τ

/-- Frontend boundary including the unique definition, signature, and the
    separately declared locals introduced by Unblock. -/
def reifyMain (f : C.fundef) : Option Code := do
  guard (f.fd_name.name == "main" && f.fd_storage == .Storage_default &&
    !f.fd_inline && f.fd_attrib.isEmpty && f.fd_params.isEmpty && !f.fd_vararg)
  let .TInt .IInt [] := f.fd_ret | none
  let σ ← f.fd_locals.foldlM reifyLocal []
  return reifyStmt σ (fun _ => .reject) f.fd_body

def reifyProgram (p : C.program) : Option Code := do
  let [f] ← findMain p | none
  reifyMain f

theorem reifyMain_correct (f : C.fundef) :
    (reifyMain f).bind Code.run = evalMain f := by
  unfold reifyMain evalMain
  have hl : f.fd_locals.foldlM enterLocal [] =
      (f.fd_locals.foldlM reifyLocal []).map realize := (reifyLocals_correct _ []).symm
  rw [hl]
  unfold guard
  split
  · simp only [pure_bind]
    split
    · rename_i _ hret
      rw [hret]
      cases he : f.fd_locals.foldlM reifyLocal [] with
      | none => rfl
      | some σ =>
        have hs := reifyStmt_correct f.fd_body σ (fun _ => .reject) (fun _ => none)
          (fun _ => rfl)
        simp only [Option.map_some, bind, Option.bind, pure, hs]
        cases evalStmt (realize σ) f.fd_body with
        | none => rfl
        | some o => cases o <;> rfl
    · split <;> first | contradiction | rfl
  · rfl

theorem reifyProgram_correct (p : C.program) :
    (reifyProgram p).bind Code.run = evalProgram p := by
  unfold reifyProgram evalProgram
  cases findMain p with
  | none => rfl
  | some fs =>
    match fs with
    | [f] => exact reifyMain_correct f
    | [] | _ :: _ :: _ => rfl

def Expr.supported : Expr → Bool
  | .invalid => false
  | .const _ => true
  | .unop op a =>
      match op with
      | .Oplus | .Ominus | .Onot | .Olognot => a.supported
      | _ => false
  | .binop op a b =>
      match op with
      | .Oadd | .Osub | .Omul | .Oand | .Oor | .Oxor
      | .Oeq | .One | .Olt | .Ogt | .Ole | .Oge
      | .Odiv | .Omod | .Oshl | .Oshr | .Ologand | .Ologor | .Ocomma =>
          a.supported && b.supported
      | _ => false
  | .cond c t f => c.supported && t.supported && f.supported

def Code.supported : Code → Bool
  | .reject => false
  | .ret e => e.supported
  | .demand e k => e.supported && k.supported
  | .branch e t f | .caseOf e _ t f => e.supported && t.supported && f.supported

/-- Fail closed on unsupported syntax in either residual tree. The checker
    does not run either program or require their results as an input. -/
def validate (p q : C.program) : Bool :=
  match reifyProgram p, reifyProgram q with
  | some a, some b => a.supported && decide (a = b)
  | _, _ => false

theorem validate_eq {p q : C.program} (h : validate p q = true) :
    evalProgram p = evalProgram q := by
  rw [← reifyProgram_correct, ← reifyProgram_correct]
  unfold validate at h
  split at h
  · rename_i a b hp hq
    have hab : a = b := of_decide_eq_true (Bool.and_eq_true_iff.mp h).2
    rw [hp, hq, hab]
  · contradiction

theorem validate_sound {p q : C.program} (h : validate p q = true) {v : Int32}
    (hval : evalProgram p = some v) : evalProgram q = some v :=
  (validate_eq h).symm.trans hval

end LCC.Cparser.TransformProof
