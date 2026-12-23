/-
  The symbolic computation common to a typed function before and after
  the C-to-C passes. Variables and callees are stamps, blocks and explicit
  sequences agree up to skips in a block spine, and a switch is the list
  of its operations. The tree is independent of names and spellings.
-/
import LCC.Cparser.CallFuel
import LCC.Cparser.LoopScopeModel

namespace LCC.Cparser.CSemantics.Calls.Proof
open Loops (Flow liftOutcome)
open LoopProof (State Exit put project Live Includes Matches Ready Realizes)

inductive Term where
  | invalid
  | lit (n : Int)
  | var (i : Nat)
  | un (op : C.unary_operator) (a : Term)
  | bin (op : C.binary_operator) (a b : Term)
  | cond (c a b : Term)
  | call (i : Nat) (args : List Term)
  deriving Repr

mutual
def Term.eval (φ : Oracle) (σ : State) : Term → Option Int32
  | .invalid => none
  | .lit n => some (I32.repr n)
  | .var i => σ i
  | .un op a => do unary op (← a.eval φ σ)
  | .bin op a b => do binary op (← a.eval φ σ) (fun _ => b.eval φ σ)
  | .cond c a b => do if (← c.eval φ σ) == I32.zero then b.eval φ σ else a.eval φ σ
  | .call i args => do φ i (← evalTerms φ σ args)

def evalTerms (φ : Oracle) (σ : State) : List Term → Option (List Int32)
  | [] => some []
  | a :: as => do
      let v ← a.eval φ σ
      let vs ← evalTerms φ σ as
      return v :: vs
end

mutual
def term : C.exp → Term
  | .mk (.EConst (.CInt n .IInt _)) (.TInt .IInt []) => .lit n
  | .mk (.EVar id) (.TInt .IInt []) => .var id.stamp
  | .mk (.EUnop op e) (.TInt .IInt []) => .un op (term e)
  | .mk (.EBinop op a b (.TInt .IInt [])) (.TInt .IInt []) => .bin op (term a) (term b)
  | .mk (.EConditional c a b) (.TInt .IInt []) => .cond (term c) (term a) (term b)
  | .mk (.ECast (.TInt .IInt []) a) (.TInt .IInt []) => term a
  | .mk (.ECall (.mk (.EVar id) (.TFun (.TInt .IInt []) (some _) false [])) args)
      (.TInt .IInt []) => .call id.stamp (terms args)
  | _ => .invalid

def terms : List C.exp → List Term
  | [] => []
  | a :: as => term a :: terms as
end

theorem term_terms_eval (φ : Oracle) (σ : State) :
    (∀ a, (term a).eval φ σ = evalExp φ σ a) ∧
    (∀ as, evalTerms φ σ (terms as) = evalArgs φ σ as) := by
  apply evalExp.mutual_induct
  case case1 => intro n t; rw [term, Term.eval, evalExp]
  case case2 => intro id; rw [term, Term.eval, evalExp]
  case case3 => intro op e ih; rw [term, Term.eval, evalExp, ih]
  case case4 => intro op a b iha ihb; rw [term, Term.eval, evalExp, iha, ihb]
  case case5 => intro c t f ihc ihf iht; rw [term, Term.eval, evalExp, ihc, ihf, iht]
  case case6 => intro e ih; rw [term, evalExp, ih]
  case case7 => intro id ps args ih; rw [term, Term.eval, evalExp, ih]
  case case8 =>
    intro e h₁ h₂ h₃ h₄ h₅ h₆ h₇
    rw [term, evalExp, Term.eval]
    all_goals assumption
  case case9 => rw [terms, evalTerms, evalArgs]
  case case10 => intro a as iha ihas; rw [terms, evalTerms, evalArgs, iha, ihas]

@[simp] theorem term_eval (φ : Oracle) (σ : State) (a : C.exp) :
    (term a).eval φ σ = evalExp φ σ a := (term_terms_eval φ σ).1 a

def Term.truth (φ : Oracle) (a : Term) (σ : State) : Option Bool :=
  (a.eval φ σ).map (· != I32.zero)

@[simp] theorem term_test (φ : Oracle) (ρ : Store) (a : C.exp) :
    (term a).truth φ (read ρ) = test φ ρ a := by simp [Term.truth, test]

/-! ## Actions -/

inductive Act where
  | invalid
  | skip
  | demand (a : Term)
  | assign (i : Nat) (a : Term)
  deriving Repr

def Act.exec (φ : Oracle) (σ : State) : Act → Option State
  | .invalid => none
  | .skip => some σ
  | .demand a => do
    let _ ← a.eval φ σ
    return σ
  | .assign i a => do return put σ i (← a.eval φ σ)

def core : C.exp → Act
  | .mk (.EBinop .Oassign (.mk (.EVar id) (.TInt .IInt [])) a (.TInt .IInt [])) (.TInt .IInt []) =>
      .assign id.stamp (term a)
  | a => .demand (term a)

def effect (e : C.exp) : Act := core (lowerEffect e)

def clause : C.stmt → Act
  | ⟨.Sskip, _⟩ => .skip
  | ⟨.Sdo e, _⟩ => effect e
  | _ => .invalid

def initializer : C.decl → Act
  | .mk .Storage_auto id (.TInt .IInt []) (some (.Init_single e)) => .assign id.stamp (term e)
  | .mk .Storage_auto _ (.TInt .IInt []) none => .skip
  | _ => .invalid

/-- An assignment needs a slot that exists for the whole activation. -/
def Act.valid (ids : List Nat) : Act → Bool
  | .invalid => false
  | .assign i _ => ids.contains i
  | _ => true

/-! ## Statements -/

inductive Op where
  | caseOf (n : Int)
  | fallback
  | effect (a : Act)
  | ret (a : Term)
  | stop
  deriving Repr

def lowerOp : SwitchOp → Op
  | .caseOf n => .caseOf n
  | .fallback => .fallback
  | .effect e => .effect (effect e)
  | .ret e => .ret (term e)
  | .stop => .stop

def defaultOps : List Op → List Op
  | [] => []
  | .fallback :: rest => rest
  | _ :: rest => defaultOps rest

def selectOps (v : Int32) (otherwise : List Op) : List Op → List Op
  | [] => otherwise
  | .caseOf n :: rest => if v == I32.repr n then rest else selectOps v otherwise rest
  | _ :: rest => selectOps v otherwise rest

theorem defaultOps_map (ops : List SwitchOp) :
    defaultOps (ops.map lowerOp) = (defaultTarget ops).map lowerOp := by
  induction ops with
  | nil => rfl
  | cons op ops ih => cases op <;> first | exact ih | rfl

theorem selectOps_map (v : Int32) (other ops : List SwitchOp) :
    selectOps v (other.map lowerOp) (ops.map lowerOp) = (selectTarget v other ops).map lowerOp := by
  induction ops with
  | nil => rfl
  | cons op ops ih =>
    cases op with
    | caseOf n =>
      simp only [List.map_cons, lowerOp, selectOps, selectTarget]
      split
      · rfl
      · exact ih
    | _ => exact ih

def runOps (φ : Oracle) (σ : State) : List Op → Option Exit
  | [] | .stop :: _ => some (.normal σ)
  | .caseOf _ :: rest | .fallback :: rest => runOps φ σ rest
  | .ret a :: _ => Exit.returned <$> a.eval φ σ
  | .effect a :: rest => do runOps φ (← a.exec φ σ) rest

inductive Code where
  | bad
  | atom (a : Act)
  | stop
  | cont
  | ret (a : Term)
  | seq (x y : Code)
  | branch (a : Term) (t f : Code)
  | switch (a : Term) (ops : List Op)
  | wh (a : Term) (b : Code)
  | post (b : Code) (a : Term)
  | loop (i : Act) (a : Term) (j : Act) (b : Code)
  deriving Repr

/-- Unblock joins the statements of a block with a sequence that drops
    neutral skips. -/
def cons (x y : Code) : Code :=
  match x, y with
  | .atom .skip, _ => y
  | _, .atom .skip => x
  | _, _ => .seq x y

mutual
def lower : C.stmt → Code
  | ⟨.Sskip, _⟩ => .atom .skip
  | ⟨.Sdo e, _⟩ => .atom (effect e)
  | ⟨.Sdecl d, _⟩ => .atom (initializer d)
  | ⟨.Sbreak, _⟩ => .stop
  | ⟨.Scontinue, _⟩ => .cont
  | ⟨.Sreturn (some a), _⟩ => .ret (term a)
  | ⟨.Sseq s t, _⟩ => .seq (lower s) (lower t)
  | ⟨.Sblock ss, _⟩ => lowerBlock ss
  | ⟨.Sif a t f, _⟩ => .branch (term a) (lower t) (lower f)
  | ⟨.Sswitch a body, _⟩ =>
      match switchOps body with
      | some ops => .switch (term a) (ops.map lowerOp)
      | none => .bad
  | ⟨.Swhile a b, _⟩ => .wh (term a) (lower b)
  | ⟨.Sdowhile b a, _⟩ => .post (lower b) (term a)
  | ⟨.Sfor i a j b, _⟩ => .loop (clause i) (term a) (clause j) (lower b)
  | _ => .bad

def lowerBlock : List C.stmt → Code
  | [] => .atom .skip
  | s :: ss => cons (lower s) (lowerBlock ss)
end

/-- The result of the pass has no blocks or declarations. Each written
    local has a slot from the function header. -/
def target (ids : List Nat) : C.stmt → Bool
  | ⟨.Sskip, _⟩ | ⟨.Sbreak, _⟩ | ⟨.Scontinue, _⟩ | ⟨.Sreturn (some _), _⟩ => true
  | ⟨.Sdo e, _⟩ => (effect e).valid ids
  | ⟨.Sseq s t, _⟩ | ⟨.Sif _ s t, _⟩ => target ids s && target ids t
  | ⟨.Swhile _ b, _⟩ | ⟨.Sdowhile b _, _⟩ => target ids b
  | ⟨.Sfor i _ j b, _⟩ => (clause i).valid ids && (clause j).valid ids && target ids b
  | ⟨.Sswitch _ body, _⟩ =>
      match switchOps body with
      | some ops => ops.all fun
          | .effect e => (effect e).valid ids
          | _ => true
      | none => false
  | _ => false

/-- The budget bounds the depth of the common tree. -/
def run (φ : Oracle) : Nat → State → Code → Option Exit
  | 0, _, _ => none
  | n + 1, σ, c =>
    match c with
    | .bad => none
    | .atom a => Exit.normal <$> a.exec φ σ
    | .stop => some (.broken σ)
    | .cont => some (.continued σ)
    | .ret a => Exit.returned <$> a.eval φ σ
    | .seq x y => do (← run φ n σ x).next (fun τ => run φ n τ y)
    | .branch a t f => do if ← a.truth φ σ then run φ n σ t else run φ n σ f
    | .switch a ops => do
      let v ← a.eval φ σ
      runOps φ σ (selectOps v (defaultOps ops) ops)
    | .wh a b => do
      if ← a.truth φ σ then (← run φ n σ b).again (fun τ => run φ n τ c)
      else return .normal σ
    | .post b a => do
      (← run φ n σ b).again fun τ => do
        if ← a.truth φ τ then run φ n τ c else return .normal τ
    | .loop i a j b => do
      let τ ← i.exec φ σ
      if ← a.truth φ τ then
        (← run φ n τ b).again fun μ => do
          run φ n (← j.exec φ μ) (.loop .skip a j b)
      else return .normal τ

mutual
/-- The extra depth when a block becomes nested sequences. It does not
    depend on the number of iterations of a loop. -/
def extra : C.stmt → Nat
  | ⟨.Sseq s t, _⟩ | ⟨.Sif _ s t, _⟩ => max (extra s) (extra t)
  | ⟨.Sblock ss, _⟩ => extraBlock ss
  | ⟨.Swhile _ b, _⟩ | ⟨.Sdowhile b _, _⟩ | ⟨.Sfor _ _ _ b, _⟩ => extra b
  | _ => 0

def extraBlock : List C.stmt → Nat
  | [] => 0
  | s :: ss => max (extra s) (extraBlock ss) + 1
end

/-! ## Decidable agreement

  A comparison succeeds only on supported trees. An invalid term does not
  agree even with itself, so unsupported code in an untaken branch fails. -/

def unaryOk : C.unary_operator → Bool
  | .Oplus | .Ominus | .Onot | .Olognot => true
  | _ => false

mutual
def Term.same : Term → Term → Bool
  | .lit m, .lit n => m == n
  | .var i, .var j => i == j
  | .un p a, .un q b => p == q && unaryOk p && a.same b
  | .bin p a b, .bin q c d => p == q && arithmetic p && a.same c && b.same d
  | .cond a b c, .cond d e f => a.same d && b.same e && c.same f
  | .call i as, .call j bs => i == j && sameTerms as bs
  | _, _ => false

def sameTerms : List Term → List Term → Bool
  | [], [] => true
  | a :: as, b :: bs => a.same b && sameTerms as bs
  | _, _ => false
end

mutual
theorem Term.same_eq : ∀ {a b : Term}, a.same b → a = b
  | .lit _, b, h => by
    cases b <;> simp_all [Term.same]
  | .var _, b, h => by
    cases b <;> simp_all [Term.same]
  | .invalid, b, h => by
    cases b <;> simp_all [Term.same]
  | .un _ a, b, h => by
    cases b <;> simp only [Term.same, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1.1, Term.same_eq h.2]
  | .bin _ _ _, b, h => by
    cases b <;> simp only [Term.same, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1.1.1, Term.same_eq h.1.2, Term.same_eq h.2]
  | .cond _ _ _, b, h => by
    cases b <;> simp only [Term.same, Bool.false_eq_true, Bool.and_eq_true] at h
    rw [Term.same_eq h.1.1, Term.same_eq h.1.2, Term.same_eq h.2]
  | .call _ _, b, h => by
    cases b <;> simp only [Term.same, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1, sameTerms_eq h.2]

theorem sameTerms_eq : ∀ {as bs : List Term}, sameTerms as bs → as = bs
  | [], bs, h => by cases bs <;> simp_all [sameTerms]
  | _ :: _, bs, h => by
    cases bs <;> simp only [sameTerms, Bool.false_eq_true, Bool.and_eq_true] at h
    rw [Term.same_eq h.1, sameTerms_eq h.2]
end

def Act.same : Act → Act → Bool
  | .skip, .skip => true
  | .demand a, .demand b => a.same b
  | .assign i a, .assign j b => i == j && a.same b
  | _, _ => false

theorem Act.same_eq {a b : Act} (h : a.same b) : a = b := by
  unfold Act.same at h
  split at h <;> try simp only [Bool.and_eq_true, beq_iff_eq] at h
  · rfl
  · rw [Term.same_eq h]
  · rw [h.1, Term.same_eq h.2]
  · contradiction

def Op.same : Op → Op → Bool
  | .caseOf m, .caseOf n => m == n
  | .fallback, .fallback | .stop, .stop => true
  | .effect a, .effect b => a.same b
  | .ret a, .ret b => a.same b
  | _, _ => false

theorem Op.same_eq {a b : Op} (h : a.same b) : a = b := by
  unfold Op.same at h
  split at h <;> try simp only [beq_iff_eq] at h
  · rw [h]
  · rfl
  · rfl
  · rw [Act.same_eq h]
  · rw [Term.same_eq h]
  · contradiction

def sameOps : List Op → List Op → Bool
  | [], [] => true
  | a :: as, b :: bs => a.same b && sameOps as bs
  | _, _ => false

theorem sameOps_eq {as bs : List Op} (h : sameOps as bs) : as = bs := by
  induction as generalizing bs with
  | nil => cases bs <;> first | rfl | contradiction
  | cons a as ih =>
    cases bs with
    | nil => contradiction
    | cons b bs =>
      rw [sameOps, Bool.and_eq_true] at h
      rw [Op.same_eq h.1, ih h.2]

def Code.same : Code → Code → Bool
  | .atom a, .atom b => a.same b
  | .stop, .stop | .cont, .cont => true
  | .ret a, .ret b => a.same b
  | .seq x y, .seq z w => x.same z && y.same w
  | .branch a x y, .branch b z w => a.same b && x.same z && y.same w
  | .switch a xs, .switch b ys => a.same b && sameOps xs ys
  | .wh a x, .wh b y => a.same b && x.same y
  | .post x a, .post y b => x.same y && a.same b
  | .loop i a j x, .loop k b l y => i.same k && a.same b && j.same l && x.same y
  | _, _ => false

theorem Code.same_eq {x y : Code} (h : x.same y) : x = y := by
  induction x generalizing y <;> cases y <;>
    simp only [Code.same, Bool.false_eq_true, Bool.and_eq_true] at h
  case atom => rw [Act.same_eq h]
  case stop | cont => rfl
  case ret => rw [Term.same_eq h]
  case seq ih₁ ih₂ _ _ => rw [ih₁ h.1, ih₂ h.2]
  case branch ih₁ ih₂ _ _ _ => rw [Term.same_eq h.1.1, ih₁ h.1.2, ih₂ h.2]
  case switch => rw [Term.same_eq h.1, sameOps_eq h.2]
  case wh ih _ _ => rw [Term.same_eq h.1, ih h.2]
  case post ih _ _ => rw [ih h.1, Term.same_eq h.2]
  case loop ih _ _ _ _ =>
    rw [Act.same_eq h.1.1.1, Term.same_eq h.1.1.2, Act.same_eq h.1.2, ih h.2]

end LCC.Cparser.CSemantics.Calls.Proof
