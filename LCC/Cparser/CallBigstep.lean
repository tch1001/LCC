/-
  Finite derivations for typed units with calls. No budget and no oracle
  occurs in the rules. A call is a premise like any other subexpression,
  so induction on a derivation covers recursion of the source program.
-/
import LCC.Cparser.CallSemantics
import LCC.Cfrontend.C2CLoopBigstep

namespace LCC.Cparser.CSemantics.Calls
open Loops (Flow Abrupt Again Leave)

mutual
/-- The value of an expression, given what its variables hold. -/
inductive Evaluates (E : Funs) : (Nat → Option Int32) → C.exp → Int32 → Prop where
  | const (σ n text) : Evaluates E σ ⟨.EConst (.CInt n .IInt text), intTy⟩ (I32.repr n)
  | var {σ id v} : σ id.stamp = some v → Evaluates E σ ⟨.EVar id, intTy⟩ v
  | unary {σ op a x v} : Evaluates E σ a x → unary op x = some v →
      Evaluates E σ ⟨.EUnop op a, intTy⟩ v
  /-- The first operand of && or || decides and the second is not evaluated. -/
  | short {σ op a b x v} : Evaluates E σ a x → binary op x (fun _ => none) = some v →
      Evaluates E σ ⟨.EBinop op a b intTy, intTy⟩ v
  | binary {σ op a b x y v} : Evaluates E σ a x → Evaluates E σ b y →
      binary op x (fun _ => some y) = some v → Evaluates E σ ⟨.EBinop op a b intTy, intTy⟩ v
  | condTrue {σ c a b x v} : Evaluates E σ c x → x ≠ I32.zero → Evaluates E σ a v →
      Evaluates E σ ⟨.EConditional c a b, intTy⟩ v
  | condFalse {σ c a b v} : Evaluates E σ c I32.zero → Evaluates E σ b v →
      Evaluates E σ ⟨.EConditional c a b, intTy⟩ v
  | cast {σ a v} : Evaluates E σ a v → Evaluates E σ ⟨.ECast intTy a, intTy⟩ v
  | call {σ id ps args vs v} : EvaluatesArgs E σ args vs → Invokes E id.stamp vs v →
      Evaluates E σ ⟨.ECall ⟨.EVar id, funTy ps⟩ args, intTy⟩ v

inductive EvaluatesArgs (E : Funs) : (Nat → Option Int32) → List C.exp → List Int32 → Prop where
  | nil (σ) : EvaluatesArgs E σ [] []
  | cons {σ a as v vs} : Evaluates E σ a v → EvaluatesArgs E σ as vs →
      EvaluatesArgs E σ (a :: as) (v :: vs)

/-- An expression statement stores a value or discards one. -/
inductive Effects (E : Funs) : Store → C.exp → Store → Prop where
  | assign {ρ e id rhs v τ} :
      lowerEffect e = ⟨.EBinop .Oassign ⟨.EVar id, intTy⟩ rhs intTy, intTy⟩ →
      Evaluates E (read ρ) rhs v → write ρ id.stamp v = some τ → Effects E ρ e τ
  | discard {ρ e v} : Evaluates E (read ρ) (lowerEffect e) v → Effects E ρ e ρ

inductive Declares (E : Funs) : Store → C.decl → Store → Prop where
  | slot {ρ id} : ρ.lookup id.stamp = none →
      Declares E ρ (.mk .Storage_auto id intTy none) ((id.stamp, none) :: ρ)
  | init {ρ id e v} : ρ.lookup id.stamp = none → Evaluates E (read ρ) e v →
      Declares E ρ (.mk .Storage_auto id intTy (some (.Init_single e))) ((id.stamp, some v) :: ρ)

inductive Clause (E : Funs) : Store → C.stmt → Store → Prop where
  | skip (ρ loc) : Clause E ρ ⟨.Sskip, loc⟩ ρ
  | effect {ρ e τ} (loc) : Effects E ρ e τ → Clause E ρ ⟨.Sdo e, loc⟩ τ

/-- The operations after the selected label. Later labels are passed. -/
inductive RunsArm (E : Funs) : Store → List SwitchOp → Outcome → Prop where
  | done (ρ) : RunsArm E ρ [] (.normal ρ)
  | stop (ρ ops) : RunsArm E ρ (.stop :: ops) (.normal ρ)
  | caseOf {ρ ops o} (n) : RunsArm E ρ ops o → RunsArm E ρ (.caseOf n :: ops) o
  | fallback {ρ ops o} : RunsArm E ρ ops o → RunsArm E ρ (.fallback :: ops) o
  | ret {ρ e v} (ops) : Evaluates E (read ρ) e v → RunsArm E ρ (.ret e :: ops) (.returned v)
  | effect {ρ e τ ops o} : Effects E ρ e τ → RunsArm E τ ops o → RunsArm E ρ (.effect e :: ops) o

inductive Executes (E : Funs) : Store → C.stmt → Flow → Prop where
  | skip (ρ loc) : Executes E ρ ⟨.Sskip, loc⟩ (.normal ρ)
  | effect {ρ e τ} (loc) : Effects E ρ e τ → Executes E ρ ⟨.Sdo e, loc⟩ (.normal τ)
  | decl {ρ d τ} (loc) : Declares E ρ d τ → Executes E ρ ⟨.Sdecl d, loc⟩ (.normal τ)
  | ret {ρ e v} (loc) : Evaluates E (read ρ) e v →
      Executes E ρ ⟨.Sreturn (some e), loc⟩ (.returned v)
  | switch {ρ e v body ops o} (loc) : Evaluates E (read ρ) e v → switchOps body = some ops →
      RunsArm E ρ (selectTarget v (defaultTarget ops) ops) o →
      Executes E ρ ⟨.Sswitch e body, loc⟩ (Loops.liftOutcome o)
  | block {ρ ss o} (loc) : ExecutesBlock E ρ ss o →
      Executes E ρ ⟨.Sblock ss, loc⟩ (ScopedLoops.leave ρ o)
  | stop (ρ loc) : Executes E ρ ⟨.Sbreak, loc⟩ (.broken ρ)
  | cont (ρ loc) : Executes E ρ ⟨.Scontinue, loc⟩ (.continued ρ)
  | seq {ρ s σ t o} (loc) : Executes E ρ s (.normal σ) → Executes E σ t o →
      Executes E ρ ⟨.Sseq s t, loc⟩ o
  | abrupt {ρ s o} (t loc) : Executes E ρ s o → Abrupt o → Executes E ρ ⟨.Sseq s t, loc⟩ o
  | ifTrue {ρ a x s o} (t loc) : Evaluates E (read ρ) a x → x ≠ I32.zero →
      Executes E ρ s o → Executes E ρ ⟨.Sif a s t, loc⟩ o
  | ifFalse {ρ a t o} (s loc) : Evaluates E (read ρ) a I32.zero →
      Executes E ρ t o → Executes E ρ ⟨.Sif a s t, loc⟩ o
  | whileFalse {ρ a} (s loc) : Evaluates E (read ρ) a I32.zero →
      Executes E ρ ⟨.Swhile a s, loc⟩ (.normal ρ)
  | whileExit {ρ a x s w o} (loc) : Evaluates E (read ρ) a x → x ≠ I32.zero →
      Executes E ρ s w → Leave w o → Executes E ρ ⟨.Swhile a s, loc⟩ o
  | whileNext {ρ a x s loc w σ o} : Evaluates E (read ρ) a x → x ≠ I32.zero →
      Executes E ρ s w → Again w σ → Executes E σ ⟨.Swhile a s, loc⟩ o →
      Executes E ρ ⟨.Swhile a s, loc⟩ o
  | doExit {ρ s w o} (a loc) : Executes E ρ s w → Leave w o →
      Executes E ρ ⟨.Sdowhile s a, loc⟩ o
  | doFalse {ρ s w σ a} (loc) : Executes E ρ s w → Again w σ →
      Evaluates E (read σ) a I32.zero → Executes E ρ ⟨.Sdowhile s a, loc⟩ (.normal σ)
  | doNext {ρ s w σ a x loc o} : Executes E ρ s w → Again w σ →
      Evaluates E (read σ) a x → x ≠ I32.zero → Executes E σ ⟨.Sdowhile s a, loc⟩ o →
      Executes E ρ ⟨.Sdowhile s a, loc⟩ o
  | forFalse {ρ i σ a} (j s loc) : Clause E ρ i σ → Evaluates E (read σ) a I32.zero →
      Executes E ρ ⟨.Sfor i a j s, loc⟩ (.normal σ)
  | forExit {ρ i σ a x s w o} (j loc) : Clause E ρ i σ → Evaluates E (read σ) a x →
      x ≠ I32.zero → Executes E σ s w → Leave w o → Executes E ρ ⟨.Sfor i a j s, loc⟩ o
  | forNext {ρ i σ a x s w τ j τ' loc o} : Clause E ρ i σ → Evaluates E (read σ) a x →
      x ≠ I32.zero → Executes E σ s w → Again w τ → Clause E τ j τ' →
      Executes E τ' ⟨.Sfor ⟨.Sskip, loc⟩ a j s, loc⟩ o → Executes E ρ ⟨.Sfor i a j s, loc⟩ o

/-- The statements of a block, before its locals are dropped. -/
inductive ExecutesBlock (E : Funs) : Store → List C.stmt → Flow → Prop where
  | nil (ρ) : ExecutesBlock E ρ [] (.normal ρ)
  | cons {ρ s σ ss o} : Executes E ρ s (.normal σ) → ExecutesBlock E σ ss o →
      ExecutesBlock E ρ (s :: ss) o
  | abrupt {ρ s o} (ss) : Executes E ρ s o → Abrupt o → ExecutesBlock E ρ (s :: ss) o

/-- A call that returns. The callee starts with its parameters and
    uninitialized locals only. -/
inductive Invokes (E : Funs) : Nat → List Int32 → Int32 → Prop where
  | intro {i f vs ρ v} : E.lookup i = some f → enter f vs = some ρ →
      Executes E ρ f.fd_body (.returned v) → Invokes E i vs v
end

/-- A finite run of the unique main. -/
def Derives (p : C.program) (r : Int32) : Prop :=
  ∃ f ρ, findMain p = some [f] ∧ enter f [] = some ρ ∧
    Executes (functions p) ρ f.fd_body (.returned r)

/-- Success at some budget. -/
def Returns (p : C.program) (r : Int32) : Prop := ∃ n, runProgram n p = some r

end LCC.Cparser.CSemantics.Calls
