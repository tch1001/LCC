/-
  Structured Cabs switches with pure closed int labels. The parser keeps
  case expressions. Elab inserts a cast and stores a signed integer beside
  the expression. Validate both pieces, including labels never selected.
-/
import LCC.Cparser.ElabEffects

namespace LCC.Cparser.ElabProof

inductive Outcome where
  | normal (ρ : SourceStore)
  | returned (v : Int32)

inductive ArmOp where
  | label (v : Int32)
  | fallback
  | effect (e : expression)
  | ret (e : expression)
  | stop

mutual
  def armOps : statement → Option (List ArmOp)
    | .NOP _ => some []
    | .BREAK _ => some [.stop]
    | .COMPUTATION e _ => some [.effect e]
    | .RETURN (some e) _ => some [.ret e]
    | .BLOCK ss _ => armsOps ss
    | .CASE c s _ => do
        let v ← evalExpr (fun _ => none) c
        return .label v :: (← armOps s)
    | .DEFAULT s _ => do return .fallback :: (← armOps s)
    | _ => none
  termination_by s => sizeOf s
  decreasing_by all_goals simp_wf; omega

  def armsOps : List statement → Option (List ArmOp)
    | [] => some []
    | s :: ss => do return (← armOps s) ++ (← armsOps ss)
  termination_by ss => sizeOf ss
  decreasing_by all_goals simp_wf; omega
end

def labelOf : ArmOp → Option (Option Int32)
  | .label v => some (some v)
  | .fallback => some none
  | _ => none

def uniqueLabels (s : statement) : Bool :=
  match armOps s with
  | some ops => decide (ops.filterMap labelOf).Nodup
  | none => false

def defaultArm : List ArmOp → List ArmOp
  | [] => []
  | .fallback :: ops => ops
  | _ :: ops => defaultArm ops

def selectArm (v : Int32) (other : List ArmOp) : List ArmOp → List ArmOp
  | [] => other
  | .label n :: ops => if v == n then ops else selectArm v other ops
  | _ :: ops => selectArm v other ops

def runArm (ρ : SourceStore) : List ArmOp → Option Outcome
  | [] | .stop :: _ => some (.normal ρ)
  | .label _ :: ops | .fallback :: ops => runArm ρ ops
  | .ret e :: _ => .returned <$> evalExpr (sourceEnv ρ) e
  | .effect e :: ops => do runArm (← evalComputation ρ e) ops

def evalSwitch (ρ : SourceStore) (c : expression) (body : statement) : Option Outcome := do
  let v ← evalExpr (sourceEnv ρ) c
  let ops ← armOps body
  runArm ρ (selectArm v (defaultArm ops) ops)

mutual
  inductive TypedArm (Γ : Scope) : statement → C.stmt → Prop where
    | skip {l k} : TypedArm Γ (.NOP l) (.mk .Sskip k)
    | stop {l k} : TypedArm Γ (.BREAK l) (.mk .Sbreak k)
    | ret {l k e e'} : IntExpr Γ e e' →
        TypedArm Γ (.RETURN (some e) l) (.mk (.Sreturn (some e')) k)
    | pure {l k e e'} : IntExpr Γ e e' →
        TypedArm Γ (.COMPUTATION e l) (.mk (.Sdo e') k)
    | update {l k e e'} : Update Γ e e' →
        TypedArm Γ (.COMPUTATION e l) (.mk (.Sdo e') k)
    | block {l k ss ts} : TypedArms Γ ss ts →
        TypedArm Γ (.BLOCK ss l) (.mk (.Sblock ts) k)
    | label {l k e e' s t n} : IntExpr [] e e' →
        evalExpr (fun _ => none) e = some (I32.repr n) →
        I32.signed (I32.repr n) = n → TypedArm Γ s t →
        TypedArm Γ (.CASE e s l)
          (.mk (.Slabeled (.Scase (.mk (.ECast intTy e') intTy) n) t) k)
    | fallback {l k s t} : TypedArm Γ s t →
        TypedArm Γ (.DEFAULT s l) (.mk (.Slabeled .Sdefault t) k)

  inductive TypedArms (Γ : Scope) : List statement → List C.stmt → Prop where
    | nil : TypedArms Γ [] []
    | cons {s t ss ts} : TypedArm Γ s t → TypedArms Γ ss ts →
        TypedArms Γ (s :: ss) (t :: ts)
end

mutual
  def checkArm (Γ : Scope) (s : statement) (t : C.stmt) : Checked (TypedArm Γ s t) :=
    match s, t with
    | .NOP _, .mk .Sskip _ => some ⟨.skip⟩
    | .BREAK _, .mk .Sbreak _ => some ⟨.stop⟩
    | .RETURN (some e) _, .mk (.Sreturn (some e')) _ =>
        checkExpr Γ e e' >>= fun he => some ⟨.ret he.down⟩
    | .COMPUTATION e _, .mk (.Sdo e') _ =>
        match checkUpdate Γ e e' with
        | some h => some ⟨.update h.down⟩
        | none => checkExpr Γ e e' >>= fun he => some ⟨.pure he.down⟩
    | .BLOCK ss _, .mk (.Sblock ts) _ =>
        checkArms Γ ss ts >>= fun h => some ⟨.block h.down⟩
    | .CASE e s _, .mk (.Slabeled (.Scase
        (.mk (.ECast (.TInt .IInt []) e') (.TInt .IInt [])) n) t) _ =>
        checkExpr [] e e' >>= fun he =>
        verify (P := evalExpr (fun _ => none) e = some (I32.repr n)) >>= fun value =>
        verify (P := I32.signed (I32.repr n) = n) >>= fun range =>
        checkArm Γ s t >>= fun h => some ⟨.label he.down value.down range.down h.down⟩
    | .DEFAULT s _, .mk (.Slabeled .Sdefault t) _ =>
        checkArm Γ s t >>= fun h => some ⟨.fallback h.down⟩
    | _, _ => none
  termination_by sizeOf s
  decreasing_by all_goals simp_wf; omega

  def checkArms (Γ : Scope) (ss : List statement) (ts : List C.stmt) : Checked (TypedArms Γ ss ts) :=
    match ss, ts with
    | [], [] => some ⟨.nil⟩
    | s :: ss, t :: ts =>
        checkArm Γ s t >>= fun h =>
        checkArms Γ ss ts >>= fun hs => some ⟨.cons h.down hs.down⟩
    | _, _ => none
  termination_by sizeOf ss
  decreasing_by all_goals simp_wf; omega
end

end LCC.Cparser.ElabProof
