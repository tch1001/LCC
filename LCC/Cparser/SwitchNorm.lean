/-
  LCC — Lean C Compiler
  Pure/state-threaded port of cparser/SwitchNorm.ml.

  Switch normalization is a C-to-C pass.  The OCaml implementation keeps
  the unstructured-switch flag and generated-label counter in global refs and
  uses assertions for impossible malformed switch bodies.  Lean threads the
  label counter explicitly, reports unsupported switches through Diagnostics,
  and uses total structural traversals with conservative fallback behavior for
  the assertion-only cases.
-/
import LCC.Cparser.C
import LCC.Cparser.Cutil
import LCC.Cparser.Diagnostics

namespace LCC.Cparser.SwitchNorm

open LCC.C
open LCC.Cparser
open LCC.Cparser.Cutil
open LCC.Cparser.Diagnostics

/-! ## Switch fragments -/

inductive switchlabel : Type where
  | Case (e : exp) (n : Int)
  | Default
deriving Repr, BEq

inductive switchbody : Type where
  | Label (l : switchlabel) (loc : location)
  | Stmt (s : stmt)
deriving Repr

private def flattenSwitch : stmt → List switchbody
  | ⟨.Sseq s1 s2, _⟩ => flattenSwitch s1 ++ flattenSwitch s2
  | ⟨.Slabeled (.Scase e n) s, loc⟩ =>
      .Label (.Case e n) loc :: flattenSwitch s
  | ⟨.Slabeled .Sdefault s, loc⟩ =>
      .Label .Default loc :: flattenSwitch s
  | ⟨.Slabeled (.Slabel label) s, loc⟩ =>
      .Stmt ⟨.Slabeled (.Slabel label) sskip, loc⟩ :: flattenSwitch s
  | s => [.Stmt s]

private def groupSwitch : List switchbody → stmt × List (switchlabel × location × stmt)
  | [] => (sskip, [])
  | .Label sw loc :: rest =>
      let (first, cases) := groupSwitch rest
      (sskip, (sw, loc, first) :: cases)
  | .Stmt s :: rest =>
      let (first, cases) := groupSwitch rest
      (sseq s.sloc s first, cases)

private def labelOfSwitchLabel : switchlabel → slabel
  | .Case e n => .Scase e n
  | .Default => .Sdefault

private def makeSLabeled (item : switchlabel × location × stmt) : stmt :=
  let (l, loc, s) := item
  ⟨.Slabeled (labelOfSwitchLabel l) s, loc⟩

private def makeSequence (sl : List stmt) : stmt :=
  sl.foldr (fun s acc => sseq LCC.Cparser.Cutil.no_loc s acc) sskip

private def makeNormalizedSwitch (e : exp)
    (cases : List (switchlabel × location × stmt)) : stmt_desc :=
  .Sswitch e (makeSequence (cases.map makeSLabeled))

private def allCasesAux : List switchlabel → stmt → List switchlabel
  | acc, ⟨.Sseq s1 s2, _⟩ => allCasesAux (allCasesAux acc s1) s2
  | acc, ⟨.Sif _ s1 s2, _⟩ => allCasesAux (allCasesAux acc s1) s2
  | acc, ⟨.Swhile _ s, _⟩ => allCasesAux acc s
  | acc, ⟨.Sdowhile s _, _⟩ => allCasesAux acc s
  | acc, ⟨.Sfor s1 _ s2 s3, _⟩ =>
      allCasesAux (allCasesAux (allCasesAux acc s1) s2) s3
  | acc, ⟨.Sswitch _ _, _⟩ => acc
  | acc, ⟨.Slabeled (.Scase e n) s, _⟩ =>
      allCasesAux (.Case e n :: acc) s
  | acc, ⟨.Slabeled .Sdefault s, _⟩ => allCasesAux (.Default :: acc) s
  | acc, ⟨.Slabeled (.Slabel _) s, _⟩ => allCasesAux acc s
  | acc, ⟨.Sblock _, _⟩ => acc
  | acc, _ => acc

private def allCases (s : stmt) : List switchlabel :=
  (allCasesAux [] s).reverse

private def findLabel (table : List (switchlabel × String))
    (sw : switchlabel) : Option String :=
  (table.find? (fun (candidate, _) => candidate == sw)).map (·.2)

private def substituteLabel (table : List (switchlabel × String)) : slabel → slabel
  | .Scase e n =>
      match findLabel table (.Case e n) with
      | some lbl => .Slabel lbl
      | none => .Scase e n
  | .Sdefault =>
      match findLabel table .Default with
      | some lbl => .Slabel lbl
      | none => .Sdefault
  | .Slabel lbl => .Slabel lbl

private def substituteCasesAux (table : List (switchlabel × String))
    (endLabel : String) (inLoop : Bool) : stmt → stmt
  | ⟨.Sseq s1 s2, loc⟩ =>
      ⟨.Sseq (substituteCasesAux table endLabel inLoop s1)
        (substituteCasesAux table endLabel inLoop s2), loc⟩
  | ⟨.Sif e s1 s2, loc⟩ =>
      ⟨.Sif e (substituteCasesAux table endLabel inLoop s1)
        (substituteCasesAux table endLabel inLoop s2), loc⟩
  | ⟨.Swhile e s, loc⟩ =>
      ⟨.Swhile e (substituteCasesAux table endLabel true s), loc⟩
  | ⟨.Sdowhile s e, loc⟩ =>
      ⟨.Sdowhile (substituteCasesAux table endLabel true s) e, loc⟩
  | ⟨.Sfor s1 e s2 s3, loc⟩ =>
      ⟨.Sfor (substituteCasesAux table endLabel inLoop s1) e
        (substituteCasesAux table endLabel inLoop s2)
        (substituteCasesAux table endLabel true s3), loc⟩
  | ⟨.Sbreak, loc⟩ =>
      ⟨if inLoop then .Sbreak else .Sgoto endLabel, loc⟩
  | ⟨.Slabeled label s, loc⟩ =>
      ⟨.Slabeled (substituteLabel table label)
        (substituteCasesAux table endLabel inLoop s), loc⟩
  | s@(⟨.Sblock _, _⟩) => s
  | s => s

private def substituteCases (table : List (switchlabel × String))
    (body : stmt) (endLabel : String) : stmt :=
  substituteCasesAux table endLabel false body

private def isSkipOrDebug : stmt → Bool
  | ⟨.Sseq a b, _⟩ => isSkipOrDebug a && isSkipOrDebug b
  | ⟨.Sskip, _⟩ => true
  | s => is_debug_stmt s

/-! ## Label state and transformation -/

structure LabelState where
  next : Nat := 0
deriving Repr, Inhabited

abbrev SwitchM (α : Type) := StateT LabelState Diagnostics.Diag α

private def runSwitchM (action : SwitchM α) : Diagnostics.Diag α :=
  (action {}).map (·.1)

private def liftDiag (action : Diagnostics.Diag α) : SwitchM α :=
  fun state => do
    let value ← action
    pure (value, state)

private def genLabel : SwitchM String := do
  let state ← get
  let next := state.next + 1
  set ({ next := next } : LabelState)
  return s!"@{next}"

private def normalizeSwitch (supportUnstructured : Bool) (loc : location)
    (e : exp) (body : stmt) : SwitchM stmt_desc := do
  let (init, cases) := groupSwitch (flattenSwitch body)
  let allcases := allCases body
  if isSkipOrDebug init && cases.length == allcases.length then
    return makeNormalizedSwitch e cases
  else
    if !supportUnstructured then
      liftDiag (Diagnostics.error loc
        "unsupported feature: non-structured 'switch' statement (consider adding option [-funstructured-switch])")
    let caseTable ← allcases.mapM (fun sw => do
      let label ← genLabel
      return (sw, label))
    let endLabel ← genLabel
    let newBody := substituteCases caseTable body endLabel
    let gotoCase (item : switchlabel × String) : switchlabel × location × stmt :=
      let (sw, label) := item
      (sw, LCC.Cparser.Cutil.no_loc,
        ⟨.Sgoto label, LCC.Cparser.Cutil.no_loc⟩)
    let caseTable' :=
      if caseTable.any (fun (sw, _) => sw == .Default) then caseTable
      else (.Default, endLabel) :: caseTable
    let switchStmt : stmt :=
      ⟨makeNormalizedSwitch e (caseTable'.map gotoCase), loc⟩
    let endStmt : stmt :=
      ⟨.Slabeled (.Slabel endLabel) sskip, LCC.Cparser.Cutil.no_loc⟩
    return .Sseq switchStmt
      (sseq LCC.Cparser.Cutil.no_loc newBody endStmt)

private def transformStmt (supportUnstructured : Bool) : stmt → SwitchM stmt
  | ⟨.Sseq s1 s2, loc⟩ => do
      return ⟨.Sseq (← transformStmt supportUnstructured s1)
        (← transformStmt supportUnstructured s2), loc⟩
  | ⟨.Sif e s1 s2, loc⟩ => do
      return ⟨.Sif e (← transformStmt supportUnstructured s1)
        (← transformStmt supportUnstructured s2), loc⟩
  | ⟨.Swhile e s1, loc⟩ =>
      return ⟨.Swhile e (← transformStmt supportUnstructured s1), loc⟩
  | ⟨.Sdowhile s1 e, loc⟩ =>
      return ⟨.Sdowhile (← transformStmt supportUnstructured s1) e, loc⟩
  | ⟨.Sfor s1 e s2 s3, loc⟩ => do
      return ⟨.Sfor (← transformStmt supportUnstructured s1) e
        (← transformStmt supportUnstructured s2)
        (← transformStmt supportUnstructured s3), loc⟩
  | ⟨.Sswitch e s1, loc⟩ => do
      let body ← transformStmt supportUnstructured s1
      return ⟨(← normalizeSwitch supportUnstructured loc e body), loc⟩
  | ⟨.Slabeled l s1, loc⟩ =>
      return ⟨.Slabeled l (← transformStmt supportUnstructured s1), loc⟩
  | ⟨.Sblock sl, loc⟩ =>
      return ⟨.Sblock (← sl.mapM (transformStmt supportUnstructured)), loc⟩
  | s => return s

private def transformFundef (supportUnstructured : Bool) (f : fundef) : SwitchM fundef := do
  return { f with fd_body := ← transformStmt supportUnstructured f.fd_body }

private def transformGlobal (supportUnstructured : Bool) : globdecl → SwitchM globdecl
  | ⟨.Gfundef f, loc⟩ => do
      let f' ← transformFundef supportUnstructured f
      return ⟨.Gfundef f', loc⟩
  | g => return g

private def transformProgram (supportUnstructured : Bool) : List globdecl →
    SwitchM (List globdecl)
  | [] => return []
  | g :: rest => do
      let g' ← transformGlobal supportUnstructured g
      let rest' ← transformProgram supportUnstructured rest
      return g' :: rest'

/-! ## Entry point -/

def program (unstructured : Bool) (p : List globdecl) :
    Diagnostics.Diag (List globdecl) :=
  runSwitchM (transformProgram unstructured p)

/-! ## Regression tests -/

private def deeplyNestedSkips : Nat → stmt
  | 0 => sskip
  | n + 1 => ⟨.Sseq sskip (deeplyNestedSkips n), LCC.Cparser.Cutil.no_loc⟩

private def deeplyNestedCases : Nat → stmt
  | 0 => sskip
  | n + 1 =>
      ⟨.Slabeled (.Scase default 0) (deeplyNestedCases n),
        LCC.Cparser.Cutil.no_loc⟩

private def countNestedCases : stmt → Nat
  | ⟨.Slabeled (.Scase _ _) s, _⟩ => countNestedCases s + 1
  | ⟨.Slabeled _ s, _⟩ => countNestedCases s
  | _ => 0

-- These guards exceed the former 10,000-step cutoff.
#guard isSkipOrDebug (deeplyNestedSkips 10001)
#guard
  let body := deeplyNestedCases 10001
  (flattenSwitch body).length == 10002 &&
    (allCases body).length == 10001 &&
    countNestedCases
      (substituteCases [(.Case default 0, "@case")] body "@end") == 0

end LCC.Cparser.SwitchNorm
