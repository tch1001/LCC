/-
  LCC — Lean C Compiler
  Direct proof of the structured branch of SwitchNorm. No comparison of
  the input and output trees or evaluated answers is required.
-/
import LCC.Cparser.CSemantics
import LCC.Cparser.SwitchNorm

namespace LCC.Cparser.SwitchNorm
open LCC.C CSemantics Cutil

private theorem append_assoc (x y z : SwitchCode) :
    appendSwitch (appendSwitch x y) z = appendSwitch x (appendSwitch y z) := by
  cases x <;> cases y <;> cases z <;> simp [appendSwitch]

private theorem append_empty (x : SwitchCode) : appendSwitch x (some []) = x := by
  cases x <;> simp [appendSwitch]

private theorem empty_append (x : SwitchCode) : appendSwitch (some []) x = x := by
  cases x <;> rfl

/-- The smart constructor drops skips and prepends to existing blocks.
    Both special cases preserve the linear instruction stream. -/
theorem switchOps_sseq (loc : location) (a b : stmt) :
    switchOps (sseq loc a b) = appendSwitch (switchOps a) (switchOps b) := by
  rcases a with ⟨da, la⟩
  rcases b with ⟨db, lb⟩
  simp only [sseq, stmt.sdesc]
  split
  · rw [switchOps, empty_append]
  · rw [switchOps, append_empty]
  · rw [switchOps, blockOps, switchOps]
  · rw [switchOps]

private def labelOp : switchlabel → SwitchOp
  | .Case _ n => .caseOf n
  | .Default => .fallback

private def pieces : List switchbody → SwitchCode
  | [] => some []
  | .Stmt s :: rest => appendSwitch (switchOps s) (pieces rest)
  | .Label l _ :: rest => appendSwitch (some [labelOp l]) (pieces rest)

private theorem pieces_append (a b : List switchbody) :
    pieces (a ++ b) = appendSwitch (pieces a) (pieces b) := by
  induction a with
  | nil => simp [pieces, empty_append]
  | cons s rest ih => cases s <;> simp [pieces, ih, append_assoc]

private theorem flatten_ops (s : stmt) :
    pieces (flattenSwitch s) = switchOps s := by
  induction s using flattenSwitch.induct with
  | case1 _ _ _ ha hb => rw [flattenSwitch, pieces_append, ha, hb, switchOps]
  | case2 _ _ _ _ ih => rw [flattenSwitch, pieces, labelOp, ih, switchOps]
  | case3 _ _ ih => rw [flattenSwitch, pieces, labelOp, ih, switchOps]
  | case4 => simp [flattenSwitch, pieces, switchOps, appendSwitch]
  | case5 => simp_all [flattenSwitch, pieces, append_empty]

private abbrev Cases := List (switchlabel × location × stmt)

private def sequence (cs : Cases) := makeSequence (cs.map makeSLabeled)

private theorem sequence_cons (l : switchlabel) (loc : location) (s : stmt)
    (cs : Cases) : switchOps (sequence ((l, loc, s) :: cs)) =
    appendSwitch (some [labelOp l]) (appendSwitch (switchOps s) (switchOps (sequence cs))) := by
  change switchOps (sseq no_loc (makeSLabeled (l, loc, s)) (sequence cs)) = _
  cases l <;> simp [switchOps_sseq, makeSLabeled, labelOfSwitchLabel, labelOp, switchOps, append_assoc]

/-- The statements preceding the first label plus the grouped cases
    reconstruct exactly the source stream, down to the expression operands. -/
private theorem group_ops (xs : List switchbody) :
    pieces xs = appendSwitch (switchOps (groupSwitch xs).1)
      (switchOps (sequence (groupSwitch xs).2)) := by
  induction xs with
  | nil => simp [pieces, groupSwitch, switchOps, sskip, sequence, makeSequence, empty_append]
  | cons item xs ih =>
    cases item with
    | Label l loc =>
      simp [pieces, groupSwitch, ih, sskip, switchOps, sequence_cons, empty_append]
    | Stmt s =>
      simp [pieces, groupSwitch, ih, switchOps_sseq, append_assoc]


private def dispatch (v : Int32) (ops : SwitchCode) : SwitchCode :=
  ops.map (fun xs => selectTarget v (defaultTarget xs) xs)

/-- Neither a skip nor a debug invocation before the first case can be
    entered by the switch dispatcher. This does not assume that debug calls
    after a case label are inert. -/
private theorem dispatch_skip (s : stmt) (h : isSkipOrDebug s = true)
    (v : Int32) (k : SwitchCode) :
    dispatch v (appendSwitch (switchOps s) k) = dispatch v k := by
  induction s using isSkipOrDebug.induct generalizing k with
  | case1 a b _ ha hb =>
    rw [isSkipOrDebug, Bool.and_eq_true] at h
    rw [switchOps, append_assoc, ha h.1, hb h.2]
  | case2 => rw [switchOps, empty_append]
  | case3 s hseq hskip =>
    rw [isSkipOrDebug] at h <;> try assumption
    rcases s with ⟨d, loc⟩
    simp only [is_debug_stmt, stmt.sdesc] at h
    split at h
    · cases k <;> simp [switchOps, appendSwitch, dispatch, selectTarget, defaultTarget]
    · contradiction

/-- The pre-normalization statement stream and reconstituted cases select
    identical suffixes for **all** signed keys, including default and
    fall-through. -/
theorem groupSwitch_dispatch (body : stmt) (v : Int32)
    (h : isSkipOrDebug (groupSwitch (flattenSwitch body)).1 = true) :
    (switchOps body).map (fun xs => selectTarget v (defaultTarget xs) xs) =
    (switchOps (makeSequence ((groupSwitch (flattenSwitch body)).2.map makeSLabeled))).map
      (fun xs => selectTarget v (defaultTarget xs) xs) := by
  change dispatch v (switchOps body) = dispatch v (switchOps (sequence (groupSwitch (flattenSwitch body)).2))
  rw [← flatten_ops, group_ops, dispatch_skip _ h]

theorem grouped_switch_preserves (body : stmt) (e : exp) (loc : location) (ρ : Store)
    (h : isSkipOrDebug (groupSwitch (flattenSwitch body)).1 = true) :
    evalStmt ρ ⟨.Sswitch e body, loc⟩ =
    evalStmt ρ ⟨makeNormalizedSwitch e (groupSwitch (flattenSwitch body)).2, loc⟩ := by
  rw [makeNormalizedSwitch, evalStmt, evalStmt]
  unfold evalSwitch
  cases hv : evalExp (read ρ) e with
  | none => rfl
  | some v =>
    have hd := groupSwitch_dispatch body v h
    have hh := congrArg (fun ops => ops.bind (runArm ρ)) hd
    have helper (x : SwitchCode) :
        (x.map (fun xs => selectTarget v (defaultTarget xs) xs)).bind (runArm ρ) =
        x.bind (fun xs => runArm ρ (selectTarget v (defaultTarget xs) xs)) := by
      cases x <;> rfl
    rw [helper, helper] at hh
    exact hh

/-- Direct statement preservation for the real structured branch. The
    premise is exactly the implementation's branch condition. It determines
    the transformed statement and ensures no labels or diagnostics change. -/
theorem normalizeSwitch_structured (mode : Bool) (loc : location) (e : exp)
    (body : stmt) (ls : LabelState) (ds : Diagnostics.DiagState)
    (h : let g := groupSwitch (flattenSwitch body)
         (isSkipOrDebug g.1 && g.2.length == (allCases body).length) = true) :
    ∃ out, normalizeSwitch mode loc e body ls ds = .ok ((out, ls), ds) ∧
      ∀ ρ, evalStmt ρ ⟨.Sswitch e body, loc⟩ = evalStmt ρ ⟨out, loc⟩ := by
  let cases := (groupSwitch (flattenSwitch body)).2
  refine ⟨makeNormalizedSwitch e cases, ?_, fun ρ =>
    grouped_switch_preserves body e loc ρ (Bool.and_eq_true_iff.mp h).1⟩
  unfold normalizeSwitch
  dsimp only
  rw [if_pos h]
  rfl

end LCC.Cparser.SwitchNorm
