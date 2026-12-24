/- What is proved about the text that `lcc-arm` writes, from the CompCert C
   program that its front end produces. Between the assembly of the theorems
   and the text are `Inline.renderProgram`, the placement of constants, which
   `Constants.PlacedDef` specifies, and the printer. -/
import LCC.ARM.Pipeline
import LCC.ARM.Upper.Syscalls

namespace LCC.ARM.Pipeline

open LCC.Smallstep
open Upper (Conf)
open Upper.Bridge (Agree)

variable {o : Options} {s : Source o.cfg}

theorem checked_ok {T : Type} {r : Res T} {t : T} (h : checked s r = .ok t) : r = .ok t := by
  cases r <;> cases h; rfl

/-- What holds for all oracles holds for those of the driver. -/
theorem oracles_all {stage : [Conf] → [CompilerOptions] → [Upper.SimplExpr.FreshIdentOracle] →
      [Upper.Selection.IfConversionHeuristic] → [Upper.RTLgen.BranchPredictionOracle] →
      [Upper.Inlining.InliningOracle] → [Upper.Allocation.RegallocOracle] → Linearize.Oracle →
      ExpandedC.Program → Prop}
    (h : ∀ [Conf] [CompilerOptions] [Upper.SimplExpr.FreshIdentOracle] [Upper.Selection.IfConversionHeuristic]
      [Upper.RTLgen.BranchPredictionOracle] [Upper.Inlining.InliningOracle] [Upper.Allocation.RegallocOracle]
      (oracle : Linearize.Oracle) (p : ExpandedC.Program), stage oracle p) : oracles o s stage := by
  have h : ∀ (a : Conf) (b : CompilerOptions) (c : Upper.SimplExpr.FreshIdentOracle)
      (d : Upper.Selection.IfConversionHeuristic) (e : Upper.RTLgen.BranchPredictionOracle)
      (f : Upper.Inlining.InliningOracle) (g : Upper.Allocation.RegallocOracle) (l : Linearize.Oracle)
      (p : @ExpandedC.Program a), @stage a b c d e f g l p := fun a b c d e f g => @h a b c d e f g
  exact h _ _ _ _ _ _ _ _ _

/-- The text is a print of `p` with its constants placed. -/
def Prints (o : Options) (s : Source o.cfg) (p : Asm.Program) (text : String) : Prop :=
  ∃ q : Asm.Program, ListForall2 Constants.PlacedDef p.prog_defs q.prog_defs ∧
    q.prog_public = p.prog_public ∧ q.prog_main = p.prog_main ∧
    TargetPrinter.printProgram o.cfg (Atoms.extern_atom s.atoms) q (placement o s) = .ok text

theorem print_prints {p : Asm.Program} {text : String} (h : print o s p = .ok text) : Prints o s p text := by
  obtain ⟨q,placed,ok⟩ := Res.bind_inversion (checked_ok h)
  obtain ⟨defs,pub,main⟩ := Constants.expandProgram_placed placed
  exact ⟨q,defs,pub,main,ok⟩

/-- CompCert C with every evaluation order that the language allows. -/
def semantics [Upper.ExternalCalls] (s : Source o.cfg) : Semantics :=
  letI : Conf := ⟨o.cfg⟩
  ExpandedC.semantics s.program

/-- Functions defined elsewhere mean the same in the C semantics as in `calls`. -/
def Agrees [Upper.ExternalCalls] (o : Options) (calls : Calls) : Prop :=
  letI : Conf := ⟨o.cfg⟩
  Agree calls

/-- The conditions on a complete program that is compiled without `-stack`. -/
def Runnable [Expanded.Offsets] [Caller] (o : Options) (s : Source o.cfg) (ext : ExternalCall) (size : Int) : Prop :=
  oracles o s fun oracle p => ExpandedC.Runnable oracle ext p size

variable [Upper.ExternalCalls] {calls : Calls} {size : Int} {fallback : Bool} {out : Output}

/-- The correctness of a verified output: every behaviour of the expanded
    assembly in `size` bytes of stack is one that the C program allows, or
    continues one in which it goes wrong. -/
def Correct (o : Options) (s : Source o.cfg) (calls : Calls) (size : Int) (text : String) : Prop :=
  ∃ p, Prints o s (Inline.renderProgram o.cfg p) text ∧
    BackwardSimulation (semantics s) (Expanded.semantics o.cfg (Events.external_call o.cfg calls) size p)

private theorem run_verified {stack : Option Int} (h : run o stack fallback s = .ok out)
    (v : out.unverified = none) :
    ∃ p, (match stack with | some n => build o n s | none => compile o s) = .ok p ∧
      Prints o s (Inline.renderProgram o.cfg p) out.text := by
  unfold run at h
  split at h
  next p e =>
    refine ⟨p,e,?_⟩
    cases ht : print o s (Inline.renderProgram o.cfg p) with
    | error => rw [ht] at h; cases h
    | ok text => rw [ht] at h; cases h; exact print_prints ht
  next =>
    split at h
    next =>
      cases hu : compileUnexpanded o s with
      | error => rw [hu] at h; cases h
      | ok p =>
        rw [hu] at h
        change (checked s (Asmexpand.expand_program o.cfg p) >>= _) = _ at h
        cases hx : checked s (Asmexpand.expand_program o.cfg p) with
        | error => rw [hx] at h; cases h
        | ok q =>
          rw [hx] at h
          change (print o s q >>= _) = _ at h
          cases ht : print o s q <;> rw [ht] at h <;> cases h
          cases v
    next => cases h

/-- With `-stack`, for complete programs, whose stack is checked. -/
theorem run_stack_correct (A : Agrees o calls) (C : calls.Ok)
    (h : run o (some size) fallback s = .ok out) (v : out.unverified = none) :
    Correct o s calls size out.text := by
  obtain ⟨p,hp,text⟩ := run_verified h v
  have := oracles_all (o := o) (s := s) (stage := fun oracle q => Agree calls → ExpandedC.buildWith oracle size q = .ok p →
      BackwardSimulation (ExpandedC.semantics q)
        (Expanded.semantics Conf.cfg (Events.external_call Conf.cfg calls) size p))
    fun _ _ A h => ExpandedC.build_backward A C h
  exact ⟨p,text,this A (checked_ok (show checked s _ = _ from hp))⟩

omit [Upper.ExternalCalls] in
/-- The same without premises, for programs whose external functions are
    system calls. -/
theorem run_stack_syscalls (h : run o (some size) fallback s = .ok out) (v : out.unverified = none) :
    letI := @Upper.syscalls ⟨o.cfg⟩
    Correct o s Events.syscalls size out.text :=
  letI := @Upper.syscalls ⟨o.cfg⟩
  run_stack_correct (@Upper.syscalls_agree ⟨o.cfg⟩) Events.syscalls_ok h v

/-- Without `-stack`. -/
theorem run_correct (A : Agrees o calls) (C : calls.Ok)
    (h : run o none fallback s = .ok out) (v : out.unverified = none)
    (r : Runnable o s (Events.external_call o.cfg calls) size) : Correct o s calls size out.text := by
  obtain ⟨p,hp,text⟩ := run_verified h v
  have := oracles_all (o := o) (s := s) (stage := fun oracle q => Agree calls → ExpandedC.compileWith oracle q = .ok p →
      ExpandedC.Runnable oracle (Events.external_call Conf.cfg calls) q size →
      BackwardSimulation (ExpandedC.semantics q)
        (Expanded.semantics Conf.cfg (Events.external_call Conf.cfg calls) size p))
    fun _ _ A h r => ExpandedC.compile_backward A C h r
  exact ⟨p,text,this A (checked_ok (show checked s _ = _ from hp)) r⟩

/-- With `-fallback`, for a file outside of the verified expansion, the text is
    that of an expansion of a correct program. -/
theorem run_unverified {stack : Option Int} (A : Agrees o calls) (C : calls.Ok)
    (h : run o stack fallback s = .ok out) (v : out.unverified ≠ none) :
    ∃ p q, BackwardSimulation (semantics s) (Asm.semantics o.cfg (Events.external_call o.cfg calls) p) ∧
      Asmexpand.expand_program o.cfg p = .ok q ∧ Prints o s q out.text := by
  unfold run at h
  split at h
  next p _ =>
    cases ht : print o s (Inline.renderProgram o.cfg p) <;> rw [ht] at h <;> cases h
    exact (v rfl).elim
  next =>
    split at h
    next =>
      cases hu : compileUnexpanded o s with
      | error => rw [hu] at h; cases h
      | ok p =>
        rw [hu] at h
        change (checked s (Asmexpand.expand_program o.cfg p) >>= _) = _ at h
        cases hx : checked s (Asmexpand.expand_program o.cfg p) with
        | error => rw [hx] at h; cases h
        | ok q =>
          rw [hx] at h
          change (print o s q >>= _) = _ at h
          cases ht : print o s q with
          | error => rw [ht] at h; cases h
          | ok text =>
            rw [ht] at h; cases h
            have := oracles_all (o := o) (s := s) (stage := fun oracle q => Agree calls →
                AsmC.compileWith oracle q = .ok p → BackwardSimulation (ExpandedC.semantics q)
                  (Asm.semantics Conf.cfg (Events.external_call Conf.cfg calls) p))
              fun _ _ A h => AsmC.compile_backward A C h
            exact ⟨p,q,this A (checked_ok (show checked s _ = _ from hu)),checked_ok hx,print_prints ht⟩
    next => cases h

end LCC.ARM.Pipeline
