/-
  LCC — Lean C Compiler
  The real SimplExpr → Cminorgen pipeline emits Sseq Sskip around returns
  and appends a default return to main. Recognise that shape with a proof
  over the original Cminor small steps.
-/
import LCC.X86.Win64Proof

namespace LCC.X86.ScalarLeaf

open X86_32 (Scalar Stack State)

/-- Recognise a direct return, passing through skip and sequencing only.
    No expression from after a return can be selected. -/
def resultExpr : Cminor.Stmt → Option Cminor.Expr
  | .Sreturn (some e) => some e
  | .Sseq a b =>
    match a with
    | .Sskip => resultExpr b
    | _ => resultExpr a
  | _ => none

def withReturn (f : Cminor.Function) (e : Cminor.Expr) : Cminor.Function :=
  {f with fn_body := .Sreturn (some e)}

theorem result_steps [ExternalCalls] (ge : Cminor.genv) (f : Cminor.Function)
    (sp : Val) (env : Cminor.env) (m : Mem) {s : Cminor.Stmt} {e : Cminor.Expr}
    (h : resultExpr s = some e) (k : Cminor.Cont) :
    ∃ k', Cminor.call_cont k' = Cminor.call_cont k ∧
      Smallstep.Star Cminor.Step ge (.State f s k sp env m) E0
        (.State f (.Sreturn (some e)) k' sp env m) := by
  induction s generalizing k <;> try (simp only [resultExpr] at h; contradiction)
  case Sreturn res =>
    cases res <;> simp [resultExpr] at h
    subst e
    exact ⟨k, rfl, .refl _⟩
  case Sseq a b iha ihb =>
    simp only [resultExpr] at h
    split at h
    ·
      obtain ⟨k', hk, hsteps⟩ := ihb h k
      exact ⟨k', hk, .step (.step_seq ..) (.step (.step_skip_seq ..) hsteps rfl) rfl⟩
    · obtain ⟨k', hk, hsteps⟩ := iha h (.Kseq b k)
      exact ⟨k', hk, .step (.step_seq ..) hsteps rfl⟩

theorem recover_call [ExternalCalls] {ge : Cminor.genv} {f : Cminor.Function}
    {args : List Val} {k : Cminor.Cont} {m m' : Mem} {mid : Cminor.State} {v : Val}
    {e : Cminor.Expr} (h : resultExpr f.fn_body = some e)
    (hc : Cminor.Step ge (.Callstate (.Internal (withReturn f e)) args k m) E0 mid)
    (hr : Cminor.Step ge mid E0 (.Returnstate v (Cminor.call_cont k) m')) :
    Smallstep.Plus Cminor.Step ge (.Callstate (.Internal f) args k m) E0
      (.Returnstate v (Cminor.call_cont k) m') := by
  cases hc with
  | step_internal_function _ _ _ _ m₁ b env ha hm he =>
    cases hr with
    | step_return_1 _ _ _ _ _ _ _ _ hev hf =>
      obtain ⟨k', hk, hsteps⟩ := result_steps ge f (.Vptr b POfs.zero) env m₁ h k
      have ht := Cminor.Step.step_return_1 (ge := ge) f e k' b env m₁ v m' hev hf
      rw [hk] at ht
      exact .left (.step_internal_function f args k m m₁ b env ha hm he)
        (Smallstep.star_right Cminor.Step hsteps ht (t := E0) rfl) rfl

def ia32 (f : Cminor.Function) : Option X86_32.Function :=
  (resultExpr f.fn_body).bind fun e => X86_32.compile (withReturn f e)

def win64 (f : Cminor.Function) : Option X86_64.Win64.Function :=
  (resultExpr f.fn_body).bind fun e => X86_64.Win64.compile (withReturn f e)

theorem ia32_correct [ExternalCalls] {f : Cminor.Function} {g : X86_32.Function}
    (h : ia32 f = some g) (ge : Cminor.genv) (m : Mem) (k : Cminor.Cont)
    (args : List Scalar) (ha : args.map Scalar.typ = X86_32.proj_sig_args f.fn_sig)
    (s : State) (ra : Int32) (tail : Stack) (hs : s.stack = X86_32.initStack args ra tail) :
    ∃ (v : Scalar) (m' : Mem) (s' : State),
      Smallstep.Plus Cminor.Step ge (.Callstate (.Internal f) (args.map Scalar.val) k m) E0
        (.Returnstate v.val (Cminor.call_cont k) m') ∧
      v.typ = X86_32.proj_sig_res f.fn_sig ∧ g.run s = some (ra, s') ∧
      s'.stack = (X86_32.pack args).map some ++ tail ∧ X86_32.returned s' v := by
  obtain ⟨e, he, hg⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨v, mid, m', s', hc, hr, ht, hex⟩ :=
    X86_32.compile_correct hg ge m k args ha s ra tail hs
  exact ⟨v, m', s', recover_call he hc hr, ht, hex⟩

theorem win64_correct [ExternalCalls] {f : Cminor.Function} {g : X86_64.Win64.Function}
    (h : win64 f = some g) (ge : Cminor.genv) (m : Mem) (k : Cminor.Cont)
    (args : List Scalar) (ha : args.map Scalar.typ = proj_sig_args f.fn_sig)
    (s : State) (pads : List Int32) (ra : Int64) (tail : Stack)
    (hs : s.stack = X86_64.Win64.homeStack args pads ra tail) :
    ∃ (m' : Mem) (s' : State),
      Smallstep.Plus Cminor.Step ge (.Callstate (.Internal f) (args.map Scalar.val) k m) E0
        (.Returnstate (X86_64.Win64.result (proj_sig_res g.signature) s') (Cminor.call_cont k) m') ∧
      X86_32.exec g.body s = some s' ∧ s'.stack = s.stack := by
  obtain ⟨e, he, hg⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨mid, m', s', hc, hr, hex⟩ :=
    X86_64.Win64.body_correct hg ge m k args ha s pads ra tail hs
  exact ⟨m', s', recover_call he hc hr, hex⟩

end LCC.X86.ScalarLeaf
