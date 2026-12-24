/-
  A semantics for the functions that a program declares and does not define.

  `ExternalCalls` leaves their meaning open. Here it is fixed: a function that
  takes at most eight arguments of type `int` and returns an `int` is a system
  call. It does not touch memory; the environment sees its name and its
  arguments and chooses the result. Every other function, and inline assembly,
  has no behavior, so that a call of it is an error of the program.
-/
import LCC.AArch64.Events

namespace LCC.AArch64.SystemCalls

def isCall (sg : Signature) : Bool :=
  sg.sig_args.all (· == .Xint) && decide (sg.sig_args.length ≤ 8) && sg.sig_res == .Xint && sg.sig_cc.cc_vararg.isNone

inductive Sem (name : String) (sg : Signature) (ge : Senv.T) : List Val → Mem → Trace → Val → Mem → Prop where
  | intro (args : List Int32) (result : Int32) (m : Mem) (ok : isCall sg = true) (len : args.length = sg.sig_args.length) :
      Sem name sg ge (args.map .Vint) m [.Event_syscall name (args.map .EVint) (.EVint result)] (.Vint result) m

theorem isCall_result {sg : Signature} (h : isCall sg = true) : sg.sig_res = .Xint := by
  simp only [isCall, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.2

theorem lessdef_ints {l : List Int32} {vs : List Val} (h : Val.lessdef_list (l.map .Vint) vs) : vs = l.map .Vint := by
  induction l generalizing vs with
  | nil => cases h; rfl
  | cons n l ih =>
    cases h with
    | lessdef_list_cons hv hl =>
      cases hv
      rw [ih hl]
      rfl

theorem inject_ints {j : Meminj} {l : List Int32} {vs : List Val} (h : Val.inject_list j (l.map .Vint) vs) :
    vs = l.map .Vint := by
  induction l generalizing vs with
  | nil => cases h; rfl
  | cons n l ih =>
    cases h with
    | inject_list_cons hv hl =>
      cases hv
      rw [ih hl]
      rfl

theorem ints_inj {l l' : List Int32} (h : l.map Val.Vint = l'.map .Vint) : l = l' :=
  List.map_inj_right (fun _ _ e => Val.Vint.inj e) |>.mp h

theorem sem_ok (name : String) (sg : Signature) : ExtcallProperties (Sem name sg) sg := by
  constructor
  · rintro _ _ _ _ _ _ ⟨_, _, _, ok, _⟩
    rw [isCall_result ok]
    trivial
  · rintro _ _ _ _ _ _ _ _ ⟨args, r, _, ok, len⟩
    exact .intro args r _ ok len
  · rintro _ _ _ _ _ _ _ ⟨⟩ h; exact h
  · rintro _ _ _ _ _ _ _ _ _ ⟨⟩ _ h; exact h
  · rintro _ _ _ _ _ _ _ _ _ _ ⟨⟩ _ h _; exact h
  · rintro _ _ _ _ _ _ m' vs ⟨args, r, _, ok, len⟩ ext h
    rw [lessdef_ints h]
    exact ⟨_, _, .intro args r m' ok len, .lessdef_refl _, ext, Mem.unchanged_on_refl _ _⟩
  · rintro _ _ _ _ _ _ _ f m' vs _ ⟨args, r, _, ok, len⟩ inj h
    rw [inject_ints h]
    refine ⟨f, _, _, .intro args r m' ok len, .inject_int _, inj, Mem.unchanged_on_refl _ _, Mem.unchanged_on_refl _ _,
      inject_incr_refl f, fun _ _ _ none some => ?_⟩
    rw [none] at some
    contradiction
  · rintro _ _ _ _ _ _ ⟨⟩; exact Nat.le_refl _
  · rintro _ _ _ _ _ _ _ ⟨args, r, _, ok, len⟩ h
    cases h with
    | match_traces_syscall _ _ _ r' _ _ ty =>
      cases r' <;> first | contradiction | skip
      exact ⟨_, _, .intro args _ _ ok len⟩
  · rintro _ _ _ _ _ _ _ _ _ ⟨args, r, _, ok, len⟩ h
    generalize hv : args.map Val.Vint = vs at h
    cases h with
    | intro args' r' _ _ _ =>
      cases ints_inj hv
      exact ⟨.match_traces_syscall _ _ _ _ trivial trivial rfl, fun e => by cases e; exact ⟨rfl, rfl⟩⟩

/-- No behavior at all. -/
def nothing : ExtcallSem := fun _ _ _ _ _ _ => False

theorem nothing_ok (sg : Signature) : ExtcallProperties nothing sg := by
  constructor <;> intros <;> contradiction

/-- The semantics of external functions in which declared functions are
    system calls. -/
@[reducible] def externalCalls : ExternalCalls where
  external_functions_sem := Sem
  external_functions_properties := sem_ok
  inline_assembly_sem _ _ := nothing
  inline_assembly_properties _ := nothing_ok

end LCC.AArch64.SystemCalls
