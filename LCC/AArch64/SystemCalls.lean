/-
  A semantics for the functions that a program declares and does not define.

  `ExternalCalls` leaves their meaning open. Here it is fixed: a function that
  takes at most eight arguments of type `int` and returns an `int` is a system
  call. It does not touch memory; the environment sees its name and its
  arguments and chooses an answer. Three functions of the C library are
  described more closely, so that they can be implemented by a few
  instructions around a call of the operating system (`Machine.Stubs`):

  * `int putchar(int c)` shows the low byte of `c`. The answer is the number of
    bytes written, and the result is that byte if this is 1, else -1.
  * `int getchar(void)`: the result is the answer if this is a byte, else -1.
  * `void exit(int status)` shows the low byte of the status. The semantics of
    external functions cannot say that `exit` does not return.

  The builtins to which CompCert gives no meaning have that of
  `ExtraBuiltins`. Every other function, and inline assembly, has no behavior,
  so that a call of it is an error of the program.
-/
import LCC.AArch64.ExtraBuiltins

namespace LCC.AArch64.SystemCalls

def isCall (sg : Signature) : Bool :=
  sg.sig_args.all (· == .Xint) && decide (sg.sig_args.length ≤ 8) && sg.sig_res == .Xint && sg.sig_cc.cc_vararg.isNone

/-- What the environment sees of the arguments, and the result. -/
structure Service where
  shown : List Int32 → List Int32
  value : List Int32 → Int32 → Val

def lowByte (n : Int32) : Int32 := (n.setWidth 8).setWidth 32

def written (n answer : Int32) : Int32 := if answer = 1 then lowByte n else -1
def received (answer : Int32) : Int32 := if answer.toNat < 256 then answer else -1

def putchar : Service := ⟨fun l => l.map lowByte, fun l r => .Vint (written (l.headD 0) r)⟩
def getchar : Service := ⟨id, fun _ r => .Vint (received r)⟩
def exit : Service := ⟨fun l => l.map lowByte, fun _ _ => .Vundef⟩
def other : Service := ⟨id, fun _ r => .Vint r⟩

/-- The arguments of `sg` are `n` integers. -/
def takes (sg : Signature) (args : List Xtype) (res : Xtype) : Bool :=
  sg.sig_args == args && sg.sig_res == res && sg.sig_cc.cc_vararg.isNone

def service (name : String) (sg : Signature) : Option Service :=
  if name = "putchar" then if takes sg [.Xint] .Xint then some putchar else none
  else if name = "getchar" then if takes sg [] .Xint then some getchar else none
  else if name = "exit" then if takes sg [.Xint] .Xvoid then some exit else none
  else if isCall sg then some other else none

inductive Sem (name : String) (sg : Signature) (ge : Senv.T) : List Val → Mem → Trace → Val → Mem → Prop where
  | intro (sv : Service) (args : List Int32) (r : Int32) (m : Mem) (ok : service name sg = some sv)
      (len : args.length = sg.sig_args.length) :
      Sem name sg ge (args.map .Vint) m [.Event_syscall name ((sv.shown args).map .EVint) (.EVint r)] (sv.value args r) m

theorem takes_ok {sg : Signature} {args : List Xtype} {res : Xtype} (h : takes sg args res = true) :
    sg.sig_args = args ∧ sg.sig_res = res ∧ sg.sig_cc.cc_vararg = none := by
  simpa only [takes, Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none, and_assoc] using h

/-- All services take integers in registers. -/
theorem service_args {name : String} {sg : Signature} {sv : Service} (h : service name sg = some sv) :
    sg.sig_args.all (· == .Xint) = true ∧ sg.sig_args.length ≤ 8 ∧ sg.sig_cc.cc_vararg = none := by
  unfold service at h
  split at h
  · split at h <;> try contradiction
    rename_i ok
    obtain ⟨a, -, v⟩ := takes_ok ok
    rw [a]; exact ⟨rfl, by decide, v⟩
  split at h
  · split at h <;> try contradiction
    rename_i ok
    obtain ⟨a, -, v⟩ := takes_ok ok
    rw [a]; exact ⟨rfl, by decide, v⟩
  split at h
  · split at h <;> try contradiction
    rename_i ok
    obtain ⟨a, -, v⟩ := takes_ok ok
    rw [a]; exact ⟨rfl, by decide, v⟩
  · split at h <;> try contradiction
    rename_i ok
    simp only [isCall, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Option.isNone_iff_eq_none] at ok
    exact ⟨ok.1.1.1, ok.1.1.2, ok.2⟩

/-- The result is an integer, or there is none. -/
theorem service_value {name : String} {sg : Signature} {sv : Service} (h : service name sg = some sv) (args : List Int32)
    (r : Int32) : (sg.sig_res = .Xint ∧ ∃ n, sv.value args r = .Vint n) ∨ (sg.sig_res = .Xvoid ∧ sv.value args r = .Vundef) := by
  unfold service at h
  split at h
  · split at h <;> try contradiction
    rename_i ok
    cases h
    exact .inl ⟨(takes_ok ok).2.1, _, rfl⟩
  split at h
  · split at h <;> try contradiction
    rename_i ok
    cases h
    exact .inl ⟨(takes_ok ok).2.1, _, rfl⟩
  split at h
  · split at h <;> try contradiction
    rename_i ok
    cases h
    exact .inr ⟨(takes_ok ok).2.1, rfl⟩
  · split at h <;> try contradiction
    rename_i ok
    cases h
    simp only [isCall, Bool.and_eq_true, beq_iff_eq] at ok
    exact .inl ⟨ok.1.2, _, rfl⟩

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

theorem match_answers {ge : Senv.T} {name : String} {l : List Eventval} {r r' : Int32} :
    MatchTraces ge [.Event_syscall name l (.EVint r)] [.Event_syscall name l (.EVint r')] :=
  .match_traces_syscall _ _ _ _ trivial trivial rfl

theorem sem_ok (name : String) (sg : Signature) : ExtcallProperties (Sem name sg) sg := by
  constructor
  · rintro _ _ _ _ _ _ ⟨sv, args, r, _, ok, _⟩
    rcases service_value ok args r with ⟨res, n, e⟩ | ⟨res, e⟩ <;> rw [res, e] <;> trivial
  · rintro _ _ _ _ _ _ _ _ ⟨sv, args, r, _, ok, len⟩
    exact .intro sv args r _ ok len
  · rintro _ _ _ _ _ _ _ ⟨⟩ h; exact h
  · rintro _ _ _ _ _ _ _ _ _ ⟨⟩ _ h; exact h
  · rintro _ _ _ _ _ _ _ _ _ _ ⟨⟩ _ h _; exact h
  · rintro _ _ _ _ _ _ m' vs ⟨sv, args, r, _, ok, len⟩ ext h
    rw [lessdef_ints h]
    exact ⟨_, _, .intro sv args r m' ok len, .lessdef_refl _, ext, Mem.unchanged_on_refl _ _⟩
  · rintro _ _ _ _ _ _ _ f m' vs _ ⟨sv, args, r, _, ok, len⟩ inj h
    rw [inject_ints h]
    refine ⟨f, _, _, .intro sv args r m' ok len, ?_, inj, Mem.unchanged_on_refl _ _, Mem.unchanged_on_refl _ _,
      inject_incr_refl f, fun _ _ _ none some => ?_⟩
    · rcases service_value ok args r with ⟨-, n, e⟩ | ⟨-, e⟩ <;> rw [e] <;> constructor
    · rw [none] at some
      contradiction
  · rintro _ _ _ _ _ _ ⟨⟩; exact Nat.le_refl _
  · rintro _ _ _ _ _ _ _ ⟨sv, args, r, _, ok, len⟩ h
    cases h with
    | match_traces_syscall _ _ _ r' _ _ ty =>
      cases r' <;> first | contradiction | skip
      exact ⟨_, _, .intro sv args _ _ ok len⟩
  · rintro _ _ _ _ _ _ _ _ _ ⟨sv, args, r, _, ok, len⟩ h
    generalize hv : args.map Val.Vint = vs at h
    cases h with
    | intro sv' args' r' _ ok' _ =>
      cases ints_inj hv
      cases ok.symm.trans ok'
      exact ⟨match_answers, fun e => by cases e; exact ⟨rfl, rfl⟩⟩

/-- No behavior at all. -/
def nothing : ExtcallSem := fun _ _ _ _ _ _ => False

theorem nothing_ok (sg : Signature) : ExtcallProperties nothing sg := by
  constructor <;> intros <;> contradiction

/-- System calls, and builtins that CompCert treats as unknown. -/
def function (name : String) (sg : Signature) : ExtcallSem :=
  match ExtraBuiltin.lookup name sg with
  | some b => b.Sem
  | none => Sem name sg

theorem function_ok (name : String) (sg : Signature) : ExtcallProperties (function name sg) sg := by
  unfold function
  split
  · rename_i h
    exact lookup_builtin_sig ExtraBuiltin.sig _ _ _ _ h ▸ ExtraBuiltin.sem_ok _
  · exact sem_ok name sg

theorem function_call {name : String} {sg : Signature} (h : ExtraBuiltin.lookup name sg = none) : function name sg = Sem name sg := by
  rw [function, h]

theorem function_extra {name : String} {sg : Signature} {b : ExtraBuiltin} (h : ExtraBuiltin.lookup name sg = some b) :
    function name sg = b.Sem := by
  rw [function, h]

/-- The semantics of external functions in which declared functions are
    system calls. -/
@[reducible] def externalCalls : ExternalCalls where
  external_functions_sem := function
  external_functions_properties := function_ok
  inline_assembly_sem _ _ := nothing
  inline_assembly_properties _ := nothing_ok

end LCC.AArch64.SystemCalls
