/- The two functions that a process gets from the kernel: `putchar` writes
   one byte to standard output and `getchar` reads one from standard input.

   A call is one event. It shows the byte, or nothing, and the answer of the
   kernel, which is the result of `write` or of `read`: the number of bytes,
   or an error. For `getchar` the answer is the byte if there is one, 256 at
   the end of the input, and otherwise the error. The result of the function
   is a function of the arguments and the answer.

   On a 32-bit target an event of type `int` may also carry the address of a
   global, and a semantics of external functions has to accept every event of
   the right type. So the answer may be an address here. It counts as -1, and
   no process gives such an answer. -/
import LCC.ARM.Events

namespace LCC.ARM

/-- The answer of the kernel as a number. -/
def answerOf : Val → Int32
  | .Vint a => a
  | _ => -1

/-- A function of the program that is one request to the kernel. -/
structure Service where
  name : String
  sg : Signature
  /-- What the event shows of the arguments. -/
  shown : List Val → Option (List Eventval)
  /-- The result, from the arguments and the answer. -/
  value : List Val → Int32 → Int32
  result : sg.sig_res = .Xint
  /-- The arguments are numbers. -/
  numbers : ∀ {vs evs}, shown vs = some evs → ∀ v ∈ vs, ∃ n, v = .Vint n

namespace Service

/-- The byte that `putchar` writes. -/
def lowByte (n : Int32) : Int32 := (n.setWidth 8).setWidth 32

/-- The result of `putchar`: the byte, if `write` has taken it. -/
def written (n answer : Int32) : Int32 := if answer = 1 then lowByte n else -1

/-- The result of `getchar`: the byte, if there is one. -/
def received (answer : Int32) : Int32 := if answer.toNat < 256 then answer else -1

def putchar : Service where
  name := "putchar"
  sg := ⟨[.Xint], .Xint, cc_default⟩
  shown | [.Vint n] => some [.EVint (lowByte n)] | _ => none
  value | [.Vint n], a => written n a | _, _ => -1
  result := rfl
  numbers := by
    intro vs evs h v hv
    split at h <;> cases h
    cases List.mem_singleton.mp hv
    exact ⟨_, rfl⟩

def getchar : Service where
  name := "getchar"
  sg := ⟨[], .Xint, cc_default⟩
  shown | [] => some [] | _ => none
  value _ a := received a
  result := rfl
  numbers := by
    intro vs evs h v hv
    split at h <;> cases h
    cases hv

theorem putchar_shown {vs : List Val} {evs : List Eventval} (h : putchar.shown vs = some evs) :
    ∃ n, vs = [.Vint n] ∧ evs = [.EVint (lowByte n)] := by
  unfold putchar at h
  dsimp only at h
  split at h <;> cases h
  exact ⟨_, rfl, rfl⟩

theorem getchar_shown {vs : List Val} {evs : List Eventval} (h : getchar.shown vs = some evs) : vs = [] ∧ evs = [] := by
  unfold getchar at h
  dsimp only at h
  split at h <;> cases h
  exact ⟨rfl, rfl⟩

/-- The service with this name and signature. -/
def find (name : String) (sg : Signature) : Option Service :=
  if name = "putchar" ∧ sg = putchar.sg then some putchar
  else if name = "getchar" ∧ sg = getchar.sg then some getchar
  else none

theorem find_cases {name : String} {sg : Signature} {s : Service} (h : find name sg = some s) :
    name = "putchar" ∧ sg = putchar.sg ∧ s = putchar ∨ name = "getchar" ∧ sg = getchar.sg ∧ s = getchar := by
  unfold find at h
  split at h
  · next e => cases h; exact .inl ⟨e.1, e.2, rfl⟩
  · split at h
    · next e => cases h; exact .inr ⟨e.1, e.2, rfl⟩
    · cases h

theorem find_some {name : String} {sg : Signature} {s : Service} (h : find name sg = some s) : s.name = name ∧ s.sg = sg := by
  rcases find_cases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> exact ⟨rfl, rfl⟩

/-- One event with the answer of the kernel. -/
inductive sem (s : Service) : Sem where
  | intro {se vs m evs ev v} (h : s.shown vs = some evs) (r : Events.EventvalMatch se ev .Tint v) :
      sem s se vs m [.Event_syscall s.name evs ev] (.Vint (s.value vs (answerOf v))) m

theorem numbers_lessdef {vs vs' : List Val} (h : ∀ v ∈ vs, ∃ n, v = .Vint n) (l : ListForall2 Asmgen.Lessdef vs vs') : vs' = vs := by
  induction l with
  | nil => rfl
  | @cons a b al bl p _ ih =>
    obtain ⟨n, rfl⟩ := h a (List.mem_cons_self ..)
    rcases p with p | p
    · cases p
    · rw [← p, ih fun v hv => h v (List.mem_cons_of_mem _ hv)]

theorem numbers_inject {j : Meminj} {vs vs' : List Val} (h : ∀ v ∈ vs, ∃ n, v = .Vint n) (l : Val.inject_list j vs vs') : vs' = vs := by
  induction l with
  | nil => rfl
  | @cons a b al bl p _ ih =>
    obtain ⟨n, rfl⟩ := h a (List.mem_cons_self ..)
    cases p
    rw [ih fun v hv => h v (List.mem_cons_of_mem _ hv)]

theorem sem_ok (s : Service) : SemOk s.sem s.sg where
  typed := by rintro _ _ _ _ _ _ ⟨_, _⟩; rw [proj_sig_res, s.result]; trivial
  single := by rintro _ _ _ _ _ _ ⟨⟩; simp
  max_perm := by rintro _ _ _ _ _ _ ⟨⟩ _ _ _ _ p; exact p
  extend := by
    rintro _ _ _ _ _ _ targs tm ⟨h, r⟩ l x
    cases numbers_lessdef (s.numbers h) l
    exact ⟨_, _, .intro h r, .inr rfl, x⟩
  inject := by
    rintro se _ _ _ _ _ j tm targs _ ⟨h, r⟩ i l
    cases numbers_inject (s.numbers h) l
    exact ⟨j, _, tm, .intro h r, .int _, i, Mem.unchanged_on_refl _ _, fun _ _ _ h => h, fun _ _ _ n h => by rw [n] at h; cases h⟩
  receptive := by
    rintro _ _ _ _ _ _ _ ⟨h, r⟩ mt
    cases mt with
    | syscall _ _ _ _ _ ok e =>
    obtain ⟨v, r⟩ := r.receptive ok e
    exact ⟨_, _, .intro h r⟩
  determinate := by
    rintro _ _ _ _ _ _ _ _ _ ⟨h, r⟩ ⟨g, q⟩
    cases h.symm.trans g
    refine ⟨.syscall _ _ _ _ r.valid q.valid (r.eventval_type.trans q.eventval_type.symm), fun e => ?_⟩
    cases e
    exact ⟨by rw [r.unique q], rfl⟩

end Service

/-- `putchar` and `getchar` are requests to the kernel. Every other function
    defined elsewhere is one event with any result, and inline assembly has
    no meaning. -/
def Events.hosted : Calls where
  functions name sg := match Service.find name sg with
    | some s => s.sem
    | none => Events.syscall name sg
  assembly := Events.syscalls.assembly

theorem Events.hosted_ok : Events.hosted.Ok where
  functions name sg := by
    unfold Events.hosted
    dsimp only
    cases h : Service.find name sg with
    | none => exact Events.syscall_ok name sg
    | some s => rw [← (Service.find_some h).2]; exact s.sem_ok
  assembly := Events.syscalls_ok.assembly

end LCC.ARM
