/-
  Machine code for `putchar`, `getchar` and `exit`, and the proof that these
  words do what `SystemCalls` says of the three functions. A program that
  declares nothing else then needs no library.
-/
import LCC.AArch64.Machine.Process

namespace LCC.AArch64.Machine
open Asm Smallstep SystemCalls

/-! ## Code -/

def move (d : Reg) (n : BitVec 16) : Inst := .moveWide true .movz 0 n d

/-- The buffer: 16 bytes below the stack pointer, with its address in X1. -/
def buffer : Inst := .addImm true true false false 16 31 1

/-- W0 becomes the byte in the buffer if W0 is 1, and -1 otherwise. -/
def choose : List Inst :=
  [.memImm .ldrb 0 1 3, .addImm false true true false 1 0 31, .moveWide false .movn 0 0 4, .select false false 4 0 3 0,
    .jump .ret 30]

structure Routine where
  before : List Inst
  after : List Inst

def Routine.words (r : Routine) : List Word := r.before.map (·.encode) ++ svc :: r.after.map (·.encode)

def putcharCode : Routine := ⟨[buffer, .memImm .strb 0 1 0, move 0 1, move 2 1, move 8 64], choose⟩
/-- The buffer is written first, so that a lack of stack is a fault here and
    not an error code of the kernel. -/
def getcharCode : Routine := ⟨[buffer, .memImm .strb 0 1 31, move 0 0, move 2 1, move 8 63], choose⟩
def exitCode : Routine := ⟨[move 8 94], [.jump .ret 30]⟩

/-- The code of a library function; nothing for functions that are not
    supported. -/
def stub : ExternalFunction → List Word
  | .EF_external name _ =>
    if name = "putchar" then putcharCode.words
    else if name = "getchar" then getcharCode.words
    else if name = "exit" then exitCode.words
    else []
  | _ => []

/-! ## Execution -/

variable {zones : Zones} {a : Address} {l : List Word} {s s' s₁ s₂ : MState}

/-- Straight code within the rights `zones`. The last instruction may jump. -/
inductive Runs (zones : Zones) : List Inst → MState → MState → Prop where
  | last {x : Inst} {s s' : MState} (h : exec x s = some s') (safe : Safe zones x s) : Runs zones [x] s s'
  | cons {x : Inst} {l : List Inst} {s s₁ s' : MState} (h : exec x s = some s₁) (safe : Safe zones x s)
      (hpc : s₁.pc = s.pc + 4) (rest : Runs zones l s₁ s') : Runs zones (x :: l) s s'

theorem Stub.code (h : Stub zones s.mem a l) {k : Nat} (hk : k < l.length) (hpc : s.pc = a + BitVec.ofNat 64 (4 * k)) :
    ∀ j < 4, zones.executable (s.pc + BitVec.ofNat 64 j) := by
  intro j hj
  rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h.runs _ (by omega)

theorem Stub.instruction (h : Stub zones s.mem a l) {k : Nat} {x : Inst} (hx : l[k]? = some x.encode)
    (hpc : s.pc = a + BitVec.ofNat 64 (4 * k)) (he : exec x s = some s') (safe : Safe zones x s) :
    ProcessStep zones s E0 s' := by
  have lt := (List.getElem?_eq_some_iff.mp hx).1
  have al := h.place k lt
  rw [← hpc] at al
  have : fetch s = x.encode := by rw [fetch, hpc]; exact h.word k _ hx
  refine .instruction ⟨h.code lt hpc, fun y hy => ?_⟩ ?_
  · rw [this, decode_encode] at hy
    cases hy
    exact safe
  simp only [advance, al, if_true, this, decode_encode, Option.bind_some, he]

theorem Stub.service (h : Stub zones s.mem a l) {k : Nat} (hx : l[k]? = some svc)
    (hpc : s.pc = a + BitVec.ofNat 64 (4 * k)) {t : Trace} (he : Kernel zones s t s') :
    ProcessStep zones s t s' := by
  have lt := (List.getElem?_eq_some_iff.mp hx).1
  have word : fetch s = svc := by rw [fetch, hpc]; exact h.word k _ hx
  refine .service ⟨h.code lt hpc, fun y hy => ?_⟩ word he
  rw [word, show decode svc = none by decide] at hy
  contradiction

theorem four (a : Address) (k : Nat) : a + BitVec.ofNat 64 (4 * k) + 4 = a + BitVec.ofNat 64 (4 * (k + 1)) := by
  rw [BitVec.add_assoc]; congr 1; rw [Nat.mul_add, BitVec.ofNat_add]; rfl

theorem Runs.steps {xs : List Inst} (h : Runs zones xs s s') (st : Stub zones s.mem a l) {k : Nat}
    (hl : ∀ i x, xs[i]? = some x → l[k + i]? = some x.encode) (hpc : s.pc = a + BitVec.ofNat 64 (4 * k)) :
    Steps zones xs.length s E0 s' ∧ ∀ x, zones.fixed x → s'.mem x = s.mem x := by
  induction h generalizing k with
  | last h safe => exact ⟨.succ (st.instruction (hl 0 _ rfl) hpc h safe) (.zero _), safe.fixed h⟩
  | cons h safe pc _ ih =>
    obtain ⟨rest, same⟩ := ih (st.congr (safe.fixed h)) (k := k + 1)
      (fun i x hx => by rw [show k + 1 + i = k + (i + 1) by omega]; exact hl (i + 1) x hx) (by rw [pc, hpc, four])
    exact ⟨.succ (st.instruction (hl 0 _ rfl) hpc h safe) rest, fun x hx => (same x hx).trans (safe.fixed h x hx)⟩

theorem Steps.append {n m : Nat} {t u : Trace} (h : Steps zones n s t s₁) (h' : Steps zones m s₁ u s₂) :
    Steps zones (n + m) s (t ++ u) s₂ := by
  induction h with
  | zero => rw [Nat.zero_add]; exact h'
  | @succ n _ _ _ _ _ h _ ih =>
    rw [show n + 1 + m = n + m + 1 by omega, List.append_assoc]
    exact .succ h (ih h')

/-- A routine: code, a system call, code. -/
theorem Routine.steps {r : Routine} {s₃ : MState} {t : Trace} (st : Stub zones s.mem s.pc r.words)
    (before : Runs zones r.before s s₁) (hpc : s₁.pc = s.pc + BitVec.ofNat 64 (4 * r.before.length)) (call : Kernel zones s₁ t s₂)
    (keep : ∀ x, zones.fixed x → s₂.mem x = s₁.mem x) (next : s₂.pc = s₁.pc + 4) (after : Runs zones r.after s₂ s₃) :
    Steps zones r.words.length s t s₃ ∧ ∀ x, zones.fixed x → s₃.mem x = s.mem x := by
  have enc : ∀ (xs : List Inst) (i : Nat) (x : Inst), xs[i]? = some x → (xs.map Inst.encode)[i]? = some x.encode := by
    intro xs i x h; rw [List.getElem?_map, h]; rfl
  obtain ⟨h₁, m₁⟩ := before.steps (k := 0) st
    (fun i x hx => by
      rw [Nat.zero_add, Routine.words, List.getElem?_append_left (by
        rw [List.length_map]; exact (List.getElem?_eq_some_iff.mp hx).1)]
      exact enc _ _ _ hx)
    (by simp)
  have st₁ := st.congr m₁
  have h₂ := st₁.service (k := r.before.length) (by
    rw [Routine.words, List.getElem?_append_right (by simp)]; simp) hpc call
  obtain ⟨h₃, m₃⟩ := after.steps (k := r.before.length + 1) (st₁.congr keep)
    (fun i x hx => by
      rw [Routine.words, List.getElem?_append_right (by rw [List.length_map]; omega), List.length_map,
        show r.before.length + 1 + i - r.before.length = i + 1 by omega, List.getElem?_cons_succ]
      exact enc _ _ _ hx)
    (by rw [next, hpc, four])
  refine ⟨?_, fun x hx => (m₃ x hx).trans ((keep x hx).trans (m₁ x hx))⟩
  have all := h₁.append ((Steps.succ h₂ (.zero _)).append h₃)
  have len : r.words.length = r.before.length + (0 + 1 + r.after.length) := by
    simp only [Routine.words, List.length_append, List.length_map, List.length_cons]; omega
  rw [len]
  simpa [E0] using all

/-! ## Effects -/

/-- Registers that the routines use. -/
def used (r : Reg) : Bool := r == 0 || r == 1 || r == 2 || r == 3 || r == 4 || r == 8

structure Same (s s' : MState) : Prop where
  x : ∀ r, used r = false → s'.x r = s.x r
  d : s'.d = s.d
  sp : s'.sp = s.sp

theorem Same.trans (h : Same s s₁) (h' : Same s₁ s₂) : Same s s₂ :=
  ⟨fun r hr => (h'.x r hr).trans (h.x r hr), h'.d.trans h.d, h'.sp.trans h.sp⟩

theorem Same.kept (h : Same s s') : Kept s s' := by
  refine ⟨fun r c hc save => h.x _ ?_, fun r c _ _ => by rw [h.d], h.sp⟩
  cases r <;> cases hc <;> first | rfl | contradiction

theorem byte_low (mem : Memory) (a : Address) : (BitVec.ofNat 64 (readBytes mem a 1)).setWidth 32 = (mem a).setWidth 32 := by
  apply BitVec.eq_of_toNat_eq
  have := (mem a).isLt
  simp only [readBytes, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

/-- The flag of the comparison. -/
theorem compare_one (w : BitVec 64) : holds 0 (addSub false true w (BitVec.setWidth 64 1#12 <<< 0)).2 = (w.setWidth 32 == 1#32) := by
  have zero : ∀ f : Flags, holds 0 f = f.z := fun f => by cases f; rfl
  rw [zero]
  change (w.setWidth 32 + 0xfffffffe#32 + 1#32 == 0#32) = _
  generalize BitVec.setWidth 32 w = v
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  constructor <;> intro h <;> bv_omega

theorem choose_runs (s : MState) (buffer : zones.readable (s.x 1)) : ∃ s', Runs zones choose s s' ∧ Same s s' ∧ s'.pc = s.x 30 ∧
    s'.mem = s.mem ∧ (s'.x 0).setWidth 32 = if (s.x 0).setWidth 32 = 1#32 then (s.mem (s.x 1)).setWidth 32 else -1 := by
  refine ⟨_, .cons rfl (.load (addr := s.x 1 + 0) rfl rfl fun k hk => ?_) rfl (.cons rfl (.quiet rfl) rfl (.cons rfl (.quiet rfl) rfl
    (.cons rfl (.quiet rfl) rfl (.last rfl (.quiet rfl))))), ⟨?_, rfl, rfl⟩, rfl, rfl, ?_⟩
  · have : k = 0 := by have : Access.ldrb.bytes = 1 := rfl; omega
    subst this
    rwa [show s.x 1 + 0 + BitVec.ofNat 64 0 = s.x 1 by simp]
  · intro r hr
    simp only [used, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at hr
    obtain ⟨⟨⟨⟨⟨h₀, h₁⟩, h₂⟩, h₃⟩, h₄⟩, h₈⟩ := hr
    change upd (upd (upd s.x 3 _) 4 _) 0 _ r = _
    rw [upd, if_neg h₀, upd, if_neg h₄, upd, if_neg h₃]
  · change (BitVec.setWidth 64 (BitVec.setWidth 32 (if holds 0 (addSub false true (s.x 0) (BitVec.setWidth 64 1#12 <<< 0)).2 = true
      then BitVec.ofNat 64 (readBytes s.mem (s.x 1 + 0) 1) else 0xffffffff#64))).setWidth 32 = _
    rw [compare_one, BitVec.setWidth_setWidth_of_le _ (by decide)]
    simp only [beq_iff_eq]
    split
    · rw [byte_low, BitVec.setWidth_eq, show s.x 1 + 0 = s.x 1 from BitVec.add_zero _]
    · rfl

/-- The address of the buffer. -/
def slot (s : MState) : Address := s.sp - 16

theorem buffer_exec (s : MState) : exec buffer s = some { s with x := upd s.x 1 (slot s), pc := s.pc + 4 } := by
  change some { s with x := upd s.x 1 (s.sp + ~~~(16#64) + 1#64), pc := s.pc + 4 } = _
  rw [show s.sp + ~~~(16#64) + 1#64 = slot s by unfold slot; bv_omega]

theorem upd_same {A B : Type} [DecidableEq A] (f : A → B) (a : A) (b : B) : upd f a b a = b := if_pos rfl
theorem upd_other {A B : Type} [DecidableEq A] (f : A → B) {a a' : A} (b : B) (h : a' ≠ a) : upd f a b a' = f a' := if_neg h

theorem upd_used {f : Reg → BitVec 64} {v : BitVec 64} {r k : Reg} (hr : used r = false) (hk : used k = true) :
    upd f k v r = f r :=
  upd_other _ _ fun e => by rw [e, hk] at hr; contradiction

theorem putchar_before (s : MState) (free : zones.writable (slot s)) : ∃ s', Runs zones putcharCode.before s s' ∧ Same s s' ∧
    s'.pc = s.pc + 20 ∧ s'.mem = upd s.mem (slot s) ((s.x 0).setWidth 8) ∧ s'.x 0 = 1 ∧ s'.x 1 = slot s ∧ s'.x 2 = 1 ∧
    s'.x 8 = 64 ∧ s'.x 30 = s.x 30 := by
  refine ⟨_, .cons (buffer_exec s) (.quiet rfl) rfl
    (.cons (s₁ := { s with x := upd s.x 1 (slot s), pc := s.pc + 4 + 4, mem := upd s.mem (slot s) ((s.x 0).setWidth 8) })
      ?_ (.store (addr := slot s + 0) rfl rfl fun k hk => ?_) rfl
      (.cons rfl (.quiet rfl) rfl (.cons rfl (.quiet rfl) rfl (.last rfl (.quiet rfl))))),
    ⟨?_, rfl, rfl⟩, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · change some { s with x := upd s.x 1 (slot s), pc := s.pc + 4 + 4, mem := upd s.mem (slot s + 0) ((s.x 0).setWidth 8) } = _
    rw [show slot s + 0 = slot s from BitVec.add_zero _]
  · have : k = 0 := by have : Access.strb.bytes = 1 := rfl; omega
    subst this
    rwa [show slot s + 0 + BitVec.ofNat 64 0 = slot s by simp]
  · intro r hr
    change upd (upd (upd (upd s.x 1 _) 0 _) 2 _) 8 _ r = _
    rw [upd_used hr rfl, upd_used hr rfl, upd_used hr rfl, upd_used hr rfl]
  · change s.pc + 4 + 4 + 4 + 4 + 4 = _
    simp only [BitVec.add_assoc]
    rfl

theorem getchar_before (s : MState) (free : zones.writable (slot s)) : ∃ s', Runs zones getcharCode.before s s' ∧ Same s s' ∧
    s'.pc = s.pc + 20 ∧ s'.mem = upd s.mem (slot s) 0 ∧ s'.x 0 = 0 ∧ s'.x 1 = slot s ∧ s'.x 2 = 1 ∧ s'.x 8 = 63 ∧
    s'.x 30 = s.x 30 := by
  refine ⟨_, .cons (buffer_exec s) (.quiet rfl) rfl
    (.cons (s₁ := { s with x := upd s.x 1 (slot s), pc := s.pc + 4 + 4, mem := upd s.mem (slot s) 0 })
      ?_ (.store (addr := slot s + 0) rfl rfl fun k hk => ?_) rfl
      (.cons rfl (.quiet rfl) rfl (.cons rfl (.quiet rfl) rfl (.last rfl (.quiet rfl))))),
    ⟨?_, rfl, rfl⟩, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · change some { s with x := upd s.x 1 (slot s), pc := s.pc + 4 + 4, mem := upd s.mem (slot s + 0) 0 } = _
    rw [show slot s + 0 = slot s from BitVec.add_zero _]
  · have : k = 0 := by have : Access.strb.bytes = 1 := rfl; omega
    subst this
    rwa [show slot s + 0 + BitVec.ofNat 64 0 = slot s by simp]
  · intro r hr
    change upd (upd (upd (upd s.x 1 _) 0 _) 2 _) 8 _ r = _
    rw [upd_used hr rfl, upd_used hr rfl, upd_used hr rfl, upd_used hr rfl]
  · change s.pc + 4 + 4 + 4 + 4 + 4 = _
    simp only [BitVec.add_assoc]
    rfl

/-- What a routine leaves behind when it returns `v`. -/
structure Served (zones : Zones) (r : Routine) (s : MState) (t : Trace) (v : Val) (s' : MState) : Prop where
  steps : Steps zones r.words.length s t s'
  keep : ∀ x, zones.fixed x → s'.mem x = s.mem x
  same : Same s s'
  pc : s'.pc = s.x 30
  scratch : Scratch 16 s s'.mem
  value : ∀ n, v = .Vint n → (s'.x 0).setWidth 32 = n

theorem low_of (w : BitVec 64) : lowByte (w.setWidth 32) = (w.setWidth 8).setWidth 32 :=
  congrArg (BitVec.setWidth 32) (BitVec.setWidth_setWidth_of_le _ (by decide))

theorem low_signExtend (r : Int32) : (r.signExtend 64).setWidth 32 = r := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend]
  simp [hi, show i < 64 by omega]

/-- A system call that sets X0 and changes nothing else but the buffer. -/
structure Called (s s' : MState) (w : BitVec 64) (mem : Memory) : Prop where
  x : s'.x = upd s.x 0 w
  rest : s'.d = s.d ∧ s'.sp = s.sp ∧ s'.pc = s.pc + 4
  mem : s'.mem = mem

theorem Called.same {w : BitVec 64} {mem : Memory} (h : Called s s' w mem) : Same s s' :=
  ⟨fun r hr => by rw [h.x, upd_used hr rfl], h.rest.1, h.rest.2.1⟩

theorem putchar_served (st : Stub zones s.mem s.pc putcharCode.words) (own : zones.readable (slot s) ∧ zones.writable (slot s)) (r : Int32) :
    ∃ s', Served zones putcharCode s [.Event_syscall "putchar" [.EVint (lowByte ((s.x 0).setWidth 32))] (.EVint r)]
      (.Vint (written ((s.x 0).setWidth 32) r)) s' := by
  obtain ⟨s₁, before, same₁, pc₁, mem₁, x₀, x₁, x₂, x₈, x₃₀⟩ := putchar_before s own.2
  obtain ⟨s₂, call, called⟩ : ∃ s₂, Kernel zones s₁ [.Event_syscall "putchar" [.EVint (lowByte ((s.x 0).setWidth 32))] (.EVint r)] s₂ ∧
      Called s₁ s₂ (r.signExtend 64) s₁.mem := by
    have call := Kernel.write r x₈ x₀ x₂ (x₁ ▸ own.1)
    rw [show (s₁.mem (s₁.x 1)).setWidth 32 = lowByte ((s.x 0).setWidth 32) by rw [x₁, mem₁, upd_same, low_of]] at call
    exact ⟨_, call, rfl, ⟨rfl, rfl, rfl⟩, rfl⟩
  obtain ⟨s₃, after, same₃, pc₃, mem₃, value⟩ := choose_runs s₂ (by rw [called.x, upd_other _ _ (by decide), x₁]; exact own.1)
  obtain ⟨steps, keep⟩ := Routine.steps st before pc₁ call (fun _ _ => by rw [called.mem]) called.rest.2.2 after
  refine ⟨s₃, steps, keep, same₁.trans (called.same.trans same₃), ?_, fun x hx => ?_, fun n hn => ?_⟩
  · rw [pc₃, called.x, upd_other _ _ (by decide), x₃₀]
  · rw [mem₃, called.mem, mem₁]
    exact upd_other _ _ (hx 16 (by decide) (by decide))
  · cases hn
    rw [value, written, called.x, called.mem, upd_same, upd_other _ _ (by decide), x₁, mem₁, upd_same, low_of,
      low_signExtend]
    simp

theorem getchar_served (st : Stub zones s.mem s.pc getcharCode.words) (own : zones.readable (slot s) ∧ zones.writable (slot s)) (r : Int32) :
    ∃ s', Served zones getcharCode s [.Event_syscall "getchar" [] (.EVint r)] (.Vint (received r)) s' := by
  obtain ⟨s₁, before, same₁, pc₁, mem₁, x₀, x₁, x₂, x₈, x₃₀⟩ := getchar_before s own.2
  obtain ⟨s₂, call, called⟩ : ∃ s₂, Kernel zones s₁ [.Event_syscall "getchar" [] (.EVint r)] s₂ ∧
      Called s₁ s₂ (readResult r) (if r.toNat < 256 then upd s₁.mem (slot s) (r.setWidth 8) else s₁.mem) :=
    ⟨_, Kernel.read r x₈ x₀ x₂ (x₁ ▸ own.2), rfl, ⟨rfl, rfl, rfl⟩, by rw [x₁]⟩
  have keep₂ : ∀ x, x ≠ slot s → s₂.mem x = s.mem x := by
    intro x hx
    rw [called.mem]
    split
    · rw [upd_other _ _ hx, mem₁, upd_other _ _ hx]
    · rw [mem₁, upd_other _ _ hx]
  obtain ⟨s₃, after, same₃, pc₃, mem₃, value⟩ := choose_runs s₂ (by rw [called.x, upd_other _ _ (by decide), x₁]; exact own.1)
  obtain ⟨steps, keep⟩ := Routine.steps st before pc₁ call
    (fun x hx => by
      have ne : x ≠ slot s := fun e => hx (e ▸ own.2)
      rw [mem₁, upd_other _ _ ne]
      exact keep₂ x ne) called.rest.2.2 after
  refine ⟨s₃, steps, keep, same₁.trans (called.same.trans same₃), ?_, fun x hx => ?_, fun n hn => ?_⟩
  · rw [pc₃, called.x, upd_other _ _ (by decide), x₃₀]
  · rw [mem₃]
    exact keep₂ x (hx 16 (by decide) (by decide))
  · cases hn
    rw [value, received, called.x, called.mem, upd_same, upd_other _ _ (by decide), x₁]
    have small := r.isLt
    unfold readResult
    by_cases h : r.toNat < 256
    · rw [if_pos h, if_pos h, if_pos h, if_pos (by decide), upd_same]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth]
      omega
    · rw [if_neg h, if_neg h, if_neg h]
      split
      · rfl
      · rw [low_signExtend, if_neg]
        intro e
        have := congrArg BitVec.toNat e
        simp at this
        omega

theorem exit_served (st : Stub zones s.mem s.pc exitCode.words) (r : Int32) :
    ∃ s', Served zones exitCode s [.Event_syscall "exit" [.EVint (lowByte ((s.x 0).setWidth 32))] (.EVint r)] .Vundef s' := by
  have before : Runs zones exitCode.before s { s with x := upd s.x 8 94, pc := s.pc + 4 } := .last rfl (.quiet rfl)
  have call := Kernel.exit (zones := zones) (s := { s with x := upd s.x 8 94, pc := s.pc + 4 }) r rfl
  obtain ⟨steps, keep⟩ := Routine.steps st before rfl call (fun _ _ => rfl) rfl (.last rfl (.quiet rfl))
  exact ⟨_, by rw [low_of]; exact steps, keep, ⟨fun r hr => upd_used hr rfl, rfl, rfl⟩, rfl, fun _ _ => rfl, fun _ h => by cases h⟩

/-! ## The library -/

attribute [local instance] externalCalls

/-- All functions that the program declares have code here. -/
def onlyStubs (p : Asm.Program) : Bool :=
  (externals (LCC.Genv.globalenv p)).all fun (_, ef) => stub ef != []

theorem stub_cases {name : String} {sg : Signature} (h : stub (.EF_external name sg) ≠ []) :
    name = "putchar" ∨ name = "getchar" ∨ name = "exit" := by
  simp only [stub] at h
  split at h
  · exact .inl (by assumption)
  split at h
  · exact .inr (.inl (by assumption))
  split at h
  · exact .inr (.inr (by assumption))
  · contradiction

variable {A : Place} {rs : Regset} {m m₁ m' : Mem} {abi : Archi.AbiKind}

/-- The words of a routine do what the semantics of system calls says. -/
theorem stub_call {ef : ExternalFunction} {args : List Val} {res : Val} {t : Trace} {ge : Senv.T} (ok : stub ef ≠ [])
    (st : Start A zones rs m s) (code : Stub zones s.mem s.pc (stub ef)) (hargs : extcall_arguments abi rs m (ef_sig ef) args)
    (hy : Expanded.yield (rs .SP) m = some m₁) (hext : external_call ef ge args m₁ t res m') :
    ∃ s', Steps zones (stub ef).length s t s' ∧ t.length ≤ 1 ∧ s'.pc = s.x 30 ∧ (∀ x, zones.fixed x → s'.mem x = s.mem x) ∧
      Start A zones (set_pair (loc_external_result (ef_sig ef)) res (undef_caller_save_regs rs)) m' s' := by
  obtain ⟨-, -, below⟩ := st.mem.yield (n := 16) st.layout st.regs.sp hy (by decide) fun _ _ => rfl
  have own : zones.readable (slot s) ∧ zones.writable (slot s) := below 16 (by decide) (by decide)
  cases ef <;> try exact absurd rfl ok
  rename_i name sg
  have plain : ExtraBuiltin.lookup name sg = none :=
    ExtraBuiltin.lookup_none (by rcases stub_cases ok with rfl | rfl | rfl <;> decide) sg
  have hext : function name sg _ _ _ _ _ _ := hext
  rw [function_call plain] at hext
  cases hext with
  | intro sv l n _ call len =>
    cases call_values (service_args call) st.regs hargs
    have finish : ∀ {rt : Routine} {s'}, stub (.EF_external name sg) = rt.words →
        Served zones rt s [.Event_syscall name ((sv.shown (intArgs s sg.sig_args.length)).map .EVint) (.EVint n)]
          (sv.value (intArgs s sg.sig_args.length) n) s' →
        ∃ s', Steps zones (stub (.EF_external name sg)).length s
          [.Event_syscall name ((sv.shown (intArgs s sg.sig_args.length)).map .EVint) (.EVint n)] s' ∧
          [Event.Event_syscall name ((sv.shown (intArgs s sg.sig_args.length)).map .EVint) (.EVint n)].length ≤ 1 ∧ s'.pc = s.x 30 ∧
          (∀ x, zones.fixed x → s'.mem x = s.mem x) ∧
          Start A zones (set_pair (loc_external_result (ef_sig (.EF_external name sg)))
            (sv.value (intArgs s sg.sig_args.length) n) (undef_caller_save_regs rs)) m₁ s' := by
      intro rt s' words served
      refine ⟨s', by rw [words]; exact served.steps, Nat.le_refl _, served.pc, served.keep, ?_⟩
      obtain ⟨mem, lay, -⟩ := st.mem.yield st.layout st.regs.sp hy (by decide) served.scratch
      have value := service_value call (intArgs s sg.sig_args.length) n
      refine ⟨st.regs.returned served.same.kept (value.imp (·.1) (·.1)) ?_, mem, lay⟩
      rcases value with ⟨-, k, e⟩ | ⟨-, e⟩
      · have := served.value k e
        rw [e]
        exact this
      · rw [e]; trivial
    rcases stub_cases ok with rfl | rfl | rfl
    · simp only [service, if_true] at call
      split at call <;> cases call
      rename_i ty
      have one : intArgs s sg.sig_args.length = [(s.x 0).setWidth 32] := by rw [(takes_ok ty).1]; rfl
      obtain ⟨s', served⟩ := putchar_served code own n
      refine finish (rt := putcharCode) rfl ?_ (s' := s')
      rw [one]
      exact served
    · simp only [service, show ¬ ("getchar" = "putchar") by decide, if_false, if_true] at call
      split at call <;> cases call
      rename_i ty
      have none : intArgs s sg.sig_args.length = [] := by rw [(takes_ok ty).1]; rfl
      obtain ⟨s', served⟩ := getchar_served code own n
      refine finish (rt := getcharCode) rfl ?_ (s' := s')
      rw [none]
      exact served
    · simp only [service, show ¬ ("exit" = "putchar") by decide, show ¬ ("exit" = "getchar") by decide, if_false,
        if_true] at call
      split at call <;> cases call
      rename_i ty
      have one : intArgs s sg.sig_args.length = [(s.x 0).setWidth 32] := by rw [(takes_ok ty).1]; rfl
      obtain ⟨s', served⟩ := exit_served code n
      refine finish (rt := exitCode) rfl ?_ (s' := s')
      rw [one]
      exact served

/-- So they are a faithful library. -/
theorem stubs_faithful [Caller] {p : Asm.Program} {r : Loading} (hr : r.image.stub = stub) (abi : Archi.AbiKind)
    (zones : Zones) (size : Int) (h : onlyStubs p = true) :
    Faithful abi zones r.image (stubLibrary zones r) size p := by
  refine ⟨?_, ?_, ?_, extra_faithful p⟩
  · intro A rs m m₁ m' s b ef args res t _ st world al pc hf ha hargs hy hext
    have ok := List.all_eq_true.mp h _ (mem_externals hf)
    simp only [bne_iff_ne, ne_eq] at ok
    obtain ⟨a, ha', -, code⟩ := world.external b ef hf
    cases ha.symm.trans ha'
    rw [hr] at code
    obtain ⟨s', steps, one, next, keep, st'⟩ := stub_call ok st code hargs hy hext
    exact ⟨A, s', fun _ _ h => h, ⟨by rw [hr]; exact ok, one, by rw [hr]; exact steps, by rw [hr]; exact code⟩, next, keep, st'⟩
  · intro ef s s₁ s₂ t₁ t₂ h₁ h₂
    exact h₁.2.2.1.determ h₂.2.2.1 h₁.2.1 h₂.2.1
  · intro ef s s' t h
    exact h.2.1

end LCC.AArch64.Machine
