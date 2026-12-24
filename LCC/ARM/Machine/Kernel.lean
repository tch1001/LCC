/- The kernel, and the machine code of `putchar` and `getchar`.

   A process asks the kernel with `svc #0`: the number of the request is in
   R7, the arguments are in R0 to R2, and the answer comes back in R0. Two
   requests are modelled, each for one byte: `write` to standard output and
   `read` from standard input. The kernel changes nothing else, but for the
   byte that `read` stores.

   Both functions are the same fifteen words, but for the number of the
   request and the file descriptor. They use one byte of memory at the address
   `buffer`, which the last word of the code holds, and put its old value back
   before they return. So a call leaves the memory as it was. -/
import LCC.ARM.Machine.Process
import LCC.ARM.Machine.Runtime
import LCC.ARM.Services

namespace LCC.ARM.A32

variable {t : Target} {Z : Zones} {s s' q : MState} {l : List Item} {base buffer : Address} {nr file : BitVec 8}

/-! ## The kernel -/

/-- The answer of the kernel as a number. An address, which no kernel gives,
    counts as -1. -/
def answer : Eventval → Int32
  | .EVint a => a
  | _ => -1

theorem answer_of {se : Senv} {ev : Eventval} {v : Val} (h : Events.EventvalMatch se ev .Tint v) : answer ev = answerOf v := by
  cases h <;> rfl

/-- What `read` returns for an answer: one byte, the end of the input, or an
    error. -/
def readResult (a : Int32) : Int32 := if a.toNat < 256 then 1 else if a = 256 then 0 else a

/-- The kernel at `svc #0`, for the requests `write` (4) of one byte to
    standard output and `read` (3) of one byte from standard input. `ok` says
    which answers there are. The event of `write` shows the byte and the
    answer: the number of bytes written, or an error. The event of `read`
    shows the byte read, 256 for the end of the input, or an error. -/
inductive Kernel (ok : Eventval → Prop) (Z : Zones) : MState → ARM.Trace → MState → Prop where
  | write {s : MState} {ev : Eventval} (h : ok ev) (request : s.x 7 = 4) (descriptor : s.x 0 = 1) (count : s.x 2 = 1)
      (seen : Z.readable (s.x 1)) :
      Kernel ok Z s [.Event_syscall "putchar" [.EVint ((s.mem (s.x 1)).setWidth 32)] ev] (s.setR 0 (answer ev)).next
  | read {s : MState} {ev : Eventval} (h : ok ev) (request : s.x 7 = 3) (descriptor : s.x 0 = 0) (count : s.x 2 = 1)
      (free : ¬ Z.fixed (s.x 1)) :
      Kernel ok Z s [.Event_syscall "getchar" [] ev]
        ({ s with x := upd s.x 0 (readResult (answer ev))
                  mem := if (answer ev).toNat < 256 then upd s.mem (s.x 1) ((answer ev).setWidth 8) else s.mem } : MState).next

/-- The answers of a kernel: numbers. -/
def Numbers (ev : Eventval) : Prop := ∃ a, ev = .EVint a

/-- The answers that the semantics of external calls has to admit. -/
def Typed (se : Senv) (ev : Eventval) : Prop := eventval_valid se ev ∧ eventval_type ev = .Tint

theorem Numbers.typed {se : Senv} {ev : Eventval} (h : Numbers ev) : Typed se ev := by
  obtain ⟨a, rfl⟩ := h
  exact ⟨trivial, rfl⟩

variable {ok ok' : Eventval → Prop} {tr tr' : ARM.Trace}

theorem Kernel.imp (h : Kernel ok Z s tr q) (sub : ∀ ev, ok ev → ok' ev) : Kernel ok' Z s tr q := by
  cases h with
  | write h request descriptor count seen => exact .write (sub _ h) request descriptor count seen
  | read h request descriptor count free => exact .read (sub _ h) request descriptor count free

/-- A kernel can answer with a number. -/
theorem Kernel.numbers (h : Kernel ok Z s tr q) : ∃ tr' q', Kernel Numbers Z s tr' q' := by
  cases h with
  | write h request descriptor count seen => exact ⟨_, _, .write ⟨0, rfl⟩ request descriptor count seen⟩
  | read h request descriptor count free => exact ⟨_, _, .read ⟨0, rfl⟩ request descriptor count free⟩

theorem Kernel.single (h : Kernel ok Z s tr q) : tr.length ≤ 1 := by
  cases h <;> exact Nat.le_refl _

theorem Kernel.keep (h : Kernel ok Z s tr q) : ∀ x, Z.fixed x → q.mem x = s.mem x := by
  cases h with
  | write => exact fun _ _ => rfl
  | read h request descriptor count free =>
    intro x hx
    change (if _ then upd s.mem (s.x 1) _ else s.mem) x = s.mem x
    split
    · rw [upd, if_neg]
      rintro rfl
      exact free hx
    · rfl

theorem Kernel.rest (h : Kernel ok Z s tr q) : q.pc = s.pc + 4 ∧ (∀ r : Reg, r ≠ 0 → q.x r = s.x r) ∧ q.d = s.d := by
  cases h <;> exact ⟨rfl, fun r hr => if_neg hr, rfl⟩

/-- Two answers to the same request. -/
theorem Kernel.determ {se : Senv} (h₁ : Kernel (Typed se) Z s tr q) (h₂ : Kernel (Typed se) Z s tr' s') :
    MatchTraces se tr tr' ∧ (tr = tr' → q = s') := by
  cases h₁ with
  | write h request descriptor count seen =>
    cases h₂ with
    | write h' => exact ⟨.syscall _ _ _ _ h.1 h'.1 (h.2.trans h'.2.symm), fun e => by cases e; rfl⟩
    | read h' request' => rw [request] at request'; cases request'
  | read h request descriptor count free =>
    cases h₂ with
    | write h' request' => rw [request] at request'; cases request'
    | read h' => exact ⟨.syscall _ _ _ _ h.1 h'.1 (h.2.trans h'.2.symm), fun e => by cases e; rfl⟩

/-! ## Instructions of the routines -/

theorem holds_eq (f : Flags) : holds 0#4 f = f.z := by
  simp only [holds, show parts 3 1 (0 : BitVec 4) = (0, 0) by decide]; rfl

/-- `ldr d, [pc, #imm]` -/
theorem exec_literal {d : Reg} {imm : BitVec 12} {w : Word} (hd : d ≠ 15) (al : aligned (s.pc + 8 + imm.setWidth 32) 4 = true)
    (hw : BitVec.ofNat 32 (readBytes s.mem (s.pc + 8 + imm.setWidth 32) 4) = w) :
    exec t (.mem true false true .off 15 d (.imm imm)) s = some (s.setR d w).next := by
  have hd' : (d = 15#4) = False := eq_false hd
  have al' : aligned (s.pc + 8#32 + imm.setWidth 32) 4 = true := al
  have hw' : BitVec.ofNat 32 (readBytes s.mem (s.pc + 8#32 + imm.setWidth 32) 4) = w := hw
  simp [exec, transfer, indexed, MState.r, hd', al', hw']

/-- `ldrb d, [n]` -/
theorem exec_loadByte {n d : Reg} (hn : n ≠ 15) (hd : d ≠ 15) :
    exec t (.mem true true true .off n d (.imm 0)) s = some (s.setR d ((s.mem (s.x n)).setWidth 32)).next := by
  have hn' : (n = 15#4) = False := eq_false hn
  have hd' : (d = 15#4) = False := eq_false hd
  simp [exec, transfer, indexed, MState.r, hn', hd', aligned, readBytes, Nat.mod_one]

/-- `strb d, [n]` -/
theorem exec_storeByte {n d : Reg} (hn : n ≠ 15) (hd : d ≠ 15) :
    exec t (.mem false true true .off n d (.imm 0)) s =
      some ({ s with mem := upd s.mem (s.x n) ((s.x d).setWidth 8) } : MState).next := by
  have hn' : (n = 15#4) = False := eq_false hn
  have hd' : (d = 15#4) = False := eq_false hd
  simp [exec, transfer, indexed, MState.r, hn', hd', aligned, writeBytes, Nat.mod_one]

/-- `mov d, #v` -/
theorem exec_moveImm {d : Reg} {v : BitVec 8} (hd : d ≠ 15) :
    exec t (.alu .mov false 0 d (.imm 0 v)) s = some (s.setR d (v.setWidth 32)).next := by
  have hd' : (d = 15#4) = False := eq_false hd
  simp [exec, operand, alu, hd', BitVec.rotateRight, BitVec.rotateRightAux]

/-- `mvn d, #0` -/
theorem exec_ones {d : Reg} (hd : d ≠ 15) :
    exec t (.alu .mvn false 0 d (.imm 0 0)) s = some (s.setR d (-1)).next := by
  have hd' : (d = 15#4) = False := eq_false hd
  simp [exec, operand, alu, hd', BitVec.rotateRight, BitVec.rotateRightAux]

/-- `mov d, m` -/
theorem exec_moveReg {d m : Reg} (hd : d ≠ 15) (hm : m ≠ 15) :
    exec t (.alu .mov false 0 d (reg m)) s = some (s.setR d (s.x m)).next := by
  have hd' : (d = 15#4) = False := eq_false hd
  have hm' : (m = 15#4) = False := eq_false hm
  simp [exec, operand, alu, hd', hm', reg, MState.r, shiftConst]

/-- `cmp n, #v` -/
theorem exec_compare {n : Reg} {v : BitVec 8} (hn : n ≠ 15) :
    exec t (.cmp false n (.imm 0 v)) s =
      some ({ s with flags := (addWithCarry (s.x n) (~~~(v.setWidth 32)) true).2 } : MState).next := by
  have hn' : (n = 15#4) = False := eq_false hn
  simp [exec, operand, hn', MState.r, BitVec.rotateRight, BitVec.rotateRightAux]
  rfl

/-- An instruction with a condition that sets a register. -/
theorem perform_set {c : BitVec 4} {i : Inst} {d : Reg} {v : BitVec 32} (h : exec t i s = some (s.setR d v).next) :
    perform t c i s = some (s.setR d (if holds c s.flags then v else s.x d)).next := by
  unfold perform
  split
  · exact h
  · have same : upd s.x d (s.x d) = s.x := by funext r; simp only [upd]; split <;> simp [*]
    simp only [MState.setR, same]

theorem reads_byte {load : Bool} {n d : Reg} (hn : n ≠ 15) (seen : Z.readable (s.x n)) :
    Reads Z (.mem load true true .off n d (.imm 0)) s := by
  intro a k e
  cases load
  · cases e
  · have hn' : (n = 15#4) = False := eq_false hn
    simp [loads, indexed, MState.r, hn'] at e
    obtain ⟨rfl, rfl⟩ := e
    intro j hj
    obtain rfl : j = 0 := by omega
    simpa using seen

theorem reads_literal {d : Reg} {imm : BitVec 12} (seen : ∀ k < 4, Z.readable (s.pc + 8 + imm.setWidth 32 + BitVec.ofNat 32 k)) :
    Reads Z (.mem true false true .off 15 d (.imm imm)) s := by
  intro a k e
  simp [loads, indexed, MState.r] at e
  obtain ⟨rfl, rfl⟩ := e
  exact seen

/-- Instructions one after the other, which may read and write memory. -/
inductive Steps (t : Target) (Z : Zones) : List Item → MState → MState → Prop where
  | nil (s : MState) : Steps t Z [] s s
  | cons {c : BitVec 4} {i : Inst} {xs : List Item} {s s₁ s₂ : MState} (hc : c ≠ 15) (he : perform t c i s = some s₁)
      (quiet : Quiet Z i s s₁) (next : s₁.pc = s.pc + 4) (tail : Steps t Z xs s₁ s₂) : Steps t Z (.inst c i :: xs) s s₂

theorem Steps.walk {xs : List Item} {s s' : MState} (h : Steps t Z xs s s') (k : Nat) (pc : s.pc = base + BitVec.ofNat 32 (4 * k))
    (words : ∀ j x, xs[j]? = some x → l[k + j]? = some x) :
    Walk t Z l base xs.length s s' ∧ s'.pc = base + BitVec.ofNat 32 (4 * (k + xs.length)) := by
  induction h generalizing k with
  | nil => exact ⟨.done _, pc⟩
  | @cons c i xs s s₁ s₂ hc he quiet next _ ih =>
    have pc₁ : s₁.pc = base + BitVec.ofNat 32 (4 * (k + 1)) := by
      rw [next, pc, BitVec.add_assoc, show 4 * (k + 1) = 4 * k + 4 from rfl, BitVec.ofNat_add]; rfl
    obtain ⟨walk, pc'⟩ := ih (k + 1) pc₁ fun j x hx => by
      rw [show k + 1 + j = k + (j + 1) by omega]; exact words (j + 1) x hx
    refine ⟨.step k pc (words 0 _ rfl) hc he quiet walk, ?_⟩
    rw [pc', List.length_cons, show k + 1 + xs.length = k + (xs.length + 1) by omega]

/-! ## The routines -/

/-- The words before `svc`: R1 is the address of the byte, R3 its old value,
    R12 the old R7, and R7, R0 and R2 are the request. -/
def asking (nr file : BitVec 8) : List Item := [
  always (.mem true false true .off 15 1 (.imm 48)),
  always (.mem true true true .off 1 3 (.imm 0)),
  always (.mem false true true .off 1 0 (.imm 0)),
  always (.alu .mov false 0 12 (reg 7)),
  always (.alu .mov false 0 7 (.imm 0 nr)),
  always (.alu .mov false 0 0 (.imm 0 file)),
  always (.alu .mov false 0 2 (.imm 0 1))]

/-- The words after `svc`: the result is the byte if the answer was 1, and
    -1 otherwise. -/
def answered : List Item := [
  always (.cmp false 0 (.imm 0 1)),
  .inst 0 (.mem true true true .off 1 0 (.imm 0)),
  .inst 1 (.alu .mvn false 0 0 (.imm 0 0)),
  always (.mem false true true .off 1 3 (.imm 0)),
  always (.alu .mov false 0 7 (reg 12))]

/-- `putchar` with 4 and 1, `getchar` with 3 and 0. -/
def routine (nr file : BitVec 8) (buffer : Address) : List Item :=
  asking nr file ++ .data svc :: answered ++ [ret, .data buffer]

/-- The state after an instruction that sets a register. -/
def assign (d : Reg) (v : BitVec 32) (s : MState) : MState := (s.setR d v).next

/-- The state after `strb d, [n]`. -/
def store (n d : Reg) (s : MState) : MState := ({ s with mem := upd s.mem (s.x n) ((s.x d).setWidth 8) } : MState).next

/-- The state in which the routine asks the kernel: R1 is the address of the
    byte, R3 its old value, and R12 the old R7. -/
def ask (nr file : BitVec 8) (buffer : Address) (s : MState) : MState :=
  let s₁ := assign 1 buffer s
  let s₂ := assign 3 ((s₁.mem (s₁.x 1)).setWidth 32) s₁
  let s₃ := store 1 0 s₂
  let s₄ := assign 12 (s₃.x 7) s₃
  let s₅ := assign 7 (nr.setWidth 32) s₄
  let s₆ := assign 0 (file.setWidth 32) s₅
  assign 2 ((1 : BitVec 8).setWidth 32) s₆

/-- The state before the routine returns, from the one that the kernel left:
    the result is the byte if the answer was 1, and -1 otherwise. -/
def settled (q : MState) : MState :=
  let q₁ : MState := ({ q with flags := (addWithCarry (q.x 0) (~~~((1 : BitVec 8).setWidth 32)) true).2 } : MState).next
  let q₂ := assign 0 (if holds 0 q₁.flags then (q₁.mem (q₁.x 1)).setWidth 32 else q₁.x 0) q₁
  let q₃ := assign 0 (if holds 1 q₂.flags then -1 else q₂.x 0) q₂
  let q₄ := store 1 3 q₃
  assign 7 (q₄.x 12) q₄

/-- The state in which the routine has returned. -/
def back (q : MState) : MState := { settled q with pc := (settled q).x 14 }

theorem store_keep {n d : Reg} (free : ¬ Z.fixed buffer) (e : s.x n = buffer) : ∀ x, Z.fixed x → (store n d s).mem x = s.mem x := by
  intro x hx
  change upd s.mem (s.x n) _ x = _
  rw [upd, if_neg]
  rintro rfl
  exact free (e ▸ hx)

/-- From the first word to `svc`. -/
theorem ask_walk (hl : l = routine nr file buffer) (pc : s.pc = base) (al : base.toNat % 4 = 0)
    (word : BitVec.ofNat 32 (readBytes s.mem (base + 56) 4) = buffer)
    (text : ∀ k < 4, Z.readable (base + 56 + BitVec.ofNat 32 k)) (free : ¬ Z.fixed buffer) (seen : Z.readable buffer) :
    Walk t Z l base 7 s (ask nr file buffer s) ∧ (ask nr file buffer s).pc = base + 28 := by
  have lit : s.pc + 8 + (48 : BitVec 12).setWidth 32 = base + 56 := by
    rw [pc, BitVec.add_assoc]; rfl
  have steps : Steps t Z (asking nr file) s (ask nr file buffer s) := by
    refine .cons (by decide) (perform_always (exec_literal (w := buffer) (by decide) ?_ (by rw [lit]; exact word)))
      ⟨fun _ _ => rfl, reads_literal (by rw [lit]; exact text)⟩ rfl ?_
    · rw [lit]
      simp only [aligned, beq_iff_eq, BitVec.toNat_add]
      have : (56 : BitVec 32).toNat = 56 := rfl
      omega
    refine .cons (by decide) (perform_always (exec_loadByte (by decide) (by decide))) ⟨fun _ _ => rfl, reads_byte (by decide) seen⟩ rfl ?_
    refine .cons (by decide) (perform_always (exec_storeByte (by decide) (by decide)))
      ⟨store_keep free rfl, reads_byte (by decide) seen⟩ rfl ?_
    refine .cons (by decide) (perform_always (exec_moveReg (by decide) (by decide))) ⟨fun _ _ => rfl, .none rfl⟩ rfl ?_
    refine .cons (by decide) (perform_always (exec_moveImm (by decide))) ⟨fun _ _ => rfl, .none rfl⟩ rfl ?_
    refine .cons (by decide) (perform_always (exec_moveImm (by decide))) ⟨fun _ _ => rfl, .none rfl⟩ rfl ?_
    exact .cons (by decide) (perform_always (exec_moveImm (by decide))) ⟨fun _ _ => rfl, .none rfl⟩ rfl (.nil _)
  subst hl
  exact steps.walk 0 (by simpa using pc) fun j x hx => by
    have : j < 7 := (List.getElem?_eq_some_iff.mp hx).1
    rcases j with _ | _ | _ | _ | _ | _ | _ | j <;> first | exact hx | omega

/-- From the word after `svc` to the caller. -/
theorem back_walk (hl : l = routine nr file buffer) (pc : q.pc = base + 32) (address : q.x 1 = buffer)
    (free : ¬ Z.fixed buffer) (seen : Z.readable buffer) : Walk t Z l base 6 q (back q) := by
  have seen' : Z.readable (q.x 1) := address ▸ seen
  have steps : Steps t Z answered q (settled q) := by
    refine .cons (by decide) (perform_always (exec_compare (by decide))) ⟨fun _ _ => rfl, .none rfl⟩ rfl ?_
    refine .cons (by decide) (perform_set (exec_loadByte (by decide) (by decide))) ⟨fun _ _ => rfl, reads_byte (by decide) seen'⟩ rfl ?_
    refine .cons (by decide) (perform_set (exec_ones (by decide))) ⟨fun _ _ => rfl, .none rfl⟩ rfl ?_
    refine .cons (by decide) (perform_always (exec_storeByte (by decide) (by decide)))
      ⟨store_keep free address, reads_byte (by decide) seen'⟩ rfl ?_
    exact .cons (by decide) (perform_always (exec_moveReg (by decide) (by decide))) ⟨fun _ _ => rfl, .none rfl⟩ rfl (.nil _)
  subst hl
  obtain ⟨walk, pc'⟩ := steps.walk (l := routine nr file buffer) (base := base) 8 pc fun j x hx => by
    have : j < 5 := (List.getElem?_eq_some_iff.mp hx).1
    rcases j with _ | _ | _ | _ | _ | j <;> first | exact hx | omega
  exact walk.trans (.step (i := .jump false 14) 13 pc' rfl (by decide) (perform_always rfl) ⟨fun _ _ => rfl, .none rfl⟩ (.done _))

/-! ## What a call does -/

theorem upd_same {A B : Type} [DecidableEq A] (f : A → B) (a : A) (b : B) : upd f a b a = b := if_pos rfl

theorem byte_again (b : BitVec 8) : (b.setWidth 32).setWidth 8 = b := by
  apply BitVec.eq_of_toNat_eq
  have := b.isLt
  simp only [BitVec.toNat_setWidth]
  omega

theorem small_again {a : Int32} (h : a.toNat < 256) : (a.setWidth 8).setWidth 32 = a := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth]
  omega

theorem one_wide : (1 : BitVec 8).setWidth 32 = 1#32 := by decide

theorem compare_one (a : BitVec 32) : (addWithCarry a (~~~((1 : BitVec 8).setWidth 32)) true).2.z = decide (a = 1) := by
  rw [one_wide]
  have e : (addWithCarry a (~~~(1#32)) true).2.z = ((addWithCarry a (~~~(1#32)) true).1 == 0#32) := rfl
  rw [e, addWithCarry_sub, Bool.eq_iff_iff]
  simp only [beq_iff_eq, decide_eq_true_eq]
  constructor <;> intro h <;> bv_omega

theorem ask_request : (ask nr file buffer s).x 7 = nr.setWidth 32 := rfl
theorem ask_descriptor : (ask nr file buffer s).x 0 = file.setWidth 32 := rfl
theorem ask_count : (ask nr file buffer s).x 2 = 1 := by
  rw [show (ask nr file buffer s).x 2 = (1 : BitVec 8).setWidth 32 from rfl]; decide
theorem ask_address : (ask nr file buffer s).x 1 = buffer := rfl
theorem ask_memory : (ask nr file buffer s).mem = upd s.mem buffer ((s.x 0).setWidth 8) := rfl

theorem ask_byte : ((ask nr file buffer s).mem ((ask nr file buffer s).x 1)).setWidth 32 = Service.lowByte (s.x 0) := by
  rw [ask_address, ask_memory, upd_same]; rfl

theorem back_x (q : MState) (r : Reg) : (back q).x r = (settled q).x r := rfl

/-- The result: the byte in memory, if the kernel left 1 in R0. -/
theorem settled_value (q : MState) : (settled q).x 0 = if q.x 0 = 1 then (q.mem (q.x 1)).setWidth 32 else -1 := by
  simp only [settled, assign, store, MState.setR, MState.next, upd_at, BitVec.reduceEq, reduceIte]
  have ne : ∀ f, holds (1 : BitVec 4) f = !f.z := holds_ne
  have eq : ∀ f, holds (0 : BitVec 4) f = f.z := holds_eq
  rw [ne, eq, compare_one]
  by_cases h : q.x 0 = 1
  · rw [if_pos h, decide_eq_true h]; rfl
  · rw [if_neg h, decide_eq_false h]; rfl

/-- A call returns to the caller and keeps what the calling convention
    protects, all of D0 to D15, and the memory. -/
theorem back_keeps (h : Kernel ok Z (ask nr file buffer s) tr q) : (back q).pc = s.x 14 ∧ Keeps s (back q) := by
  have again : ∀ (m : Memory) (x : Address), (∀ y, y ≠ buffer → m y = s.mem y) →
      upd m buffer (((s.mem buffer).setWidth 32).setWidth 8) x = s.mem x := by
    intro m x hm
    rw [byte_again, upd]
    split
    · next e => rw [e]
    · next e => exact hm x e
  have other : ∀ (b : BitVec 8) (y : Address), y ≠ buffer → upd s.mem buffer b y = s.mem y := fun b y e => if_neg e
  cases h with
  | write h request descriptor count seen =>
    refine ⟨rfl, fun r hr => ?_, fun _ _ => rfl, funext fun x => again _ x (other _)⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  | read h request descriptor count free =>
    refine ⟨rfl, fun r hr => ?_, fun _ _ => rfl, funext fun x => ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · refine again _ x fun y e => ?_
      change (if _ then upd (ask nr file buffer s).mem buffer _ else (ask nr file buffer s).mem) y = _
      split
      · rw [upd, if_neg e]; exact other _ y e
      · exact other _ y e

set_option maxRecDepth 4000 in
/-- `putchar` asks the kernel to write the low byte of its argument, and
    returns that byte if the kernel has written it. -/
theorem put_request {ev : Eventval} (h : ok ev) (seen : Z.readable buffer) :
    ∃ q, Kernel ok Z (ask 4 1 buffer s) [.Event_syscall "putchar" [.EVint (Service.lowByte (s.x 0))] ev] q ∧
      (back q).x 0 = Service.written (s.x 0) (answer ev) := by
  have step := Kernel.write (Z := Z) (s := ask 4 1 buffer s) h (by rw [ask_request]; decide) (by rw [ask_descriptor]; decide) ask_count
    (by rw [ask_address]; exact seen)
  rw [ask_byte] at step
  refine ⟨_, step, ?_⟩
  rw [back_x, settled_value]
  change (if answer ev = 1 then ((ask 4 1 buffer s).mem ((ask 4 1 buffer s).x 1)).setWidth 32 else -1) = _
  rw [ask_byte]
  rfl

theorem readResult_one (a : Int32) : readResult a = 1 ↔ a.toNat < 256 := by
  unfold readResult
  split
  · simp [*]
  · next h =>
    split
    · simp [h]
    · refine ⟨fun e => ?_, fun lt => absurd lt h⟩
      rw [e] at h
      exact absurd (by decide) h

set_option maxRecDepth 4000 in
/-- `getchar` asks the kernel to read a byte and returns it if there is one. -/
theorem get_request {ev : Eventval} (h : ok ev) (free : ¬ Z.fixed buffer) :
    ∃ q, Kernel ok Z (ask 3 0 buffer s) [.Event_syscall "getchar" [] ev] q ∧ (back q).x 0 = Service.received (answer ev) := by
  refine ⟨_, .read h (by rw [ask_request]; decide) (by rw [ask_descriptor]; decide) ask_count (by rw [ask_address]; exact free), ?_⟩
  rw [back_x, settled_value]
  change (if readResult (answer ev) = 1 then
    ((if (answer ev).toNat < 256 then upd (ask 3 0 buffer s).mem buffer ((answer ev).setWidth 8) else (ask 3 0 buffer s).mem) buffer).setWidth 32
    else -1) = _
  unfold Service.received
  by_cases lt : (answer ev).toNat < 256
  · rw [if_pos ((readResult_one _).mpr lt), if_pos lt, if_pos lt, upd_same, small_again lt]
  · rw [if_neg (mt (readResult_one _).mp lt), if_neg lt]

end LCC.ARM.A32
