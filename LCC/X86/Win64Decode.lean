/-
  LCC — Lean C Compiler
  Decode the actual Win64 Asm sequence. Check the ABI home moves, reject
  32-bit stack pointer writes, then validate the exact return sequence.
-/
import LCC.X86.Win64Entry
import LCC.X86_32.Decode

namespace LCC.X86_64.Win64
open X86_32 (Insn Scalar Stack State)

/-- Only the stack pointer updates differ from the shared scalar subset.
    An IA32 ADD or SUB on ESP would clear the upper half of RSP. -/
def decodeWiden (a : Asm.Instruction) : Option Insn :=
  if a = .Psubq_ri .RSP 8 then some .sub8
  else if a = .Paddq_ri .RSP 8 then some .add8
  else do
    let i ← X86_32.decodeInsn a
    guard (i ≠ .sub8 ∧ i ≠ .add8)
    return i

theorem decode_widen (i : Insn) (he : i.encodable = true) : decodeWiden (widen i) = some i := by
  by_cases hs : i = .sub8
  · subst i; rfl
  by_cases ha : i = .add8
  · subst i; rfl
  have hw : widen i = i.asm := by cases i <;> first | rfl | contradiction
  have hd := (X86_32.decodeInsn_iff i.asm i).mpr ⟨he, rfl⟩
  have hs' : i.asm ≠ .Psubq_ri .RSP 8 := by
    intro h
    rw [h] at hd
    contradiction
  have ha' : i.asm ≠ .Paddq_ri .RSP 8 := by
    intro h
    rw [h] at hd
    contradiction
  rw [hw, decodeWiden, if_neg hs', if_neg ha', hd]
  simp [guard, hs, ha]

private theorem decode_body (body : X86_32.Code) (he : body.all Insn.encodable = true) :
    (body.map widen).mapM decodeWiden = some body := by
  induction body with
  | nil => rfl
  | cons i body ih =>
    simp only [List.all_cons, Bool.and_eq_true] at he
    simp [List.mapM_cons, decode_widen i he.1, ih he.2]

/-- Recover the checked prologue, body and epilogue boundaries from only
    the function signature and the instruction stream. -/
def decodeAsm (a : Asm.Function) : Option Function := do
  let stores ← home a.fn_sig
  guard (a.fn_code.take stores.length = stores)
  let rest := a.fn_code.drop stores.length
  let epilogue := finish (proj_sig_res a.fn_sig)
  let n := rest.length - epilogue.length
  guard (rest.drop n = epilogue)
  let body ← (rest.take n).mapM decodeWiden
  return ⟨a.fn_sig, stores, body⟩

theorem decode_asm {g : Function} (hh : home g.signature = some g.stores)
    (he : g.body.all Insn.encodable = true) : decodeAsm g.asm = some g := by
  have ht : ∀ (a b : Asm.code), (a ++ b).take a.length = a := by intro a b; simp
  have hd : ∀ (a b : Asm.code), (a ++ b).drop a.length = b := by intro a b; simp
  simp only [decodeAsm, Function.asm, List.append_assoc, hh, ht, hd, List.length_append,
    Nat.add_sub_cancel, decode_body _ he, bind, Bind.bind, Option.bind, guard, if_true]
  <;> rfl

def runCode (a : Asm.Function) (regs : Registers) (s : State) :
    Option (Int64 × Val × Stack) := do
  let g ← decodeAsm a
  g.run regs s

theorem runCode_asm {f : Cminor.Function} {g : Function}
    (h : X86.ScalarLeaf.win64 f = some g) (regs : Registers) (s : State) :
    runCode g.asm regs s = g.run regs s := by
  obtain ⟨_, _, hc⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, _, _, _, hsig, hh, he, _⟩ := compile_spec hc
  rw [← hsig] at hh
  simp [runCode, decode_asm hh he]

def compileAsm (f : Cminor.Function) : Option Asm.Function :=
  (X86.ScalarLeaf.win64 f).map Function.asm

theorem compileAsm_correct [ExternalCalls] {f : Cminor.Function} {a : Asm.Function}
    (h : compileAsm f = some a) (ge : Cminor.genv) (m : Mem) (k : Cminor.Cont)
    (args : List Scalar) (ha : args.map Scalar.typ = proj_sig_args f.fn_sig)
    (regs : Registers) (s : State) (pads : List Int32) (ra : Int64) (shadow tail : Stack)
    (hi : incoming regs 0 4 args pads) (hsh : shadow.length = 8)
    (hs : s.stack = entryStack args pads ra shadow tail) :
    ∃ (v : Val) (m' : Mem),
      Smallstep.Plus Cminor.Step ge (.Callstate (.Internal f) (args.map Scalar.val) k m) E0
        (.Returnstate v (Cminor.call_cont k) m') ∧
      runCode a regs s = some (ra, v, words args pads ++ (shadow.drop (2*args.length) ++ tail)) := by
  obtain ⟨g, hc, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [runCode_asm hc]
  exact run_correct hc ge m k args ha regs s pads ra shadow tail hi hsh hs

end LCC.X86_64.Win64
