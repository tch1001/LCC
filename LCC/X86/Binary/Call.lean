/- A direct-call instruction at any validated source position executes to
   the named destination. A constant-return callee can also be run back to
   the exact byte following the call. -/
import LCC.X86.Binary.Site
import LCC.X86.Binary.Run

namespace LCC.Binary
namespace Machine

/-- Only the relevant bytes are constrained. A caller and callee can share
    one flat memory and the same PIE bias. -/
def Loaded (exe : ByteArray) (s : Elf.Symbol) (bias : Nat) (m : Mem) : Prop :=
  ∀ i < s.size, m (bias+s.addr+i) = byte exe (s.off exe+i)

theorem Loaded.holds {exe s bias m} (h : Loaded exe s bias m) :
    Holds m (bias+s.addr) (s.bytes exe) := by
  unfold Holds Elf.Symbol.bytes
  rw [slice_length]
  apply List.map_congr_left
  exact fun i hi => h i (List.mem_range.mp hi)

theorem call_step {m p sp a d dest}
    (code : Holds m p (0xe8 :: d)) (width : d.length = 4)
    (reach : (p : Int) + 5 + signed d = (dest : Nat))
    (lo : 8 ≤ sp) (hi : sp < 2^64) (target : dest < 2^64) :
    step ⟨p,sp,a,m⟩ = some ⟨dest,sp-8,a,store m (sp-8) (p+5)⟩ := by
  unfold Holds at code
  rw [List.length_cons, width, fetch_succ, List.cons.injEq] at code
  have hw : wrap ((sp : Int) - 8) = sp-8 := by
    unfold wrap
    rw [Int.emod_eq_of_lt (by omega) (by omega)]
    omega
  have hd : wrap dest = dest := by
    unfold wrap
    rw [Int.emod_eq_of_lt (by omega) (by omega)]
    simp
  simp only [step, code.1, code.2, hw, reach, hd]

theorem run_add (n k : Nat) (s : State) :
    run (n+k) s = (run n s).bind (run k) := by
  induction n generalizing s with
  | zero => simp [run]
  | succ n ih =>
    rw [Nat.succ_add, run, run, Option.bind_assoc]
    exact congrArg (Option.bind (step s)) (funext (ih ·))

end Machine

open Machine

theorem Site.loaded {u s before i pc f bias m}
    (h : Site u s before i pc f) (hm : Loaded u.exe s.exe bias m) :
    Holds m (bias+s.exe.addr+pc) f.exe := by
  unfold Holds
  refine Eq.trans ?_ h.linkedBytes
  apply List.map_congr_left
  intro j hj
  have bound := h.linkedBound
  have hj' := List.mem_range.mp hj
  simpa only [Nat.add_assoc] using hm (pc+j) (by omega)

theorem CallSite.step {u s t before id sg pc d bias m sp a}
    (h : CallSite u s t before id sg pc d) (hm : Loaded u.exe s.exe bias m)
    (lo : 8 ≤ sp) (hi : sp < 2^64) (target : bias+t.exe.addr < 2^64) :
    Machine.step ⟨bias+s.exe.addr+pc,sp,a,m⟩ =
      some ⟨bias+t.exe.addr,sp-8,a,store m (sp-8) (bias+s.exe.addr+pc+5)⟩ := by
  have hd := h.reaches
  exact call_step (h.instruction.loaded hm) h.width (by omega) lo hi target

/-- CALL, six instructions of the callee, then back at the caller. The
    return slot at sp-8 and the callee scratch slot at sp-16 both remain
    visible in memory. -/
theorem CallSite.roundtrip {u s t before id sg pc d bias m sp a n}
    (h : CallSite u s t before id sg pc d)
    (callee : Body u t (constantMain n))
    (callerMem : Loaded u.exe s.exe bias m)
    (targetMem : Loaded u.exe t.exe bias m)
    (lo : 16 ≤ sp) (hi : sp < 2^64)
    (resume : bias+s.exe.addr+pc+5 < 2^64)
    (target : bias+t.exe.addr+23 ≤ 2^64)
    (sep : Apart (sp-16) 16 (bias+t.exe.addr) 23) :
    let ra := bias+s.exe.addr+pc+5
    run 7 ⟨bias+s.exe.addr+pc,sp,a,m⟩ =
      some ⟨ra,sp,n.toNat,store (store m (sp-8) ra) (sp-16) sp⟩ := by
  let ra := bias+s.exe.addr+pc+5
  have ht := targetMem.holds
  rw [callee.constant_bytes.2.1] at ht
  have code : Holds (store m (sp-8) ra) (bias+t.exe.addr) (leafBytes n) :=
    ht.disjoint (by rw [leafBytes_length]; unfold Apart at *; omega)
  have hf := run_leaf code (store_read m (sp-8) ra) (by omega) (by omega) resume
    (by unfold Apart at *; omega) a
  rw [show sp-8+8 = sp by omega, show sp-8-8 = sp-16 by omega] at hf
  dsimp only
  rw [run, h.step callerMem (by omega) hi (by omega)]
  exact hf

end LCC.Binary
