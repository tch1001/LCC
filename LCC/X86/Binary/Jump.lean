/- Conditional and unconditional local jumps. No flag values are inferred
   for undefined Asm registers. A concrete five-bit flag vector must be
   supplied, together with the correspondence to Asm's CR registers. -/
import LCC.X86.Binary.Label
import LCC.X86.Binary.Call

namespace LCC.Binary
namespace Machine

abbrev Flags := Asm.Crbit → Bool

/-- Low nibble of a conditional jump opcode. -/
def condition (flags : Flags) : Nat → Bool
  | 2 => flags .CF
  | 3 => !flags .CF
  | 4 => flags .ZF
  | 5 => !flags .ZF
  | 6 => flags .CF || flags .ZF
  | 7 => !flags .CF && !flags .ZF
  | 10 => flags .PF
  | 11 => !flags .PF
  | 12 => flags .OF != flags .SF
  | 13 => flags .OF == flags .SF
  | 14 => (flags .OF != flags .SF) || flags .ZF
  | 15 => (flags .OF == flags .SF) && !flags .ZF
  | _ => false

def flagValue (b : Bool) := if b then I32.one else I32.zero

def Correspond (flags : Flags) (rs : Asm.regset) : Prop :=
  ∀ f, rs (.CR f) = .Vint (flagValue (flags f))

private theorem flag_one (b : Bool) : I32.eq (flagValue b) I32.one = b := by
  cases b <;> decide
private theorem flag_zero (b : Bool) : I32.eq (flagValue b) I32.zero = !b := by
  cases b <;> decide
private theorem xor_one (a b : Bool) :
    I32.eq (I32.xor (flagValue a) (flagValue b)) I32.one = (a != b) := by
  cases a <;> cases b <;> decide
private theorem xor_zero (a b : Bool) :
    I32.eq (I32.xor (flagValue a) (flagValue b)) I32.zero = (a == b) := by
  cases a <;> cases b <;> decide

theorem eval_condition {flags rs} (h : Correspond flags rs) (c : Asm.Testcond) :
    Asm.eval_testcond c rs = some (condition flags (cc c)) := by
  unfold Correspond at h
  cases c <;> simp only [Asm.eval_testcond,h,cc,condition,flag_one,flag_zero,xor_one,xor_zero]

def taken (rs : Asm.regset) : Asm.Instruction → Option Bool
  | .Pjmp_l _ => some true
  | .Pjcc c _ => Asm.eval_testcond c rs
  | _ => none

private def transfer (m : Mem) (p size n : Nat) (test : Bool) : Int :=
  let next : Int := p + size + n
  if test then next + signed (fetch m (p+size) n) else next

private def available (x : Nat) : Prop := (2 ≤ x ∧ x ≤ 7) ∨ (10 ≤ x ∧ x ≤ 15)
private instance (x) : Decidable (available x) := by unfold available; infer_instance

/-- Read the opcode at RIP, including the 0F escape if present. Return a
    mathematical link-time PC plus load bias, before architecture-specific
    canonical-address checks. Unknown condition codes are rejected. -/
def jumpPC (m : Mem) (p : Nat) (flags : Flags) : Option Int :=
  let b := m p
  if b = 0xeb then some (transfer m p 1 1 true)
  else if b = 0xe9 then some (transfer m p 1 4 true)
  else if available (b-0x70) then
    some (transfer m p 1 1 (condition flags (b-0x70)))
  else if b = 0x0f ∧ available (m (p+1)-0x80) then
    some (transfer m p 2 4 (condition flags (m (p+1)-0x80)))
  else none

private theorem available_cc (c) : available (cc c) := by cases c <;> decide

private theorem cc_bound (c) : cc c ≤ 15 := by cases c <;> decide

private theorem fetch_one {m p x} (h : Holds m p [x]) : m p = x := by
  unfold Holds at h
  rw [List.length_cons,fetch_succ,List.cons.injEq] at h
  exact h.1

private theorem fetch_two {m p x y} (h : Holds m p [x,y]) : m p = x ∧ m (p+1) = y := by
  unfold Holds at h
  rw [List.length_cons,fetch_succ,List.cons.injEq,List.length_cons,fetch_succ,List.cons.injEq] at h
  exact ⟨h.1,h.2.1⟩

/-- Decode either a short or near jump, with taken and fall-through
    successors expressed independently of the decoder. -/
theorem decode_jump {i l op n m p flags rs d}
    (form : Branch i l op n) (width : d.length = n)
    (code : Holds m p (op ++ d)) (h : Correspond flags rs) :
    ∃ b, taken rs i = some b ∧ jumpPC m p flags =
      some (if b then (p : Int) + op.length + n + signed d else (p : Int) + op.length + n) := by
  obtain ⟨hop,hd⟩ := code.split
  unfold Holds at hd
  rw [width] at hd
  cases form with
  | j8 =>
    refine ⟨true,rfl,?_⟩
    change fetch m (p+1) 1 = _ at hd
    simp [jumpPC,fetch_one hop,transfer,hd]
  | j32 =>
    refine ⟨true,rfl,?_⟩
    change fetch m (p+1) 4 = _ at hd
    simp [jumpPC,fetch_one hop,transfer,hd]
  | @cc8 l c =>
    refine ⟨condition flags (cc c),eval_condition h c,?_⟩
    change fetch m (p+1) 1 = _ at hd
    have bound := cc_bound c
    have ne₁ : 0x70 + cc c ≠ 0xeb := by omega
    have ne₂ : 0x70 + cc c ≠ 0xe9 := by omega
    simp [jumpPC,fetch_one hop,ne₁,ne₂,available_cc,transfer,hd]
  | @cc32 l c =>
    refine ⟨condition flags (cc c),eval_condition h c,?_⟩
    change fetch m (p+2) 4 = _ at hd
    obtain ⟨h₁,h₂⟩ := fetch_two hop
    have no : ¬ available (0x0f-0x70) := by decide
    simp [jumpPC,h₁,h₂,no,available_cc,transfer,hd]

end Machine

open Machine

/-- A loaded, checked local jump follows the same condition as the Asm
    register set. Its taken destination has the source lookup witness
    in `JumpSite.target`, even when the assembler has relaxed this branch. -/
theorem JumpSite.next {u s before after i l pc dest op d bias m flags rs}
    (site : JumpSite u s before after i l pc dest op d)
    (mem : Loaded u.exe s.exe bias m) (hf : Correspond flags rs) :
    ∃ b, taken rs i = some b ∧ jumpPC m (bias+s.exe.addr+pc) flags =
      some (if b then ((bias+s.exe.addr+dest : Nat) : Int)
        else ((bias+s.exe.addr+pc+op.length+d.length : Nat) : Int)) := by
  obtain ⟨b,hb,he⟩ := decode_jump site.form rfl (site.instruction.loaded mem) hf
  refine ⟨b,hb,?_⟩
  have reach := site.reaches
  rw [he]
  split <;> congr 1 <;> omega

/-- Lift the byte-address result to any local jump in a checked function.
    The taken instruction index is the result of Asm.label_pos. The same
    encoded prefix certifies the corresponding machine offset. -/
theorem Valid.jump {name p obj exe caller before after i l} {fn : Asm.Function}
    (h : Valid name p obj exe)
    (hd : (caller, Globdef.Gfun (.Internal fn)) ∈ p.prog_defs)
    (hc : fn.fn_code = before ++ i :: after) (localJump : Local l i) :
    ∃ s pc dest op d, Located ⟨name,p,obj,exe⟩ caller s ∧
      JumpSite ⟨name,p,obj,exe⟩ s before after i l pc dest op d ∧
      LabelAt ⟨name,p,obj,exe⟩ s fn.fn_code l dest ∧
      ∀ bias m flags rs, Loaded exe s.exe bias m → Correspond flags rs →
        ∃ b, taken rs i = some b ∧ jumpPC m (bias+s.exe.addr+pc) flags =
          some (if b then ((bias+s.exe.addr+dest : Nat) : Int)
            else ((bias+s.exe.addr+pc+op.length+d.length : Nat) : Int)) := by
  obtain ⟨s,hl,hb⟩ := h.definition hd
  rw [hc] at hb ⊢
  obtain ⟨pc,dest,op,d,site⟩ := hb.jump localJump
  exact ⟨s,pc,dest,op,d,hl,site,site.target,fun _ _ _ _ hm hf => site.next hm hf⟩

end LCC.Binary
