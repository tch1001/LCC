/- Executable byte-level semantics for the x86-64 constant leaf fragment.
   State projects away unaffected registers and flags. The instructions
   supported here do not read flags. Memory is flat and byte addressed.
   Permissions, faults and asynchronous events are outside this model. -/
import LCC.X86.Binary.Leaf

namespace LCC.Binary.Machine

abbrev Mem := Nat → Nat

def fetch (m : Mem) (pc n : Nat) : Bytes :=
  (List.range n).map fun i => m (pc+i)

def Holds (m : Mem) (p : Nat) (xs : Bytes) : Prop := fetch m p xs.length = xs

@[simp] theorem fetch_length (m : Mem) (p n : Nat) : (fetch m p n).length = n := by
  simp [fetch]

theorem fetch_add (m : Mem) (p a b : Nat) :
    fetch m p (a+b) = fetch m p a ++ fetch m (p+a) b := by
  simp [fetch, List.range_add, List.map_map, Function.comp_def, Nat.add_assoc]

theorem fetch_succ (m : Mem) (p n : Nat) :
    fetch m p (n+1) = m p :: fetch m (p+1) n := by
  rw [Nat.add_comm n, fetch_add]
  rfl

theorem Holds.split {m p xs ys} (h : Holds m p (xs++ys)) :
    Holds m p xs ∧ Holds m (p+xs.length) ys := by
  unfold Holds at *
  rw [List.length_append, fetch_add] at h
  exact List.append_inj h (fetch_length ..)

def store (m : Mem) (p v : Nat) : Mem :=
  fun a => if p ≤ a ∧ a < p+8 then (digits 8 v)[a-p]?.getD 0 else m a

theorem store_read (m : Mem) (p v : Nat) : Holds (store m p v) p (digits 8 v) := by
  unfold Holds
  refine List.ext_getElem (fetch_length ..) ?_
  intro i hi hi'
  have h : i < 8 := by simpa using hi'
  simp [fetch, store, h]

theorem Holds.disjoint {m p xs} (h : Holds m p xs) {a v : Nat}
    (hd : Apart a 8 p xs.length) : Holds (store m a v) p xs := by
  unfold Holds at *
  refine Eq.trans ?_ h
  apply List.map_congr_left
  intro i hi
  simp only [List.mem_range] at hi
  have : ¬(a ≤ p+i ∧ p+i < a+8) := by unfold Apart at hd; omega
  simp [store, this]

/-- RIP, RSP, RAX and flat memory suffice to observe this fragment. -/
structure State where
  rip : Nat
  rsp : Nat
  rax : Nat
  mem : Mem

def wrap (x : Int) := (x % 2^64).toNat

def sx8 (x : Nat) : Int := if x < 128 then x else (x : Int) - 256

/-- Fetch from the current memory at every step. The stack-pointer and LEA
    immediates are arbitrary signed bytes. MOV r32 zero-extends. RET reads
    eight bytes from the current stack and advances RSP. CALL pushes the
    next RIP and adds its signed disp32 to that address. -/
def step (s : State) : Option State :=
  let m := s.mem
  let p := s.rip
  match m p with
  | 0x48 =>
    match m (p+1), m (p+2) with
    | 0x83, 0xec => some { s with rip := p+4, rsp := wrap (s.rsp - sx8 (m (p+3))) }
    | 0x83, 0xc4 => some { s with rip := p+4, rsp := wrap (s.rsp + sx8 (m (p+3))) }
    | 0x8d, 0x44 =>
      if m (p+3) = 0x24 then
        some { s with rip := p+5, rax := wrap (s.rsp + sx8 (m (p+4))) }
      else none
    | 0x89, 0x04 =>
      if m (p+3) = 0x24 then
        some { s with rip := p+4, mem := store m s.rsp s.rax }
      else none
    | _, _ => none
  | 0xb8 => some { s with rip := p+5, rax := unsigned (fetch m (p+1) 4) }
  | 0x67 =>
    if m (p+1) = 0x8d ∧ m (p+2) = 0x40 then
      some { s with rip := p+4, rax := (I32.repr ((s.rax : Int) + sx8 (m (p+3)))).toNat }
    else none
  | 0xe8 =>
    let sp := wrap ((s.rsp : Int) - 8)
    some { s with rip := wrap ((p : Int) + 5 + signed (fetch m (p+1) 4)),
                  rsp := sp, mem := store m sp (p+5) }
  | 0xc3 => some { s with rip := unsigned (fetch m s.rsp 8), rsp := wrap (s.rsp + 8) }
  | _ => none

def run : Nat → State → Option State
  | 0, s => some s
  | n+1, s => (step s).bind (run n)

theorem sub_rsp {m p sp a} (h : Holds m p [0x48,0x83,0xec,8])
    (lo : 8 ≤ sp) (hi : sp < 2^64) :
    step ⟨p,sp,a,m⟩ = some ⟨p+4,sp-8,a,m⟩ := by
  simp only [Holds, List.length_cons, List.length_nil, fetch_succ, List.cons.injEq,
    Nat.add_assoc, Nat.reduceAdd] at h
  have hw : wrap ((sp : Int) - sx8 8) = sp-8 := by
    unfold wrap
    change (((sp : Int) - 8 : Int) % 2^64).toNat = _
    rw [Int.emod_eq_of_lt (by omega) (by omega)]
    omega
  simp [step, h.1, h.2.1, h.2.2.1, h.2.2.2.1, hw]

theorem lea_rax {m p sp a} (h : Holds m p [0x48,0x8d,0x44,0x24,16])
    (hi : sp+16 < 2^64) :
    step ⟨p,sp,a,m⟩ = some ⟨p+5,sp,sp+16,m⟩ := by
  simp only [Holds, List.length_cons, List.length_nil, fetch_succ, List.cons.injEq,
    Nat.add_assoc, Nat.reduceAdd] at h
  have hw : wrap ((sp : Int) + sx8 16) = sp+16 := by
    unfold wrap
    change (((sp : Int) + 16 : Int) % 2^64).toNat = _
    rw [Int.emod_eq_of_lt (by omega) (by omega)]
    omega
  simp [step, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, hw]

theorem store_rax {m p sp a} (h : Holds m p [0x48,0x89,0x04,0x24]) :
    step ⟨p,sp,a,m⟩ = some ⟨p+4,sp,a,store m sp a⟩ := by
  simp only [Holds, List.length_cons, List.length_nil, fetch_succ, List.cons.injEq,
    Nat.add_assoc, Nat.reduceAdd] at h
  simp [step, h.1, h.2.1, h.2.2.1, h.2.2.2.1]

theorem mov_eax {m p sp a} {n : LCC.Int32} (h : Holds m p ([0xb8] ++ digits 4 n.toNat)) :
    step ⟨p,sp,a,m⟩ = some ⟨p+5,sp,n.toNat,m⟩ := by
  obtain ⟨hop,himm⟩ := h.split
  have ho : m p = 0xb8 := by
    simp only [Holds, List.length_cons, List.length_nil, fetch_succ, List.cons.injEq] at hop
    exact hop.1
  change Holds m (p+1) _ at himm
  unfold Holds at himm
  rw [digits_length] at himm
  have hn : n.toNat < 256^4 := n.isLt
  simp only [step, ho, himm, unsigned_digits hn]

theorem add_rsp {m p sp a} (h : Holds m p [0x48,0x83,0xc4,8])
    (hi : sp+8 < 2^64) :
    step ⟨p,sp,a,m⟩ = some ⟨p+4,sp+8,a,m⟩ := by
  simp only [Holds, List.length_cons, List.length_nil, fetch_succ, List.cons.injEq,
    Nat.add_assoc, Nat.reduceAdd] at h
  have hw : wrap ((sp : Int) + sx8 8) = sp+8 := by
    unfold wrap
    change (((sp : Int) + 8 : Int) % 2^64).toNat = _
    rw [Int.emod_eq_of_lt (by omega) (by omega)]
    omega
  simp [step, h.1, h.2.1, h.2.2.1, h.2.2.2.1, hw]

theorem ret {m p sp a ra} (h : Holds m p [0xc3]) (stk : Holds m sp (digits 8 ra))
    (hi : sp+8 < 2^64) (addr : ra < 2^64) :
    step ⟨p,sp,a,m⟩ = some ⟨ra,sp+8,a,m⟩ := by
  simp only [Holds, List.length_cons, List.length_nil, fetch_succ, List.cons.injEq] at h
  unfold Holds at stk
  rw [digits_length] at stk
  have h64 : ra < 256^8 := addr
  have hw : wrap ((sp : Int) + 8) = sp+8 := by
    unfold wrap
    rw [Int.emod_eq_of_lt (by omega) (by omega)]
    omega
  simp [step, h.1, hw, stk, unsigned_digits h64]

end LCC.Binary.Machine
