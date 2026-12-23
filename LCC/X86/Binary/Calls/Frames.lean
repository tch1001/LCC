/- The stack of active frames. Asm sees fragments of return addresses and
   possibly undefined saved registers. The machine sees words. Both views
   are tied to one position per frame, its distance below the caller's
   return slot, and survive every store below that position. -/
import LCC.X86.Binary.Calls.Static
import LCC.X86.Binary.Calls.Memory

namespace LCC.Binary.Calls

open Asm

/-! ## Disjoint accesses -/

theorem read_other {mm : Machine.Mem} {p q n : Nat} {xs : Bytes}
    (h : q + n ≤ p ∨ p + xs.length ≤ q) : read (write mm p xs) q n = read mm q n := by
  unfold read
  congr 1
  apply List.map_congr_left
  intro i hi
  have := List.mem_range.mp hi
  exact write_other (by omega)

theorem read_congr {mm mm' : Machine.Mem} {q n : Nat} (h : ∀ i < n, mm' (q+i) = mm (q+i)) :
    read mm' q n = read mm q n := by
  unfold read
  congr 1
  apply List.map_congr_left
  exact fun i hi => h i (List.mem_range.mp hi)

theorem read_write {mm : Machine.Mem} {p : Nat} (x : Word) :
    BitVec.ofNat 64 (read (write mm p (digits 8 x.toNat)) p 8) = x := by
  have : read (write mm p (digits 8 x.toNat)) p 8 = x.toNat % 256^8 := read_bytes (by
    intro k hk
    rw [write_get (by simpa using hk)]
    exact Option.some.inj ((List.getElem?_eq_getElem (by simpa using hk)).symm.trans
      (digits_get (x := x.toNat) hk)))
  rw [this, Nat.mod_eq_of_lt x.isLt, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- A load of the stack is unaffected by a store at another coordinate. -/
theorem slot_other {ch ch' : MemoryChunk} {m m' : LCC.Mem} {b : LCC.Block} {v u : Val} {i j : Int}
    (hs : Mem.storev ch m (.Vptr b (ofs j)) v = some m')
    (hi : i ≤ outer) (hj : j ≤ outer) (lo : -8 ≤ i) (lo' : -8 ≤ j)
    (h : i ≤ j - size_chunk ch ∨ j ≤ i - size_chunk ch')
    (hl : Mem.loadv ch' m (.Vptr b (ofs i)) = some u) :
    Mem.loadv ch' m' (.Vptr b (ofs i)) = some u := by
  have hst := Mem.storev_store _ _ _ _ _ _ hs
  unfold Mem.loadv at hl ⊢
  dsimp only at hl ⊢
  rw [Mem.load_store_other _ _ _ _ _ _ hst]
  · exact hl
  · right
    rw [ofs_unsigned hi lo, ofs_unsigned hj lo']
    omega

theorem Bounded.store {ch m m' b b' o v} (h : Bounded m b)
    (hs : Mem.storev ch m (.Vptr b' o) v = some m') : Bounded m' b := by
  have := (storev_inv hs).2.2.2
  intro o k p hp
  refine h o k p ?_
  unfold Mem.perm at hp ⊢
  rwa [this] at hp

/-! ## Code -/

/-- One entry into the program: the interpretation of memory, the loaded
    functions and variables, the load bias and the machine state at the
    first instruction. -/
structure Env where
  w : World
  table : List Fn
  vars : List Var
  bias : Nat
  entry : State

/-- Machine address of an offset in a function. -/
def Env.at (E : Env) (f : Fn) (pc : Int) : Word := BitVec.ofInt 64 (E.bias + f.addr + pc)

/-- The checked table is present in memory, apart from stack and data. -/
structure Env.Good (E : Env) (ge : genv) : Prop where
  fits : E.w.Fits
  sound : ∀ f ∈ E.table, f.Sound E.table E.vars
  found : ∀ f ∈ E.table, ∃ fn, Genv.find_symbol ge f.id = some f.block ∧
    Genv.find_funct_ptr ge f.block = some (.Internal fn) ∧ fn.fn_code = f.code
  distinct : ∀ f ∈ E.table, ∀ g ∈ E.table, f.block = g.block → f = g
  foreign : ∀ f ∈ E.table, E.w.origin f.block = none
  known : ∀ v ∈ E.vars, Genv.find_symbol ge v.id = some v.block ∧
    E.w.place v.block = some (E.bias + v.addr,v.bytes.length)
  loaded : ∀ f ∈ E.table, Machine.Holds E.entry.mem (E.bias + f.addr) f.body
  range : ∀ f ∈ E.table, E.bias + f.addr + f.body.length ≤ 2^64
  apart : ∀ f ∈ E.table, E.bias + f.addr + f.body.length ≤ E.w.top - E.w.depth ∨
    E.w.top ≤ E.bias + f.addr
  constant : ∀ f ∈ E.table, ∀ b a n, E.w.place b = some (a,n) →
    E.bias + f.addr + f.body.length ≤ a ∨ a + n ≤ E.bias + f.addr

/-- No address of a variable. -/
def World.Free (w : World) (x : Nat) : Prop :=
  ∀ b a n, w.place b = some (a,n) → x < a ∨ a + n ≤ x

/-- Memory outside the backed stack and all variables is that of the caller. -/
def Env.Outside (E : Env) (mm : Machine.Mem) : Prop :=
  ∀ a, a < E.w.top - E.w.depth ∨ E.w.top ≤ a → E.w.Free a → mm a = E.entry.mem a

theorem decode_nil : decode.run [] = none := rfl

/-- Bytes fetched at a checked position, whatever the state of the stack. -/
theorem Env.Good.step {E : Env} {ge : genv} (good : E.Good ge) {f : Fn} (hf : f ∈ E.table)
    {mm : Machine.Mem} (ho : E.Outside mm) {pc : Nat} {i : Instruction} (hi : f.fetch pc = some i)
    (choice : Flags) {s : State} (hm : s.mem = mm) (hr : s.rip = E.at f pc) :
    Calls.step choice s = i.op.exec (E.at f (pc + i.size)) choice s := by
  have hlt : pc < f.body.length := by
    rcases Nat.lt_or_ge pc f.body.length with h | h
    · exact h
    · rw [Fn.fetch, List.drop_eq_nil_of_le h] at hi
      exact absurd (hi.symm.trans decode_nil) (by simp)
  have hrange := good.range f hf
  have hz : s.rip = BitVec.ofNat 64 (E.bias + f.addr + pc) := by
    rw [hr, Env.at]
    exact BitVec.ofInt_natCast 64 (E.bias + f.addr + pc)
  have hn : s.rip.toNat = E.bias + f.addr + pc := by
    rw [hz, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  have hold : Machine.Holds mm (E.bias + f.addr) f.body := by
    have h := good.loaded f hf
    unfold Machine.Holds at h ⊢
    rw [← h]
    simp only [Machine.fetch_length]
    apply List.map_congr_left
    intro a ha
    have := List.mem_range.mp ha
    refine ho _ ?_ ?_
    · have := good.apart f hf
      omega
    · intro b x n hp
      have := good.constant f hf b x n hp
      omega
  have hb : f.body = f.body.take pc ++ ((f.body.drop pc).take 15 ++ (f.body.drop pc).drop 15) := by
    rw [List.take_append_drop, List.take_append_drop]
  rw [hb] at hold
  have hold := hold.split.2.split.1
  rw [List.length_take, Nat.min_eq_left (by omega)] at hold
  unfold Machine.Holds at hold
  have hl : ((f.body.drop pc).take 15).length ≤ 15 := by rw [List.length_take]; omega
  have hd := decode_append hi (Machine.fetch mm (E.bias + f.addr + pc +
    ((f.body.drop pc).take 15).length) (15 - ((f.body.drop pc).take 15).length))
  rw [← hold, Machine.fetch_length, ← Machine.fetch_add, Nat.add_sub_cancel' hl] at hd
  unfold Calls.step
  rw [hm, hn, hd, hz]
  simp only [Option.bind_some]
  congr 1
  rw [Env.at, ← BitVec.ofNat_add, ← BitVec.ofInt_natCast]
  congr 1
  omega

/-! ## Frames -/

/-- The registers at one moment, as seen by the machine and by Asm. -/
structure Bank where
  word : Reg → Word
  val : Ireg → Val

def Bank.Agree (rs : List Reg) (x y : Bank) : Prop :=
  (∀ r ∈ rs, x.word r = y.word r) ∧ ∀ r, num r ∈ rs → x.val r = y.val r

theorem Bank.Agree.trans {rs ss x y z} (h : Bank.Agree rs x y) (h' : Bank.Agree ss y z)
    (hs : ∀ r ∈ rs, r ∈ ss) : Bank.Agree rs x z :=
  ⟨fun r hr => (h.1 r hr).trans (h'.1 r (hs r hr)),fun r hr => (h.2 r hr).trans (h'.2 r (hs _ hr))⟩

theorem Bank.Agree.sub {rs ss x y} (h : Bank.Agree rs x y) (hs : ∀ r ∈ ss, r ∈ rs) :
    Bank.Agree ss x y := ⟨fun r hr => h.1 r (hs r hr),fun r hr => h.2 r (hs _ hr)⟩

/-- Contents of the tracked slots of one frame. `e` is the position of its
    return address, `cs` the registers when it was entered. -/
structure Frame (E : Env) (m : LCC.Mem) (mm : Machine.Mem) (A : Abs) (e : Nat) (cs : Bank) : Prop where
  saved : ∀ r o, (r,o) ∈ A.saved → e + A.frame - o ≤ E.w.depth ∧
    BitVec.ofNat 64 (read mm (E.w.top - (e + A.frame - o)) 8) = cs.word r
  value : ∀ (r : Ireg) o, (num r,o) ∈ A.saved →
    Mem.loadv .Many64 m (.Vptr E.w.stk (ofs ((e + A.frame - o : Nat) : Int))) = some (cs.val r)
  slot : ∀ o : Nat, A.slot = some o →
    Mem.loadv .Mint64 m (.Vptr E.w.stk (ofs ((e + A.frame - o : Nat) : Int))) =
      some (.Vptr E.w.stk (ofs ((e : Int) - 8)))
  spill : ∀ o ∈ A.spill, ∀ i : Nat, i < 8 →
    CleanCell E.w (cell m E.w.stk (outer - ((e + A.frame - o : Nat) : Int) + i))

theorem Frame.mono {E m mm A B e cs} (h : Frame E m mm A e cs) (hab : A.Entails B) :
    Frame E m mm B e cs := by
  obtain ⟨hf,hs,_,_,hl,_,_,hc⟩ := hab
  constructor
  · intro r o hr
    rw [hf]
    exact h.saved r o (hs _ hr)
  · intro r o hr
    rw [hf]
    exact h.value r o (hs _ hr)
  · intro o ho
    rw [hf]
    rcases hl with hl | hl
    · rw [hl] at ho; contradiction
    · exact h.slot o (hl ▸ ho)
  · intro o ho
    rw [hf]
    exact h.spill o (hc o ho)

/-- The values which a function finds in the registers of its caller. -/
structure Resumes (w : World) (A : Abs) (cs : Bank) (result : Bool) : Prop where
  link : A.link = false
  plain : ∀ r, num r ∈ A.plain → num r ∈ callee ∧ Scalar (cs.val r)
  clean : ∀ r, num r ∈ A.clean → (num r ∈ callee ∧ Clean w (cs.val r)) ∨ (num r = 0 ∧ result = true)

/-- Suspended callers. The outermost return slot belongs to the machine
    caller: Asm keeps a null sentinel there, the machine an address. The
    last two indices are what the active function relies on and promises:
    the size of the argument area and whether it returns a clean RAX. -/
inductive Stack (E : Env) (m : LCC.Mem) (mm : Machine.Mem) : Nat → Bank → Nat → Bool → Prop
  | base {v result} (sentinel : Mem.loadv Mptr m (.Vptr E.w.stk (ofs 0)) = some Vnullptr) :
      Stack E m mm 0 ⟨E.entry.regs,v⟩ 0 result
  | call {f : Fn} {k : Nat} {l A} {e args : Nat} {cs cs' : Bank} {result}
      (table : f ∈ E.table) (line : f.lines[k]? = some l) (abs : l.abs = some A)
      (resumes : Resumes E.w A cs' result)
      (asm : Mem.loadv Mptr m (.Vptr E.w.stk (ofs ((e + A.frame + 8 : Nat) : Int))) =
        some (.Vptr f.block (BitVec.ofNat 64 k)))
      (ret : BitVec.ofNat 64 (read mm (E.w.top - (e + A.frame + 8)) 8) = E.at f l.pc)
      (frame : Frame E m mm A e cs) (kept : Bank.Agree A.kept cs' cs)
      (room : args ≤ A.frame) (tail : Stack E m mm e cs f.args f.result) :
      Stack E m mm (e + A.frame + 8) cs' args result

theorem Stack.weaken {E m mm e cs args args' result result'} (h : Stack E m mm e cs args result)
    (le : args' ≤ args) (hr : result = true → result' = true) : Stack E m mm e cs args' result' := by
  cases h with
  | base hs =>
    obtain rfl := Nat.le_zero.mp le
    exact .base hs
  | call t l a b asm ret fr k room tail =>
    exact .call t l a ⟨b.link,b.plain,fun r h => (b.clean r h).imp_right fun ⟨h,h'⟩ => ⟨h,hr h'⟩⟩
      asm ret fr k (Nat.le_trans le room) tail

/-- Stack arguments lie in the frame of the caller. -/
theorem Stack.arguments {E m mm e cs args result} (h : Stack E m mm e cs args result) (ha : 0 < args) :
    args + 8 ≤ e := by
  cases h with
  | base => omega
  | call _ _ _ _ _ _ _ _ room => omega

theorem mptr_size : size_chunk Mptr = 8 := rfl
theorem mint64_size : size_chunk .Mint64 = 8 := rfl
theorem many64_size : size_chunk .Many64 = 8 := rfl

/-- Positions up to `e` are untouched. -/
structure Above (E : Env) (m m' : LCC.Mem) (mm mm' : Machine.Mem) (e : Nat) : Prop where
  asm : ∀ ch (j : Nat) v, j ≤ e → 8 ≤ j ∨ j = 0 → size_chunk ch ≤ 8 →
    Mem.loadv ch m (.Vptr E.w.stk (ofs j)) = some v → Mem.loadv ch m' (.Vptr E.w.stk (ofs j)) = some v
  bytes : ∀ a, E.w.top - e ≤ a → a < E.w.top → mm' a = mm a
  cells : ∀ o, outer - (e : Int) ≤ o → o < outer → cell m' E.w.stk o = cell m E.w.stk o

theorem Above.mono {E m m' mm mm' e e'} (h : Above E m m' mm mm' e) (le : e' ≤ e) :
    Above E m m' mm mm' e' :=
  ⟨fun ch j v hj => h.asm ch j v (Nat.le_trans hj le),fun a ha => h.bytes a (by omega),
    fun o ho => h.cells o (by omega)⟩

theorem Frame.above {E m m' mm mm' A e cs} (hw : E.w.Fits) (h : Frame E m mm A e cs)
    (hA : A.Formed) (ha : Above E m m' mm mm' (e + A.frame)) : Frame E m' mm' A e cs := by
  have := hw.room
  constructor
  · intro r o hr
    obtain ⟨hd,hv⟩ := h.saved r o hr
    have := hA.1 _ hr
    dsimp only at this
    refine ⟨hd,?_⟩
    rw [← hv]
    exact congrArg (BitVec.ofNat 64) (read_congr fun i _ => ha.bytes _ (by omega) (by omega))
  · intro r o hr
    have := hA.1 _ hr
    dsimp only at this
    have small : size_chunk .Many64 ≤ 8 := Int.le_of_eq many64_size
    exact ha.asm .Many64 (e + A.frame - o) (cs.val r) (by omega) (.inl (by omega)) small (h.value r o hr)
  · intro o ho
    have := hA.2.1 o ho
    exact ha.asm _ _ _ (by omega) (.inl (by omega)) (Int.le_of_eq mint64_size) (h.slot o ho)
  · intro o ho i hi
    have := hA.2.2.2.2 o ho
    rw [ha.cells _ (by omega) (by omega)]
    exact h.spill o ho i hi

theorem Stack.above {E : Env} {ge : genv} {m m' mm mm' e cs args result} (good : E.Good ge)
    (h : Stack E m mm e cs args result) (ha : Above E m m' mm mm' e) (low : e ≤ E.w.depth) :
    Stack E m' mm' e cs args result := by
  have fits := good.fits.room
  induction h with
  | base hs =>
    have := ha.asm Mptr 0 Vnullptr (Nat.zero_le _) (.inr rfl) (Int.le_of_eq mptr_size)
      (by rw [Int.natCast_zero]; exact hs)
    rw [Int.natCast_zero] at this
    exact .base this
  | @call f k l A e args cs cs' result t hl hab b asm ret fr kp room _ ih =>
    have hA := ((good.sound f t).line k l A hl hab).1
    have le8 : 8 ≤ e + A.frame + 8 := Nat.le_add_left _ _
    have small : size_chunk Mptr ≤ 8 := Int.le_of_eq mptr_size
    have asm' := ha.asm Mptr (e + A.frame + 8) (.Vptr f.block (BitVec.ofNat 64 k))
      (Nat.le_refl _) (.inl le8) small asm
    have fr' := fr.above good.fits hA (ha.mono (Nat.le_add_right _ 8))
    have ih' := ih (ha.mono (by omega)) (by omega)
    have ret' : BitVec.ofNat 64 (read mm' (E.w.top - (e + A.frame + 8)) 8) = E.at f l.pc := by
      rw [← ret, read_congr fun i _ => ha.bytes _ (Nat.le_add_right _ _) (by omega)]
    exact Stack.call t hl hab b asm' ret' fr' kp room ih'

/-- A store strictly below a position does not reach it. -/
theorem Above.store {E ch m m' v e j mm} {n : Nat} {xs : Bytes} (hw : E.w.Fits)
    (hs : Mem.storev ch m (.Vptr E.w.stk (ofs ((j : Nat) : Int))) v = some m')
    (hn : size_chunk ch = n) (len : xs.length = n) (hj : j ≤ E.w.depth) (h : e + n ≤ j) :
    Above E m m' mm (write mm (E.w.top - j) xs) e := by
  have := hw.limit
  have := hw.room
  refine ⟨?_,?_,?_⟩
  · intro ch' i u hi _ hc hl
    exact slot_other hs (by omega) (by omega) (by omega) (by omega) (.inl (by omega)) hl
  · intro a ha _
    exact write_other (by omega)
  · intro o ho _
    refine (storev_inv hs).2.2.1 _ _ (.inr (.inr ?_))
    rw [ofs_unsigned (by omega) (by omega)]
    omega

/-- A store to a variable does not reach the stack. -/
theorem Above.data {E ch m m' v b o mm} {x n : Nat} {xs : Bytes} (hw : E.w.Fits)
    (hs : Mem.storev ch m (.Vptr b o) v = some m') (hb : b ≠ E.w.stk) {a k : Nat}
    (hp : E.w.place b = some (a,k)) (lo : a ≤ x) (hi : x + n ≤ a + k) (len : xs.length = n) :
    (∀ e ≤ E.w.depth, Above E m m' mm (write mm x xs) e) ∧
      ∀ {A e cs}, A.Formed → Frame E m mm A e cs → Frame E m' (write mm x xs) A e cs := by
  have hst := Mem.storev_store _ _ _ _ _ _ hs
  have := hw.apart _ _ _ hp
  have := hw.room
  have load : ∀ {ch' i u}, Mem.loadv ch' m (.Vptr E.w.stk (ofs i)) = some u →
      Mem.loadv ch' m' (.Vptr E.w.stk (ofs i)) = some u := by
    intro ch' i u hl
    unfold Mem.loadv at hl ⊢
    dsimp only at hl ⊢
    rw [Mem.load_store_other _ _ _ _ _ _ hst _ _ _ (.inl (Ne.symm hb))]
    exact hl
  have cells : ∀ o, cell m' E.w.stk o = cell m E.w.stk o :=
    fun o => (storev_inv hs).2.2.1 _ _ (.inl (Ne.symm hb))
  refine ⟨fun e low => ⟨fun _ _ _ _ _ _ hl => load hl,fun a _ _ => write_other (by omega),
    fun o _ _ => cells o⟩,fun {A e cs} hA h => ⟨?_,fun r o hr => load (h.value r o hr),
    fun o ho => load (h.slot o ho),fun o ho i hi => by rw [cells]; exact h.spill o ho i hi⟩⟩
  intro r o hr
  obtain ⟨hd,hv⟩ := h.saved r o hr
  have := hA.1 _ hr
  dsimp only at this
  refine ⟨hd,?_⟩
  rw [← hv]
  exact congrArg (BitVec.ofNat 64) (read_congr fun i _ => write_other (by omega))

end LCC.Binary.Calls
