/- The stack of active frames. Asm sees fragments of return addresses and
   possibly undefined saved registers. The machine sees words. Both views
   are tied to one position per frame, its distance below the caller's
   return slot, and survive every store below that position. -/
import LCC.X86.Binary.Calls.Guard
import LCC.X86.Binary.Calls.Memory

namespace LCC.Binary.Calls

open Asm

/-! ## Disjoint accesses -/

theorem read_other {mm : Machine.Mem} {p q n : Nat} {xs : Bytes}
    (h : q + n ≤ p ∨ p + xs.length ≤ q) : read (write mm p xs) q n = read mm q n := by
  unfold read
  refine congrArg (fun xs => unsigned (List.map (· % 256) xs)) (List.map_congr_left fun i hi => ?_)
  have := List.mem_range.mp hi
  exact write_other (by omega)

theorem read_congr {mm mm' : Machine.Mem} {q n : Nat} (h : ∀ i < n, mm' (q+i) = mm (q+i)) :
    read mm' q n = read mm q n := by
  unfold read
  exact congrArg (fun xs => unsigned (List.map (· % 256) xs))
    (List.map_congr_left fun i hi => h i (List.mem_range.mp hi))

theorem read_write {mm : Machine.Mem} {p : Nat} (x : Word) :
    BitVec.ofNat 64 (read (write mm p (digits 8 x.toNat)) p 8) = x := by
  have : read (write mm p (digits 8 x.toNat)) p 8 = x.toNat % 256^8 := read_bytes (by
    intro k hk
    rw [write_get (by simpa using hk)]
    exact Option.some.inj ((List.getElem?_eq_getElem (by simpa using hk)).symm.trans
      (digits_get (x := x.toNat) hk)))
  rw [this, Nat.mod_eq_of_lt x.isLt, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- A load of the stack is unaffected by a store at another coordinate. -/
theorem Put.slot {ch' : MemoryChunk} {m m' : LCC.Mem} {b : LCC.Block} {u : Val} {i j : Int} {cs : List Memval}
    (hs : Put m b (POfs.unsigned (ofs j)) cs m')
    (hi : i ≤ outer) (hj : j ≤ outer) (lo : -8 ≤ i) (lo' : -8 ≤ j)
    (h : i ≤ j - cs.length ∨ j ≤ i - size_chunk ch')
    (hl : Mem.loadv ch' m (.Vptr b (ofs i)) = some u) :
    Mem.loadv ch' m' (.Vptr b (ofs i)) = some u := by
  refine hs.load (.inr ?_) hl
  rw [ofs_unsigned hi lo, ofs_unsigned hj lo']
  omega

theorem slot_other {ch ch' : MemoryChunk} {m m' : LCC.Mem} {b : LCC.Block} {v u : Val} {i j : Int}
    (hs : Mem.storev ch m (.Vptr b (ofs j)) v = some m')
    (hi : i ≤ outer) (hj : j ≤ outer) (lo : -8 ≤ i) (lo' : -8 ≤ j)
    (h : i ≤ j - size_chunk ch ∨ j ≤ i - size_chunk ch')
    (hl : Mem.loadv ch' m (.Vptr b (ofs i)) = some u) :
    Mem.loadv ch' m' (.Vptr b (ofs i)) = some u :=
  (storev_put hs).slot hi hj lo lo' (by rw [encode_length]; exact h) hl

theorem Bounded.put {m m' b b' o cs} (h : Bounded m b) (hs : Put m b' o cs m') : Bounded m' b :=
  fun o k p hp => h o k p (hs.perm.mp hp)

theorem Bounded.store {ch m m' b b' o v} (h : Bounded m b)
    (hs : Mem.storev ch m (.Vptr b' o) v = some m') : Bounded m' b := h.put (storev_put hs)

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
  entry : ∀ f ∈ E.table, E.w.code f.block = some (E.bias + f.addr)
  /-- Instructions which contain an address are right at one place only. -/
  still : ∀ f ∈ E.table, f.fixed = true → E.bias = 0
  known : ∀ v ∈ E.vars, Genv.find_symbol ge v.id = some v.block ∧
    E.w.place v.block = some (E.bias + v.addr,v.size)
  /-- Nothing is known about the addresses of other symbols. -/
  absent : ∀ id b, Genv.find_symbol ge id = some b → (∀ v ∈ E.vars, v.id ≠ id) → E.w.origin b = none
  joined : ∀ b, E.w.joined b = Calls.joined E.vars b
  loaded : ∀ f ∈ E.table, ∀ x ∈ f.texts, Machine.Holds E.entry.mem (E.bias + x.1) x.2
  range : ∀ f ∈ E.table, ∀ x ∈ f.texts, E.bias + x.1 + x.2.length ≤ 2^64
  apart : ∀ f ∈ E.table, ∀ x ∈ f.texts, E.bias + x.1 + x.2.length ≤ E.w.top - E.w.depth ∨
    E.w.top ≤ E.bias + x.1
  constant : ∀ f ∈ E.table, ∀ x ∈ f.texts, ∀ i < x.2.length, ∀ b a n, E.w.place b = some (a,n) →
    E.bias + x.1 + i < a ∨ a + n ≤ E.bias + x.1 + i
  imports : ∀ f ∈ E.table, ∀ x ∈ f.imports, Genv.find_symbol ge x.id = some x.block ∧
    Genv.find_funct_ptr ge x.block = some (.External x.ef)

/-- No address of a variable. -/
def World.Free (w : World) (x : Nat) : Prop :=
  ∀ b a n, w.place b = some (a,n) → x < a ∨ a + n ≤ x

/-- Memory outside the backed stack and all variables is that of the caller. -/
def Env.Outside (E : Env) (mm : Machine.Mem) : Prop :=
  ∀ a, a < E.w.top - E.w.depth ∨ E.w.top ≤ a → E.w.Free a → mm a = E.entry.mem a

theorem decode_nil : decode.run [] = none := rfl

/-- Bytes which never change are still those of the entry. -/
theorem Env.Good.remains {E : Env} {ge : genv} (good : E.Good ge) {f : Fn} (hf : f ∈ E.table)
    {mm : Machine.Mem} (ho : E.Outside mm) {x} (hx : x ∈ f.texts) : Machine.Holds mm (E.bias + x.1) x.2 := by
  have h := good.loaded f hf x hx
  unfold Machine.Holds at h ⊢
  rw [← h]
  simp only [Machine.fetch_length]
  apply List.map_congr_left
  intro a ha
  have := List.mem_range.mp ha
  refine ho _ ?_ ?_
  · have := good.apart f hf x hx
    omega
  · intro b y n hp
    exact good.constant f hf x hx a (List.mem_range.mp ha) b y n hp

theorem Env.at_disp (E : Env) (f : Fn) (pc d : Int) :
    E.at f pc + BitVec.ofInt 64 d = E.at f (pc + d) := by
  unfold Env.at
  rw [← BitVec.ofInt_add]
  congr 1
  omega

/-- Immediates in the pool are still there. -/
theorem Env.Good.means {E : Env} {ge : genv} (good : E.Good ge) {f : Fn} (hf : f ∈ E.table)
    {s : State} (ho : E.Outside s.mem) {next : Nat} {op want : Op} (h : f.means next op want = true) (choice : Flags) :
    op.exec (E.at f next) choice s = want.exec (E.at f next) choice s := by
  unfold Fn.means at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · rw [of_decide_eq_true h]
  · split at h <;> try contradiction
    next k d disp _ =>
    obtain ⟨⟨a,xs⟩,hc,h⟩ := List.any_eq_true.mp h
    obtain ⟨ha,hl,hw⟩ := of_decide_eq_true h
    dsimp only at ha hl hw
    have hm : (a,xs) ∈ f.texts := .tail _ hc
    have hold := good.remains hf ho hm
    have hr := good.range f hf _ hm
    dsimp only at hold hr
    have hp : (E.at f next + BitVec.ofInt 64 disp).toNat = E.bias + a := by
      rw [E.at_disp]
      unfold Env.at
      rw [show ((E.bias : Int) + f.addr + ((next : Int) + disp)) = ((E.bias + a : Nat) : Int) by omega,
        BitVec.ofInt_natCast, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by omega)
    have hx : read s.mem (E.at f next + BitVec.ofInt 64 disp).toNat 8 = unsigned ((xs.take 8).map (· % 256)) := by
      unfold Machine.Holds at hold
      obtain ⟨n,hn⟩ : ∃ n, xs.length = 8 + n := ⟨xs.length - 8,by omega⟩
      rw [hn, Machine.fetch_add] at hold
      rw [hp, read, ← hold, List.take_left' (Machine.fetch_length ..)]
    rw [Op.fill_exec, hx, hw]

/-- Bytes fetched at a position of a text in memory. -/
theorem Env.fetched {E : Env} {f : Fn} {mm : Machine.Mem} (hold : Machine.Holds mm (E.bias + f.addr) f.body)
    (hrange : E.bias + f.addr + f.body.length ≤ 2^64) {pc : Nat} {i : Instruction} (hi : f.fetch pc = some i)
    (choice : Flags) {s : State} (hm : s.mem = mm) (hr : s.rip = E.at f pc) :
    Calls.step choice s = i.op.exec (E.at f (pc + i.size)) choice s := by
  have hlt : pc < f.body.length := by
    rcases Nat.lt_or_ge pc f.body.length with h | h
    · exact h
    · rw [Fn.fetch, List.drop_eq_nil_of_le h] at hi
      exact absurd (hi.symm.trans decode_nil) (by simp)
  have hz : s.rip = BitVec.ofNat 64 (E.bias + f.addr + pc) := by
    rw [hr, Env.at]
    exact BitVec.ofInt_natCast 64 (E.bias + f.addr + pc)
  have hn : s.rip.toNat = E.bias + f.addr + pc := by
    rw [hz, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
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

/-- Bytes fetched at a checked position, whatever the state of the stack. -/
theorem Env.Good.step {E : Env} {ge : genv} (good : E.Good ge) {f : Fn} (hf : f ∈ E.table)
    {mm : Machine.Mem} (ho : E.Outside mm) {pc : Nat} {i : Instruction} (hi : f.fetch pc = some i)
    (choice : Flags) {s : State} (hm : s.mem = mm) (hr : s.rip = E.at f pc) :
    Calls.step choice s = i.op.exec (E.at f (pc + i.size)) choice s :=
  Env.fetched (good.remains hf ho (.head _)) (good.range f hf _ (.head _)) hi choice hm hr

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
  spill : ∀ o ∈ A.spill, e + A.frame - o ≤ E.w.depth ∧ ∀ i : Nat, i < 8 →
    CleanCell E.w (cell m E.w.stk (outer - ((e + A.frame - o : Nat) : Int) + i)) (mm (E.w.top - (e + A.frame - o) + i))

theorem Frame.mono {E m mm A B e cs} (h : Frame E m mm A e cs) (hab : A.Entails B) :
    Frame E m mm B e cs := by
  obtain ⟨hf,hs,_,_,hl,_,_,hc,_⟩ := hab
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
structure Resumes (w : World) (A : Abs) (cs : Bank) (result : Yield) : Prop where
  link : A.link = false
  plain : ∀ r, num r ∈ A.plain → num r ∈ callee ∧ Scalar (cs.val r)
  clean : ∀ r, num r ∈ A.clean → (num r ∈ callee ∧ Clean w (cs.val r) (cs.word (num r))) ∨ (num r = 0 ∧ result.clean = true)
  short : ∀ r ∈ A.short, (r ∈ callee ∧ (cs.word r).toNat < 2^32) ∨ (r = 0 ∧ result.short = true)
  stale : A.stale = true
  wide : A.wide = []

/-- Suspended callers. The outermost return slot belongs to the machine
    caller: Asm keeps a null sentinel there, the machine an address. The
    last two indices are what the active function relies on and promises:
    the size of the argument area and what RAX holds on return. -/
inductive Stack (E : Env) (m : LCC.Mem) (mm : Machine.Mem) : Nat → Bank → Nat → Yield → Prop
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
    (le : args' ≤ args) (hr : result.Within result') : Stack E m mm e cs args' result' := by
  cases h with
  | base hs =>
    obtain rfl := Nat.le_zero.mp le
    exact .base hs
  | call t l a b asm ret fr k room tail =>
    exact .call t l a ⟨b.link,b.plain,fun r h => (b.clean r h).imp_right fun ⟨h,h'⟩ => ⟨h,hr.1 h'⟩,
      fun r h => (b.short r h).imp_right fun ⟨h,h'⟩ => ⟨h,hr.2 h'⟩,b.stale,b.wide⟩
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
  · intro o ho
    have := hA.2.2.2.2.1 o ho
    obtain ⟨hd,hc⟩ := h.spill o ho
    refine ⟨hd,fun i hi => ?_⟩
    rw [ha.cells _ (by omega) (by omega), ha.bytes _ (by omega) (by omega)]
    exact hc i hi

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
theorem Above.put {E m m' e j mm cs} {n : Nat} {xs : Bytes} (hw : E.w.Fits)
    (hs : Put m E.w.stk (POfs.unsigned (ofs ((j : Nat) : Int))) cs m')
    (hn : cs.length = n) (len : xs.length = n) (hj : j ≤ E.w.depth) (h : e + n ≤ j) :
    Above E m m' mm (write mm (E.w.top - j) xs) e := by
  have := hw.limit
  have := hw.room
  refine ⟨?_,?_,?_⟩
  · intro ch' i u hi _ hc hl
    exact hs.slot (by omega) (by omega) (by omega) (by omega) (.inl (by omega)) hl
  · intro a ha _
    exact write_other (by omega)
  · intro o ho _
    refine hs.old _ _ (.inr (.inr ?_))
    rw [ofs_unsigned (by omega) (by omega)]
    omega

/-- A store to a variable does not reach the stack. -/
theorem Above.data {E m m' b o mm} {cells : List Memval} {x n : Nat} {xs : Bytes} (hw : E.w.Fits)
    (hs : Put m b o cells m') (hb : b ≠ E.w.stk) {a k : Nat}
    (hp : E.w.place b = some (a,k)) (lo : a ≤ x) (hi : x + n ≤ a + k) (len : xs.length = n) :
    (∀ e ≤ E.w.depth, Above E m m' mm (write mm x xs) e) ∧
      ∀ {A e cs}, A.Formed → Frame E m mm A e cs → Frame E m' (write mm x xs) A e cs := by
  have := hw.apart _ _ _ hp
  have := hw.room
  have load : ∀ {ch' i u}, Mem.loadv ch' m (.Vptr E.w.stk (ofs i)) = some u →
      Mem.loadv ch' m' (.Vptr E.w.stk (ofs i)) = some u := hs.load (.inl (Ne.symm hb))
  have cells : ∀ o, cell m' E.w.stk o = cell m E.w.stk o :=
    fun o => hs.old _ _ (.inl (Ne.symm hb))
  refine ⟨fun e low => ⟨fun _ _ _ _ _ _ hl => load hl,fun a _ _ => write_other (by omega),
    fun o _ _ => cells o⟩,fun {A e cs} hA h => ⟨?_,fun r o hr => load (h.value r o hr),
    fun o ho => load (h.slot o ho),fun o ho => ?_⟩⟩
  · intro r o hr
    obtain ⟨hd,hv⟩ := h.saved r o hr
    have := hA.1 _ hr
    dsimp only at this
    refine ⟨hd,?_⟩
    rw [← hv]
    exact congrArg (BitVec.ofNat 64) (read_congr fun i _ => write_other (by omega))
  · have := hA.2.2.2.2.1 o ho
    obtain ⟨hd,hc⟩ := h.spill o ho
    refine ⟨hd,fun i hi => ?_⟩
    rw [cells, write_other (by omega)]
    exact hc i hi

/-- A store away from all tracked slots of a frame. -/
theorem Frame.other {E m m' mm A e cs} {cells : List Memval} {j n : Nat} {xs : Bytes} (hw : E.w.Fits) (hb : Bounded m E.w.stk)
    (h : Frame E m mm A e cs) (hA : A.Formed) (hs : Put m E.w.stk (POfs.unsigned (ofs (j : Int))) cells m')
    (hn : cells.length = n) (len : xs.length = n) (hj : j ≤ E.w.depth) (low : e ≤ E.w.depth)
    (away : ∀ o, ((∃ r, (r,o) ∈ A.saved) ∨ A.slot = some o ∨ o ∈ A.spill) →
      j + 8 ≤ e + A.frame - o ∨ e + A.frame - o + n ≤ j) :
    Frame E m' (write mm (E.w.top - j) xs) A e cs := by
  have room := hw.room
  have lim := hw.limit
  have small := hA.2.2.2.1
  have load : ∀ {ch' o u}, o + 8 ≤ A.frame → size_chunk ch' = 8 →
      j + 8 ≤ e + A.frame - o ∨ e + A.frame - o + n ≤ j →
      Mem.loadv ch' m (.Vptr E.w.stk (ofs ((e + A.frame - o : Nat) : Int))) = some u →
      Mem.loadv ch' m' (.Vptr E.w.stk (ofs ((e + A.frame - o : Nat) : Int))) = some u := by
    intro ch' o u inside hz ha hl
    have := outer_eq
    have := (hb.coordinate (loadv_inv hl).1 (by omega) (by omega)).1
    exact hs.slot (by omega) (by omega) (by omega) (by omega) (by omega) hl
  constructor
  · intro r o hr
    obtain ⟨hd,hv⟩ := h.saved r o hr
    have := hA.1 _ hr
    have := away o (.inl ⟨r,hr⟩)
    refine ⟨hd,?_⟩
    rw [read_other (by dsimp only at *; omega), hv]
  · exact fun r o hr => load (hA.1 _ hr) many64_size (away o (.inl ⟨_,hr⟩)) (h.value r o hr)
  · exact fun o ho => load (hA.2.1 o ho) mint64_size (away o (.inr (.inl ho))) (h.slot o ho)
  · intro o ho
    have := hA.2.2.2.2.1 o ho
    have := away o (.inr (.inr ho))
    obtain ⟨hd,hc⟩ := h.spill o ho
    refine ⟨hd,fun i hi => ?_⟩
    have := hc i hi
    rwa [write_other (by omega), hs.old _ _ (.inr (by
      rw [ofs_unsigned (by omega) (by omega)]
      omega))]

theorem Active.low {T m b A o lo hi} (h : Active T m b A o lo hi) : o ≤ lo := by
  induction h with
  | here => omega
  | up _ _ _ _ _ _ ih => omega

/-- The caller found through the return address in Asm memory is the one of
    the correspondence, and it may be put back after a store. -/
theorem Stack.caller {E : Env} {ge : genv} (good : E.Good ge) (len : ∀ f ∈ E.table, f.lines.length < 2^64)
    {m : LCC.Mem} {mm : Machine.Mem} {e cs args result} (st : Stack E m mm e cs args result) {f : Fn} {k : Nat} {l B}
    (member : f ∈ E.table) (line : f.lines[k]? = some l) (abs : l.abs = some B) (bound : k < 2^64)
    (ret : Mem.loadv Mptr m (.Vptr E.w.stk (ofs (e : Int))) = some (.Vptr f.block (BitVec.ofNat 64 k))) :
    ∃ e' cs', e = e' + B.frame + 8 ∧ B.Formed ∧ Frame E m mm B e' cs' ∧ Stack E m mm e' cs' f.args f.result ∧
      ∀ {m' mm'}, Mem.loadv Mptr m' (.Vptr E.w.stk (ofs (e : Int))) = some (.Vptr f.block (BitVec.ofNat 64 k)) →
        read mm' (E.w.top - e) 8 = read mm (E.w.top - e) 8 → Frame E m' mm' B e' cs' →
        Stack E m' mm' e' cs' f.args f.result → Stack E m' mm' e cs args result := by
  cases st with
  | base hs0 =>
    rw [Int.natCast_zero, hs0] at ret
    exact nomatch ret
  | @call f' k' l' A' e' args cs' _ _ table hl' hab blank asm ret' frame kept' room' tail =>
    rw [asm] at ret
    injection ret with ret
    injection ret with r1 r2
    obtain rfl := good.distinct f' table f member r1
    have hk : k' = k := by
      have := len f' table
      have := (List.getElem?_eq_some_iff.mp hl').1
      have := congrArg BitVec.toNat r2
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt bound] at this
      exact this
    subst hk
    cases hl'.symm.trans line
    cases hab.symm.trans abs
    refine ⟨e',cs',rfl,((good.sound f' table).line _ _ _ hl' hab).1,frame,tail,?_⟩
    intro m' mm' h1 h2 h3 h4
    exact .call table hl' hab blank h1 (by rw [h2, ret']) h3 kept' room' h4

/-- The offset of the return slot of the innermost function. -/
private theorem return_slot {o : Int} {e n : Nat} (h : o = outer - ((e + n : Nat) : Int)) :
    BitVec.ofInt 64 (o + (n : Int)) = ofs (e : Int) := congrArg (BitVec.ofInt 64) (by omega)

/-- Data of active functions is below the return slot of the program. -/
theorem Active.high {E : Env} {ge : genv} (good : E.Good ge) (len : ∀ f ∈ E.table, f.lines.length < 2^64)
    {m : LCC.Mem} {mm : Machine.Mem} {A o lo hi} (ha : Active E.table m E.w.stk A o lo hi) :
    ∀ {e cs args result}, o = outer - ((e + A.frame : Nat) : Int) → A.Formed →
      Stack E m mm e cs args result → hi ≤ outer := by
  induction ha with
  | here =>
    intro e cs args result ho formed _
    have := formed.2.2.2.2.2.1
    omega
  | up member line abs bound ret rest ih =>
    intro e cs args result ho formed st
    rw [return_slot ho] at ret
    obtain ⟨e',cs',rfl,formed',_,tail,_⟩ := st.caller good len member line abs bound ret
    exact ih (by omega) formed' tail

/-- Only the size of the frame and its data area matter. -/
theorem Active.congr {T m b A B o lo hi} (h : Active T m b A o lo hi) (hf : B.frame = A.frame)
    (ha : B.area = A.area) : Active T m b B o lo hi := by
  cases h with
  | here => rw [← ha]; exact .here
  | up member line abs bound ret rest =>
    exact .up member line abs bound (by rw [hf]; exact ret) (by rw [hf]; exact rest)

/-- A range that is not empty belongs to a caller when the frame has no
    data. Then the frame may change its size. -/
theorem Active.lifted {T m b A B} {o o' lo hi : Int} (h : Active T m b A o lo hi) (hlt : lo < hi)
    (ha : A.area.2 ≤ A.area.1) (hf : o + (A.frame : Int) = o' + (B.frame : Int)) : Active T m b B o' lo hi := by
  cases h with
  | here => omega
  | up member line abs bound ret rest =>
    exact .up member line abs bound (by rw [← hf]; exact ret) (by rw [← hf]; exact rest)

/-- Data of active functions stays so when nothing changes at and above the
    return slot of the innermost function. -/
theorem Active.above {E : Env} {ge : genv} (good : E.Good ge) (len : ∀ f ∈ E.table, f.lines.length < 2^64)
    {m m' : LCC.Mem} {mm mm' : Machine.Mem} {A o lo hi} (ha : Active E.table m E.w.stk A o lo hi) :
    ∀ {e cs args result}, o = outer - ((e + A.frame : Nat) : Int) → Stack E m mm e cs args result →
      Above E m m' mm mm' e → Active E.table m' E.w.stk A o lo hi := by
  induction ha with
  | here => exact fun _ _ _ => .here
  | up member line abs bound ret rest ih =>
    intro e cs args result ho st hab
    have ret0 := ret
    rw [return_slot ho] at ret0
    obtain ⟨e',cs',he,_,_,tail,_⟩ := st.caller good len member line abs bound ret0
    have ret' := hab.asm Mptr e _ (Nat.le_refl _) (.inl (by omega)) (Int.le_of_eq mptr_size) ret0
    refine .up member line abs bound ?_ (ih (by omega) tail (hab.mono (by omega)))
    rw [return_slot ho]
    exact ret'

/-- A store to the data of an active function keeps the tracked slots of all
    active functions. -/
theorem Active.write {E : Env} {ge : genv} (good : E.Good ge) (len : ∀ f ∈ E.table, f.lines.length < 2^64)
    {m m' : LCC.Mem} {mm : Machine.Mem} {A o lo hi} (ha : Active E.table m E.w.stk A o lo hi)
    {cells : List Memval} {j n : Nat} {xs : Bytes} (hb : Bounded m E.w.stk)
    (hs : Put m E.w.stk (POfs.unsigned (ofs (j : Int))) cells m')
    (hn : cells.length = n) (length : xs.length = n) (hj : j ≤ E.w.depth) (h1 : lo ≤ outer - j)
    (h2 : outer - j + n ≤ hi) : ∀ {e cs args result}, o = outer - ((e + A.frame : Nat) : Int) → A.Formed →
      e ≤ E.w.depth → Frame E m mm A e cs → Stack E m mm e cs args result →
      Frame E m' (Calls.write mm (E.w.top - j) xs) A e cs ∧
      Stack E m' (Calls.write mm (E.w.top - j) xs) e cs args result := by
  have inside : ∀ {A : Abs} {p}, A.Formed → ((∃ r, (r,p) ∈ A.saved) ∨ A.slot = some p ∨ p ∈ A.spill) →
      p + 8 ≤ A.frame := by
    intro A p formed hp
    rcases hp with ⟨r,hp⟩ | hp | hp
    · exact formed.1 _ hp
    · exact formed.2.1 _ hp
    · exact formed.2.2.2.2.1 _ hp
  induction ha with
  | @here A o =>
    intro e cs args result ho formed low fr st
    obtain ⟨a1,a2,a3,a4⟩ := formed.2.2.2.2.2
    refine ⟨fr.other good.fits hb formed hs hn length hj low ?_,
      st.above good (.put good.fits hs hn length hj (by omega)) low⟩
    intro p hp
    have := inside formed hp
    have : p + 8 ≤ A.area.1 ∨ A.area.2 ≤ p := by
      rcases hp with ⟨r,hp⟩ | hp | hp
      · exact a2 _ hp
      · exact a3 _ hp
      · exact a4 _ hp
    omega
  | @up A o f k l B lo hi member line abs bound ret rest ih =>
    intro e cs args result ho formed low fr st
    rw [return_slot ho] at ret
    obtain ⟨e',cs',he,formed',frame,tail,back⟩ := st.caller good len member line abs bound ret
    have hlo := rest.low
    have room := good.fits.room
    have lim := good.fits.limit
    obtain ⟨fr',st'⟩ := ih h1 h2 (by omega) formed' (by omega) frame tail
    refine ⟨fr.other good.fits hb formed hs hn length hj low fun p hp => ?_,back ?_ ?_ fr' st'⟩
    · have := inside formed hp
      omega
    · exact hs.slot (by omega) (by omega) (by omega) (by omega) (.inr (by rw [mptr_size]; omega)) ret
    · exact read_other (by omega)

/-- A store to the data of an active function keeps the data of all active
    functions: the return addresses which lead to it are elsewhere. -/
theorem Active.stays {E : Env} {ge : genv} (good : E.Good ge) (len : ∀ f ∈ E.table, f.lines.length < 2^64)
    {m m' : LCC.Mem} {mm : Machine.Mem} {A o lo hi} (ha : Active E.table m E.w.stk A o lo hi)
    {cells : List Memval} {j n : Nat}
    (hs : Put m E.w.stk (POfs.unsigned (ofs (j : Int))) cells m')
    (hn : cells.length = n) (hj : j ≤ E.w.depth) (h1 : lo ≤ outer - j)
    (h2 : outer - j + n ≤ hi) : ∀ {e cs args result lo' hi'}, o = outer - ((e + A.frame : Nat) : Int) → A.Formed →
      e ≤ E.w.depth → Stack E m mm e cs args result → Active E.table m E.w.stk A o lo' hi' →
      Active E.table m' E.w.stk A o lo' hi' := by
  induction ha with
  | @here A o =>
    intro e cs args result lo' hi' ho formed low st other
    have := formed.2.2.2.2.2.1
    exact other.above good len ho st (.put (mm := mm) (xs := List.replicate n 0) good.fits hs hn
      List.length_replicate hj (by omega))
  | @up A o f k l B lo hi member line abs bound ret rest ih =>
    intro e cs args result lo' hi' ho formed low st other
    cases other with
    | here => exact .here
    | @up _ _ f' k' l' B' _ _ member' line' abs' bound' ret' rest' =>
      have ret0 := ret
      rw [return_slot ho] at ret0
      obtain ⟨e',cs',he,formed',_,tail,_⟩ := st.caller good len member line abs bound ret0
      rw [ret] at ret'
      injection ret' with ret'
      injection ret' with r1 r2
      obtain rfl := good.distinct f member f' member' r1
      have hk : k = k' := by
        have := congrArg BitVec.toNat r2
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound, Nat.mod_eq_of_lt bound'] at this
        exact this
      subst hk
      cases line.symm.trans line'
      cases abs.symm.trans abs'
      have hlo := rest.low
      have room := good.fits.room
      have lim := good.fits.limit
      refine .up member line abs bound ?_ (ih h1 h2 (by omega) formed' (by omega) tail rest')
      rw [return_slot ho]
      exact hs.slot (by omega) (by omega) (by omega) (by omega) (.inr (by rw [mptr_size]; omega)) ret0

end LCC.Binary.Calls
