/- A jump through a table of distances which lies behind the code. The
   machine uses all 64 bits of the index, so the upper half has to be known,
   and changes the flags, which Asm keeps. -/
import LCC.X86.Binary.Calls.Transfer
import LCC.X86.Binary.Calls.Vectors
import LCC.X86.Binary.Calls.Copy

namespace LCC.Binary.Calls

open Asm AsmexpandProof

theorem nth_get {α : Type} {l : List α} {n : Int} {x : α} (h : list_nth_z l n = some x) :
    ∃ i : Nat, n = i ∧ l[i]? = some x := by
  induction l generalizing n with
  | nil => exact nomatch h
  | cons y l ih =>
    rw [list_nth_z] at h
    split at h
    · next hn => exact ⟨0,hn,h⟩
    · obtain ⟨i,hi,hx⟩ := ih h
      exact ⟨i+1,by omega,hx⟩

/-- One word of a table in memory. -/
theorem table_word {m : Machine.Mem} {a i : Nat} {ys : Bytes} (hold : Machine.Holds m a ys)
    (h : 4*i + 4 ≤ ys.length) : read m (a + 4*i) 4 = unsigned (((ys.drop (4*i)).take 4).map (· % 256)) := by
  unfold Machine.Holds at hold
  obtain ⟨n,hn⟩ : ∃ n, ys.length = 4*i + (4 + n) := ⟨ys.length - (4*i+4),by omega⟩
  rw [hn, Machine.fetch_add, Machine.fetch_add] at hold
  rw [read, ← hold, List.drop_left' (Machine.fetch_length ..), List.take_left' (Machine.fetch_length ..)]

/-- RAX and RDX are used by the jump. -/
theorem Facts.clobbered {E : Env} {rs m s f k pc A e cs} (h : Facts E rs m s f k pc A e cs) (formed : A.Formed)
    {regs : Reg → Word} {flags : Flags} (keep : ∀ r : Reg, r ≠ 0 → r ≠ 2 → regs r = s.regs r) (k' : Nat) (pc' : Int) :
    Facts E (Pregmap.set .PC (.Vptr f.block (BitVec.ofNat 64 k'))
        (Pregmap.set (.IR .RDX) .Vundef (Pregmap.set (.IR .RAX) .Vundef rs))) m
      { s with rip := E.at f pc', regs := regs, flags := flags } f k' pc' A.tabled e cs := by
  have same : ∀ r : Ireg, num r ≠ 0 → num r ≠ 2 →
      Pregmap.set .PC (.Vptr f.block (BitVec.ofNat 64 k'))
        (Pregmap.set (.IR .RDX) .Vundef (Pregmap.set (.IR .RAX) .Vundef rs)) (.IR r) = rs (.IR r) := by
    intro r h0 h2
    cases r <;> first | rfl | exact absurd rfl h0 | exact absurd rfl h2
  have used : ∀ {l : List Reg} {r : Reg}, r ∈ l.filter (fun r => decide (r ≠ 0 ∧ r ≠ 2)) → r ∈ l ∧ r ≠ 0 ∧ r ≠ 2 :=
    fun hr => ⟨(List.mem_filter.mp hr).1,of_decide_eq_true (List.mem_filter.mp hr).2⟩
  have safe : ∀ r ∈ callee, r ≠ (0 : Reg) ∧ r ≠ 2 := by decide
  refine ⟨h.table,if_pos rfl,h.sp,rfl,fun r => ?_,nofun,fun r => h.floats r,h.mem,h.bounded,h.data,h.outside,
    h.stack,h.low,⟨h.frame.saved,h.frame.value,h.frame.slot,h.frame.spill⟩,⟨fun r hr => ?_,fun r hr => ?_⟩,nofun,
    fun r hr => ?_,fun r hr => ?_,fun r hr hs => ?_⟩
  · by_cases h0 : num r = 0
    · cases r <;> first | exact trivial | exact absurd h0 (by decide)
    · by_cases h2 : num r = 2
      · cases r <;> first | exact trivial | exact absurd h2 (by decide)
      · rw [same r h0 h2]
        dsimp only
        rw [keep _ h0 h2]
        exact h.regs r
  · have := safe r (formed.2.2.1 r hr)
    exact (keep r this.1 this.2).trans (h.kept.1 r hr)
  · have := safe _ (formed.2.2.1 _ hr)
    exact (same r this.1 this.2).trans (h.kept.2 r hr)
  · obtain ⟨hr,h0,h2⟩ := used hr
    rw [same r h0 h2]
    exact h.plain r hr
  · obtain ⟨hr,h0,h2⟩ := used hr
    rw [same r h0 h2]
    dsimp only
    rw [keep _ h0 h2]
    exact h.clean r hr
  · obtain ⟨hr,h0,h2⟩ := used hr
    dsimp only
    rw [keep _ h0 h2]
    exact h.short r hr hs

theorem Facts.table_step {E : Env} {ge : genv} (good : E.Good ge) {rs m s f k A e cs fn}
    {pc : Nat} {r : Ireg} {tbl : List label} {t1 t2 : Reg} {disp : Int} {n1 n2 n3 n4 : Nat} {c : Nat × Bytes} {rs' m'}
    (h : Facts E rs m s f k pc A e cs) (formed : A.Formed) (hc : fn.fn_code = f.code)
    (lea : f.fetch pc = some ⟨n1,.rip (.lea t1) disp⟩)
    (load : f.fetch (pc+n1) = some ⟨n2,.widen t2 ⟨some t1,some (num r,4),0⟩⟩)
    (add : f.fetch (pc+n1+n2) = some ⟨n3,.alu true .add t1 (.reg t2)⟩)
    (jump : f.fetch (pc+n1+n2+n3) = some ⟨n4,.jmpReg t1⟩) (temps : Temporaries (num r) t1 t2)
    (small : num r ∈ A.short) (entry : c ∈ f.pool) (place : (f.addr : Int) + (pc+n1 : Nat) + disp = c.1)
    (whole : 4*tbl.length ≤ c.2.length)
    (goals : ∀ i l, tbl[i]? = some l → ∃ t : Nat, label_pos l 0 f.code = some (t : Nat) ∧
      f.Reaches t A.tabled (c.1 + entryOf c.2 i - f.addr))
    (hx : exec ge fn (.Pjmptbl r tbl) rs m = .Next rs' m') (choices : Nat → Flags) :
    ∃ t, Steps E.Stop choices s ([pc,pc+n1,pc+n1+n2,pc+n1+n2+n3].map fun p : Nat => E.at f p) t ∧
      Match E (.State rs' m') t := by
  change (match rs (.IR r) with | .Vint n => _ | _ => _) = _ at hx
  split at hx <;> try contradiction
  next n hn =>
  split at hx <;> try contradiction
  next l hl =>
  obtain ⟨i,hi,hl⟩ := nth_get hl
  obtain ⟨t,ht,next⟩ := goals i l hl
  obtain ⟨rfl,rfl⟩ := goto_inv hc ht (rs := Pregmap.set (.IR .RDX) .Vundef (Pregmap.set (.IR .RAX) .Vundef rs)) h.pc hx
  have hlen : i < tbl.length := (List.getElem?_eq_some_iff.mp hl).1
  obtain ⟨a,ys⟩ := c
  dsimp only at place whole next
  have hmem : (a,ys) ∈ f.texts := .tail _ entry
  have hold := good.remains h.table h.outside hmem
  have hr := good.range f h.table _ hmem
  dsimp only at hold hr
  obtain ⟨h1,h2,h12,h1r,hrs⟩ := temps
  have s1 : rsp ≠ t1 := by rcases h1 with rfl | rfl <;> decide
  have s2 : rsp ≠ t2 := by rcases h2 with rfl | rfl <;> decide
  -- The index register holds the index in all its 64 bits.
  have hx : (s.regs (num r)).toNat = i := by
    have h1 := h.regs r
    rw [hn] at h1
    have h2 := h.short _ small hrs
    have h3 := congrArg BitVec.toNat (show Calls.low (s.regs (num r)) = n from h1)
    rw [Calls.low, BitVec.toNat_setWidth, Nat.mod_eq_of_lt h2] at h3
    rw [h3]
    exact Int.ofNat.inj hi
  have hp : E.at f ((pc+n1 : Nat) : Int) + BitVec.ofInt 64 disp = BitVec.ofNat 64 (E.bias + a) := by
    rw [E.at_disp]
    unfold Env.at
    rw [← BitVec.ofInt_natCast]
    congr 1
    omega
  have hw := table_word (i := i) hold (by omega)
  have haddr : (BitVec.ofNat 64 (E.bias + a) + (s.regs (num r) * BitVec.ofNat 64 4 + BitVec.ofInt 64 0)).toNat
      = E.bias + a + 4*i := by
    rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, BitVec.toNat_add, BitVec.toNat_mul, hx,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  have hsmall : e + A.frame < 2^63 := Nat.lt_of_lt_of_le (h.small good formed) (by decide)
  let w := BitVec.ofNat 32 (unsigned (((ys.drop (4*i)).take 4).map (· % 256)))
  let u1 : State := { s with rip := E.at f ((pc+n1 : Nat) : Int), regs := set s.regs t1 (BitVec.ofNat 64 (E.bias + a)) }
  let u2 : State := { u1 with rip := E.at f ((pc+n1+n2 : Nat) : Int), regs := set u1.regs t2 (w.signExtend 64) }
  have go1 := run_one (t := u1) (choices := choices) good h.table hsmall lea h.outside h.rip h.rsp_eq (by
    simp only [Op.exec, Move.exec, u1, ← Int.natCast_add, hp])
  have go2 := run_one (t := u2) (choices := fun i => choices (i+1)) good h.table hsmall load (s := u1) h.outside rfl
    ((if_neg s1).trans h.rsp_eq) (by
      have e1 : u1.regs t1 = BitVec.ofNat 64 (E.bias + a) := if_pos rfl
      have e2 : u1.regs (num r) = s.regs (num r) := if_neg fun e => h1r e.symm
      simp only [Op.exec, Address.eval, Option.map_some, Option.getD_some, e1, e2]
      rw [haddr]
      simp only [u1, u2, hw, w, ← Int.natCast_add])
  let u3 : State := { u2 with
    rip := E.at f ((pc+n1+n2+n3 : Nat) : Int)
    regs := set u2.regs t1 (BitVec.ofNat 64 (E.bias + a) + w.signExtend 64)
    flags := settle (addFlags (BitVec.ofNat 64 (E.bias + a)) (w.signExtend 64)) (choices 2) }
  have go3 := run_one (t := u3) (choices := fun i => choices (i+2)) good h.table hsmall add (s := u2) h.outside rfl
    ((if_neg s2).trans ((if_neg s1).trans h.rsp_eq)) (by
      have e1 : u2.regs t1 = BitVec.ofNat 64 (E.bias + a) := (if_neg h12).trans (if_pos rfl)
      have e2 : u2.regs t2 = w.signExtend 64 := if_pos rfl
      simp only [Op.exec, if_true, Source.value, Alu.apply, Option.map_some, Option.getD_some, e1, e2]
      simp only [u3, ← Int.natCast_add])
  have goal : BitVec.ofNat 64 (E.bias + a) + w.signExtend 64 = E.at f (a + entryOf ys i - f.addr) := by
    change _ = BitVec.ofInt 64 ((E.bias : Int) + f.addr + (a + w.toInt - f.addr))
    rw [← BitVec.ofInt_natCast, BitVec.signExtend, ← BitVec.ofInt_add]
    congr 1
    omega
  have go4 := run_one (t := { u3 with rip := E.at f (a + entryOf ys i - f.addr) }) (choices := fun i => choices (i+3))
    good h.table hsmall jump (s := u3) h.outside rfl
    ((if_neg s1).trans ((if_neg s2).trans ((if_neg s1).trans h.rsp_eq))) (by
      have e1 : u3.regs t1 = E.at f (a + entryOf ys i - f.addr) := (if_pos rfl).trans goal
      simp only [Op.exec, e1])
  refine ⟨_,((go1.append go2).append go3).append go4,?_⟩
  refine (h.clobbered formed (fun r r0 r2 => ?_) t _).arrive next
  have n1 : r ≠ t1 := by rcases h1 with rfl | rfl <;> assumption
  have n2 : r ≠ t2 := by rcases h2 with rfl | rfl <;> assumption
  exact (if_neg n1).trans ((if_neg n2).trans (if_neg n1))

end LCC.Binary.Calls
