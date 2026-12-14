/- From a finite run of the projected integer interpreter to an execution
   relation on bytes fetched from arbitrary loaded memory. -/
import LCC.X86.Binary.Loop.Integer

namespace LCC.Binary.Loop

/-- The SUB, LEA and stack store of the aligned 16-byte leaf frame. -/
def prologue : Bytes :=
  [0x48,0x83,0xec,8] ++ [0x48,0x8d,0x44,0x24,16] ++ [0x48,0x89,0x04,0x24]

def epilogue : Bytes := [0x48,0x83,0xc4,8] ++ [0xc3]

structure State where
  pc : Nat
  bank : Bank

/-- PC is relative to the loaded main, including the frame instructions.
    Both fallthrough and a taken branch must stay in that function. -/
def step (bs : Bytes) (size : Nat) (s : State) : Option State := do
  let i ← decode bs
  let e ← (semantics i.op).run s.bank
  let dest := ((s.pc + i.size : Nat) : Int) + e.disp
  if prologue.length ≤ dest ∧ dest < size then some ⟨dest.toNat,e.apply s.bank⟩ else none

theorem step_refines {bs size s t} (h : step bs size s = some t)
    {b : Bank} (hr : Refines s.bank b) :
    ∃ b', step bs size ⟨s.pc,b⟩ = some ⟨t.pc,b'⟩ ∧ Refines t.bank b' := by
  unfold step at *
  obtain ⟨i,hi,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨e,he,h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  split at h
  · next ok =>
      cases h
      refine ⟨e.apply b,?_,e.preserves hr⟩
      exact Option.bind_eq_some_iff.mpr ⟨i,hi,Option.bind_eq_some_iff.mpr
        ⟨e,(semantics i.op).stable hr he, if_pos ok⟩⟩
  · contradiction

/-- Unbounded finite executions. The body never writes memory or RSP.
    Every step decodes directly at the current loaded RIP, reading no
    further than the end of the symbol. -/
inductive Path (m : Machine.Mem) (base size : Nat) : State → List Nat → State → Prop
  | done (s) : Path m base size s [] s
  | more {s t u pcs}
      (one : step (Machine.fetch m (base+s.pc) (size-s.pc)) size s = some t)
      (rest : Path m base size t pcs u) : Path m base size s (s.pc :: pcs) u

/-- Two units of fuel are reserved for the stack restoration and RET. -/
def run (text : Bytes) : Nat → State → Option (List Nat × LCC.Int32)
  | 0, _ => none
  | fuel+1, s =>
    let bs := text.drop s.pc
    if bs = epilogue then
      if fuel = 0 then none else
      (s.bank.regs .ax).map (fun x => ([s.pc,s.pc+4], x.setWidth 32))
    else
      match step bs text.length s with
      | none => none
      | some t => (run text fuel t).map (fun pair => (s.pc :: pair.1, pair.2))

private theorem fetched {m base size text} (hm : Machine.fetch m base size = text)
    (pc : Nat) : Machine.fetch m (base+pc) (size-pc) = text.drop pc := by
  subst text
  by_cases h : pc ≤ size
  · have hf := Machine.fetch_add m base pc (size-pc)
    rw [Nat.add_sub_of_le h] at hf
    rw [hf, List.drop_append_of_le_length (by simp)]
    simp
  · rw [List.drop_eq_nil_of_le (by simp; omega), Nat.sub_eq_zero_of_le (by omega)]
    rfl

/-- Successful abstract execution determines a finite dynamic PC trace
    and result for every more defined initial bank. The final bytes are
    obtained from memory and will execute in the frame model. -/
theorem run_sound {m base size text fuel s pcs n}
    (hm : Machine.fetch m base size = text)
    (h : run text fuel s = some (pcs,n))
    {b : Bank} (hr : Refines s.bank b) :
    ∃ body t x, Path m base size ⟨s.pc,b⟩ body t ∧
      pcs = body ++ [t.pc,t.pc+4] ∧ pcs.length ≤ fuel ∧
      Machine.Holds m (base+t.pc) epilogue ∧ t.pc+5 = size ∧
      t.bank.regs .ax = some x ∧ x.setWidth 32 = n := by
  have len : text.length = size := by rw [← hm, Machine.fetch_length]
  induction fuel generalizing s pcs b with
  | zero => simp [run] at h
  | succ fuel ih =>
    rw [run] at h
    split at h
    next last =>
      split at h
      · contradiction
      next hf =>
        obtain ⟨x, hx, he⟩ := Option.map_eq_some_iff.mp h
        cases he
        have hlast := (fetched hm s.pc).trans last
        have hlen := congrArg List.length hlast
        rw [Machine.fetch_length] at hlen
        change size - s.pc = 5 at hlen
        rw [hlen] at hlast
        exact ⟨[],⟨s.pc,b⟩,x,.done _,rfl,by simp;omega,hlast,by dsimp;omega,
          hr.regs _ _ hx, rfl⟩
    next =>
      split at h
      · contradiction
      next t ht =>
        obtain ⟨⟨ps,k⟩,hs,he⟩ := Option.map_eq_some_iff.mp h
        cases he
        obtain ⟨b',hs',hr'⟩ := step_refines ht hr
        rw [len,← fetched hm] at hs'
        obtain ⟨body,u,x,hp,rfl,hf,hrest⟩ := ih hs hr'
        exact ⟨s.pc::body,u,x,.more hs' hp,rfl,Nat.succ_le_succ hf,hrest⟩

end LCC.Binary.Loop
