/- Allow a new, arbitrary value for each undefined arithmetic flag after
   every dynamic instruction. Registers and flags in this machine are total. -/
import LCC.X86.Binary.Loop.Witness

namespace LCC.Binary.Loop

structure Concrete where
  pc : Nat
  regs : Reg → LCC.Int64
  flags : Machine.Flags

def Concrete.bank (c : Concrete) : Bank :=
  ⟨fun r => some (c.regs r),fun f => some (c.flags f)⟩

/-- An unwritten register or flag vector retains its previous value. A
    written vector may include undefined individual flags. The caller
    supplies their values for this particular step. -/
def Concrete.update (c : Concrete) (next : Nat) (e : Effect)
    (choice : Machine.Flags) : Concrete :=
  { pc := next
    regs := fun r => (e.writes r).getD (c.regs r)
    flags := match e.flags with
      | none => c.flags
      | some f => fun bit => (f bit).getD (choice bit) }

theorem Concrete.update_refines {c : Concrete} {a : Bank} (h : Refines a c.bank)
    (pc : Nat) (e : Effect) (choice : Machine.Flags) :
    Refines (e.apply a) (c.update pc e choice).bank := by
  have hr := e.preserves h
  constructor
  · intro r x hx
    have hr' := hr.regs r x hx
    simp only [Effect.apply, Concrete.bank, Concrete.update] at hr' ⊢
    cases he : e.writes r <;> rw [he] at hr' <;> exact hr'
  · intro f v hv
    have hr' := hr.flags f v hv
    simp only [Effect.apply, Concrete.bank, Concrete.update] at hr' ⊢
    cases he : e.flags with
    | none => rw [he] at hr'; exact hr'
    | some flags =>
      rw [he] at hr'
      change flags f = some v at hr'
      exact congrArg some (show (flags f).getD (choice f) = v by rw [hr']; rfl)

def concreteStep (bs : Bytes) (size : Nat) (choice : Machine.Flags) (s : Concrete) :
    Option Concrete := do
  let i ← decode bs
  let e ← (semantics i.op).run s.bank
  let dest := ((s.pc + i.size : Nat) : Int) + e.disp
  if prologue.length ≤ dest ∧ dest < size then some (s.update dest.toNat e choice) else none

theorem step_concrete {bs size s t} (h : step bs size s = some t)
    {c : Concrete} (pc : c.pc = s.pc) (hr : Refines s.bank c.bank)
    (choice : Machine.Flags) :
    ∃ d, concreteStep bs size choice c = some d ∧ d.pc = t.pc ∧ Refines t.bank d.bank := by
  unfold step at h
  obtain ⟨i,hi,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨e,he,h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  split at h
  next ok =>
    cases h
    refine ⟨_,?_,rfl,Concrete.update_refines hr _ e choice⟩
    unfold concreteStep
    rw [pc]
    exact Option.bind_eq_some_iff.mpr ⟨i,hi,Option.bind_eq_some_iff.mpr
      ⟨e,(semantics i.op).stable hr he,if_pos ok⟩⟩
  next => contradiction

/-- Indexed by dynamic step, so two visits to a single PC can choose
    different values. Each step has a total register and flag vector. -/
inductive ConcretePath (m : Machine.Mem) (base size : Nat) :
    (Nat → Machine.Flags) → Concrete → List Nat → Concrete → Prop
  | done (choices s) : ConcretePath m base size choices s [] s
  | more {choices s t u pcs}
      (one : concreteStep (Machine.fetch m (base+s.pc) (size-s.pc))
        size (choices 0) s = some t)
      (rest : ConcretePath m base size (fun i => choices (i+1)) t pcs u) :
      ConcretePath m base size choices s (s.pc :: pcs) u

theorem Path.concrete {m base size s pcs t} (h : Path m base size s pcs t)
    {c : Concrete} (pc : c.pc = s.pc) (hr : Refines s.bank c.bank)
    (choices : Nat → Machine.Flags) :
    ∃ d, ConcretePath m base size choices c pcs d ∧ d.pc = t.pc ∧ Refines t.bank d.bank := by
  induction h generalizing c choices with
  | done s => exact ⟨c,.done _ _,pc,hr⟩
  | more one _ ih =>
    obtain ⟨d,hd,hpc,hb⟩ := step_concrete one pc hr (choices 0)
    obtain ⟨u,hu,he,hr'⟩ := ih hpc hb (fun i => choices (i+1))
    rw [← pc] at hd ⊢
    exact ⟨u,.more hd hu,he,hr'⟩

def startBody (sp : Nat) (regs : Reg → LCC.Int64) (flags : Machine.Flags) : Concrete :=
  ⟨13,fun r => if r = .ax then BitVec.ofNat 64 (sp+8) else regs r,flags⟩

/-- The projected execution with all volatile registers and five flags
    concrete at every loop iteration. The three opening and two closing
    frame instructions execute directly on machine memory. -/
def Completed (m : Machine.Mem) (base size sp ra : Nat)
    (regs : Reg → LCC.Int64) (flags : Machine.Flags)
    (choices : Nat → Machine.Flags) (pcs : List Nat) (n : LCC.Int32) : Prop :=
  let scratch := Machine.store m (sp-8) (sp+8)
  Machine.run 3 ⟨base,sp,(regs .ax).toNat,m⟩ = some ⟨base+13,sp-8,sp+8,scratch⟩ ∧
  ∃ body t,
    ConcretePath scratch base size choices (startBody sp regs flags) body t ∧
    pcs = 0 :: 4 :: 9 :: (body ++ [t.pc,t.pc+4]) ∧ t.pc+5 = size ∧
    Machine.Holds scratch (base+t.pc) epilogue ∧ (t.regs .ax).setWidth 32 = n ∧
    Machine.run 2 ⟨base+t.pc,sp-8,(t.regs .ax).toNat,scratch⟩ =
      some ⟨ra,sp+8,(t.regs .ax).toNat,scratch⟩

theorem Returned.completed {m base size sp ra regs flags pcs n}
    (h : Returned m base size sp ra regs flags pcs n) (choices : Nat → Machine.Flags) :
    Completed m base size sp ra regs flags choices pcs n := by
  obtain ⟨sub,lea,store,body,t,x,path,rfl,bound,last,ax,rfl,add,ret⟩ := h
  have start : Refines (bodyBank sp regs flags) (startBody sp regs flags).bank :=
    ⟨fun _ _ => id, fun _ _ => id⟩
  obtain ⟨u,hu,hpc,ref⟩ := path.concrete rfl start choices
  have he : u.regs .ax = x := Option.some.inj (ref.regs .ax x ax)
  refine ⟨?_,body,u,hu,by rw [hpc],by rw [hpc,bound],by rw [hpc]; exact last,by rw [he],?_⟩
  · simp only [Machine.run,sub,lea,store,Option.bind_some]
  · rw [hpc,he]
    simp only [Machine.run,add,ret,Option.bind_some]

private theorem concrete_terminal {m base size s t choice}
    (bound : s.pc+5 = size) (last : Machine.Holds m (base+s.pc) epilogue)
    (one : concreteStep (Machine.fetch m (base+s.pc) (size-s.pc))
      size choice s = some t) : False := by
  change Machine.fetch m (base+s.pc) 5 = epilogue at last
  have stop : concreteStep epilogue size choice s = none := rfl
  rw [show size - s.pc = 5 by omega,last,stop] at one
  contradiction

theorem ConcretePath.unique {m base size choices s pcs t pcs' t'}
    (a : ConcretePath m base size choices s pcs t)
    (bound : t.pc+5 = size) (last : Machine.Holds m (base+t.pc) epilogue)
    (b : ConcretePath m base size choices s pcs' t')
    (bound' : t'.pc+5 = size) (last' : Machine.Holds m (base+t'.pc) epilogue) :
    pcs = pcs' ∧ t = t' := by
  induction a generalizing pcs' t' with
  | done =>
    cases b with
    | done => exact ⟨rfl,rfl⟩
    | more one _ => exact False.elim (concrete_terminal bound last one)
  | more one _ ih =>
    cases b with
    | done => exact False.elim (concrete_terminal bound' last' one)
    | more one' rest =>
      cases Option.some.inj (one.symm.trans one')
      obtain ⟨rfl,rfl⟩ := ih bound last rest bound' last'
      exact ⟨rfl,rfl⟩

theorem Completed.unique {m base size sp ra regs flags choices pcs n pcs' n'}
    (h : Completed m base size sp ra regs flags choices pcs n)
    (h' : Completed m base size sp ra regs flags choices pcs' n') : pcs = pcs' ∧ n = n' := by
  obtain ⟨_,_,_,path,rfl,bound,last,rfl,_⟩ := h
  obtain ⟨_,_,_,path',rfl,bound',last',rfl,_⟩ := h'
  obtain ⟨rfl,rfl⟩ := path.unique bound last path' bound' last'
  exact ⟨rfl,rfl⟩

/-- For every entry, flag choice stream and candidate trace/result, a
    concrete execution exists exactly for the certified trace and result. -/
theorem Returns.iff_completed {exe s pcs n} (h : Returns exe s pcs n)
    {bias sp ra m} (entry : Machine.Entry exe s bias sp ra m)
    (regs flags choices) {ps v} :
    Completed m (bias+s.addr) s.size sp ra regs flags choices ps v ↔ pcs = ps ∧ n = v := by
  have one := (h _ _ _ _ entry regs flags).completed choices
  constructor
  · exact one.unique
  · rintro ⟨rfl,rfl⟩
    exact one

end LCC.Binary.Loop
