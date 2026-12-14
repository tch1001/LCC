/-
  Match individual visits in a verified dynamic trace, even at repeated
  addresses. The occurrence is identified by the entire preceding trace
  and the entire suffix. Each visit has two actual execution steps and a
  checked instruction site in the bytes fetched from the loaded image.
-/
import LCC.X86.Binary.LoopAgreement

namespace LCC.Binary

namespace LoopTrace
open Asm

/-- The same PC projection as Path, stopped before the selected instruction. -/
inductive Prefix (p : Asm.program) (b : LCC.Block) (rows : List Row) :
    Asm.State → List Nat → Asm.State → Prop
  | here (st) : Prefix p b rows st [] st
  | step {rs m o row next pcs last}
      (pc : rs .PC = Val.Vptr b o) (index : rows[o.toNat]? = some row)
      (exec : (AsmexpandProof.semantics p).Step (.State rs m) E0 next)
      (tail : Prefix p b rows next pcs last) :
      Prefix p b rows (.State rs m) (emit row pcs) last

theorem Prefix.steps {p b rows st pcs last} (h : Prefix p b rows st pcs last) :
    (AsmexpandProof.semantics p).Star st E0 last := by
  induction h with
  | here => exact .refl _
  | step _ _ ex _ ih => exact .step ex ih rfl

/-- Registers, memory and encoding at one particular occurrence. -/
structure Visit (u : Input) (s : Location) (b : LCC.Block) (f : Asm.Function)
    (rows : List Row) (st : Asm.State) (pre : List Nat) (pc : Nat)
    (post : List Nat) (n : Int32) where
  rs : regset
  m : Mem
  o : Ptrofs
  i : Instruction
  left : Asm.code
  right : Asm.code
  frag : Fragment
  next : Asm.State
  earlier : Prefix u.program b rows st pre (.State rs m)
  address : rs .PC = .Vptr b o
  code : f.fn_code = left ++ i :: right
  position : left.length = o.toNat
  fetched : find_instr (POfs.unsigned o) f.fn_code = some i
  site : Site u s left i pc frag
  bytes : 0 < frag.exe.length
  real : directive i = false
  step : (AsmexpandProof.semantics u.program).Step (.State rs m) E0 next
  later : Path u s b f rows next post n

/-- Recover the deployed expanded instruction equation from the fetched
    instruction, global-environment resolution and witnessed step. -/
theorem Visit.instruction {u s b f rows st pre pc post n}
    (v : Visit u s b f rows st pre pc post n)
    (hf : Genv.find_funct_ptr (Genv.globalenv u.program) b = some (.Internal f)) :
    ∃ rs' m', AsmexpandProof.exec (Genv.globalenv u.program) f v.i v.rs v.m =
      .Next rs' m' ∧ v.next = .State rs' m' := by
  obtain ⟨b',o',f',i',rs',m',hpc,hfn,hi,he,hnext⟩ :=
    AsmexpandProof.tick_internal v.step.2
  rw [v.address] at hpc
  cases hpc
  change Genv.find_funct_ptr (Genv.globalenv u.program) _ = _ at hfn
  rw [hf] at hfn
  cases hfn
  rw [v.fetched] at hi
  cases hi
  exact ⟨rs',m',he,hnext⟩

private theorem Visit.prepend {u s b f rows pre pc post n rs m o row next}
    (v : Visit u s b f rows next pre pc post n)
    (hp : rs .PC = Val.Vptr b o) (hr : rows[o.toNat]? = some row)
    (he : (AsmexpandProof.semantics u.program).Step (.State rs m) E0 next) :
    Nonempty (Visit u s b f rows (.State rs m) (emit row pre) pc post n) :=
  ⟨{v with earlier := .step hp hr he v.earlier}⟩

theorem Path.visit {u s b f rows st pcs pre pc post n} (h : Path u s b f rows st pcs n)
    (hpcs : pcs = pre ++ pc :: post) :
    Nonempty (Visit u s b f rows st pre pc post n) := by
  induction h generalizing pre with
  | done => simp at hpcs
  | @step rs m o row i left right frag next tail n hp hr hc hi hf hs hw hz he ht ih =>
    unfold emit at hpcs
    split at hpcs
    next hzero =>
      obtain ⟨v⟩ := ih hpcs
      simpa only [emit,hzero,if_true] using v.prepend hp hr he
    next hnonzero =>
      cases pre with
      | nil =>
        obtain ⟨rfl,rfl⟩ := List.cons.inj hpcs
        exact ⟨⟨rs,m,o,i,left,right,frag,next,.here _,hp,hc,hi,hf,hs,by omega,
          Bool.eq_false_iff.mpr (fun hi => hnonzero (hz.mpr hi)),he,ht⟩⟩
      | cons p pre =>
        obtain ⟨rfl,htail⟩ := List.cons.inj hpcs
        obtain ⟨v⟩ := ih htail
        simpa only [emit,if_neg hnonzero] using v.prepend hp hr he

end LoopTrace

namespace LoopRefinement

private theorem body_visit {m base size a z pcs pre pc post}
    (h : Loop.Path m base size a pcs z) (hpcs : pcs = pre ++ pc :: post) :
    ∃ x y, Loop.Path m base size a pre x ∧ x.pc = pc ∧
      Loop.step (Machine.fetch m (base+pc) (size-pc)) size x = some y ∧
      Loop.Path m base size y post z := by
  induction h generalizing pre with
  | done => simp at hpcs
  | @more a x z pcs one rest ih =>
    cases pre with
    | nil =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj hpcs
      exact ⟨a,x,.done _,rfl,one,rest⟩
    | cons p pre =>
      obtain ⟨rfl,hrest⟩ := List.cons.inj hpcs
      obtain ⟨y,t,hp,hs,hy,ht⟩ := ih hrest
      exact ⟨y,t,.more one hp,hs,hy,ht⟩

private theorem scratch_loaded {exe s bias sp ra m}
    (entry : Machine.Entry exe s bias sp ra m) :
    Machine.Loaded exe s bias (Machine.store m (sp-8) (sp+8)) := by
  intro i hi
  have hs := entry.separate
  unfold Apart at hs
  unfold Machine.store
  rw [if_neg (by omega)]
  exact entry.loaded i hi

/-- The bytes of the checked instruction form an initial segment of the
    decoder input at that occurrence. The decoder can use the full suffix
    of main, while the Site proof identifies the precise Asm fragment. -/
theorem visit_bytes {u s b f rows st pre pc post n bias m}
    (v : LoopTrace.Visit u s b f rows st pre pc post n)
    (hl : Machine.Loaded u.exe s.exe bias m) :
    ∃ suffix, Machine.fetch m (bias+s.exe.addr+pc) (s.exe.size-pc) =
      v.frag.exe ++ suffix := by
  have hb := v.site.linkedBound
  have he := v.site.loaded hl
  let k := s.exe.size - pc - v.frag.exe.length
  have len : s.exe.size - pc = v.frag.exe.length + k := by unfold k; omega
  rw [len,Machine.fetch_add]
  unfold Machine.Holds at he
  rw [he]
  exact ⟨_,rfl⟩

/-- Both machines execute the indexed occurrence. The Asm prefix also
    includes the frame instructions, and its suffix includes stack
    restoration and RET. The AMD64 body path starts after the frame store.
    This relation makes no equality assumption about register contents. -/
def Matched (u : Input) (s : Location) (bias : Nat) (scratch : Machine.Mem)
    (a z : Loop.State) (pre : List Nat) (pc : Nat) (post : List Nat) (n : Int32) : Prop :=
  let base := bias+s.exe.addr
  ∃ b f rows st,
    Genv.find_symbol (Genv.globalenv u.program) u.program.prog_main = some b ∧
    Genv.find_funct_ptr (Genv.globalenv u.program) b = some (.Internal f) ∧
    LoopTrace.Layout u s f.fn_code rows ∧ AsmexpandProof.start u.program = some st ∧
    ∃ v : LoopTrace.Visit u s b f rows st (0::4::9::pre) pc (post ++ [z.pc,z.pc+4]) n,
      ∃ rs' m' x y suffix,
        AsmexpandProof.exec (Genv.globalenv u.program) f v.i v.rs v.m = .Next rs' m' ∧
        v.next = .State rs' m' ∧
        Loop.Path scratch base s.exe.size a pre x ∧ x.pc = pc ∧
        Machine.fetch scratch (base+pc) (s.exe.size-pc) = v.frag.exe ++ suffix ∧
        Loop.step (v.frag.exe ++ suffix) s.exe.size x = some y ∧
        Loop.Path scratch base s.exe.size y post z

theorem visits {u : Input} {s : Location} {pcs n}
    (obs : LoopTrace.Observed u s pcs n) (ret : Loop.Returns u.exe s.exe pcs n)
    {bias sp ra m} (entry : Machine.Entry u.exe s.exe bias sp ra m) (regs flags) :
    let a : Loop.State := ⟨13,Loop.bodyBank sp regs flags⟩
    let scratch := Machine.store m (sp-8) (sp+8)
    ∃ body z, Loop.Path scratch (bias+s.exe.addr) s.exe.size a body z ∧
      pcs = 0 :: 4 :: 9 :: (body ++ [z.pc,z.pc+4]) ∧
      ∀ pre pc post, body = pre ++ pc :: post →
        Matched u s bias scratch a z pre pc post n := by
  obtain ⟨_,b,f,rows,st,hb,hf,layout,hi,path⟩ := obs
  obtain ⟨_,_,_,body,z,_,hp,heq,_⟩ := ret _ _ _ _ entry regs flags
  refine ⟨body,z,hp,heq,?_⟩
  intro pre pc post h
  have hp' : pcs = (0::4::9::pre) ++ pc :: (post ++ [z.pc,z.pc+4]) := by
    simp [heq,h,List.append_assoc]
  obtain ⟨v⟩ := path.visit hp'
  obtain ⟨rs',m',hex,hnext⟩ := v.instruction hf
  obtain ⟨x,y,hpre,hx,hy,hpost⟩ := body_visit hp h
  obtain ⟨suffix,loaded⟩ := visit_bytes v (scratch_loaded entry)
  rw [loaded] at hy
  exact ⟨b,f,rows,st,hb,hf,layout,hi,v,rs',m',x,y,suffix,hex,hnext,hpre,hx,loaded,hy,hpost⟩

end LoopRefinement
end LCC.Binary
