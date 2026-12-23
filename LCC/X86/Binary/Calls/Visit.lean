/- Correspondence at every occurrence of an instruction. A position in the
   expanded execution determines a prefix of the machine execution, the
   instruction site in both files and the machine state before it. All
   registers and the whole stack memory correspond there. The machine
   instructions executed next are those of that occurrence. -/
import LCC.X86.Binary.Calls.Check

namespace LCC.Binary.Calls

open Asm AsmexpandProof

/-- One visited line: the Asm state `rs, m` and the machine state `x`. -/
structure Visit (u : Input) (T : List Fn) (bias : Nat) (w : World) (rs : regset) (m : LCC.Mem)
    (x : State) (s : Location) (fn : Asm.Function) (b : LCC.Block) (left : Asm.code)
    (i : Asm.Instruction) (right : Asm.code) (pc : Nat) (frag : Fragment) : Prop where
  /-- Both program counters are at the same instruction of the function. -/
  asmPC : rs .PC = .Vptr b (BitVec.ofNat 64 left.length)
  rip : x.rip = BitVec.ofNat 64 (bias + s.exe.addr + pc)
  func : Genv.find_funct_ptr (Genv.globalenv u.program) b = some (.Internal fn)
  code : fn.fn_code = left ++ i :: right
  fetched : find_instr (POfs.unsigned (BitVec.ofNat 64 left.length)) fn.fn_code = some i
  /-- The instruction, its encoding and relocations in the object and in the
      image, and these bytes in the current machine memory. -/
  site : Site u s left i pc frag
  bytes : Machine.Holds x.mem (bias + s.exe.addr + pc) frag.exe
  /-- Integers agree, and pointers into the stack are its addresses. -/
  regs : RegRel w rs x.regs
  flags : FlagRel rs x.flags
  mem : MemRel w m x.mem
  sp : ∃ j : Nat, j ≤ w.depth + 2147483648 ∧ rs (.IR .RSP) = .Vptr w.stk (ofs j) ∧
    x.regs rsp = BitVec.ofInt 64 (w.top - (j : Int))

theorem Match.visit {u : Input} {T : List Fn} (h : Table u T) {b bias depth s}
    (caller : Caller u bias depth s)
    {rs m x} (hm : Match (env T b bias depth s) (.State rs m) x) :
    ∃ l fn b' left i right pc frag, Visit u T bias (world b (s.regs rsp).toNat depth) rs m x l fn b'
      left i right pc frag := by
  obtain ⟨f,k,line,A,e,cs,hl,hA,hm⟩ := hm
  obtain ⟨l,fn,d⟩ := h.described f hm.table
  have hp : (f.lines.map Line.pc)[k]? = some line.pc := by rw [List.getElem?_map, hl]; rfl
  obtain ⟨left,i,right,frag,hc,hlen,site⟩ := d.layout.site hp
  have hk := (List.getElem?_eq_some_iff.mp hl).1
  have := h.lengths f hm.table
  have hu : POfs.unsigned (BitVec.ofNat 64 left.length) = left.length := by
    change ((BitVec.ofNat 64 left.length).toNat : Int) = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have loaded : Machine.Loaded u.exe l.exe bias x.mem := by
    intro a ha
    rw [← caller.code _ l d.located a ha]
    apply hm.outside
    have := caller.apart _ l d.located
    have := caller.room
    change _ < (s.regs rsp).toNat - depth ∨ (s.regs rsp).toNat ≤ _
    unfold Apart at *
    omega
  refine ⟨l,fn,f.block,left,i,right,line.pc,frag,?_⟩
  constructor
  · rw [hm.pc, hlen]
  · rw [hm.rip, ← d.addr]
    exact BitVec.ofInt_natCast 64 (bias + f.addr + line.pc)
  · exact d.code
  · exact hc
  · rw [hu, find_instr_get, hc, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    rfl
  · exact site
  · exact site.loaded loaded
  · exact hm.regs
  · exact hm.flags
  · exact hm.mem
  · have formed := ((h.sound f hm.table).line k line A hl hA).1
    have hlow : e ≤ depth := hm.low
    have hframe := formed.2.2.2
    exact ⟨e + A.frame,Nat.add_le_add hlow (Nat.le_of_lt hframe),hm.sp,hm.rsp_eq⟩

/-- Every occurrence, in every execution of every caller. `pre` and `post`
    are the earlier and later Asm states, so repeated visits to one
    address are different occurrences. -/
theorem Table.visits {u : Input} {T : List Fn} (h : Table u T) {depth : Nat} {st sts sf n}
    (hs : start u.program = some st) (path : Path (Genv.globalenv u.program) st sts sf)
    (exit : exitResult sf = some n) (hd : Enough u.program depth) {bias s}
    (caller : Caller u bias depth s) : ∃ b, ∀ choices pre rs m post, sts = pre ++ .State rs m :: post →
      ∃ x y t, Steps (Popped s) choices s (loaded bias (trace T pre)) x ∧
        (∃ l fn b' left i right pc frag, Visit u T bias (world b (s.regs rsp).toNat depth) rs m x
          l fn b' left i right pc frag) ∧
        Steps (Popped s) (fun i => choices (i + (trace T pre).length)) x
          (loaded bias (addresses T (.State rs m))) y ∧
        Run (Popped s) (fun i => choices (i + (trace T (pre ++ [.State rs m])).length)) y
          (loaded bias (trace T post)) t ∧ Returned n depth s t := by
  have limit : (depth : Int) ≤ outer := by
    rcases hd with hd | hd
    · exact Int.le_of_eq hd
    · exact hd.1
  obtain ⟨b,good,hm⟩ := h.begins caller limit hs
  refine ⟨b,?_⟩
  intro choices pre rs m post hsts
  subst hsts
  have deep : ∀ x ∈ pre ++ .State rs m :: post, (env T b bias depth s).Deep x := by
    intro x hx
    rcases hd with hd | hd
    · exact .inl hd
    · refine .inr (hd.2 x ⟨st,hs,?_⟩)
      obtain ⟨xs,ys,he⟩ := List.append_of_mem hx
      rw [he] at path
      exact path.split.1.star
  obtain ⟨p1,p2⟩ := path.split
  cases p2 with
  | cons one rest =>
  obtain ⟨x,hx,ax⟩ := p1.follow good h.lengths (.inl hm) (fun y hy => deep y (List.mem_append_left _ hy))
    (deep _ (List.mem_append_right _ (.head _))) choices
  have mx := ax.matched one
  obtain ⟨y,hy,ay⟩ := (Path.cons one .nil).follow good h.lengths (.inl mx)
    (fun z hz => deep z (List.mem_append_right _ (by
      rw [List.mem_singleton.mp hz]; exact .head _)))
    (by
      cases rest with
      | nil => exact exit_deep exit
      | cons => exact deep _ (List.mem_append_right _ (.tail _ (.head _))))
    (fun i => choices (i + (trace T pre).length))
  obtain ⟨t,ht,at'⟩ := rest.follow good h.lengths ay
    (fun z hz => deep z (List.mem_append_right _ (.tail _ hz))) (exit_deep exit)
    (fun i => choices (i + (trace T (pre ++ [.State rs m])).length))
  have hr := at'.returned exit
  rw [env_stop] at hx hy ht
  have single : trace T [.State rs m] = addresses T (.State rs m) := List.append_nil _
  refine ⟨x,y,t,hx,mx.visit h caller,?_,ht.finish hr.sp,hr⟩
  rw [← single]
  exact hy

/-- Every instruction occurrence of the machine trace belongs to exactly
    one of these visits. -/
theorem trace_occurrence {T : List Fn} {sts : List Asm.State} {xs ys : List Nat} {p : Nat}
    (h : trace T sts = xs ++ p :: ys) : ∃ pre st post before after,
      sts = pre ++ st :: post ∧ addresses T st = before ++ p :: after ∧
      xs = trace T pre ++ before ∧ ys = after ++ trace T post := by
  induction sts generalizing xs with
  | nil => simp [trace] at h
  | cons st sts ih =>
    change addresses T st ++ trace T sts = _ at h
    rcases List.append_eq_append_iff.mp h with ⟨zs,h1,h2⟩ | ⟨zs,h1,h2⟩
    · obtain ⟨pre,st',post,before,after,rfl,ha,rfl,hy⟩ := ih h2
      exact ⟨st :: pre,st',post,before,after,rfl,ha,by rw [h1]; simp [trace],hy⟩
    · cases zs with
      | nil =>
        obtain ⟨pre,st',post,before,after,rfl,ha,hb,hy⟩ := ih (xs := []) h2.symm
        refine ⟨st :: pre,st',post,before,after,rfl,ha,?_,hy⟩
        rw [List.append_nil] at h1
        rw [← h1]
        have : trace T (st :: pre) = addresses T st ++ trace T pre := rfl
        rw [this, List.append_assoc, ← hb, List.append_nil]
      | cons z zs =>
        have h2 : p :: ys = z :: (zs ++ trace T sts) := h2
        obtain ⟨rfl,h3⟩ := List.cons.inj h2
        exact ⟨[],st,sts,xs,zs,rfl,h1,rfl,h3⟩

end LCC.Binary.Calls
