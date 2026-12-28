/- Correspondence at every occurrence of an instruction. A position in the
   expanded execution determines a prefix of the machine execution, the
   line of the certificate and the machine state before it. All registers,
   the whole stack memory and all variables correspond there. The machine
   instructions executed next are those of that occurrence. For a pair of
   files, the line is also a site in both of them. -/
import LCC.X86.Binary.Calls.Check

namespace LCC.Binary.Calls

open Asm AsmexpandProof Elf

/-- One visited line: the Asm state `rs, m` and the machine state `x`. -/
structure Visit (p : Asm.program) (T : List Fn) (bias : Nat) (w : World) (rs : regset) (m : LCC.Mem)
    (x : State) (f : Fn) (k : Nat) (l : Line) (fn : Asm.Function) : Prop where
  member : f ∈ T
  line : f.lines[k]? = some l
  /-- Both program counters are at the same instruction of the function. -/
  asmPC : rs .PC = .Vptr f.block (BitVec.ofNat 64 k)
  rip : x.rip = BitVec.ofNat 64 (bias + f.addr + l.pc)
  func : Genv.find_funct_ptr (Genv.globalenv p) f.block = some (.Internal fn)
  code : fn.fn_code = f.code
  fetched : find_instr (POfs.unsigned (BitVec.ofNat 64 k)) fn.fn_code = some l.instr
  /-- The function is still in the current machine memory. -/
  bytes : Machine.Holds x.mem (bias + f.addr) f.body
  /-- Integers agree, and pointers into the stack and to variables are their
      addresses. -/
  regs : RegRel w rs x.regs
  /-- Known where the instruction reads them. Asm keeps the flags in some
      instructions which change them on the machine. -/
  flags : consults l.instr = true → FlagRel rs x.flags
  floats : FloatRel w rs x.xmm
  /-- All bytes in the stack region and all of the variables. -/
  mem : MemRel w m x.mem
  sp : ∃ j : Nat, j ≤ w.depth + 2147483648 ∧ rs (.IR .RSP) = .Vptr w.stk (ofs j) ∧
    x.regs rsp = BitVec.ofInt 64 (w.top - (j : Int))

private theorem none_some {α : Type} {x : Option α} {y : α} (h : x = none) (h' : x = some y) : False := by
  rw [h] at h'
  exact nomatch h'

/-- No line reads flags about which nothing is known. -/
theorem Certified.aware {T V f k A pc guard emits i} (h : Certified T V f k A pc guard emits i)
    (hi : consults i = true) : A.stale = false := by
  refine Bool.eq_false_iff.mpr fun hA => ?_
  have none₁ : access i = none := by cases i <;> first | rfl | (cases hi; done)
  have none₂ : accessV i = none := by cases i <;> first | rfl | (cases hi; done)
  have none₃ : pooled i = none := by cases i <;> first | rfl | (cases hi; done)
  have none₄ : strings i = none := by cases i <;> first | rfl | (cases hi; done)
  cases h <;> first
    | (rename_i blind _ _; rw [blind hA] at hi; cases hi; done)
    | (rename_i blind _; rw [blind hA] at hi; cases hi; done)
    | (rename_i known _ _; rw [hA] at known; cases known; done)
    | (cases hi; done)
    | exact none_some none₁ (by assumption)
    | exact none_some none₂ (by assumption)
    | exact none_some none₃ (by assumption)
    | exact none_some none₄ (by assumption)

theorem Paired.blind {T V f k A pc guard emits i i'} (h : Paired T V f k A pc guard emits i i') : consults i = false := by
  cases h with
  | mk form => cases i <;> first | rfl | exact nomatch form

theorem Match.visit {p : Asm.program} {T V} (h : Linked p T V) {b bias depth s}
    (entry : Entry p T V bias depth s)
    {rs m x} (hm : Match (env T V b bias depth s) (.State rs m) x) :
    ∃ f k l fn, Visit p T bias (world T V b bias (s.regs rsp).toNat depth) rs m x f k l fn := by
  obtain ⟨f,k,l,A,e,cs,hl,hA,hm,_⟩ := hm
  have hf : f ∈ T := hm.table
  obtain ⟨fn,_,hfn,hc⟩ := h.function f hf
  have hk := (List.getElem?_eq_some_iff.mp hl).1
  have := h.lengths f hf
  have hu : POfs.unsigned (BitVec.ofNat 64 k) = k := by
    change ((BitVec.ofNat 64 k).toNat : Int) = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine ⟨f,k,l,fn,hf,hl,hm.pc,?_,hfn,hc,?_,?_,hm.regs,?_,hm.floats,hm.mem,?_⟩
  · rw [hm.rip]
    exact BitVec.ofInt_natCast 64 (bias + f.addr + l.pc)
  · rw [hu, find_instr_get, hc, Fn.code, List.getElem?_map, hl]
    rfl
  · have old := entry.code f hf _ f.main_text
    unfold Machine.Holds at old ⊢
    refine Eq.trans ?_ old
    apply List.map_congr_left
    intro i hi
    have := List.mem_range.mp hi
    have := entry.apart f hf _ f.main_text
    dsimp only at this
    have := entry.room
    refine hm.outside _ ?_ fun b' a n hp => ?_
    · change _ < (s.regs rsp).toNat - depth ∨ (s.regs rsp).toNat ≤ _
      omega
    · obtain ⟨v,hv,_,rfl,rfl⟩ := placed_inv hp
      have := h.constant f hf _ f.main_text v hv
      dsimp only at this
      omega
  · refine fun hi => hm.flags ?_
    obtain ⟨_,one,two⟩ := (h.sound f hf).line k l A hl hA
    cases hk : l.mark with
    | false => exact (one hk).aware hi
    | true =>
      obtain ⟨_,_,cert⟩ := two hk
      exact absurd (cert.blind.symm.trans hi) (by decide)
  · have formed := ((h.sound f hf).line k l A hl hA).1
    have hlow : e ≤ depth := hm.low
    exact ⟨e + A.frame,Nat.add_le_add hlow (Nat.le_of_lt formed.2.2.2.1),hm.sp,hm.rsp_eq⟩

/-- Every occurrence, in every execution of every caller. `pre` and `post`
    are the earlier and later Asm states, so repeated visits to one
    address are different occurrences. -/
theorem Linked.visits {p : Asm.program} {T V} (h : Linked p T V) {depth : Nat} {st sts sf n}
    (hs : start p = some st) (path : Path (Genv.globalenv p) st sts sf)
    (exit : exitResult sf = some n) (hd : Enough p depth) (safe : Safe p T V) {bias s}
    (entry : Entry p T V bias depth s) : ∃ b, ∀ choices pre rs m post, sts = pre ++ .State rs m :: post →
      ∃ x y t, Steps (Popped s) choices s (loaded bias (trace T pre)) x ∧
        (∃ f k l fn, Visit p T bias (world T V b bias (s.regs rsp).toNat depth) rs m x f k l fn) ∧
        Steps (Popped s) (fun i => choices (i + (trace T pre).length)) x
          (loaded bias (addresses T (.State rs m))) y ∧
        Run (Popped s) (fun i => choices (i + (trace T (pre ++ [.State rs m])).length)) y
          (loaded bias (trace T post)) t ∧ Returned (Variable V bias) n depth s t := by
  obtain ⟨b,good,hm⟩ := h.begins entry hd.limit hs (full := false) nofun
  obtain ⟨_,exit⟩ := exitResult_at exit
  refine ⟨b,?_⟩
  intro choices pre rs m post hsts
  subst hsts
  have deep : ∀ x ∈ pre ++ .State rs m :: post, (env T V b bias depth s).Deep x := hd.deep hs path
  have guard := safe.path hs path
  obtain ⟨p1,p2⟩ := path.split
  cases p2 with
  | cons one rest =>
  obtain ⟨x,hx,ax⟩ := p1.follow good h.lengths (.inl hm) (fun y hy => deep y (List.mem_append_left _ hy))
    (deep _ (List.mem_append_right _ (.head _))) (fun y hy => guard y (List.mem_append_left _ hy)) choices
  have mx := ax.matched good one
  obtain ⟨y,hy,ay⟩ := (Path.cons one .nil).follow good h.lengths (.inl mx)
    (fun z hz => deep z (List.mem_append_right _ (by
      rw [List.mem_singleton.mp hz]; exact .head _)))
    (by
      cases rest with
      | nil => exact exit_deep exit
      | cons => exact deep _ (List.mem_append_right _ (.tail _ (.head _))))
    (fun z hz => guard z (List.mem_append_right _ (by
      rw [List.mem_singleton.mp hz]; exact .head _)))
    (fun i => choices (i + (trace T pre).length))
  obtain ⟨t,ht,at'⟩ := rest.follow good h.lengths ay
    (fun z hz => deep z (List.mem_append_right _ (.tail _ hz))) (exit_deep exit)
    (fun z hz => guard z (List.mem_append_right _ (.tail _ hz)))
    (fun i => choices (i + (trace T (pre ++ [.State rs m])).length))
  have hr := at'.returned exit
  rw [env_stop] at hx hy ht
  have single : trace T [.State rs m] = addresses T (.State rs m) := List.append_nil _
  refine ⟨x,y,t,hx,mx.visit h entry,?_,ht.finish hr.sp,hr⟩
  rw [← single]
  exact hy

/-! ## Files -/

/-- A line of the certificate is an instruction of the Asm function together
    with its encoding and relocations in the object and in the image. -/
theorem Table.site {u : Input} {T V} (h : Table u T V) {f : Fn} (hf : f ∈ T) {k l}
    (hl : f.lines[k]? = some l) : ∃ s fn left right frag, Located u f.id s ∧ f.addr = s.exe.addr ∧
      f.body = s.exe.bytes u.exe ∧ Genv.find_funct_ptr (Genv.globalenv u.program) f.block = some (.Internal fn) ∧
      fn.fn_code = left ++ l.instr :: right ∧ left.length = k ∧ Site u s left l.instr l.pc frag := by
  obtain ⟨s,fn,d⟩ := h.described f hf
  have hp : (f.lines.map Line.pc)[k]? = some l.pc := by rw [List.getElem?_map, hl]; rfl
  obtain ⟨left,i,right,frag,hc,hlen,site⟩ := d.layout.site hp
  have hi : fn.fn_code[k]? = some l.instr := by
    rw [d.lines, Fn.code, List.getElem?_map, hl]
    rfl
  rw [hc, ← hlen, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hi
  cases hi
  exact ⟨s,fn,left,right,frag,d.located,d.addr,d.bytes,d.code,hc,hlen,site⟩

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
