/-
  A complete family requiring no assumption that the checker succeeds.
  This is also the seven-instruction fragment consumed by a byte-level
  proof of constant-return programs.
-/
import LCC.X86.AsmexpandProof

namespace LCC.AsmexpandProof

open Asm Ireg Asmgenproof

def sourceMain (n : Int32) : Asm.code :=
  [.Pallocframe 16 8 0, .Pmovl_ri RAX n, .Pfreeframe 16 8 0, .Pret]

def constantMain (n : Int32) : Asm.code :=
  prologue 16 0 ++ [.Pmovl_ri RAX n] ++ epilogue 16 ++ [.Pret]

private theorem layout16 : Layout 16 8 0 :=
  ⟨by decide, by decide, by decide, by decide, by decide⟩

private theorem no_exit {rs : regset} {m : Mem} {b : Block} {o : Ptrofs}
    (hp : rs .PC = .Vptr b o) : exitResult (.State rs m) = none := by
  simp only [exitResult]
  split <;> try rfl
  split <;> simp [result, hp, Vnullptr, Archi.ptr64]

/-- Stepping a straight-line prefix uses exactly as many units of fuel
    as there are instructions. -/
theorem Straight.run_prefix {p : Asm.program} {f : Asm.Function}
    {b : Block} {o : Ptrofs} {c rest : Asm.code}
    {rs rs' : regset} {m m' : Mem}
    (h : Straight (Genv.globalenv p) f c rs m rs' m')
    (hlen : list_length_z f.fn_code ≤ POfs.max_unsigned)
    (hp : rs .PC = .Vptr b o)
    (hf : Genv.find_funct_ptr (Genv.globalenv p) b = some (.Internal f))
    (ht : code_tail (POfs.unsigned o) f.fn_code (c ++ rest)) (k : Nat) :
    targetRun p (k + c.length) (.State rs m) = targetRun p k (.State rs' m') := by
  induction h generalizing o with
  | one he _ =>
    have he' := (fetch_step hp hf (find_instr_tail ht) he).2
    simp only [targetRun, List.length_cons, List.length_nil, run, no_exit hp, he']
  | cons he hn _ ih =>
    have he' := (fetch_step hp hf (find_instr_tail ht) he).2
    have hi := ih (o := POfs.add o POfs.one)
      (by simpa [hp, Val.offset_ptr] using hn) (code_tail_next_int hlen ht)
    simp only [targetRun, List.length_cons, ← Nat.add_assoc, run, no_exit hp, he']
    exact hi

private def entry : Ptrofs := POfs.repr (stackSize - 8)

/-- The start procedure itself supplies the return sentinel and the
    writable home for the saved link. -/
private theorem initial_stack {p : Asm.program} {m : Mem}
    (hm : Genv.init_mem p = some m) :
    ∃ b tm, start p = some (.State (entryRegs p (.Vptr b entry) .Vundef) tm) ∧
      Mem.loadv Mptr tm (.Vptr b entry) = some Vnullptr ∧
      b.succ = tm.nextblock ∧
      Mem.range_perm tm b (POfs.unsigned entry - adjustment 16)
        (POfs.unsigned entry) .Cur .Writable := by
  rcases ha : Mem.alloc m 0 stackSize with ⟨am, b⟩
  have hv : Mem.valid_access am Mptr b (POfs.unsigned entry) .Writable :=
    Mem.valid_access_implies _ _ _ _ _ _
      (Mem.valid_access_alloc_same _ _ _ _ _ ha _ _ (by decide) (by decide) (by decide))
      (.perm_F_any _)
  obtain ⟨tm, hs⟩ := valid_store_ptr Vnullptr (o := entry) (by decide) hv
  refine ⟨b, tm, ?_, load_ptr_store hs rfl, ?_, ?_⟩
  · unfold entry at hs
    simp [start, hm, ha, hs, entry]
  · rw [Mem.nextblock_store _ _ _ _ _ _ (Mem.storev_store _ _ _ _ _ _ hs),
      Mem.nextblock_alloc _ _ _ _ _ ha, Mem.alloc_result _ _ _ _ _ ha]
  · intro o ho
    have hlo : 0 ≤ POfs.unsigned entry - adjustment 16 := by decide
    have hhi : POfs.unsigned entry ≤ stackSize := by decide
    exact Mem.perm_store_1 _ _ _ _ _ _ (Mem.storev_store _ _ _ _ _ _ hs) _ _ _ _
      (Mem.perm_implies _ _ _ _ _ _ (Mem.perm_alloc_2 _ _ _ _ _ ha o .Cur (by omega))
        (.perm_F_any _))

private theorem entry_pc {p : Asm.program} {b : Block} (sp ra : Val)
    (hs : Genv.find_symbol (Genv.globalenv p) p.prog_main = some b) :
    entryRegs p sp ra .PC = .Vptr b POfs.zero := by
  change Genv.symbol_address _ _ _ = _
  simp [Genv.symbol_address, hs]

theorem constant_main_target {tp : Asm.program} {m : Mem} {b : Block} {f : Asm.Function}
    {n : Int32}
    (hinit : Genv.init_mem tp = some m)
    (hmain : Genv.find_symbol (Genv.globalenv tp) tp.prog_main = some b)
    (hfind : Genv.find_funct_ptr (Genv.globalenv tp) b = some (.Internal f))
    (hcode : f.fn_code = constantMain n) :
    ∃ st, start tp = some st ∧ targetRun tp 7 st = some n := by
  obtain ⟨tb, tm, ht, hs, hblock, hv⟩ := initial_stack hinit
  let rs := entryRegs tp (.Vptr tb entry) .Vundef
  have hp := entry_pc (.Vptr tb entry) .Vundef hmain
  have hal : POfs.unsigned entry % 16 = 8 := by decide
  have hroom : adjustment 16 ≤ POfs.unsigned entry := by decide
  obtain ⟨_, hvalid⟩ := link_access layout16 hal hroom hv
  obtain ⟨tm', hstore⟩ := valid_store_ptr (.Vptr tb (caller entry))
    (o := POfs.add (base entry 16) 0) (by decide) hvalid
  have hret : Mem.loadv Mptr tm' (.Vptr tb entry) = some Vnullptr := by
    have hother := Mem.load_store_other _ _ _ _ _ _ (Mem.storev_store _ _ _ _ _ _ hstore)
      Mptr tb (POfs.unsigned entry) (.inr (.inr (by decide)))
    simp only [Mem.loadv, hother]
    exact hs
  obtain ⟨r₁, he, hsp, _, _⟩ := enter_correct (Genv.globalenv tp) f
    (rs := rs) (by rfl) hstore
  let r₂ := nextinstr_nf (Pregmap.set (.IR RAX) (.Vint n) r₁)
  have hmov : Straight (Genv.globalenv tp) f [.Pmovl_ri RAX n] r₁ tm' r₂ tm' :=
    .one rfl rfl
  have hsp₂ : r₂ (.IR RSP) = .Vptr tb (base entry 16) := hsp
  obtain ⟨r₃, hx, hsp₃, hinv⟩ := leave_correct (Genv.globalenv tp) f tm' hsp₂
  have hax : r₃ (.IR RAX) = .Vint n := hinv _ rfl (by decide)
  have hlen : list_length_z f.fn_code ≤ POfs.max_unsigned := by
    rw [hcode]
    change (7 : Int) ≤ POfs.max_unsigned
    decide
  have htail : code_tail (POfs.unsigned POfs.zero) f.fn_code
      (prologue 16 0 ++ ([.Pmovl_ri RAX n] ++ (epilogue 16 ++ [.Pret]))) := by
    rw [hcode]
    exact .code_tail_0 _
  obtain ⟨o₁, hp₁, ht₁⟩ := (he.steps hlen hp hfind htail).2
  obtain ⟨o₂, hp₂, ht₂⟩ := (hmov.steps hlen hp₁ hfind ht₁).2
  obtain ⟨o₃, hp₃, ht₃⟩ := (hx.steps hlen hp₂ hfind ht₂).2
  have pop : exec (Genv.globalenv tp) f .Pret r₃ tm' =
      .Next (Pregmap.set .PC Vnullptr
        (Pregmap.set (.IR RSP) (.Vptr tb (caller entry)) r₃)) tm' :=
    pop_correct hsp₃ hret
  have hl := (fetch_step hp₃ hfind (find_instr_tail ht₃) pop).2
  refine ⟨_, ht, ?_⟩
  apply (he.run_prefix hlen hp hfind htail 3).trans
  apply (hmov.run_prefix hlen hp₁ hfind ht₁ 2).trans
  apply (hx.run_prefix hlen hp₂ hfind ht₂ 1).trans
  simp only [targetRun, run, no_exit hp₃, hl]
  have heq : caller entry = POfs.repr stackSize := by decide
  have htop : tb.succ = tm'.nextblock := by
    rw [Mem.nextblock_store _ _ _ _ _ _ (Mem.storev_store _ _ _ _ _ _ hstore), hblock]
  simp [exitResult, result, Pregmap.set, heq, hax, htop]

private theorem source_run_step {p : Asm.program} {f : Asm.Function} {b : Block}
    {o : Ptrofs} {i : Instruction} {rs rs' : regset} {m m' : Mem}
    (hp : rs .PC = .Vptr b o)
    (hf : Genv.find_funct_ptr (Genv.globalenv p) b = some (.Internal f))
    (hi : find_instr (POfs.unsigned o) f.fn_code = some i)
    (he : exec_instr (Genv.globalenv p) f i rs m = .Next rs' m') (k : Nat) :
    sourceRun p (k+1) (.State rs m) = sourceRun p k (.State rs' m') := by
  unfold sourceRun
  rw [run]
  simp only [tick, hp, hf, hi, sourceExec_internal he]
  simp [result, hp, Vnullptr, Archi.ptr64]

theorem constant_main_source {p : Asm.program} {m : Mem} {b : Block} {f : Asm.Function}
    {n : Int32}
    (hinit : Genv.init_mem p = some m)
    (hmain : Genv.find_symbol (Genv.globalenv p) p.prog_main = some b)
    (hfind : Genv.find_funct_ptr (Genv.globalenv p) b = some (.Internal f))
    (hcode : f.fn_code = sourceMain n) :
    ∃ st, sourceStart p = some st ∧ sourceRun p 7 st = some n := by
  let rs := entryRegs p Vnullptr Vnullptr
  have hp := entry_pc Vnullptr Vnullptr hmain
  obtain ⟨sb, r₁, m₁, he, hp₁, hsp, _, hrange, hlink, hret, _⟩ :=
    fresh_source_frame (Genv.globalenv p) f rs m layout16 rfl rfl
  have hpc₁ : r₁ .PC = .Vptr b 1 := by rw [hp₁, show rs .PC = _ from hp]; rfl
  let r₂ := nextinstr_nf (Pregmap.set (.IR RAX) (.Vint n) r₁)
  have hmov : exec_instr (Genv.globalenv p) f (.Pmovl_ri RAX n) r₁ m₁ =
      .Next r₂ m₁ := rfl
  have hpc₂ : r₂ .PC = .Vptr b 2 := by
    change Val.offset_ptr (r₁ .PC) POfs.one = _
    rw [hpc₁]
    rfl
  have hsp₂ : r₂ (.IR RSP) = .Vptr sb POfs.zero := hsp
  obtain ⟨m₂, hm⟩ := Mem.range_perm_free _ _ _ _ hrange
  let r₃ := nextinstr (Pregmap.set .RA Vnullptr (Pregmap.set (.IR RSP) Vnullptr r₂))
  have hfree : exec_instr (Genv.globalenv p) f (.Pfreeframe 16 8 0) r₂ m₁ =
      .Next r₃ m₂ := by
    simp only [exec_instr, hsp₂, show Val.offset_ptr (.Vptr sb POfs.zero) 8 =
      .Vptr sb 8 from rfl, show Val.offset_ptr (.Vptr sb POfs.zero) 0 =
      .Vptr sb 0 from rfl, hret, hlink, hm]
    rfl
  have hpc₃ : r₃ .PC = .Vptr b 3 := by
    change Val.offset_ptr (r₂ .PC) POfs.one = _
    rw [hpc₂]
    rfl
  let r₄ := Pregmap.set .PC Vnullptr r₃
  have hex : exec_instr (Genv.globalenv p) f .Pret r₃ m₂ = .Next r₄ m₂ := rfl
  refine ⟨.State rs m, by simp [sourceStart, hinit, rs], ?_⟩
  apply (source_run_step hp hfind (by rw [hcode]; rfl) he 6).trans
  apply (source_run_step hpc₁ hfind (by rw [hcode]; rfl) hmov 5).trans
  apply (source_run_step hpc₂ hfind (by rw [hcode]; rfl) hfree 4).trans
  apply (source_run_step hpc₃ hfind (by rw [hcode]; rfl) hex 3).trans
  have hr : result (.State r₄ m₂) = some n := by
    have hrax : r₄ (.IR RAX) = .Vint n := rfl
    have hpc : r₄ .PC = Vnullptr := rfl
    simp [result, hpc, hrax]
  unfold sourceRun
  rw [run, hr]

open Asmexpandaux

theorem constant_main_emitted [CompilerOptions] [InternStringOracle]
    (hd : debug () = false) (id : Ident) (n : Int32) :
    Asmexpand.expand_fundef {} id (.Internal ⟨signature_main, sourceMain n⟩) =
      .ok (.Internal ⟨signature_main, constantMain n⟩) := by
  simp only [Asmexpand.expand_fundef, Asmexpand.expand_function, Asmexpandaux.expand,
    hd, Bool.false_eq_true, if_false]
  rfl

/-- All int constants, all global environments containing this main.
    The only compiler-mode condition is that debug insertion is off. -/
theorem constant_main_check [CompilerOptions] [InternStringOracle]
    {p tp : Asm.program} {m : Mem} {b : Block} {n : Int32}
    (hd : debug () = false) (he : Asmexpand.expand_program {} p = .ok tp)
    (hinit : Genv.init_mem p = some m)
    (hmain : Genv.find_symbol (Genv.globalenv p) p.prog_main = some b)
    (hfind : Genv.find_funct_ptr (Genv.globalenv p) b =
      some (.Internal ⟨signature_main, sourceMain n⟩)) :
    check 7 p tp = true := by
  obtain ⟨_, tfd, hf, ⟨id, heq⟩, _⟩ := Genv.find_funct_ptr_match
    (FunMatch {}) Eq p (expand_program_match he) hfind
  rw [constant_main_emitted hd id n] at heq
  cases heq
  have htmain : Genv.find_symbol (Genv.globalenv tp) tp.prog_main = some b := by
    rw [match_program_main (expand_program_match he)]
    exact ((symbols_preserved he).1 _).trans hmain
  obtain ⟨t, ht, htr⟩ := constant_main_target (n := n)
    (init_mem_preserved he hinit) htmain hf rfl
  obtain ⟨s, hs, hsr⟩ := constant_main_source (n := n) hinit hmain hfind rfl
  simp [check, hs, ht, htr, hsr]

theorem constant_main_correct [ExternalCalls] [CompilerOptions] [InternStringOracle]
    {p tp : Asm.program} {m : Mem} {b : Block} {n : Int32}
    (hd : debug () = false) (he : Asmexpand.expand_program {} p = .ok tp)
    (hinit : Genv.init_mem p = some m)
    (hmain : Genv.find_symbol (Genv.globalenv p) p.prog_main = some b)
    (hfind : Genv.find_funct_ptr (Genv.globalenv p) b =
      some (.Internal ⟨signature_main, sourceMain n⟩)) :
    Smallstep.BackwardSimulation (Asm.semantics p) (semantics tp) :=
  expand_program_correct he (constant_main_check hd he hinit hmain hfind)

end LCC.AsmexpandProof
