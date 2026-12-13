/-
  Program correspondence, entry, frame allocation and direct-offset return.
  The proofs use the same concrete memory as Mach's internal entry and return.
-/
import LCC.AArch64.AsmExecution
import LCC.AArch64.Asmgen

namespace LCC.AArch64.Asmgen
open Asm Smallstep

def match_prog (syms : Symbols) (p : Mach.program) (tp : Asm.Program) : Prop :=
  match_program (fun _ f tf => transf_fundef syms f = .ok tf) Eq p tp

theorem transf_program_match {syms : Symbols} {p : Mach.program} {tp : Asm.Program}
    (h : transf_program syms p = .ok tp) : match_prog syms p tp :=
  match_transform_partial_program (transf_fundef syms) p tp h

section Preservation

variable {syms : Symbols} {p : Mach.program} {tp : Asm.Program} (tr : match_prog syms p tp)
include tr

theorem symbols_preserved (id : Ident) :
    LCC.Genv.find_symbol (LCC.Genv.globalenv tp) id =
      LCC.Genv.find_symbol (LCC.Genv.globalenv p) id :=
  LCC.Genv.find_symbol_transf_partial (transf_fundef syms) tr id

theorem senv_preserved :
    Senv.equiv (LCC.Genv.to_senv (LCC.Genv.globalenv p))
      (LCC.Genv.to_senv (LCC.Genv.globalenv tp)) :=
  LCC.Genv.senv_transf_partial (transf_fundef syms) tr

theorem functions_translated {b : Block} {f : Mach.fundef}
    (h : LCC.Genv.find_funct_ptr (LCC.Genv.globalenv p) b = some f) :
    ∃ tf, LCC.Genv.find_funct_ptr (LCC.Genv.globalenv tp) b = some tf ∧
      transf_fundef syms f = .ok tf :=
  LCC.Genv.find_funct_ptr_transf_partial (transf_fundef syms) tr h

theorem match_initial {m : Mem} {b : Block}
    (hm : LCC.Genv.init_mem p = some m)
    (hmain : LCC.Genv.find_symbol (LCC.Genv.globalenv p) p.prog_main = some b) :
    ∃ rs, InitialState tp (.State rs m) ∧ rs .PC = .Vptr b POfs.zero ∧
      rs .SP = Vnullptr ∧ rs (.IR .X30) = Vnullptr := by
  have ht := LCC.Genv.init_mem_transf_partial (transf_fundef syms) tr hm
  refine ⟨_, .initial_state_intro m ht, ?_, rfl, rfl⟩
  change LCC.Genv.symbol_address (LCC.Genv.globalenv tp) tp.prog_main POfs.zero = _
  rw [match_program_main tr, LCC.Genv.symbol_address, symbols_preserved tr, hmain]

theorem function_entry {b : Block} {f : Mach.Function} {rs : Regset}
    (hfun : LCC.Genv.find_funct_ptr (LCC.Genv.globalenv p) b = some (.Internal f))
    (hpc : rs .PC = .Vptr b POfs.zero) :
    ∃ c, transl_code syms f f.fn_code true = .ok c ∧
      Located (LCC.Genv.globalenv tp) rs
        (.Pallocframe f.fn_stacksize f.fn_link_ofs f.fn_retaddr_ofs ::
          .Pcfi_rel_offset (POfs.to_int f.fn_retaddr_ofs) :: c) := by
  obtain ⟨tf, hf, htf⟩ := functions_translated tr hfun
  cases ht : transf_function syms f with
  | error msg =>
    simp only [transf_fundef, transf_partial_fundef, ht, Res.bind_def, Res.bind] at htf
    contradiction
  | ok tf' =>
    simp only [transf_fundef, transf_partial_fundef, ht, Res.bind_def, Res.bind] at htf
    cases htf
    obtain ⟨c, hc, _, hcode, hlen⟩ := transf_function_inv ht
    exact ⟨c, hc, b, tf', [], hf, hlen, hcode, hpc⟩

end Preservation

theorem exec_alloc (rel : Relocation) (ge : Asm.Genv) (f : Asm.Function)
    (sz : Int) (link ra : Ptrofs) (rs : Regset) (m : Mem) :
    exec_instr rel ge f (.Pallocframe sz link ra) rs m = allocframe rs m sz link ra := rfl

private theorem frame_save_ra_some (rs : Regset) (sp : Val) (ra : Ptrofs) (m : Mem) :
    frame_save_ra rs sp ra (some m) =
      frame_result rs sp (Mem.storev .Mint64 m (Val.offset_ptr sp ra) (rs (.IR .X30))) := rfl

private theorem frame_save_sp_pair (rs : Regset) (link ra : Ptrofs) (m : Mem) (b : Block) :
    frame_save_sp rs link ra (m, b) = frame_save_ra rs (.Vptr b POfs.zero) ra
      (Mem.storev .Mint64 m (Val.offset_ptr (.Vptr b POfs.zero) link) (rs .SP)) := rfl

private theorem allocframe_success {rs : Regset} {m m₁ m₂ m₃ : Mem} {b : Block}
    {sz : Int} {link ra : Ptrofs} (alloc : Mem.alloc m 0 sz = (m₁, b))
    (saveSP : Mem.storev .Mint64 m₁ (Val.offset_ptr (.Vptr b POfs.zero) link) (rs .SP) = some m₂)
    (saveRA : Mem.storev .Mint64 m₂ (Val.offset_ptr (.Vptr b POfs.zero) ra) (rs (.IR .X30)) = some m₃) :
    allocframe rs m sz link ra = .Next
      (write (set (set rs (.IR .X15) (rs .SP)) .SP (.Vptr b POfs.zero)) (.IR .X16) .Vundef) m₃ := by
  rw [allocframe, alloc, frame_save_sp_pair, saveSP, frame_save_ra_some, saveRA]
  rfl

theorem prologue_steps [ExternalCalls] (abi : Archi.AbiKind) (rel : Relocation)
    {ge : Asm.Genv} {rs : Regset} {m m₁ m₂ m₃ : Mem} {b : Block}
    {sz : Int} {link ra : Ptrofs} {k : Code}
    (loc : Located ge rs (.Pallocframe sz link ra :: .Pcfi_rel_offset (POfs.to_int ra) :: k))
    (alloc : Mem.alloc m 0 sz = (m₁, b))
    (saveSP : Mach.store_stack m₁ (.Vptr b POfs.zero) Tptr link (rs .SP) = some m₂)
    (saveRA : Mach.store_stack m₂ (.Vptr b POfs.zero) Tptr ra (rs (.IR .X30)) = some m₃) :
    ∃ rs', Plus (Step abi rel) ge (.State rs m) E0 (.State rs' m₃) ∧ Located ge rs' k ∧
      rs' .SP = .Vptr b POfs.zero ∧ rs' (.IR .X15) = rs .SP ∧ SameBlock rs rs' ∧
      ∀ r : Mreg, r ≠ .R15 → rs' (preg_of r) = rs (preg_of r) := by
  let rs₁ := write (set (set rs (.IR .X15) (rs .SP)) .SP (.Vptr b POfs.zero)) (.IR .X16) .Vundef
  have hs : Step abi rel ge (.State rs m) E0 (.State rs₁ m₃) := by
    apply loc.step abi
    intro f
    rw [exec_alloc]
    exact allocframe_success alloc saveSP saveRA
  have loc₁ := loc.next (rs' := rs₁) rfl
  have hs' : Step abi rel ge (.State rs₁ m₃) E0 (.State (nextinstr rs₁) m₃) :=
    loc₁.step abi (fun _ => rfl)
  refine ⟨nextinstr rs₁, plus_two _ hs hs' rfl, loc₁.next rfl, rfl, rfl, ?_, ?_⟩
  · intro fb h
    exact same_block_next (rs := rs₁) rfl fb (same_block_next (rs := rs) rfl fb h)
  intro r h
  have h₁ := preg_not_reserved r
  have h₂ : preg_of r ≠ .IR .X15 := fun e => h (preg_of_injective (a₂ := .R15) e)
  simp [rs₁, write, nextinstr, Asm.set, h₁.1, h₁.2.2.2.1, h₁.2.2.2.2, h₂]

theorem restore_addr_steps [ExternalCalls] (abi : Archi.AbiKind) (rel : Relocation)
    {ge : Asm.Genv} {rs : Regset} {m m' : Mem} {b : Block} {ofs : Ptrofs}
    {sz : Int} {link ra : Ptrofs} {k : Code} {sp pc : Val}
    {addr : Asm.Addressing}
    (loc : Located ge rs (.Pldrx .X30 addr ::
      .Pfreeframe sz link :: k))
    (hsp : rs .SP = .Vptr b ofs)
    (addr_eq : Asm.eval_addressing rel ge addr rs = Val.offset_ptr (.Vptr b ofs) ra)
    (loadSP : Mach.load_stack m (.Vptr b ofs) Tptr link = some sp)
    (loadRA : Mach.load_stack m (.Vptr b ofs) Tptr ra = some pc)
    (free : Mem.free m b 0 sz = some m') :
    ∃ rs', Plus (Step abi rel) ge (.State rs m) E0 (.State rs' m') ∧
      Located ge rs' k ∧ rs' (.IR .X30) = pc ∧ rs' .SP = sp ∧ ∀ r : Mreg, rs' (preg_of r) = rs (preg_of r) := by
  let rs₁ := write rs (.IR .X30) pc
  let rs₂ := write (set rs₁ .SP sp) (.IR .X16) .Vundef
  have hs : Step abi rel ge (.State rs m) E0 (.State rs₁ m) := by
    apply loc.step abi
    intro f
    change exec_load rel ge .Mint64 (fun v => v) addr (.IR .X30) rs m = _
    change Mem.loadv .Mint64 m (Val.offset_ptr (.Vptr b ofs) ra) = _ at loadRA
    rw [exec_load, addr_eq, loadRA]
  have loc₁ := loc.next (rs' := rs₁) rfl
  have hs' : Step abi rel ge (.State rs₁ m) E0 (.State rs₂ m') := by
    apply loc₁.step abi
    intro f
    change freeframe rs₁ m sz link = _
    change Mem.loadv .Mint64 m (Val.offset_ptr (.Vptr b ofs) link) = _ at loadSP
    rw [freeframe, show rs₁ .SP = .Vptr b ofs from hsp, loadSP]
    simp only [free]
    rfl
  refine ⟨_, plus_two _ hs hs' rfl, loc₁.next (rs' := rs₂) rfl, rfl, rfl, ?_⟩
  intro r
  have h := preg_not_reserved r
  simp [rs₂, rs₁, write, nextinstr, Asm.set, h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2]

private theorem finish_return [ExternalCalls] {abi : Archi.AbiKind} {rel : Relocation}
    {ge : Asm.Genv} {rs t : Regset} {m m' : Mem} {k : Code} {sp pc : Val}
    (run : Plus (Step abi rel) ge (.State rs m) E0 (.State t m'))
    (next : Located ge t (.Pret .X30 :: k)) (lr : t (.IR .X30) = pc) (tsp : t .SP = sp)
    (saved : ∀ r, t (preg_of r) = rs (preg_of r)) :
    ∃ rs', Plus (Step abi rel) ge (.State rs m) E0 (.State rs' m') ∧
      rs' .PC = pc ∧ rs' .SP = sp ∧ ∀ r : Mreg, rs' (preg_of r) = rs (preg_of r) := by
  have step : Step abi rel ge (.State t m') E0 (.State (Asm.set t .PC pc) m') := by
    apply next.step abi
    intro tf
    change Outcome.Next (Asm.set t .PC (t (.IR .X30))) m' = _
    rw [lr]
  refine ⟨_, plus_star_trans _ run (star_one _ step) rfl, rfl, tsp, ?_⟩
  intro r
  simpa [Asm.set, (preg_not_reserved r).2.2.2.2] using saved r

theorem return_addr_steps [ExternalCalls] (abi : Archi.AbiKind) (rel : Relocation)
    {ge : Asm.Genv} {rs : Regset} {m m' : Mem} {b : Block} {ofs : Ptrofs}
    {sz : Int} {link ra : Ptrofs} {k : Code} {sp pc : Val}
    {addr : Asm.Addressing}
    (loc : Located ge rs (.Pldrx .X30 addr ::
      .Pfreeframe sz link :: .Pret .X30 :: k))
    (hsp : rs .SP = .Vptr b ofs)
    (addr_eq : Asm.eval_addressing rel ge addr rs = Val.offset_ptr (.Vptr b ofs) ra)
    (loadSP : Mach.load_stack m (.Vptr b ofs) Tptr link = some sp)
    (loadRA : Mach.load_stack m (.Vptr b ofs) Tptr ra = some pc)
    (free : Mem.free m b 0 sz = some m') :
    ∃ rs', Plus (Step abi rel) ge (.State rs m) E0 (.State rs' m') ∧
      rs' .PC = pc ∧ rs' .SP = sp ∧ ∀ r : Mreg, rs' (preg_of r) = rs (preg_of r) := by
  obtain ⟨t, run, next, lr, tsp, saved⟩ := restore_addr_steps abi rel loc hsp addr_eq loadSP loadRA free
  exact finish_return run next lr tsp saved

/-- Return where the return-address slot can be accessed without first
    materializing its offset into a scratch register. -/
theorem direct_return_steps [ExternalCalls] (abi : Archi.AbiKind) (rel : Relocation)
    {ge : Asm.Genv} {rs : Regset} {m m' : Mem} {b : Block} {ofs : Ptrofs}
    {sz : Int} {link ra : Ptrofs} {k : Code} {sp pc : Val}
    (loc : Located ge rs (.Pldrx .X30 (.ADimm .XSP ra) ::
      .Pfreeframe sz link :: .Pret .X30 :: k))
    (hsp : rs .SP = .Vptr b ofs)
    (loadSP : Mach.load_stack m (.Vptr b ofs) Tptr link = some sp)
    (loadRA : Mach.load_stack m (.Vptr b ofs) Tptr ra = some pc)
    (free : Mem.free m b 0 sz = some m') :
    ∃ rs', Plus (Step abi rel) ge (.State rs m) E0 (.State rs' m') ∧
      rs' .PC = pc ∧ rs' .SP = sp ∧ ∀ r : Mreg, rs' (preg_of r) = rs (preg_of r) := by
  refine return_addr_steps abi rel loc hsp ?_ loadSP loadRA free
  change Val.addl (rs .SP) (.Vlong ra) = _
  rw [hsp]
  simp only [Val.addl, LCC.Archi.ptr64, POfs.of_int64_eq, Val.offset_ptr, if_true]

/-- Execute the actual epilogue, including large offsets materialized in X16. -/
theorem restore_steps [ExternalCalls] (abi : Archi.AbiKind) (rel : Relocation)
    {ge : Asm.Genv} {rs : Regset} {m m' : Mem} {b : Block} {ofs : Ptrofs}
    {f : Mach.Function} {k : Code} {sp pc : Val}
    (loc : Located ge rs (make_epilogue f k))
    (hsp : rs .SP = .Vptr b ofs)
    (loadSP : Mach.load_stack m (.Vptr b ofs) Tptr f.fn_link_ofs = some sp)
    (loadRA : Mach.load_stack m (.Vptr b ofs) Tptr f.fn_retaddr_ofs = some pc)
    (free : Mem.free m b 0 f.fn_stacksize = some m') :
    ∃ rs', Plus (Step abi rel) ge (.State rs m) E0 (.State rs' m') ∧
      Located ge rs' k ∧ rs' (.IR .X30) = pc ∧ rs' .SP = sp ∧ ∀ r : Mreg, rs' (preg_of r) = rs (preg_of r) := by
  simp only [make_epilogue, loadptr, indexed_memory_access, POfs.to_int64_eq] at loc
  split at loc
  · refine restore_addr_steps abi rel loc hsp ?_ loadSP loadRA free
    change Val.addl (rs .SP) (.Vlong f.fn_retaddr_ofs) = _
    rw [hsp]
    simp only [Val.addl, LCC.Archi.ptr64, POfs.of_int64_eq, Val.offset_ptr, if_true]
  · obtain ⟨t, steps, next, _, eff⟩ := loadimm64_steps abi rel m loc
    have tsp := (eff.preserved .SP (by decide) (by decide)).trans hsp
    have addr : Asm.eval_addressing rel ge (.ADreg .XSP .X16) t =
        Val.offset_ptr (.Vptr b ofs) f.fn_retaddr_ofs := by
      change Val.addl (t .SP) (t (.IR .X16)) = _
      rw [tsp, eff.result]
      simp only [Val.addl, LCC.Archi.ptr64, POfs.of_int64_eq, Val.offset_ptr, if_true]
    obtain ⟨u, leave, atK, pc', sp', saved⟩ :=
      restore_addr_steps abi rel next tsp addr loadSP loadRA free
    exact ⟨u, plus_star_trans _ steps (plus_star _ leave) rfl, atK, pc', sp',
      fun r => (saved r).trans (eff.preserved _ (preg_not_reserved r).2.2.2.2
        (preg_not_reserved r).1)⟩

theorem epilogue_steps [ExternalCalls] (abi : Archi.AbiKind) (rel : Relocation)
    {ge : Asm.Genv} {rs : Regset} {m m' : Mem} {b : Block} {ofs : Ptrofs}
    {f : Mach.Function} {k : Code} {sp pc : Val}
    (loc : Located ge rs (make_epilogue f (.Pret .X30 :: k)))
    (hsp : rs .SP = .Vptr b ofs)
    (loadSP : Mach.load_stack m (.Vptr b ofs) Tptr f.fn_link_ofs = some sp)
    (loadRA : Mach.load_stack m (.Vptr b ofs) Tptr f.fn_retaddr_ofs = some pc)
    (free : Mem.free m b 0 f.fn_stacksize = some m') :
    ∃ rs', Plus (Step abi rel) ge (.State rs m) E0 (.State rs' m') ∧
      rs' .PC = pc ∧ rs' .SP = sp ∧ ∀ r : Mreg, rs' (preg_of r) = rs (preg_of r) := by
  obtain ⟨t, run, next, lr, tsp, saved⟩ := restore_steps abi rel loc hsp loadSP loadRA free
  exact finish_return run next lr tsp saved

end LCC.AArch64.Asmgen
