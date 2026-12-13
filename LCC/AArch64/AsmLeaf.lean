/-
  Whole-program behavior for a straight-line integer main. Other functions
  and global variables are unrestricted apart from successful translation
  and memory initialization.
-/
import LCC.AArch64.AsmFrames
import LCC.AArch64.AsmStraight
import LCC.Common.Behaviors

namespace LCC.AArch64.Asmgen
open Asm Smallstep

/-- A frame with the link and return address in its first two words.
    Both are null on entry to main. -/
structure MainFrame (m : Mem) (sz : Int) where
  b : Block
  m₁ : Mem
  m₂ : Mem
  m₃ : Mem
  out : Mem
  alloc : Mem.alloc m 0 sz = (m₁, b)
  saveSP : Mach.store_stack m₁ (.Vptr b POfs.zero) Tptr 0 Vnullptr = some m₂
  saveRA : Mach.store_stack m₂ (.Vptr b POfs.zero) Tptr 8 Vnullptr = some m₃
  loadSP : Mach.load_stack m₃ (.Vptr b POfs.zero) Tptr 0 = some Vnullptr
  loadRA : Mach.load_stack m₃ (.Vptr b POfs.zero) Tptr 8 = some Vnullptr
  free : Mem.free m₃ b 0 sz = some out

private theorem stack_store {b : Block} {m : Mem} {ofs : Ptrofs} {i : Int}
    (h : POfs.unsigned (POfs.add POfs.zero ofs) = i)
    (hi : i + size_chunk .Mint64 ≤ I64.modulus) :
    Mach.store_stack m (.Vptr b POfs.zero) Tptr ofs Vnullptr =
      Mem.store .Mint64 m b i Vnullptr := by
  simp only [Mach.store_stack, show chunk_of_type Tptr = .Mint64 from rfl, Val.offset_ptr,
    Mem.storev, h, if_pos hi]

private theorem stack_load {b : Block} {m : Mem} {ofs : Ptrofs} {i : Int}
    (h : POfs.unsigned (POfs.add POfs.zero ofs) = i)
    (hi : i + size_chunk .Mint64 ≤ I64.modulus) :
    Mach.load_stack m (.Vptr b POfs.zero) Tptr ofs = Mem.load .Mint64 m b i := by
  simp only [Mach.load_stack, show chunk_of_type Tptr = .Mint64 from rfl, Val.offset_ptr,
    Mem.loadv, h, if_pos hi]

/-- Prove all memory operations, including disjointness of the saves and
    the continued availability of Freeable permission, from the size. -/
theorem main_frame_exists (m : Mem) {sz : Int} (hsize : 16 ≤ sz) : Nonempty (MainFrame m sz) := by
  obtain ⟨m₁, b, ha⟩ : ∃ m₁ b, Mem.alloc m 0 sz = (m₁, b) :=
    ⟨(Mem.alloc m 0 sz).1, (Mem.alloc m 0 sz).2, rfl⟩
  have validSP := Mem.valid_access_alloc_same m 0 sz m₁ b ha .Mint64 0
    (by decide) (by change (0 : Int) + 8 ≤ sz; omega) (by decide)
  have validRA := Mem.valid_access_alloc_same m 0 sz m₁ b ha .Mint64 8
    (by decide) hsize (by decide)
  obtain ⟨m₂, hs⟩ := Mem.valid_access_store m₁ .Mint64 b 0 Vnullptr
    (Mem.valid_access_freeable_any _ _ _ _ _ validSP)
  obtain ⟨m₃, hr⟩ := Mem.valid_access_store m₂ .Mint64 b 8 Vnullptr
    (Mem.store_valid_access_1 _ _ _ _ _ _ hs _ _ _ _
      (Mem.valid_access_freeable_any _ _ _ _ _ validRA))
  have hl : Mem.load .Mint64 m₃ b 0 = some Vnullptr := by
    rw [Mem.load_store_other _ _ _ _ _ _ hr .Mint64 b 0 (.inr (.inl (by decide)))]
    exact Mem.load_store_same _ _ _ _ _ _ hs
  have ht : Mem.load .Mint64 m₃ b 8 = some Vnullptr := Mem.load_store_same _ _ _ _ _ _ hr
  obtain ⟨out, hf⟩ := Mem.range_perm_free m₃ b 0 sz (fun i hi =>
    Mem.perm_store_1 _ _ _ _ _ _ hr _ _ _ _
      (Mem.perm_store_1 _ _ _ _ _ _ hs _ _ _ _
        (Mem.perm_alloc_2 _ _ _ _ _ ha i .Cur hi)))
  refine ⟨b, m₁, m₂, m₃, out, ha, ?_, ?_, ?_, ?_, hf⟩
  · rw [stack_store (i := 0) (by decide) (by decide), hs]
  · rw [stack_store (i := 8) (by decide) (by decide), hr]
  · rw [stack_load (i := 0) (by decide) (by decide), hl]
  · rw [stack_load (i := 8) (by decide) (by decide), ht]

def int_main (c : Mach.code) (sz : Int) : Mach.Function :=
  ⟨signature_main, c, sz, 0, 8⟩

def initial_regs := Mach.Regmap.init Val.Vundef

private theorem entry_regs : Mach.undef_regs destroyed_at_function_entry initial_regs = initial_regs := by
  funext r
  simp [destroyed_at_function_entry, Mach.undef_regs, Mach.Regmap.set, initial_regs, Mach.Regmap.init]

theorem Computes.mach_terminates [ExternalCalls] (abi : Archi.AbiKind)
    (ret : Mach.Function → Mach.code → Ptrofs → Prop)
    {p : Mach.program} {m : Mem} {fb : Block} {c : Mach.code} {sz : Int} {n : Int32}
    (body : Computes initial_regs c n) (fr : MainFrame m sz)
    (mem : LCC.Genv.init_mem p = some m)
    (main : LCC.Genv.find_symbol (LCC.Genv.globalenv p) p.prog_main = some fb)
    (fn : LCC.Genv.find_funct_ptr (LCC.Genv.globalenv p) fb = some (.Internal (int_main c sz))) :
    ProgramBehaves (Mach.semantics abi ret p) (.Terminates E0 n) := by
  let ge := LCC.Genv.globalenv p
  let sp := Val.Vptr fr.b POfs.zero
  have enter : Mach.Step abi ret ge (.Callstate [] fb initial_regs m) E0
      (.State [] fb sp c initial_regs fr.m₃) :=
    .exec_function_internal _ _ _ _ _ _ _ _ _ _ fn fr.alloc fr.saveSP fr.saveRA entry_regs.symm
  obtain ⟨ms, run, result⟩ := body.mach_steps abi ret ge [] fb sp fr.m₃
  have leave : Mach.Step abi ret ge (.State [] fb sp [.Mreturn] ms fr.m₃) E0
      (.Returnstate [] ms fr.out) :=
    .exec_Mreturn _ _ _ _ _ _ _ _ _ fn fr.loadSP fr.loadRA fr.free
  have start := Mach.InitialState.initial_state_intro (p := p) fb m mem main
  have finish := Mach.FinalState.final_state_intro ms fr.out .R0 n rfl result
  exact .program_runs _ _ start (.state_terminates _ _ _
    (star_left _ enter (star_right _ run leave rfl) rfl) finish)

theorem Computes.asm_terminates [ExternalCalls] (abi : Archi.AbiKind)
    (rel : Relocation) {syms : Symbols} {p : Mach.program} {tp : Asm.Program}
    {m : Mem} {fb : Block} {c : Mach.code} {sz : Int} {n : Int32}
    (body : Computes initial_regs c n) (fr : MainFrame m sz)
    (tr : match_prog syms p tp)
    (mem : LCC.Genv.init_mem p = some m)
    (main : LCC.Genv.find_symbol (LCC.Genv.globalenv p) p.prog_main = some fb)
    (fn : LCC.Genv.find_funct_ptr (LCC.Genv.globalenv p) fb = some (.Internal (int_main c sz))) :
    ProgramBehaves (Asm.semantics abi rel tp) (.Terminates E0 n) := by
  obtain ⟨rs, start, pc, sp, ra⟩ := match_initial tr mem main
  obtain ⟨ac, translated, loc⟩ := function_entry tr fn pc
  have hs : Mach.store_stack fr.m₁ (.Vptr fr.b POfs.zero) Tptr 0 (rs .SP) = some fr.m₂ :=
    sp.symm ▸ fr.saveSP
  have hr : Mach.store_stack fr.m₂ (.Vptr fr.b POfs.zero) Tptr 8 (rs (.IR .X30)) = some fr.m₃ :=
    ra.symm ▸ fr.saveRA
  obtain ⟨t, enter, loc', tsp, _, _⟩ := prologue_steps abi rel loc fr.alloc hs hr
  obtain ⟨u, run, epilogue, usp, result⟩ :=
    body.asm_steps abi rel fr.m₃ (fun _ => .lessdef_undef _) translated loc'
  change Located _ u [.Pldrx .X30 (.ADimm .XSP 8), .Pfreeframe sz 0, .Pret .X30] at epilogue
  obtain ⟨v, leave, vpc, _, preserved⟩ := direct_return_steps abi rel epilogue
    (usp.trans tsp) fr.loadSP fr.loadRA fr.free
  have finish := FinalState.final_state_intro v fr.out n vpc ((preserved .R0).trans result)
  exact .program_runs _ _ start (.state_terminates _ _ _
    (star_trans _ (plus_star _ enter) (star_trans _ run (plus_star _ leave) rfl) rfl) finish)

/-- Both the original and the generated programs terminate with the same
    integer and an empty trace. No assumption of an assembly execution is
    needed. Initialization and the main lookup are source-side hypotheses. -/
theorem int_main_correct [ExternalCalls] (abi : Archi.AbiKind)
    (ret : Mach.Function → Mach.code → Ptrofs → Prop) (rel : Relocation)
    {syms : Symbols} {p : Mach.program} {tp : Asm.Program} {m : Mem} {fb : Block}
    {c : Mach.code} {sz : Int} {n : Int32}
    (tr : transf_program syms p = .ok tp)
    (mem : LCC.Genv.init_mem p = some m)
    (main : LCC.Genv.find_symbol (LCC.Genv.globalenv p) p.prog_main = some fb)
    (fn : LCC.Genv.find_funct_ptr (LCC.Genv.globalenv p) fb = some (.Internal (int_main c sz)))
    (size : 16 ≤ sz) (body : Computes initial_regs c n) :
    ProgramBehaves (Mach.semantics abi ret p) (.Terminates E0 n) ∧
    ProgramBehaves (Asm.semantics abi rel tp) (.Terminates E0 n) := by
  obtain ⟨fr⟩ := main_frame_exists m size
  exact ⟨body.mach_terminates abi ret fr mem main fn,
    body.asm_terminates abi rel fr (transf_program_match tr) mem main fn⟩

end LCC.AArch64.Asmgen
