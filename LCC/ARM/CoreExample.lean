/- Nonvacuity of the finite execution theorem. For every pair of inputs and
   every ARM configuration, construct a Mach run and successful translation.
   The execution conclusion for assembly then follows by simulation. -/
import LCC.ARM.CoreSimulation

namespace LCC.ARM.Asmgen

open Asm Asm.Ireg Asm.Instruction

theorem decompose_length (stride mask : Int32) (fuel : Nat) (n p : Int32) :
    (decompose stride mask fuel n p).length ≤ fuel+1 := by
  induction fuel generalizing n p with
  | zero => rw [decompose]; split <;> simp
  | succ k ih =>
    rw [decompose]
    split
    · exact Nat.le.step (ih _ _)
    · exact Nat.succ_le_succ (ih _ _)

theorem decompose_int_length (cfg : Config) (n : Int32) :
    (decompose_int cfg n).length ≤ 25 := by
  have hl : (decompose_int_base cfg n).length ≤ 25 := by
    unfold decompose_int_base
    split
    · split
      · simp
      · exact decompose_length 1 1 24 _ _
    · exact Nat.le_trans (decompose_length 2 3 12 _ _) (by decide)
  unfold decompose_int
  split
  · simp
  · exact hl

theorem loadimm_length (cfg : Config) (r : Ireg) (n : Int32) (k : Code) :
    (loadimm cfg r n k).length ≤ 25 + k.length := by
  have iter (op1 op2 : ShiftOp → Asm.Instruction) (l : List Int32) (hl : l.length ≤ 25) :
      (iterate_op op1 op2 l k).length ≤ 25 + k.length := by
    cases l <;> simp only [iterate_op, List.length_cons, List.length_append, List.length_map] at *
    all_goals omega
  unfold loadimm
  dsimp only
  split
  · simp; omega
  split
  · simp; omega
  split
  · unfold loadimm_word
    dsimp only
    split <;> simp <;> omega
  split <;> apply iter <;> apply decompose_int_length

namespace Affine

def fn (x y : Int32) : Mach.Function :=
  ⟨signature_main,
   [.Mop (.Ointconst x) [] .R0, .Mop (.Ointconst y) [] .R1,
    .Mop .Omla [.R0, .R1, .R0] .R0, .Mreturn], 8, 0, 4⟩

def prog (x y : Int32) : Mach.Program :=
  ⟨[(.xH, .Gfun (.Internal (fn x y)))], [.xH], .xH⟩

theorem core (x y : Int32) : CoreProgram (Genv.globalenv (prog x y)) := by
  intro b fd find
  change (Genv.add_global (Genv.empty [.xH]) (.xH, .Gfun (.Internal (fn x y)))).find_funct_ptr b =
    some fd at find
  simp only [Genv.find_funct_ptr, Genv.add_global, Genv.empty, PTree.gsspec] at find
  by_cases he : b = .xH
  · subst b
    simp at find
    subst fd
    change ∀ i ∈ (fn x y).fn_code, CoreInstr false i
    intro i hi
    simp [fn] at hi
    rcases hi with rfl|rfl|rfl|rfl
    · exact CoreOp.intconst _
    · exact CoreOp.intconst _
    · exact CoreOp.mla ..
    · exact True.intro
  · simp [he] at find

def body (cfg : Config) (x y : Int32) : Code :=
  loadimm cfg IR0 x (loadimm cfg IR1 y
    [Pmla IR0 IR0 IR1 IR0, Pldr IR14 IR13 (.SOimm 4), Pfreeframe 8 0, Pbreg IR14 signature_main])

def asmfn (cfg : Config) (x y : Int32) : Asm.Function :=
  ⟨signature_main, Pallocframe 8 0 :: Pstr IR14 IR13 (.SOimm 4) ::
    Pcfi_rel_offset 4 :: body cfg x y⟩

def target (cfg : Config) (x y : Int32) : Asm.Program :=
  ⟨[(.xH, .Gfun (.Internal (asmfn cfg x y)))], [.xH], .xH⟩

theorem compile (cfg : Config) (x y : Int32) :
    transf_program cfg (prog x y) = .ok (target cfg x y) := by
  have ok : transl_function cfg (fn x y) = .ok (asmfn cfg x y) := by rfl
  have limit : ¬ I32.max_unsigned < ((asmfn cfg x y).fn_code.length : Int) := by
    unfold asmfn body
    simp only [List.length_cons]
    have bound (k : Asm.Code) : (loadimm cfg IR0 x (loadimm cfg IR1 y k)).length ≤
        25 + (25 + k.length) :=
      Nat.le_trans (loadimm_length ..) (Nat.add_le_add_left (loadimm_length ..) _)
    have h := bound [Pmla IR0 IR0 IR1 IR0, Pldr IR14 IR13 (.SOimm 4),
      Pfreeframe 8 0, Pbreg IR14 signature_main]
    simp only [List.length_cons, List.length_nil] at h
    unfold I32.max_unsigned
    omega
  have compiled : transf_function cfg (fn x y) = .ok (asmfn cfg x y) := by
    simp [transf_function, ok, limit]
  simp [transf_program, prog, transf_globdef, transf_fundef, transf_partial_fundef,
    compiled, Res.mmap, target]

theorem run_mach (cfg : Config) (x y : Int32) (ext : ExternalCall) :
    ∃ s t, Mach.InitialState cfg (prog x y) s ∧
      Mach.Steps cfg ext (return_address_offset cfg) (Genv.globalenv (prog x y)) s [] t ∧
      Mach.FinalState cfg t (I32.add (I32.mul x y) x) := by
  have init : ∃ m, Genv.init_mem cfg (prog x y) = some m := by
    obtain ⟨⟨mg,b⟩, alloc⟩ := (show ∃ a, Mem.alloc Mem.empty 0 1 = a from ⟨_,rfl⟩)
    obtain ⟨m, drop⟩ := Mem.range_perm_drop_2 mg b 0 1 .Nonempty
      (fun o h => Mem.perm_alloc_2 _ _ _ _ _ alloc o _ h)
    refine ⟨m, ?_⟩
    simp [Genv.init_mem, prog, Genv.alloc_global, alloc, drop]
  obtain ⟨m, hm⟩ := init
  obtain ⟨⟨m₁,b⟩, alloc⟩ := (show ∃ a, Mem.alloc m 0 8 = a from ⟨_,rfl⟩)
  have free₁ : Mem.range_perm m₁ b 0 8 .Cur .Freeable :=
    fun o h => Mem.perm_alloc_2 _ _ _ _ _ alloc o _ h
  have wr : Mem.range_perm m₁ b 0 8 .Cur .Writable :=
    Mem.range_perm_implies _ _ _ _ _ _ _ free₁ (.perm_F_any _)
  obtain ⟨m₂,link⟩ := Memory.store_exists cfg .Mint32 m₁ b 0 Vzero
    (fun o h => wr o (by change 0 ≤ o ∧ o < 0 + 4 at h; omega)) ⟨0, by simp⟩
  obtain ⟨m₃,save⟩ := Memory.store_exists cfg .Mint32 m₂ b 4 Vzero (by
    unfold Mem.range_perm Mem.perm
    rw [Memory.store_access link]
    exact fun o h => wr o (by change 4 ≤ o ∧ o < 4 + 4 at h; omega)) ⟨1, by rfl⟩
  have hlink : Memory.load cfg .Mint32 m₃ b 0 = some Vzero := by
    rw [Memory.load_store_other save _ _ _ (.inr (Intv.disjoint_range _ _ (.inl (by decide))))]
    exact Memory.load_store_same link
  have hsave : Memory.load cfg .Mint32 m₃ b 4 = some Vzero := Memory.load_store_same save
  obtain ⟨m₄,free⟩ := Mem.range_perm_free m₃ b 0 8 (by
    unfold Mem.range_perm Mem.perm
    rw [Memory.store_access save, Memory.store_access link]
    exact free₁)
  have find : (Genv.globalenv (prog x y)).find_funct_ptr .xH = some (.Internal (fn x y)) := rfl
  let ms₀ := Mach.undef_regs destroyed_at_function_entry (Mach.Regmap.init Vundef)
  let ms₁ := Mach.Regmap.set .R0 (Vint x) ms₀
  let ms₂ := Mach.Regmap.set .R1 (Vint y) ms₁
  let ms₃ := Mach.Regmap.set .R0 (Vint (I32.add (I32.mul x y) x)) ms₂
  refine ⟨_, .Returnstate [] ms₃ m₄, .initial_state_intro .xH m hm rfl, ?_, ?_⟩
  · let ptr := Vptr b I32.zero
    let code := [Mach.Instruction.Mop .Omla [.R0, .R1, .R0] .R0, .Mreturn]
    refine Mach.Steps.cons (y := []) (.exec_function_internal (cfg := cfg) [] .xH
      (Mach.Regmap.init Vundef) m (fn x y) m₁ m₂ m₃ b ms₀ find alloc link save rfl) ?_
    refine Mach.Steps.cons (y := []) (.exec_Mop [] .xH ptr (.Ointconst x) [] .R0
      (.Mop (.Ointconst y) [] .R1 :: code) ms₀ m₃ (Vint x) ms₁ rfl rfl) ?_
    refine Mach.Steps.cons (y := []) (.exec_Mop [] .xH ptr (.Ointconst y) [] .R1
      code ms₁ m₃ (Vint y) ms₂ rfl rfl) ?_
    refine Mach.Steps.cons (y := []) (.exec_Mop [] .xH ptr .Omla [.R0, .R1, .R0] .R0
      [.Mreturn] ms₂ m₃ (Vint (I32.add (I32.mul x y) x)) ms₃ rfl rfl) ?_
    exact .cons (.exec_Mreturn (cfg := cfg) [] .xH b I32.zero [] ms₃ m₃ (fn x y) m₄
      find hlink hsave free) (.refl _)
  · exact .final_state_intro _ _ .R0 _ rfl rfl

theorem run_asm (cfg : Config) (x y : Int32) (ext : ExternalCall) :
    ∃ s t, Asm.initial_state cfg (target cfg x y) = some s ∧
      Asm.Silent cfg (Genv.globalenv (target cfg x y)) ext s t ∧
      Asm.final_state t = some (I32.add (I32.mul x y) x) := by
  obtain ⟨_, _, init, run, final⟩ := run_mach cfg x y ext
  exact (core_termination_preserved (compile cfg x y) (core x y) init run final).2

end Affine
end LCC.ARM.Asmgen
