/-
  Lift straight-line register semantics to actual instruction fetch and
  assembly steps, accounting for the 64-bit PC and code-size guard.
-/
import LCC.AArch64.AsmStep
import LCC.AArch64.AsmgenProof

namespace LCC.AArch64.Asm
open Smallstep

/-- The instruction suffix beginning at the program counter. The code
    size hypothesis is provided by successful Asmgen translation. -/
def Located (ge : Genv) (rs : Regset) (c : Code) : Prop :=
  ∃ b f pre, LCC.Genv.find_funct_ptr ge b = some (.Internal f) ∧
    list_length_z f.fn_code ≤ POfs.max_unsigned ∧ f.fn_code = pre ++ c ∧
    rs .PC = .Vptr b (POfs.repr (list_length_z pre))

theorem find_instr_append (pre : Code) (i : Instruction) (k : Code) :
    find_instr (list_length_z pre) (pre ++ i :: k) = some i := by
  unfold find_instr
  induction pre with
  | nil => rfl
  | cons a pre ih =>
      rw [List.cons_append, list_nth_z, if_neg (by simp [list_length_z]; omega)]
      simpa [list_length_z] using ih

theorem Located.fetch {ge : Genv} {rs : Regset} {i : Instruction} {k : Code}
    (loc : Located ge rs (i :: k)) :
    ∃ b ofs f, rs .PC = .Vptr b ofs ∧ LCC.Genv.find_funct_ptr ge b = some (.Internal f) ∧
      find_instr (POfs.unsigned ofs) f.fn_code = some i := by
  obtain ⟨b, f, pre, hfun, hlen, hcode, hpc⟩ := loc
  refine ⟨_, _, _, hpc, hfun, ?_⟩
  have bound : list_length_z pre ≤ POfs.max_unsigned := by
    rw [hcode] at hlen
    simp only [list_length_z, List.length_append, List.length_cons] at *
    omega
  have hn : POfs.unsigned (POfs.repr (list_length_z pre)) = list_length_z pre :=
    I64.unsigned_repr _ (by simp [list_length_z]) bound
  rw [hn, hcode, find_instr_append]

theorem Located.step [ExternalCalls] (abi : Archi.AbiKind) {rel : Relocation}
    {ge : Genv} {rs rs' : Regset} {i : Instruction} {k : Code} {m m' : Mem}
    (loc : Located ge rs (i :: k))
    (run : ∀ f, exec_instr rel ge f i rs m = .Next rs' m') :
    Step abi rel ge (.State rs m) E0 (.State rs' m') := by
  obtain ⟨b, ofs, f, pc, fn, find⟩ := loc.fetch
  exact .exec_step_internal b ofs f i rs m rs' m' pc fn find (run f)

theorem Located.next {ge : Genv} {rs rs' : Regset} {i : Instruction} {k : Code}
    (loc : Located ge rs (i :: k)) (hpc' : rs' .PC = Val.offset_ptr (rs .PC) POfs.one) :
    Located ge rs' k := by
  obtain ⟨b, f, pre, hfun, hlen, hcode, hpc⟩ := loc
  refine ⟨b, f, pre ++ [i], hfun, hlen, by simpa using hcode, ?_⟩
  rw [hpc', hpc]
  simp only [Val.offset_ptr, list_length_z, List.length_append, List.length_cons, List.length_nil,
    Nat.zero_add, Int.natCast_add, Int.natCast_one, POfs.add, POfs.repr, I64.add, I64.repr, BitVec.ofInt_add]
  rfl

theorem exec_move_pc {i : Instruction} {rs rs' : Regset} (h : exec_move i rs = some rs') :
    rs' .PC = Val.offset_ptr (rs .PC) POfs.one := by
  unfold exec_move at h
  split at h <;> cases h <;> rfl

def InBlock (rs : Regset) (b : Block) : Prop := ∃ ofs, rs .PC = .Vptr b ofs

def SameBlock (rs rs' : Regset) : Prop := ∀ b, InBlock rs b → InBlock rs' b

theorem same_block_next {rs rs' : Regset} (h : rs' .PC = Val.offset_ptr (rs .PC) POfs.one) :
    SameBlock rs rs' := by
  rintro b ⟨ofs, pc⟩
  exact ⟨POfs.add ofs POfs.one, by rw [h, pc]; rfl⟩

theorem Executes.same_block {rs rs' : Regset} {c k : Code} (run : Executes exec_move c rs k rs') :
    SameBlock rs rs' := by
  induction run with
  | done => exact fun _ h => h
  | step h _ ih => exact fun b pc => ih b (same_block_next (exec_move_pc h) b pc)

theorem Executes.steps [ExternalCalls] (abi : Archi.AbiKind) (rel : Relocation) (m : Mem)
    {ge : Genv} {rs rs' : Regset} {c k : Code}
    (run : Executes exec_move c rs k rs') (loc : Located ge rs c) :
    Star (Step abi rel) ge (.State rs m) E0 (.State rs' m) ∧ Located ge rs' k := by
  induction run with
  | done => exact ⟨.refl _, loc⟩
  | step h _ ih =>
    obtain ⟨steps, loc'⟩ := ih (loc.next (exec_move_pc h))
    exact ⟨.step (loc.step abi (fun f => exec_instr_move rel ge f m h)) steps rfl, loc'⟩

theorem Executes.steps_positive [ExternalCalls] (abi : Archi.AbiKind) (rel : Relocation) (m : Mem)
    {ge : Genv} {rs rs' : Regset} {c k : Code}
    (run : Executes exec_move c rs k rs') (loc : Located ge rs c) (hne : c ≠ k) :
    Plus (Step abi rel) ge (.State rs m) E0 (.State rs' m) ∧ Located ge rs' k := by
  cases run with
  | done => contradiction
  | step h tail =>
    obtain ⟨steps, loc'⟩ := tail.steps abi rel m (loc.next (exec_move_pc h))
    exact ⟨.left (loc.step abi (fun f => exec_instr_move rel ge f m h)) steps rfl, loc'⟩

end LCC.AArch64.Asm

namespace LCC.AArch64.Asmgen
open Asm Smallstep

theorem decompose_int_length {w : Nat} (x : BitVec w) (n p : Nat) :
    (decompose_int x n p).length ≤ n := by
  induction n generalizing p with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have := ih (p + 16)
    simp only [decompose_int]
    split <;> (try simp only [List.length_cons]) <;> omega

theorem loadimm_k_length (sz : Isize) (rd : Ireg) (neg : Bool) (fs : List Fragment) (k : Code) :
    (loadimm_k sz rd neg fs k).length = fs.length + k.length := by
  induction fs with
  | nil => simp [loadimm_k]
  | cons hd tail ih =>
    rcases hd with ⟨f, p⟩
    simp only [loadimm_k, List.length_cons, ih]
    omega

theorem loadimm_plan_length (sz : Isize) (rd : Ireg) (neg : Bool) (fs : List Fragment) (k : Code) :
    (loadimm_plan sz rd neg fs k).length = max 1 fs.length + k.length := by
  cases fs with
  | nil => simp [loadimm_plan, Nat.add_comm]
  | cons hd tail =>
    rcases hd with ⟨f, p⟩
    simp only [loadimm_plan, loadimm_k_length, List.length_cons]
    omega

theorem loadimm_length {w : Nat} (sz : Isize) (rd : Ireg) (n : BitVec w) (k : Code) :
    k.length < (loadimm sz rd n k).length ∧
    (loadimm sz rd n k).length ≤ max 1 (w / 16) + k.length := by
  have hp := decompose_int_length n (w / 16) 0
  have hn := decompose_int_length (~~~n) (w / 16) 0
  unfold loadimm
  dsimp only
  split <;> rw [loadimm_plan_length] <;> omega

theorem loadimm32_length (rd : Ireg) (n : Int32) (k : Code) :
    k.length < (loadimm32 rd n k).length ∧ (loadimm32 rd n k).length ≤ 2 + k.length := by
  unfold loadimm32
  split
  · simp only [List.length_cons]
    omega
  · exact loadimm_length .W rd n k

theorem loadimm64_length (rd : Ireg) (n : Int64) (k : Code) :
    k.length < (loadimm64 rd n k).length ∧ (loadimm64 rd n k).length ≤ 4 + k.length := by
  unfold loadimm64
  split
  · simp only [List.length_cons]
    omega
  · exact loadimm_length .X rd n k

theorem loadimm32_steps [ExternalCalls] (abi : Archi.AbiKind) (rel : Relocation) (m : Mem)
    {ge : Asm.Genv} {rs : Regset} {rd : Ireg} {n : Int32} {k : Code}
    (loc : Located ge rs (loadimm32 rd n k)) :
    ∃ rs', Plus (Step abi rel) ge (.State rs m) E0 (.State rs' m) ∧ Located ge rs' k ∧
      SameBlock rs rs' ∧ Effect rs rd (.Vint n) rs' := by
  obtain ⟨rs', run, eff⟩ := loadimm32_correct rd n k rs
  have hne := (loadimm32_length rd n k).1
  obtain ⟨steps, loc'⟩ := run.steps_positive abi rel m loc
    (fun h => (Nat.ne_of_gt hne) (congrArg List.length h))
  exact ⟨rs', steps, loc', run.same_block, eff⟩

theorem loadimm64_steps [ExternalCalls] (abi : Archi.AbiKind) (rel : Relocation) (m : Mem)
    {ge : Asm.Genv} {rs : Regset} {rd : Ireg} {n : Int64} {k : Code}
    (loc : Located ge rs (loadimm64 rd n k)) :
    ∃ rs', Plus (Step abi rel) ge (.State rs m) E0 (.State rs' m) ∧ Located ge rs' k ∧
      SameBlock rs rs' ∧ Effect rs rd (.Vlong n) rs' := by
  obtain ⟨rs', run, eff⟩ := loadimm64_correct rd n k rs
  have hne := (loadimm64_length rd n k).1
  obtain ⟨steps, loc'⟩ := run.steps_positive abi rel m loc
    (fun h => (Nat.ne_of_gt hne) (congrArg List.length h))
  exact ⟨rs', steps, loc', run.same_block, eff⟩

end LCC.AArch64.Asmgen
