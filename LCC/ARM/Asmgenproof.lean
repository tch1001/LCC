/- Lifting ARM instruction proofs to the real PC, code lookup and memory
   in the small-step assembly semantics. -/
import LCC.ARM.AsmSemantics
import LCC.ARM.Asmgenproof1

namespace LCC.ARM.Asm

/-- Nonempty silent progress. The first step is retained even for jumps
    whose destination is the current instruction. -/
inductive Progress (cfg : Config) (ge : Genv Asm.Fundef) (ext : ExternalCall) :
    State → State → Prop where
  | cons {s mid t} (h : Step cfg ge ext s [] mid) (run : Silent cfg ge ext mid t) :
      Progress cfg ge ext s t

variable {cfg : Config} {ge : Genv Asm.Fundef} {ext : ExternalCall} {s mid t : State}

theorem Progress.silent (p : Progress cfg ge ext s t) : Silent cfg ge ext s t := by
  cases p with
  | cons h rest => exact .cons h rest

theorem Silent.then_progress (h : Silent cfg ge ext s mid) (p : Progress cfg ge ext mid t) :
    Progress cfg ge ext s t := by
  induction h with
  | refl => exact p
  | cons step _ ih => exact .cons step (ih p).silent

/-- Instructions that neither change the frame nor leave the function. -/
def plain : Instruction → Bool
  | .Pallocframe .. | .Pfreeframe .. | .Pbsymb .. | .Pbreg .. | .Pblsymb .. | .Pblreg ..
  | .Pbuiltin .. => false
  | _ => true

/-- The next instruction is a plain one. -/
def Calm (ge : Genv Asm.Fundef) (s : State) : Prop := ∃ f i, fetch ge s.rs = some (f,i) ∧ plain i = true

/-- Silent steps of plain instructions. -/
inductive Quiet (cfg : Config) (ge : Genv Asm.Fundef) (ext : ExternalCall) : State → State → Prop where
  | refl (s : State) : Quiet cfg ge ext s s
  | cons {s mid t : State} (calm : Calm ge s) (h : Step cfg ge ext s [] mid) (run : Quiet cfg ge ext mid t) :
      Quiet cfg ge ext s t

/-- At least one of them. -/
inductive QuietProgress (cfg : Config) (ge : Genv Asm.Fundef) (ext : ExternalCall) :
    State → State → Prop where
  | cons {s mid t : State} (calm : Calm ge s) (h : Step cfg ge ext s [] mid) (run : Quiet cfg ge ext mid t) :
      QuietProgress cfg ge ext s t

theorem Quiet.silent (h : Quiet cfg ge ext s t) : Silent cfg ge ext s t := by
  induction h with
  | refl => exact .refl _
  | cons _ step _ ih => exact .cons step ih

theorem QuietProgress.progress (h : QuietProgress cfg ge ext s t) : Progress cfg ge ext s t := by
  cases h with | cons _ step run => exact .cons step run.silent

theorem QuietProgress.quiet (h : QuietProgress cfg ge ext s t) : Quiet cfg ge ext s t := by
  cases h with | cons calm step run => exact .cons calm step run

theorem Quiet.trans (h : Quiet cfg ge ext s mid) (g : Quiet cfg ge ext mid t) :
    Quiet cfg ge ext s t := by
  induction h with
  | refl => exact g
  | cons calm step _ ih => exact .cons calm step (ih g)

theorem Quiet.then_progress (h : Quiet cfg ge ext s mid) (p : QuietProgress cfg ge ext mid t) :
    QuietProgress cfg ge ext s t := by
  cases h with
  | refl => exact p
  | cons calm step run => exact .cons calm step (run.trans p.quiet)

theorem exec_data_plain {syms : Symbols} {vp : ValidPtr} {i : Instruction} {rs rs' : Regset}
    (h : exec_data cfg syms vp i rs = some rs') : plain i = true := by
  cases i <;> first | rfl | cases h

end LCC.ARM.Asm

namespace LCC.ARM.Asmgen

open Asm Asm.Preg

/-- The PC denotes the start of a specific suffix of a particular function.
    The bound comes from Asmgen.transf_function's code size guard. -/
def AtCode (ge : Genv Asm.Fundef) (fb : Block) (f : Asm.Function) (rs : Regset) (c : Code) : Prop :=
  ∃ ofs, rs PC = Vptr fb ofs ∧ ge.find_funct_ptr fb = some (.Internal f) ∧
    (f.fn_code.length : Int) ≤ I32.max_unsigned ∧ ofs.toNat ≤ f.fn_code.length ∧
    f.fn_code.drop ofs.toNat = c

variable {cfg : Config} {ge : Genv Asm.Fundef} {fb : Block} {f : Asm.Function} {rs rs' : Regset}
  {m m' : Mem} {i : Instruction} {k c : Code}

theorem AtCode.fetch_head (h : AtCode ge fb f rs (i :: k)) : fetch ge rs = some (f,i) := by
  obtain ⟨ofs, hp, hf, _, _, hc⟩ := h
  have hl : ofs.toNat < f.fn_code.length := by
    have := congrArg List.length hc
    simp only [List.length_drop, List.length_cons] at this
    omega
  rw [List.drop_eq_getElem_cons hl] at hc
  obtain ⟨hi, _⟩ := List.cons.inj hc
  simp [fetch, hp, hf, find_instr, List.getElem?_eq_getElem hl, hi]

theorem AtCode.next (h : AtCode ge fb f rs (i :: k))
    (hpc : rs' PC = Val.offset_ptr (rs PC) 1) : AtCode ge fb f rs' k := by
  obtain ⟨ofs, hp, hf, hsize, _, hc⟩ := h
  have hl : ofs.toNat < f.fn_code.length := by
    have := congrArg List.length hc
    simp only [List.length_drop, List.length_cons] at this
    omega
  have noWrap : (I32.add ofs 1).toNat = ofs.toNat + 1 := by
    rw [I32.add, BitVec.toNat_add, show (1 : Int32).toNat = 1 by decide]
    apply Nat.mod_eq_of_lt
    unfold I32.max_unsigned at hsize
    omega
  rw [List.drop_eq_getElem_cons hl] at hc
  refine ⟨I32.add ofs 1, ?_, hf, hsize, ?_, ?_⟩
  · rw [hpc, hp]; rfl
  · omega
  · rw [noWrap]
    exact (List.cons.inj hc).2

theorem AtCode.step (h : AtCode ge fb f rs (i :: k))
    (he : exec_instr cfg ge.symbols f i rs m = some ⟨rs',m'⟩)
    (ext : ExternalCall) : Step cfg ge ext ⟨rs,m⟩ [] ⟨rs',m'⟩ := by
  apply Step.internal
  simp [internal_step, h.fetch_head, he]

theorem AtCode.calm (h : AtCode ge fb f rs (i :: k)) (m : Mem) (ok : plain i = true) :
    Calm ge ⟨rs,m⟩ := ⟨f,i,h.fetch_head,ok⟩

theorem AtCode.step_data (h : AtCode ge fb f rs (i :: k))
    (he : exec_data cfg ge.symbols (Mem.valid_pointer m) i rs = some rs')
    (ext : ExternalCall) : Step cfg ge ext ⟨rs,m⟩ [] ⟨rs',m⟩ :=
  h.step (by simp [exec_instr, he]) ext

theorem Straight.steps (h : Straight cfg ge.symbols (Mem.valid_pointer m) c rs k rs')
    (hpc : AtCode ge fb f rs c) (ext : ExternalCall) :
    QuietProgress cfg ge ext ⟨rs,m⟩ ⟨rs',m⟩ ∧ AtCode ge fb f rs' k := by
  induction h with
  | one e pc => exact ⟨.cons (hpc.calm m (exec_data_plain e)) (hpc.step_data e ext) (.refl _), hpc.next pc⟩
  | cons e pc _ ih =>
    obtain ⟨run, pos⟩ := ih (hpc.next pc)
    exact ⟨.cons (hpc.calm m (exec_data_plain e)) (hpc.step_data e ext) run.quiet, pos⟩

theorem Writes.steps {r : Ireg} {v : Val}
    (h : Writes cfg ge.symbols (Mem.valid_pointer m) rs k r v c)
    (hpc : AtCode ge fb f rs c) (ext : ExternalCall) :
    ∃ out, Quiet cfg ge ext ⟨rs,m⟩ ⟨out,m⟩ ∧ AtCode ge fb f out k ∧ out (IR r) = v ∧
      ∀ t, t ≠ IR r → if_preg t = true → out t = rs t := by
  obtain ⟨out, run, res, keep⟩ := h
  obtain ⟨steps, pos⟩ := run.steps hpc ext
  exact ⟨out, steps.quiet, pos, res, keep⟩

theorem transl_intconst_steps {dst : Mreg} {n : Int32}
    (ht : transl_op cfg (.Ointconst n) [] dst k = .ok c)
    (hpc : AtCode ge fb f rs c) (m : Mem) (ext : ExternalCall) :
    ∃ out, Quiet cfg ge ext ⟨rs,m⟩ ⟨out,m⟩ ∧ AtCode ge fb f out k ∧
      eval_operation cfg ge.symbols (rs (IR SP)) (.Ointconst n) [] (Mem.valid_pointer m) =
        some (out (preg_of dst)) ∧
      ∀ r, r ≠ dst → out (preg_of r) = rs (preg_of r) := by
  change (do return loadimm cfg (← ireg_of dst) n k : Res Code) = .ok c at ht
  obtain ⟨r, hr, he⟩ := Res.bind_inversion ht
  cases he
  obtain ⟨out, run, pos, res, keep⟩ :=
    (loadimm_correct cfg ge.symbols (Mem.valid_pointer m) rs k r n).steps hpc ext
  have hp : preg_of dst = IR r := by
    unfold ireg_of at hr
    split at hr <;> simp_all
  refine ⟨out, run, pos, ?_, ?_⟩
  · rw [hp, res]; rfl
  · intro t ne
    apply keep
    · exact fun eq => ne (preg_of_injective (eq.trans hp.symm))
    · cases t <;> rfl

end LCC.ARM.Asmgen
