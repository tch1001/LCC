/- Simulation of Mach's frame protocol in the fetched ARM instruction semantics. -/
import LCC.ARM.ProgramProof
import LCC.ARM.MachSemantics

namespace LCC.ARM

theorem Asm.Silent.trans {cfg ge ext s t u}
    (h : Asm.Silent cfg ge ext s t) (k : Asm.Silent cfg ge ext t u) :
    Asm.Silent cfg ge ext s u := by
  induction h with
  | refl => exact k
  | cons e _ ih => exact .cons e (ih k)

namespace Asmgen

open Asm Asm.Preg Asm.Ireg Asm.Instruction Asm.ShiftOp

variable {cfg : Config} {ge : Genv Asm.Fundef} {fb : Block} {tf : Asm.Function} {rs : Regset}
  {m m' : Mem} {k : Code} {ofs : Ptrofs}

/-- The immediate field may not hold the requested offset. In both cases
    reach the actual access with the same effective address. -/
theorem prepare_address (base scratch : Ireg) (op : Ireg → Int32 → Instruction)
    (imm : Int32 → Int32) (n : Int32) (m : Mem) (ext : ExternalCall)
    (h : AtCode ge fb tf rs (if n = imm n then op base n :: k
        else addimm cfg scratch base (I32.sub n (imm n)) (op scratch (imm n) :: k))) :
    ∃ out a d, Quiet cfg ge ext ⟨rs,m⟩ ⟨out,m⟩ ∧ AtCode ge fb tf out (op a d :: k) ∧
      Val.add (out (IR a)) (Vint d) = Val.add (rs (IR base)) (Vint n) ∧
      (∀ t, t ≠ IR scratch → if_preg t = true → out t = rs t) ∧
      (n = imm n → out = rs) := by
  split at h
  · exact ⟨rs, base, n, .refl _, h, rfl, fun _ _ _ => rfl, fun _ => rfl⟩
  next ne =>
    obtain ⟨out, steps, pc, res, keep⟩ :=
      (addimm_correct cfg ge.symbols (Mem.valid_pointer m) rs _ scratch base
        (I32.sub n (imm n))).steps h ext
    refine ⟨out, scratch, imm n, steps, pc, ?_, keep, fun e => (ne e).elim⟩
    rw [res, Val.add_int_assoc, show I32.add (I32.sub n (imm n)) (imm n) = n from
      BitVec.sub_add_cancel _ _]

theorem save_lr_steps (ext : ExternalCall)
    (h : AtCode ge fb tf rs (save_lr cfg ofs k))
    (hs : Memory.storev cfg .Mint32 m (Val.add (rs (IR SP)) (Vint ofs)) (rs (IR RA)) = some m') :
    ∃ out, Quiet cfg ge ext ⟨rs,m⟩ ⟨out,m'⟩ ∧ AtCode ge fb tf out k ∧
      (∀ t, t ≠ IR IR12 → if_preg t = true → out t = rs t) ∧
      (save_lr_preserves_R12 cfg ofs → out (IR IR12) = rs (IR IR12)) := by
  obtain ⟨mid, a, d, steps, pc, addr, keep, short⟩ :=
    prepare_address (cfg := cfg) (k := k) SP IR12 (fun b n => Pstr RA b (SOimm n))
      (mk_immed_mem_word cfg) ofs m ext h
  have e : exec_instr cfg ge.symbols tf (Pstr RA a (SOimm d)) mid m =
      some ⟨nextinstr mid, m'⟩ := by
    change exec_store cfg .Mint32 (Val.add (mid (IR a)) (Vint d)) (IR RA) mid m = _
    rw [addr]
    simp [exec_store, keep (IR RA) (by decide) rfl, hs]
  refine ⟨_, steps.trans (.cons (pc.calm m rfl) (pc.step e ext) (.refl _)), pc.next rfl, ?_, ?_⟩
  · intro t ne ok
    have := keep t ne ok
    cases t <;> first | contradiction | exact this
  · intro he
    rw [short (eq_of_beq he)]
    rfl

theorem loadind_int_steps (base dst : Ireg) (v : Val) (ext : ExternalCall)
    (h : AtCode ge fb tf rs (loadind_int cfg base ofs dst k))
    (hl : Memory.loadv cfg .Mint32 m (Val.add (rs (IR base)) (Vint ofs)) = some v) :
    ∃ out, Quiet cfg ge ext ⟨rs,m⟩ ⟨out,m⟩ ∧ AtCode ge fb tf out k ∧
      out (IR dst) = v ∧
      ∀ t, t ≠ IR RA → t ≠ IR dst → if_preg t = true → out t = rs t := by
  obtain ⟨mid, a, d, steps, pc, addr, keep, _⟩ :=
    prepare_address (cfg := cfg) (k := k) base RA (fun b n => Pldr dst b (SOimm n))
      (mk_immed_mem_word cfg) ofs m ext h
  have e : exec_instr cfg ge.symbols tf (Pldr dst a (SOimm d)) mid m =
      some ⟨nextinstr (set mid (IR dst) v), m⟩ := by
    change exec_load cfg .Mint32 (Val.add (mid (IR a)) (Vint d)) (IR dst) mid m = _
    rw [addr]
    simp [exec_load, hl]
  refine ⟨_, steps.trans (.cons (pc.calm m rfl) (pc.step e ext) (.refl _)), pc.next rfl, set_same .., ?_⟩
  intro t ne ne' ok
  have := (set_other mid (IR dst) v t ne').trans (keep t ne ok)
  cases t <;> first | contradiction | exact this

end Asmgen
end LCC.ARM
