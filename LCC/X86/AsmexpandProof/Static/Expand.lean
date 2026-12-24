/-
  The output of `Asmexpand.expand_program` on the programs that the static
  proof covers: ordinary functions without builtins, whose frames keep the
  return address in the highest eight bytes.
-/
import LCC.X86.AsmexpandProof.Static.Shape
import LCC.X86.AsmexpandProof.External

namespace LCC.AsmexpandProof.Static
open Asm Asmexpand Asmexpandaux Ireg

/-- Frames as laid out by `Stacklayout`. -/
def frameOk (size : Int) (ra link : Ptrofs) : Bool :=
  decide (8 ≤ size) && decide (size % 8 = 0) && offset_in_range (adjustment size + 8) &&
    decide (POfs.unsigned ra = size - 8) && decide (POfs.unsigned link + 8 ≤ size - 8)

theorem frameOk_spec {size : Int} {ra link : Ptrofs} (h : frameOk size ra link = true) :
    8 ≤ size ∧ size % 8 = 0 ∧ offset_in_range (adjustment size + 8) = true ∧ POfs.unsigned ra = size - 8 ∧
      POfs.unsigned link + 8 ≤ size - 8 := by
  simp only [frameOk, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

/-- The compiler never keeps the address of an indirect callee in RAX, which
    the expansion may need for the bound on vector registers. -/
def covered : Instruction → Bool
  | .Pallocframe size ra link => frameOk size ra link
  | .Pcall_r r sg | .Pjmp_r r sg => decide (r ≠ RAX) || (fixup sg).isEmpty
  | .Pbuiltin .. => false
  | _ => true

def coveredFunction (f : Asm.Function) : Bool :=
  f.fn_sig.sig_cc.cc_vararg.isNone && f.fn_code.all covered &&
    decide (list_length_z (expandCode f.fn_code) ≤ POfs.max_unsigned)

/-- External functions whose arguments have known places. -/
def okExternal : ExternalFunction → Bool
  | .EF_external _ sg => (Open.places sg).isSome
  | _ => false

def coveredProgram (p : Asm.program) : Bool :=
  p.prog_defs.all fun
    | (_, .Gfun (.Internal f)) => coveredFunction f
    | (_, .Gfun (.External ef)) => okExternal ef
    | _ => true

/-- Effect of an expansion on the state of the emitter. -/
def Emits (c : code) (m : EmitM Unit) : Prop :=
  ∀ s : Emitter, s.current_function.fn_sig.sig_cc.cc_vararg.isSome = false →
    ∃ n, m.run s = .ok ((), { s with current_code := c.reverse ++ s.current_code, current_function_stacksize := n })

theorem emits_one (i : Instruction) : Emits [i] (emit i) := fun s _ => ⟨s.current_function_stacksize, rfl⟩

theorem Emits.bind {c d : code} {m m' : EmitM Unit} (h : Emits c m) (h' : Emits d m') :
    Emits (c ++ d) (do m; m') := by
  intro s hs
  obtain ⟨n, e⟩ := h s hs
  obtain ⟨n', e'⟩ := h' { s with current_code := c.reverse ++ s.current_code, current_function_stacksize := n } hs
  refine ⟨n', ?_⟩
  rw [StateT.run_bind, e]
  refine e'.trans ?_
  rw [List.reverse_append, List.append_assoc]

theorem emits_fixup (sg : Signature) : Emits (fixup sg) (fixup_funcall sg) := by
  show Emits (fixup sg) (fixup_funcall_elf64 sg)
  unfold fixup fixup_funcall_elf64
  split
  · exact emits_one _
  · exact fun s _ => ⟨s.current_function_stacksize, rfl⟩

theorem emits_instruction [InternStringOracle] {i : Instruction} (h : covered i = true) :
    Emits (group i) (expand_instruction i) := by
  cases i
  case Pallocframe size ra link =>
    intro s hs
    exact ⟨_, emit_prologue ra link hs (frameOk_spec h).2.2.1⟩
  case Pfreeframe size ra link =>
    intro s hs
    exact ⟨s.current_function_stacksize, emit_epilogue size ra link hs⟩
  case Pcall_s id sg => exact (emits_fixup sg).bind (emits_one _)
  case Pcall_r r sg => exact (emits_fixup sg).bind (emits_one _)
  case Pjmp_s id sg => exact (emits_fixup sg).bind (emits_one _)
  case Pjmp_r r sg => exact (emits_fixup sg).bind (emits_one _)
  case Pbuiltin => cases h
  all_goals exact emits_one _

theorem emits_code [InternStringOracle] {c : code} (h : ∀ i ∈ c, covered i = true) :
    Emits (expandCode c) (expand_simple expand_instruction c) := by
  induction c with
  | nil => exact fun s _ => ⟨s.current_function_stacksize, rfl⟩
  | cons i c ih =>
    have hi := h i (.head _)
    have := (emits_instruction hi).bind (ih fun j hj => h j (.tail _ hj))
    rw [← expandCode_cons] at this
    cases i <;> first | exact this | cases hi

/-- **The compiler expands a covered function to `expandCode`.** -/
theorem expand_covered [CompilerOptions] [InternStringOracle] (quiet : debug () = false)
    {f : Asm.Function} (h : coveredFunction f = true) (hooks : DebugHooks) (id : Ident) :
    expand_function hooks id f = .ok { f with fn_code := expandCode f.fn_code } := by
  simp only [coveredFunction, Bool.and_eq_true, List.all_eq_true] at h
  have h := h.1
  have ordinary : f.fn_sig.sig_cc.cc_vararg.isSome = false := by
    have := h.1
    cases hv : f.fn_sig.sig_cc.cc_vararg <;> simp_all
  let s : Emitter := { current_function := f }
  obtain ⟨n, e⟩ := emits_code h.2 s ordinary
  have run : (do
      set_current_function f
      expand hooks id (int_reg_to_dwarf RSP) preg_to_dwarf expand_instruction f.fn_code
      get_current_function : EmitM Function).run {} =
      (get_current_function : EmitM Function).run
        { s with current_code := (expandCode f.fn_code).reverse ++ s.current_code, current_function_stacksize := n } := by
    unfold expand
    rw [quiet]
    show StateT.run (expand_simple expand_instruction f.fn_code >>= fun _ => get_current_function) s = _
    rw [StateT.run_bind, e]
    rfl
  unfold expand_function
  simp only [EmitM.run', run]
  show Res.ok { f with fn_code := ((expandCode f.fn_code).reverse ++ []).reverse } = _
  rw [List.append_nil, List.reverse_reverse]

end LCC.AsmexpandProof.Static
