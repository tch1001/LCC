/-
  A source-position map for ordinary ELF functions. In particular, resolution
  after a branch is relative to the expanded lengths of all earlier fragments,
  including stack instructions and the AL fixup for variadic callees.
-/
import LCC.X86.AsmexpandProof.Frame

namespace LCC.AsmexpandProof

open Asm Asmexpand Asmexpandaux

/-- This map excludes builtins (which can themselves add fresh labels) and
    prologues requiring the split LEA sequence. -/
def supported : Instruction → Bool
  | .Pallocframe size .. => offset_in_range (adjustment size + 8)
  | .Pbuiltin .. => false
  | _ => true

def callFragment (sg : Signature) (i : Instruction) : Asm.code :=
  if sg.sig_cc.cc_vararg.isSome || sg.sig_cc.cc_unproto then
    let (_, fr, _) := next_arg_locations 0 0 0 (proj_sig_args sg)
    [.Pmovl_ri .RAX (I32.repr fr), i]
  else [i]

def fragment (i : Instruction) : Asm.code :=
  match i with
  | .Pallocframe size _ link => prologue size link
  | .Pfreeframe size .. => epilogue size
  | .Pjmp_s _ sg | .Pjmp_r _ sg | .Pcall_s _ sg | .Pcall_r _ sg =>
    callFragment sg i
  | .Pbuiltin .. => []
  | _ => [i]

def translate (c : Asm.code) := c.flatMap fragment

private theorem call_emit (sg : Signature) (i : Instruction) (s : Emitter) :
    (do fixup_funcall sg; emit i : EmitM Unit).run s =
      .ok ((), {s with current_code := (callFragment sg i).reverse ++ s.current_code}) := by
  unfold fixup_funcall fixup_funcall_elf64 callFragment
  split <;> simp only [Archi.win64, Bool.false_eq_true, if_false] <;>
    try contradiction
  all_goals split <;> rfl

private theorem fragment_emitted [InternStringOracle] (s : Emitter) (i : Instruction)
    (hn : s.current_function.fn_sig.sig_cc.cc_vararg.isSome = false)
    (hi : supported i = true) :
    ∃ t, (expand_instruction i).run s = .ok ((), t) ∧
      t.current_code = (fragment i).reverse ++ s.current_code ∧
      t.current_function = s.current_function := by
  unfold fragment
  split
  · exact ⟨_, emit_prologue _ _ hn hi, rfl, rfl⟩
  · exact ⟨_, emit_epilogue _ _ _ hn, rfl, rfl⟩
  · rw [expand_instruction.eq_3]
    exact ⟨_, call_emit _ _ _, rfl, rfl⟩
  · rw [expand_instruction.eq_4]
    exact ⟨_, call_emit _ _ _, rfl, rfl⟩
  · rw [expand_instruction.eq_5]
    exact ⟨_, call_emit _ _ _, rfl, rfl⟩
  · rw [expand_instruction.eq_6]
    exact ⟨_, call_emit _ _ _, rfl, rfl⟩
  · contradiction
  · rw [expand_instruction.eq_16] <;> try assumption
    exact ⟨{s with current_code := i :: s.current_code}, rfl, rfl, rfl⟩

theorem translate_emitted [InternStringOracle] (s : Emitter) (c : Asm.code)
    (hn : s.current_function.fn_sig.sig_cc.cc_vararg.isSome = false)
    (hc : c.all supported = true) :
    ∃ t, (expand_simple expand_instruction c).run s = .ok ((), t) ∧
      t.current_code = (translate c).reverse ++ s.current_code ∧
      t.current_function = s.current_function := by
  induction c generalizing s with
  | nil => exact ⟨s, rfl, rfl, rfl⟩
  | cons i rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hc
    obtain ⟨t, ht, htcode, htf⟩ := fragment_emitted s i hn hc.1
    obtain ⟨u, hu, hucode, huf⟩ := ih t (by rw [htf]; exact hn) hc.2
    refine ⟨u, ?_, ?_, huf.trans htf⟩
    · rw [expand_simple.eq_2, StateT.run_bind, ht]
      · exact hu
      · intro _ _ _ _ _ h
        subst i
        have hbad := hc.1
        contradiction
    · simp [translate, hucode, htcode]

theorem expand_function_exact [CompilerOptions] [InternStringOracle]
    (id : Ident) (f : Asm.Function)
    (hd : debug () = false) (hn : f.fn_sig.sig_cc.cc_vararg.isSome = false)
    (hc : f.fn_code.all supported = true) :
    expand_function {} id f = .ok { f with fn_code := translate f.fn_code } := by
  let s : Emitter := { current_function := f }
  obtain ⟨t, ht, htc, htf⟩ := translate_emitted s _ hn hc
  have h : (do
      set_current_function f
      expand_simple expand_instruction f.fn_code
      get_current_function : EmitM Asm.Function).run' =
      .ok { f with fn_code := translate f.fn_code } := by
    change ((do
      expand_simple expand_instruction f.fn_code
      get_current_function : EmitM Asm.Function).run s).map Prod.fst = _
    rw [StateT.run_bind, ht]
    change Except.ok {t.current_function with fn_code := t.current_code.reverse} = _
    rw [htc, htf]
    simp [s]
  simp only [expand_function, Asmexpandaux.expand, hd, Bool.false_eq_true, if_false, h]

open Asmgenproof

/-- New instruction index of a source position, including all inserted
    instructions in its prefix. -/
def relocate (c : Asm.code) (pos : Int) : Int :=
  (translate (c.take pos.toNat)).length

private theorem relocate_cons (i : Instruction) (c : Asm.code)
    {pos : Int} (hp : 0 ≤ pos) :
    relocate (i :: c) (pos + 1) = (fragment i).length + relocate c pos := by
  have he : (pos + 1).toNat = pos.toNat + 1 := by omega
  simp [relocate, he, translate]

theorem relocate_tail {c rest : Asm.code} {p : Int} (ht : code_tail p c rest) :
    code_tail (relocate c p) (translate c) (translate rest) := by
  have append_tail (pre : Asm.code) {a b : Asm.code} {n : Int}
      (h : code_tail n a b) : code_tail (pre.length + n) (pre ++ a) b := by
    induction pre with
    | nil => simpa using h
    | cons i pre ih =>
      have ht' : code_tail ((pre.length + n) + 1) (i :: (pre ++ a)) b :=
        .code_tail_S _ _ _ _ ih
      simp only [List.length_cons, List.cons_append]
      rwa [show ((↑(pre.length + 1) : Int) + n) = pre.length + n + 1 by omega]
  induction ht with
  | code_tail_0 c =>
    change code_tail 0 _ _
    exact .code_tail_0 _
  | code_tail_S p i c rest h ih =>
    rw [relocate_cons _ _ (code_tail_pos h)]
    exact append_tail _ ih

private theorem no_label_call (sg : Signature) (i : Instruction) (l : label)
    (p : Int) (rest : Asm.code) (hn : is_label l i = false) :
    label_pos l p (callFragment sg i ++ rest) =
      label_pos l (p + (callFragment sg i).length) rest := by
  unfold callFragment
  have hm : ∀ n, is_label l (.Pmovl_ri .RAX n) = false := fun _ => rfl
  split <;> simp [label_pos, hn, hm] <;> congr 1 <;> omega

private theorem label_fragment (i : Instruction) (l : label) (p : Int) (rest : Asm.code)
    (hn : is_label l i = false) :
    label_pos l p (fragment i ++ rest) = label_pos l (p + (fragment i).length) rest := by
  unfold fragment
  split
  · simp [prologue, label_pos, is_label]
    congr 1
    omega
  · simp [epilogue, label_pos, is_label]
  · exact no_label_call _ _ _ _ _ hn
  · exact no_label_call _ _ _ _ _ hn
  · exact no_label_call _ _ _ _ _ hn
  · exact no_label_call _ _ _ _ _ hn
  · simp
  · simp [label_pos, hn]

private theorem label_relocate_aux {l : label} {c : Asm.code} {p pos : Int}
    (h : label_pos l p c = some pos) (q : Int) :
    0 ≤ pos - p ∧
      label_pos l q (translate c) = some (q + relocate c (pos - p)) := by
  induction c generalizing p q with
  | nil => contradiction
  | cons i rest ih =>
    rw [label_pos] at h
    cases hi : is_label l i with
    | true =>
      rw [hi, if_pos rfl] at h
      cases h
      have he := is_label_correct l i
      rw [hi, if_pos rfl] at he
      subst i
      rw [show p + 1 - p = 1 by omega]
      exact ⟨by decide, by simp [translate, fragment, label_pos, is_label, relocate]⟩
    | false =>
      simp only [hi, Bool.false_eq_true, if_false] at h
      obtain ⟨hn, ht⟩ := ih h (q + (fragment i).length)
      have he : translate (i :: rest) = fragment i ++ translate rest := rfl
      refine ⟨by omega, ?_⟩
      rw [he, label_fragment _ _ _ _ hi, ht,
        show pos - p = pos - (p + 1) + 1 by omega, relocate_cons _ _ hn, Int.add_assoc]

/-- Even duplicate labels resolve to the corresponding first occurrence. -/
theorem label_relocate {l : label} {c : Asm.code} {pos : Int}
    (h : label_pos l 0 c = some pos) :
    label_pos l 0 (translate c) = some (relocate c pos) := by
  simpa using (label_relocate_aux h 0).2

/-- The code returned by the actual expander uses the relocated branch PC.
    The two PC values may differ, and the jump leaves both memories alone. -/
theorem jump_simulation [CompilerOptions] [InternStringOracle]
    {id : Ident} {f tf : Asm.Function}
    (hd : debug () = false) (hn : f.fn_sig.sig_cc.cc_vararg.isSome = false)
    (hc : f.fn_code.all supported = true) (he : expand_function {} id f = .ok tf)
    {l : label} {pos : Int} (hl : label_pos l 0 f.fn_code = some pos)
    {rs trs : regset} {b : Block} {o to' : Ptrofs} (m tm : Mem)
    (hp : rs .PC = .Vptr b o) (htp : trs .PC = .Vptr b to') :
    goto_label f l rs m = .Next (Pregmap.set .PC (.Vptr b (POfs.repr pos)) rs) m ∧
    goto_label tf l trs tm = .Next (Pregmap.set .PC
      (.Vptr b (POfs.repr (relocate f.fn_code pos))) trs) tm := by
  rw [expand_function_exact _ _ hd hn hc] at he
  cases he
  simp only [goto_label, hp, htp, hl, label_relocate hl]
  exact ⟨trivial, trivial⟩

end LCC.AsmexpandProof
