/-
  Expansion of x86-64 code as a function on lists: every instruction has a
  replacement, and positions in the expanded code correspond to positions in
  the code before the expansion. `expandsTo` compares this with the output of
  the compiler.
-/
import LCC.X86.AsmexpandProof.Frame
import LCC.X86.AsmexpandProof.External

namespace LCC.AsmexpandProof.Static
open Asm Asmexpand Ireg Smallstep
open Asmgenproof (code_tail code_tail_next_int code_tail_bounds_1 find_instr_tail is_tail_code_tail find_label
  label_pos_code_tail exec_straight)

/-- For variadic functions RAX bounds the number of vector registers with arguments. -/
def fixup (sg : Signature) : code :=
  if sg.sig_cc.cc_vararg.isSome || sg.sig_cc.cc_unproto then
    [.Pmovl_ri RAX (I32.repr (next_arg_locations 0 0 0 (proj_sig_args sg)).2.1)]
  else []

/-- The replacement of an instruction. -/
def group : Instruction → code
  | .Pallocframe size _ link => prologue size link
  | .Pfreeframe size _ _ => epilogue size
  | .Pcall_s id sg => fixup sg ++ [.Pcall_s id sg]
  | .Pcall_r r sg => fixup sg ++ [.Pcall_r r sg]
  | .Pjmp_s id sg => fixup sg ++ [.Pjmp_s id sg]
  | .Pjmp_r r sg => fixup sg ++ [.Pjmp_r r sg]
  | i => [i]

def expandCode (c : code) : code := c.flatMap group

theorem expandCode_cons (i : Instruction) (c : code) : expandCode (i :: c) = group i ++ expandCode c :=
  List.flatMap_cons

theorem expandCode_append (c d : code) : expandCode (c ++ d) = expandCode c ++ expandCode d :=
  List.flatMap_append

theorem expandCode_tail {k c : code} (h : k <:+ c) : expandCode k <:+ expandCode c := by
  obtain ⟨p, rfl⟩ := h
  exact ⟨expandCode p, (expandCode_append _ _).symm⟩

/-- Instructions which stand for themselves and have the same effect before
    and after the expansion. -/
def plain : Instruction → Bool
  | .Pallocframe .. | .Pfreeframe .. | .Pcall_s .. | .Pcall_r .. | .Pjmp_s .. | .Pjmp_r .. | .Pret
  | .Pbuiltin .. | .Plabel _ => false
  | _ => true

theorem expandCode_plain {p : code} (h : ∀ i ∈ p, plain i = true) : expandCode p = p := by
  induction p with
  | nil => rfl
  | cons i p ih =>
    rw [expandCode_cons, ih fun j hj => h j (.tail _ hj)]
    have := h i (.head _)
    cases i <;> first | rfl | cases this

/-- Instructions which only the expansion emits are undefined before it. -/
theorem exec_plain {ge : genv} {f : Asm.Function} {i : Instruction} {rs rs' : regset} {m m' : Mem}
    (h : exec_instr ge f i rs m = .Next rs' m') (p : plain i = true) : exec ge f i rs m = .Next rs' m' := by
  cases i
  case Pcfi_adjust | Pnop | Pbswap16 | Pbswap32 | Pbswap64 | Psqrtsd | Pmovb_rm | Pmovw_rm | Prep_movsl | Pmovsb |
      Pmovsw | Psubq_ri => exact nomatch (show Outcome.Stuck = _ from h)
  all_goals first | (cases p; done) | exact h

/-! ## Labels -/

theorem find_label_append {l : label} {p k : code} (h : ∀ i ∈ p, is_label l i = false) :
    find_label l (p ++ k) = find_label l k := by
  induction p with
  | nil => rfl
  | cons i p ih =>
    rw [List.cons_append, find_label, h i (.head _)]
    exact ih fun j hj => h j (.tail _ hj)

theorem group_label (l : label) (i : Instruction) (h : is_label l i = false) :
    ∀ j ∈ group i, is_label l j = false := by
  have fix : ∀ sg, ∀ j ∈ fixup sg, is_label l j = false := by
    intro sg j hj
    unfold fixup at hj
    split at hj
    · cases List.mem_singleton.mp hj
      rfl
    · cases hj
  intro j hj
  cases i <;> simp only [group, prologue, epilogue, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false] at hj
  all_goals first
    | (cases hj; exact h)
    | (rcases hj with hj | rfl
       · exact fix _ _ hj
       · rfl)
    | (rcases hj with rfl | rfl | rfl | rfl <;> rfl)
    | (subst hj; rfl)

theorem find_label_expand (l : label) (c : code) :
    find_label l (expandCode c) = (find_label l c).map expandCode := by
  induction c with
  | nil => rfl
  | cons i c ih =>
    rw [expandCode_cons]
    cases h : is_label l i with
    | true =>
      cases i <;> try cases h
      next l' => simp [group, find_label, h]
    | false =>
      rw [find_label_append (group_label l i h), ih, find_label, h]
      rfl

/-! ## Positions -/

/-- `rs` is in the function at `fb`, at the replacement of `k`. -/
def At (ge : genv) (xf : Asm.Function) (fb : Block) (rs : regset) (k : code) : Prop :=
  Genv.find_funct_ptr ge fb = some (.Internal xf) ∧ list_length_z xf.fn_code ≤ POfs.max_unsigned ∧
    ∃ o, rs .PC = .Vptr fb o ∧ code_tail (POfs.unsigned o) xf.fn_code (expandCode k)

variable {F : Open.Meaning} {ge : genv} {xf : Asm.Function} {fb : Block} {rs rs' : regset} {m m' : Mem} {k : code}

theorem At.congr (h : At ge xf fb rs k) (e : rs' .PC = rs .PC) : At ge xf fb rs' k := by
  obtain ⟨hf, len, o, hp, ht⟩ := h
  exact ⟨hf, len, o, e.trans hp, ht⟩

theorem Straight.open_steps {c : code} (h : Straight ge xf c rs m rs' m') {o : Ptrofs} {rest : code}
    (hlen : list_length_z xf.fn_code ≤ POfs.max_unsigned) (hp : rs .PC = .Vptr fb o)
    (hf : Genv.find_funct_ptr ge fb = some (.Internal xf))
    (ht : code_tail (POfs.unsigned o) xf.fn_code (c ++ rest)) :
    Plus (Open.Step F) ge (.State rs m) E0 (.State rs' m') ∧
    ∃ o', rs' .PC = .Vptr fb o' ∧ code_tail (POfs.unsigned o') xf.fn_code rest := by
  induction h generalizing o with
  | one he hn =>
    exact ⟨plus_one _ (Open.tick_closed (fetch_step hp hf (find_instr_tail ht) he).2),
      POfs.add o POfs.one, by simpa [hp, Val.offset_ptr] using hn, code_tail_next_int hlen ht⟩
  | cons he hn _ ih =>
    obtain ⟨steps, after⟩ := ih (o := POfs.add o POfs.one)
      (by simpa [hp, Val.offset_ptr] using hn) (code_tail_next_int hlen ht)
    exact ⟨plus_left' _ (Open.tick_closed (fetch_step hp hf (find_instr_tail ht) he).2) steps rfl, after⟩

/-- Run the replacement of one instruction. -/
theorem At.group {i : Instruction} (h : At ge xf fb rs (i :: k)) (run : Straight ge xf (Static.group i) rs m rs' m') :
    Plus (Open.Step F) ge (.State rs m) E0 (.State rs' m') ∧ At ge xf fb rs' k := by
  obtain ⟨hf, len, o, hp, ht⟩ := h
  rw [expandCode_cons] at ht
  obtain ⟨steps, after⟩ := Straight.open_steps run len hp hf ht
  exact ⟨steps, hf, len, after⟩

/-- Run plain instructions in front of `k`. -/
theorem At.plain {p : code} (h : At ge xf fb rs (p ++ k)) (hp : ∀ i ∈ p, Static.plain i = true)
    (run : exec_straight ge xf (p ++ k) rs m k rs' m') :
    Plus (Open.Step F) ge (.State rs m) E0 (.State rs' m') ∧ At ge xf fb rs' k := by
  have short : ∀ {c c' : code} {rs m rs' m'}, exec_straight ge xf c rs m c' rs' m' → c'.length < c.length := by
    intro c c' rs m rs' m' h
    induction h with
    | exec_straight_one => simp
    | exec_straight_step _ _ _ ih => simp only [List.length_cons]; omega
  suffices ∀ {c : code} {rs m k rs' m'}, exec_straight ge xf c rs m k rs' m' → ∀ {p : code}, c = p ++ k →
      (∀ i ∈ p, Static.plain i = true) → Straight ge xf p rs m rs' m' by
    obtain ⟨hf, len, o, hpc, ht⟩ := h
    rw [expandCode_append, expandCode_plain hp] at ht
    obtain ⟨steps, after⟩ := Straight.open_steps (this run rfl hp) len hpc hf ht
    exact ⟨steps, hf, len, after⟩
  clear h hp run
  intro c rs m k rs' m' run
  induction run with
  | @exec_straight_one i c _ _ _ _ he hn =>
    intro p e hp
    match p with
    | [] => exact absurd (congrArg List.length e) (by simp)
    | i' :: p =>
      obtain ⟨rfl, e'⟩ := List.cons.inj e
      obtain rfl : p = [] := by
        have := congrArg List.length e'
        exact List.length_eq_zero_iff.mp (by
          rw [show List.length (p.append _) = _ from List.length_append] at this
          omega)
      exact .one (exec_plain he (hp _ (.head _))) hn
  | @exec_straight_step i c c' _ _ _ _ _ _ he hn rest ih =>
    intro p e hp
    match p with
    | [] =>
      have := short rest
      have := congrArg List.length e
      simp only [List.length_cons, List.nil_append] at this
      omega
    | i' :: p =>
      obtain ⟨rfl, e'⟩ := List.cons.inj e
      exact .cons (exec_plain he (hp _ (.head _))) hn (ih e' fun j hj => hp j (.tail _ hj))

/-- One instruction, wherever it goes. -/
theorem At.step {i : Instruction} (h : At ge xf fb rs (i :: k)) (one : Static.group i = [i])
    (he : exec ge xf i rs m = .Next rs' m') : Open.Step F ge (.State rs m) E0 (.State rs' m') := by
  obtain ⟨hf, len, o, hp, ht⟩ := h
  rw [expandCode_cons, one] at ht
  exact Open.tick_closed (fetch_step hp hf (find_instr_tail ht) he).2

/-- A jump to a label. -/
theorem At.goto {l : label} {c c' : code} (h : At ge xf fb rs k) (code : xf.fn_code = expandCode c)
    (find : find_label l c = some c') :
    ∃ rs', goto_label xf l rs m = .Next rs' m ∧ At ge xf fb rs' c' ∧ ∀ r, r ≠ .PC → rs' r = rs r := by
  obtain ⟨hf, len, o, hp, _⟩ := h
  have find' : find_label l xf.fn_code = some (expandCode c') := by
    rw [code, find_label_expand, find]
    rfl
  obtain ⟨pos, hpos, tail, lo, hi⟩ := label_pos_code_tail (pos := 0) find'
  have hu : POfs.unsigned (POfs.repr pos) = pos := by
    refine I64.unsigned_repr pos (by omega) ?_
    have : pos ≤ POfs.max_unsigned := by omega
    simpa [POfs.max_unsigned] using this
  refine ⟨Pregmap.set .PC (.Vptr fb (POfs.repr pos)) rs, ?_, ⟨hf, len, _, Pregmap.gss .., ?_⟩,
    fun r hr => Pregmap.gso _ _ _ _ hr⟩
  · simp [goto_label, hpos, hp]
  · rw [hu]
    simpa using tail

theorem code_tail_length {p : Int} {c k : code} (h : code_tail p c k) : (k.length : Int) + p = c.length := by
  induction h with
  | code_tail_0 => omega
  | code_tail_S _ _ _ _ _ ih => simp only [List.length_cons]; omega

/-- Positions of the same tail are the same. -/
theorem code_tail_unique {p q : Int} {c k : code} (h : code_tail p c k) (h' : code_tail q c k) : p = q := by
  have := code_tail_length h
  have := code_tail_length h'
  omega

end LCC.AsmexpandProof.Static
