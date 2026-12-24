/-
  Expansion of x86-64 code as a function on lists: every instruction has a
  replacement, and positions in the expanded code correspond to positions in
  the code before the expansion. `expandsTo` compares this with the output of
  the compiler.
-/
import LCC.X86.AsmexpandProof.Frame
import LCC.X86.AsmexpandProof.Static.Builtin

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
  | .Pbuiltin ef args res => (inline ef args res).getD [.Pbuiltin ef args res]
  | i => [i]

/-- Where the pieces of small copies start in the replacement. -/
def marksOf : Instruction → List Bool
  | i@(.Pbuiltin ef _ _) => if small ef then alternate (group i) else (group i).map fun _ => false
  | i => (group i).map fun _ => false

theorem marksOf_length (i : Instruction) : (marksOf i).length = (group i).length := by
  unfold marksOf
  split
  · split
    · exact alternate_length _
    · exact List.length_map _
  · exact List.length_map _

def expandCode (c : code) : code := c.flatMap group

theorem expandCode_cons (i : Instruction) (c : code) : expandCode (i :: c) = group i ++ expandCode c :=
  List.flatMap_cons

theorem expandCode_append (c d : code) : expandCode (c ++ d) = expandCode c ++ expandCode d :=
  List.flatMap_append

def expandMarks (c : code) : List Bool := c.flatMap marksOf

theorem expandMarks_cons (i : Instruction) (c : code) : expandMarks (i :: c) = marksOf i ++ expandMarks c :=
  List.flatMap_cons

theorem expandMarks_append (c d : code) : expandMarks (c ++ d) = expandMarks c ++ expandMarks d :=
  List.flatMap_append

theorem expandMarks_length (c : code) : (expandMarks c).length = (expandCode c).length := by
  induction c with
  | nil => rfl
  | cons i c ih => rw [expandMarks_cons, expandCode_cons, List.length_append, List.length_append, ih, marksOf_length]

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

theorem marks_plain {i : Instruction} (h : plain i = true) : marksOf i = (group i).map fun _ => false := by
  cases i <;> first | rfl | cases h

theorem expandMarks_plain {p : code} (h : ∀ i ∈ p, plain i = true) : expandMarks p = p.map fun _ => false := by
  induction p with
  | nil => rfl
  | cons i p ih =>
    rw [expandMarks_cons, ih fun j hj => h j (.tail _ hj), marks_plain (h i (.head _))]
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

private theorem smallCopy_label (l : label) (ws : List Nat) (a b : addrmode) :
    ∀ j ∈ smallCopy a b ws, is_label l j = false := by
  induction ws generalizing a b with
  | nil => exact fun _ h => nomatch h
  | cons w ws ih =>
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · unfold piece; split <;> rfl
    rcases List.mem_cons.mp hj with rfl | hj
    · unfold piece; split <;> rfl
    · exact ih _ _ j hj

private theorem largeCopy_label (l : label) {n : Nat} {s d : BuiltinArg preg} {sa da : addrmode} :
    ∀ j ∈ largeCopy n s d sa da, is_label l j = false := by
  have pt : ∀ r a am, ∀ j ∈ point r a am, is_label l j = false := by
    intro r a am j hj
    unfold point at hj
    split at hj
    · cases hj
    · cases List.mem_singleton.mp hj
      rfl
  intro j hj
  unfold largeCopy at hj
  simp only [List.mem_append, List.mem_cons] at hj
  rcases hj with h | h | rfl | rfl | h | h
  · exact pt _ _ _ _ h
  · exact pt _ _ _ _ h
  · rfl
  · rfl
  · split at h
    · cases List.mem_singleton.mp h
      rfl
    · cases h
  · split at h
    · cases List.mem_singleton.mp h
      rfl
    · cases h

private theorem loadOf_label (l : label) {ch : MemoryChunk} {r : preg} {a : addrmode} {i : Instruction}
    (h : loadOf ch r a = some i) : is_label l i = false := by
  unfold loadOf at h
  split at h <;> cases h <;> rfl

private theorem storeOf_label (l : label) {ch : MemoryChunk} {r : preg} {a : addrmode} {i : Instruction}
    (h : storeOf ch r a = some i) : is_label l i = false := by
  unfold storeOf at h
  split at h <;> cases h <;> rfl

private theorem moveTo_label (l : label) {r s : ireg} : ∀ j ∈ moveTo r s, is_label l j = false := by
  intro j hj
  unfold moveTo at hj
  split at hj
  · cases List.mem_singleton.mp hj
    rfl
  · cases hj

/-- Builtins put no label into the code. -/
theorem inline_label (l : label) {ef : ExternalFunction} {args : List (BuiltinArg preg)} {res : BuiltinRes preg}
    {j : Instruction} (hj : j ∈ (inline ef args res).getD [.Pbuiltin ef args res]) : is_label l j = false := by
  cases e : inline ef args res with
  | none =>
    rw [e] at hj
    cases List.mem_singleton.mp hj
    rfl
  | some c =>
    rw [e] at hj
    have hj : j ∈ c := hj
    unfold inline at e
    split at e
    · split at e <;> try contradiction
      split at e <;> try contradiction
      split at e
      · split at e <;> try contradiction
        cases e
        exact smallCopy_label _ _ _ _ _ hj
      · split at e <;> try contradiction
        cases e
        exact largeCopy_label _ _ hj
    · split at e <;> try contradiction
      split at e <;> try contradiction
      cases e
      cases List.mem_singleton.mp hj
      rfl
    · split at e <;> try contradiction
      all_goals
        split at e <;> try contradiction
        cases e
        rcases List.mem_append.mp hj with hj | hj
        · exact moveTo_label _ _ hj
        · cases List.mem_singleton.mp hj
          rfl
    · split at e <;> try contradiction
      obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.mp e
      cases List.mem_singleton.mp hj
      exact loadOf_label _ hi
    · split at e <;> try contradiction
      obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.mp e
      cases List.mem_singleton.mp hj
      exact storeOf_label _ hi
    · contradiction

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
    | exact inline_label l hj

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

theorem code_tail_length {p : Int} {c k : code} (h : code_tail p c k) : (k.length : Int) + p = c.length := by
  induction h with
  | code_tail_0 => omega
  | code_tail_S _ _ _ _ _ ih => simp only [List.length_cons]; omega

/-- Positions of the same tail are the same. -/
theorem code_tail_unique {p q : Int} {c k : code} (h : code_tail p c k) (h' : code_tail q c k) : p = q := by
  have := code_tail_length h
  have := code_tail_length h'
  omega

/-- From the offset `o` of the block `fb` on, the code is `c`, with the marks `ms`. -/
structure Here (H : Raw.Marks) (fb : Block) (xf : Asm.Function) (o : Ptrofs) (c : code) (ms : List Bool) : Prop where
  tail : code_tail (POfs.unsigned o) xf.fn_code c
  marks : ∀ n : Nat, H fb (POfs.unsigned o + n) = ms.getD n false

/-- `xf`, at the block `fb`, is the replacement of `c`. -/
structure Image (H : Raw.Marks) (fb : Block) (xf : Asm.Function) (c : code) : Prop where
  text : xf.fn_code = expandCode c
  marks : ∀ n : Nat, H fb n = (expandMarks c).getD n false

/-- `rs` is in the function at `fb`, at the replacement of `k`. -/
def At (H : Raw.Marks) (ge : genv) (xf : Asm.Function) (fb : Block) (rs : regset) (k : code) : Prop :=
  Genv.find_funct_ptr ge fb = some (.Internal xf) ∧ list_length_z xf.fn_code ≤ POfs.max_unsigned ∧
    ∃ o, rs .PC = .Vptr fb o ∧ Here H fb xf o (expandCode k) (expandMarks k)

variable {F : Open.Meaning} {H : Raw.Marks} {ge : genv} {xf : Asm.Function} {fb : Block} {rs rs' : regset} {m m' : Mem}
    {k : code}

theorem Here.next {o : Ptrofs} {i : Instruction} {c : code} {x : Bool} {ms : List Bool} (h : Here H fb xf o (i :: c) (x :: ms))
    (len : list_length_z xf.fn_code ≤ POfs.max_unsigned) :
    Here H fb xf (POfs.add o POfs.one) c ms ∧ POfs.unsigned (POfs.add o POfs.one) = POfs.unsigned o + 1 := by
  have tail := code_tail_next_int len h.tail
  have e : POfs.unsigned (POfs.add o POfs.one) = POfs.unsigned o + 1 := by
    have := code_tail_length tail
    have := code_tail_length h.tail
    simp only [List.length_cons] at this
    omega
  refine ⟨⟨tail, fun n => ?_⟩, e⟩
  have := h.marks (n + 1)
  rw [e, Int.add_assoc, Int.add_comm 1]
  exact this

/-- A step at a position without a mark. -/
theorem Here.step {o : Ptrofs} {i : Instruction} {c : code} {ms : List Bool} (h : Here H fb xf o (i :: c) (false :: ms))
    (hp : rs .PC = .Vptr fb o) (hf : Genv.find_funct_ptr ge fb = some (.Internal xf))
    (he : exec ge xf i rs m = .Next rs' m') : Raw.Step F H ge (.State rs m) E0 (.State rs' m') := by
  have un : Raw.copyAt H ge rs = none := by
    refine Raw.copyAt_none fun b o' e => ?_
    cases hp.symm.trans e
    simpa using h.marks 0
  refine (Raw.tick_open un).trans ?_
  exact Open.tick_closed (fetch_step hp hf (find_instr_tail h.tail) he).2

theorem At.congr (h : At H ge xf fb rs k) (e : rs' .PC = rs .PC) : At H ge xf fb rs' k := by
  obtain ⟨hf, len, o, hp, ht⟩ := h
  exact ⟨hf, len, o, e.trans hp, ht⟩

theorem Straight.raw_steps {c : code} (h : Straight ge xf c rs m rs' m') {o : Ptrofs} {rest : code} {ms : List Bool}
    (hlen : list_length_z xf.fn_code ≤ POfs.max_unsigned) (hp : rs .PC = .Vptr fb o)
    (hf : Genv.find_funct_ptr ge fb = some (.Internal xf))
    (ht : Here H fb xf o (c ++ rest) (c.map (fun _ => false) ++ ms)) :
    Plus (Raw.Step F H) ge (.State rs m) E0 (.State rs' m') ∧
    ∃ o', rs' .PC = .Vptr fb o' ∧ Here H fb xf o' rest ms := by
  induction h generalizing o with
  | one he hn =>
    exact ⟨plus_one _ (ht.step hp hf he),
      POfs.add o POfs.one, by simpa [hp, Val.offset_ptr] using hn, (ht.next hlen).1⟩
  | cons he hn _ ih =>
    obtain ⟨steps, after⟩ := ih (o := POfs.add o POfs.one)
      (by simpa [hp, Val.offset_ptr] using hn) (ht.next hlen).1
    exact ⟨plus_left' _ (ht.step hp hf he) steps rfl, after⟩

/-- Run the replacement of one instruction without marks. -/
theorem At.group {i : Instruction} (h : At H ge xf fb rs (i :: k)) (run : Straight ge xf (Static.group i) rs m rs' m')
    (un : marksOf i = (Static.group i).map fun _ => false) :
    Plus (Raw.Step F H) ge (.State rs m) E0 (.State rs' m') ∧ At H ge xf fb rs' k := by
  obtain ⟨hf, len, o, hp, ht⟩ := h
  rw [expandCode_cons, expandMarks_cons, un] at ht
  obtain ⟨steps, after⟩ := Straight.raw_steps run len hp hf ht
  exact ⟨steps, hf, len, after⟩

/-- An instruction that stands for itself has no mark. -/
theorem marks_one {i : Instruction} (one : Static.group i = [i]) : marksOf i = [false] := by
  unfold marksOf
  split
  · split <;> rw [one] <;> rfl
  · rw [one]; rfl

/-- Run plain instructions in front of `k`. -/
theorem At.plain {p : code} (h : At H ge xf fb rs (p ++ k)) (hp : ∀ i ∈ p, Static.plain i = true)
    (run : exec_straight ge xf (p ++ k) rs m k rs' m') :
    Plus (Raw.Step F H) ge (.State rs m) E0 (.State rs' m') ∧ At H ge xf fb rs' k := by
  have short : ∀ {c c' : code} {rs m rs' m'}, exec_straight ge xf c rs m c' rs' m' → c'.length < c.length := by
    intro c c' rs m rs' m' h
    induction h with
    | exec_straight_one => simp
    | exec_straight_step _ _ _ ih => simp only [List.length_cons]; omega
  suffices ∀ {c : code} {rs m k rs' m'}, exec_straight ge xf c rs m k rs' m' → ∀ {p : code}, c = p ++ k →
      (∀ i ∈ p, Static.plain i = true) → Straight ge xf p rs m rs' m' by
    obtain ⟨hf, len, o, hpc, ht⟩ := h
    rw [expandCode_append, expandCode_plain hp, expandMarks_append, expandMarks_plain hp] at ht
    obtain ⟨steps, after⟩ := Straight.raw_steps (this run rfl hp) len hpc hf ht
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
theorem At.step {i : Instruction} (h : At H ge xf fb rs (i :: k)) (one : Static.group i = [i])
    (he : exec ge xf i rs m = .Next rs' m') : Raw.Step F H ge (.State rs m) E0 (.State rs' m') := by
  obtain ⟨hf, len, o, hp, ht⟩ := h
  rw [expandCode_cons, expandMarks_cons, marks_one one, one] at ht
  exact ht.step hp hf he

theorem find_label_split {l : label} {c c' : code} (h : find_label l c = some c') : ∃ p, c = p ++ c' := by
  induction c with
  | nil => cases h
  | cons i c ih =>
    rw [find_label] at h
    split at h
    · cases h
      exact ⟨[i], rfl⟩
    · obtain ⟨p, rfl⟩ := ih h
      exact ⟨i :: p, rfl⟩

/-- A position in the replacement of a function. -/
theorem Image.here {p k : code} (h : Image H fb xf (p ++ k)) {o : Ptrofs}
    (e : code_tail (POfs.unsigned o) xf.fn_code (expandCode k)) : Here H fb xf o (expandCode k) (expandMarks k) := by
  refine ⟨e, fun n => ?_⟩
  have l := code_tail_length e
  rw [h.text, expandCode_append, List.length_append] at l
  have o' : POfs.unsigned o = ((expandCode p).length : Int) := by omega
  rw [o', show ((expandCode p).length : Int) + n = (((expandCode p).length + n : Nat) : Int) by omega, h.marks,
    expandMarks_append]
  simp only [List.getD_eq_getElem?_getD, ← expandMarks_length]
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]

/-- A jump to a label. -/
theorem At.goto {l : label} {c c' : code} (h : At H ge xf fb rs k) (code : Image H fb xf c)
    (find : find_label l c = some c') :
    ∃ rs', goto_label xf l rs m = .Next rs' m ∧ At H ge xf fb rs' c' ∧ ∀ r, r ≠ .PC → rs' r = rs r := by
  obtain ⟨hf, len, o, hp, _⟩ := h
  have find' : find_label l xf.fn_code = some (expandCode c') := by
    rw [code.text, find_label_expand, find]
    rfl
  obtain ⟨pos, hpos, tail, lo, hi⟩ := label_pos_code_tail (pos := 0) find'
  have hu : POfs.unsigned (POfs.repr pos) = pos := by
    refine I64.unsigned_repr pos (by omega) ?_
    have : pos ≤ POfs.max_unsigned := by omega
    simpa [POfs.max_unsigned] using this
  obtain ⟨p, rfl⟩ := find_label_split find
  refine ⟨Pregmap.set .PC (.Vptr fb (POfs.repr pos)) rs, ?_, ⟨hf, len, _, Pregmap.gss .., code.here ?_⟩,
    fun r hr => Pregmap.gso _ _ _ _ hr⟩
  · simp [goto_label, hpos, hp]
  · rw [hu]
    simpa using tail

end LCC.AsmexpandProof.Static
