/-
  Mach states and states of the expanded code: programs, return addresses,
  stack frames and the bytes of stack in use.
-/
import LCC.X86.AsmexpandProof.Static.Expand
import LCC.X86.AsmexpandProof.Static.Memory

namespace LCC.AsmexpandProof.Static
open Asm Asmgen Asmexpandaux Smallstep Ireg
open Asmgenproof (code_tail is_tail_code_tail code_tail_bounds_1)

/-! ## Programs -/

/-- Where the pieces of small copies start in the expansion of `p`. -/
def marks (p : Asm.program) : Raw.Marks := fun b o =>
  match Genv.find_funct_ptr (Genv.globalenv p) b with
  | some (.Internal f) => (expandMarks f.fn_code).getD o.toNat false
  | _ => false

theorem marks_image {p : Asm.program} {b : Block} {f xf : Asm.Function}
    (h : Genv.find_funct_ptr (Genv.globalenv p) b = some (.Internal f)) (e : xf.fn_code = expandCode f.fn_code) :
    Image (marks p) b xf f.fn_code := by
  refine ⟨e, fun n => ?_⟩
  unfold marks
  rw [h]
  rfl

/-- The marks of a function, for programs that compute with them. -/
theorem marks_code {p : Asm.program} {b : Block} {f : Asm.function} (h : Genv.find_funct_ptr (Genv.globalenv p) b = some (.Internal f))
    (o : Int) : marks p b o = (expandMarks f.fn_code).getD o.toNat false := by
  simp only [marks, h]

/-- The program has no small copy of a structure. -/
def wholeValues (p : Asm.program) : Bool :=
  p.prog_defs.all fun
    | (_, .Gfun (.Internal f)) => f.fn_code.all fun i => (marksOf i).all (!·)
    | _ => true

theorem marks_nowhere {p : Asm.program} (h : wholeValues p = true) : marks p = Raw.nowhere := by
  funext b o
  unfold marks
  split
  · next f hf =>
    obtain ⟨id, mem⟩ := Genv.find_funct_ptr_inversion p hf
    have whole : (f.fn_code.all fun i => (marksOf i).all (!·)) = true := List.all_eq_true.mp h _ mem
    cases e : (expandMarks f.fn_code)[o.toNat]? with
    | none => simp [List.getD_eq_getElem?_getD, e, Raw.nowhere]
    | some x =>
      obtain ⟨i, hi, hx⟩ := List.mem_flatMap.mp (List.mem_of_getElem? e)
      have := List.all_eq_true.mp (List.all_eq_true.mp whole i hi) x hx
      cases x with
      | false => simp [List.getD_eq_getElem?_getD, e, Raw.nowhere]
      | true => cases this
  · rfl

/-- No global variable is volatile. -/
def Still (p : Mach.program) : Prop := ∀ b, Genv.block_is_volatile (Genv.globalenv p) b = false

/-- The proof covers the instruction in this program. -/
def Within (p : Mach.program) (i : Instruction) : Prop := covered i = true ∧ (watched i = true → Still p)

/-- `xp` is the expansion of the assembly generated for `p`, and `H` marks its small copies. -/
structure Linked (p : Mach.program) (H : Raw.Marks) (xp : Asm.program) : Prop where
  symbols : ∀ id, Genv.find_symbol (Genv.globalenv xp) id = Genv.find_symbol (Genv.globalenv p) id
  senv : Senv.equiv (Genv.to_senv (Genv.globalenv p)) (Genv.to_senv (Genv.globalenv xp))
  internal : ∀ b f, Genv.find_funct_ptr (Genv.globalenv p) b = some (.Internal f) →
    ∃ tf xf, transf_function f = .ok tf ∧ coveredFunction tf = true ∧ Image H b xf tf.fn_code ∧
      Genv.find_funct_ptr (Genv.globalenv xp) b = some (.Internal xf) ∧ ∀ i ∈ tf.fn_code, watched i = true → Still p
  external : ∀ b ef, Genv.find_funct_ptr (Genv.globalenv p) b = some (.External ef) →
    Genv.find_funct_ptr (Genv.globalenv xp) b = some (.External ef)
  initial : ∀ m, Genv.init_mem p = some m → Genv.init_mem xp = some m
  narrow : ∀ m, Genv.init_mem p = some m → ∀ b x k pm, Mem.perm m b x k pm → x < POfs.max_unsigned
  main : xp.prog_main = p.prog_main
  next : (Genv.globalenv xp).genv_next = (Genv.globalenv p).genv_next

private theorem senv_trans {a b c : Senv.T} (h : Senv.equiv a b) (h' : Senv.equiv b c) : Senv.equiv a c :=
  ⟨fun id => (h'.1 id).trans (h.1 id), fun id => (h'.2.1 id).trans (h.2.1 id),
    fun b => (h'.2.2 b).trans (h.2.2 b)⟩

/-- Every block of the global environment has a definition. -/
theorem defined_blocks {F V : Type} (l : List (Ident × Globdef F V)) (ge : Genv.T F V)
    (h : ∀ b, Pos.lt b ge.genv_next → ∃ g, Genv.find_def ge b = some g) :
    ∀ b, Pos.lt b (Genv.add_globals ge l).genv_next → ∃ g, Genv.find_def (Genv.add_globals ge l) b = some g := by
  induction l generalizing ge with
  | nil => exact h
  | cons x l ih =>
    refine ih (Genv.add_global ge x) fun b hb => ?_
    by_cases e : b = ge.genv_next
    · subst e
      exact ⟨x.2, PTree.gss _ _ _⟩
    · obtain ⟨g, hg⟩ := h b (by
        rcases Pos.lt_succ_inv hb with h | h
        · exact h
        · exact absurd h e)
      exact ⟨g, (PTree.gso _ _ _ _ e).trans hg⟩

/-- No global reaches the end of the address space. -/
theorem narrow_memory {p : Asm.program} (cover : coveredProgram p = true) {m : Mem}
    (h : Genv.init_mem p = some m) : ∀ b x k pm, Mem.perm m b x k pm → x < POfs.max_unsigned := by
  intro b x k pm hp
  have hb : Pos.lt b (Genv.globalenv p).genv_next := by
    rw [Genv.init_mem_genv_next p h]
    exact Mem.perm_valid_block _ _ _ _ _ hp
  obtain ⟨g, hg⟩ := defined_blocks p.prog_defs (Genv.empty_genv p.prog_public) (fun b hb => absurd (show b.toNat < 1 from hb) (Nat.not_lt.mpr (Pos.toNat_pos b))) b hb
  have hg : Genv.find_def (Genv.globalenv p) b = some g := hg
  cases g with
  | Gfun f =>
    have := ((Genv.init_mem_characterization_2 p (Genv.find_funct_ptr_iff.mpr hg) h).2 _ _ _ hp).1
    subst this
    decide
  | Gvar v =>
    have := ((Genv.init_mem_characterization p (Genv.find_var_info_iff.mpr hg) h).2.1 _ _ _ hp).2.1
    obtain ⟨id, mem⟩ := Genv.find_def_inversion p hg
    have := of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp cover).1 _ mem)
    omega

theorem still {p : Asm.program} (h : p.prog_defs.all (fun
    | (_, .Gvar v) => !v.gvar_volatile
    | _ => true) = true) (b : Block) : Genv.block_is_volatile (Genv.globalenv p) b = false := by
  cases hb : Genv.block_is_volatile (Genv.globalenv p) b with
  | false => rfl
  | true =>
    unfold Genv.block_is_volatile at hb
    split at hb <;> try contradiction
    next v hv =>
    obtain ⟨id, hm⟩ := Genv.find_def_inversion _ (Genv.find_var_info_iff.mp hv)
    have := List.all_eq_true.mp h _ hm
    simp only [hb, Bool.not_true, Bool.false_eq_true] at this

/-- **The compiler's output is linked to its Mach program.** -/
theorem linked [CompilerOptions] [InternStringOracle] (quiet : debug () = false) {hooks : DebugHooks}
    {p : Mach.program} {tp xp : Asm.program} (mg : Asmgenproof.match_prog p tp) (cover : coveredProgram tp = true)
    (exp : Asmexpand.expand_program hooks tp = .ok xp) : Linked p (marks tp) xp := by
  let R : Asm.program → Asm.fundef → Asm.fundef → Prop := fun _ f tf => ∃ id, Asmexpand.expand_fundef hooks id f = .ok tf
  have mx : match_program_gen R Eq tp tp xp :=
    match_transform_partial_program2 R Eq (Asmexpand.expand_fundef hooks) (fun _ v => .ok v) tp tp xp exp
      (fun id f tf h => ⟨id, h⟩) (fun _ _ _ h => Res.ok.inj h)
  refine ⟨fun id => ?_, senv_trans (Asmgenproof.senv_preserved p tp mg) (Genv.senv_match R Eq tp tp xp mx), ?_, ?_,
    fun m h => Genv.init_mem_match R Eq tp mx (Genv.init_mem_match (fun _ f tf => Asmgen.transf_fundef f = .ok tf) Eq p mg h),
    fun m h => narrow_memory cover (Genv.init_mem_match (fun _ f tf => Asmgen.transf_fundef f = .ok tf) Eq p mg h),
    mx.2.1.trans (match_program_main mg), (Genv.globalenvs_match _ _ _ _ _ mx).mge_next.trans
      (Genv.globalenvs_match _ _ _ _ _ mg).mge_next⟩
  · exact ((Genv.senv_match R Eq tp tp xp mx).1 id).trans (Asmgenproof.symbols_preserved p tp mg id)
  · intro b f h
    obtain ⟨tf', ht, e⟩ := Asmgenproof.functions_translated p tp mg h
    cases htf : transf_function f with
    | error err => simp [Asmgen.transf_fundef, transf_partial_fundef, htf] at e
    | ok tf =>
      simp only [Asmgen.transf_fundef, transf_partial_fundef, htf] at e
      cases e
      obtain ⟨_, xf', hx, ⟨id, e'⟩, _⟩ := Genv.find_funct_ptr_match R Eq tp mx ht
      obtain ⟨i, mem⟩ := Genv.find_funct_ptr_inversion tp ht
      have cov : coveredFunction tf = true := List.all_eq_true.mp (Bool.and_eq_true_iff.mp cover).1 _ mem
      have calm : ∀ i ∈ tf.fn_code, watched i = true → Still p := by
        intro i hi hw b
        rcases Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp cover).2 with calm | calm
        · exact ((Asmgenproof.senv_preserved p tp mg).2.2 b).symm.trans (still calm b)
        · have := List.all_eq_true.mp (List.all_eq_true.mp calm _ mem) i hi
          simp [hw] at this
      rw [Asmexpand.expand_fundef, expand_covered quiet cov] at e'
      cases e'
      exact ⟨tf, _, rfl, cov, marks_image ht rfl, hx, calm⟩
  · intro b ef h
    obtain ⟨tf', ht, e⟩ := Asmgenproof.functions_translated p tp mg h
    cases e
    obtain ⟨_, xf', hx, ⟨id, e'⟩, _⟩ := Genv.find_funct_ptr_match R Eq tp mx ht
    cases e'
    exact hx

/-- The code of a translated function. -/
theorem transf_shape {f : Mach.Function} {tf : Asm.Function} (h : transf_function f = .ok tf) :
    ∃ tc, transl_code f f.fn_code true = .ok tc ∧ tf.fn_sig = f.fn_sig ∧
      tf.fn_code = .Pallocframe f.fn_stacksize f.fn_retaddr_ofs f.fn_link_ofs :: tc := by
  simp only [transf_function] at h
  cases ht : transl_function f with
  | error msg => simp [ht] at h
  | ok tf' =>
    by_cases hover : POfs.max_unsigned < list_length_z tf'.fn_code
    · simp [ht, hover] at h
    · simp [ht, hover] at h
      cases h
      simp only [transl_function] at ht
      cases hc : transl_code' f f.fn_code true with
      | error msg => simp [hc] at ht
      | ok tc =>
        simp [hc] at ht
        cases ht
        exact ⟨tc, by rw [← Asmgenproof.transl_code'_transl_code]; exact hc, rfl, rfl⟩

theorem covered_spec {f : Mach.Function} {tf : Asm.Function} (h : transf_function f = .ok tf)
    (c : coveredFunction tf = true) :
    frameOk f.fn_stacksize f.fn_retaddr_ofs f.fn_link_ofs = true ∧ (∀ i ∈ tf.fn_code, covered i = true) ∧
      list_length_z (expandCode tf.fn_code) ≤ POfs.max_unsigned := by
  simp only [coveredFunction, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at c
  obtain ⟨tc, _, _, code⟩ := transf_shape h
  exact ⟨c.1.2 (.Pallocframe f.fn_stacksize f.fn_retaddr_ofs f.fn_link_ofs) (by rw [code]; exact .head _), c.1.2, c.2⟩

/-! ## Return addresses -/

/-- The return address of a call that is followed by `c`: the position of the
    replacement of the code generated for `c`. -/
def returns (f : Mach.Function) (c : Mach.code) (ofs : Ptrofs) : Prop :=
  ∀ tf tc, transf_function f = .ok tf → list_length_z (expandCode tf.fn_code) ≤ POfs.max_unsigned →
    transl_code f c false = .ok tc → code_tail (POfs.unsigned ofs) (expandCode tf.fn_code) (expandCode tc)

theorem transl_instr_tail {f : Mach.Function} {i : Mach.Instruction} {ep : Bool} {k c : code}
    (h : transl_instr f i ep k = .ok c) : k <:+ c := by
  have hi := Asmgenproof.transl_instr_label h
  cases i <;> simp only at hi
  all_goals first
    | exact Asmgenproof.tail_nolabel_is_tail hi
    | (subst c; exact List.suffix_cons _ _)

theorem returns_exists {f : Mach.Function} {sg : Signature} {ros : Sum mreg Ident} {c : Mach.code}
    (htail : .Mcall sg ros :: c <:+ f.fn_code) : ∃ ra, returns f c ra := by
  cases htf : transf_function f with
  | error err => exact ⟨POfs.zero, fun tf _ hf => by rw [htf] at hf; cases hf⟩
  | ok tf =>
    by_cases small : list_length_z (expandCode tf.fn_code) ≤ POfs.max_unsigned
    · obtain ⟨tcs, ep, hs, sub⟩ := Asmgenproof.transf_function_inv htf
      obtain ⟨tc', ep', h', sub'⟩ :=
        Asmgenproof.transl_code_tail (fun _ _ _ _ _ h => transl_instr_tail h) htail hs
      simp only [transl_code] at h'
      obtain ⟨tc, htc, hi⟩ := Res.bind_inversion h'
      have htc : transl_code f c false = .ok tc := by simpa [it1_is_parent] using htc
      obtain ⟨ofs, tail⟩ := is_tail_code_tail (expandCode_tail ((transl_instr_tail hi).trans (sub'.trans sub)))
      refine ⟨POfs.repr ofs, ?_⟩
      intro tf' tc₁ h₁ _ h₂
      cases htf.symm.trans h₁
      cases htc.symm.trans h₂
      have b := code_tail_bounds_1 tail
      rw [show POfs.unsigned (POfs.repr ofs) = ofs from I64.unsigned_repr ofs b.1 (Int.le_trans b.2 small)]
      exact tail
    · refine ⟨POfs.zero, fun tf' _ h₁ small' => ?_⟩
      cases htf.symm.trans h₁
      exact absurd small' small

/-! ## The stack -/

/-- Bytes from the stack pointer of a function to that of its caller. -/
def extent (size : Int) : Int := adjustment size + 8

theorem extent_spec {size : Int} (h : 8 ≤ size) (al : size % 8 = 0) :
    extent size % 16 = 0 ∧ (size % 16 = 0 ∧ extent size = size ∨ size % 16 = 8 ∧ extent size = size + 8) := by
  have := adjustment_spec h
  unfold extent
  omega

/-- What the frame of the source keeps as its return address. The call
    instruction has put it in the highest eight bytes of the frame. If the
    expansion pads the frame these are not those of the source. -/
def saved (size : Int) (v : Val) : Val := if size % 16 = 0 then v else .Vundef

/-- Mach whose outermost stack pointer is undefined. -/
@[reducible] def origin : Mach.Origin where
  sp := .Vundef
  sp_type := trivial
  saved := saved
  saved_type := by
    intro size v h
    unfold saved
    split
    · exact h
    · trivial
  strict := True

attribute [local instance] origin

/-- The frame of `f`, the block `b` in the source, takes the bytes from `δ`
    to `top` of the stack block. In a padded frame the return address of the
    caller is where the source has no memory. -/
structure Frame (stk : Block) (j : Meminj) (m tm : Mem) (f : Mach.Function) (b : Block) (δ top : Int) (ra : Val) :
    Prop where
  map : j b = some (stk, δ)
  extent : δ + extent f.fn_stacksize = top
  aligned : δ % 16 = 0
  low : 0 ≤ δ
  layout : frameOk f.fn_stacksize f.fn_retaddr_ofs f.fn_link_ofs = true
  alone : ∀ b₁ d x, j b₁ = some (stk, d) → δ ≤ x + d → x + d < δ + f.fn_stacksize → Mem.perm m b₁ x .Max .Nonempty →
    b₁ = b
  gap : f.fn_stacksize % 16 ≠ 0 → (∀ x, top - 8 ≤ x → x < top → Spare j m tm stk x) ∧ Holds tm stk (top - 8) ra

section
variable (p : Mach.program) (H : Raw.Marks) (xp : Asm.program) (stk : Block) (N : Int) (j : Meminj) (m tm : Mem)

/-- Suspended callers; the last frame starts at the second index. -/
inductive Stack : List Mach.Stackframe → Int → Prop where
  | nil : Stack [] N
  | push {s fb f tf b c ac ra δ q} (below : Stack s q)
      (fn : Genv.find_funct_ptr (Genv.globalenv p) fb = some (.Internal f))
      (trf : transf_function f = .ok tf) (frame : Frame stk j m tm f b δ q (Mach.parent_ra s))
      (tr : transl_code f c false = .ok ac ∧ ∀ i ∈ ac, Within p i)
      (resume : ∃ xf, ∀ t : regset, t .PC = .Vptr fb ra → At H (Genv.globalenv xp) xf fb t ac ∧
        Image H fb xf tf.fn_code) :
      Stack (.Stackframe fb (.Vptr b POfs.zero) (.Vptr fb ra) c :: s) δ
end

variable {p : Mach.program} {H : Raw.Marks} {xp : Asm.program} {stk : Block} {N lo : Int} {j j' : Meminj} {m m' tm tm' : Mem}
    {s : List Mach.Stackframe} {q : Int}

theorem Frame.size {f : Mach.Function} {b : Block} {δ top : Int} {ra : Val} (h : Frame stk j m tm f b δ top ra) :
    8 ≤ f.fn_stacksize ∧ δ + 16 ≤ top ∧ top % 16 = 0 ∧
      (f.fn_stacksize % 16 = 0 ∧ δ + f.fn_stacksize = top ∨ f.fn_stacksize % 16 = 8 ∧ δ + f.fn_stacksize + 8 = top) := by
  obtain ⟨h₁, h₂, _⟩ := frameOk_spec h.layout
  have := extent_spec h₁ h₂
  have := h.extent
  have := h.aligned
  omega

theorem Frame.keep {f : Mach.Function} {b : Block} {δ top : Int} {ra : Val} (h : Frame stk j m tm f b δ top ra)
    (keep : Kept stk lo j j' m m' tm tm') (le : lo ≤ δ) : Frame stk j' m' tm' f b δ top ra := by
  have := h.size
  refine ⟨keep.incr _ _ _ h.map, h.extent, h.aligned, h.low, h.layout,
    fun b₁ d x hj h₁ h₂ hp =>
      have r := keep.less b₁ d x hj (by omega) hp
      h.alone b₁ d x r.1 h₁ h₂ r.2, fun odd => ?_⟩
  obtain ⟨spare, holds⟩ := h.gap odd
  exact ⟨fun x h₁ h₂ => (keep.spare x (by omega) (spare x h₁ h₂)).1,
    holds.keep fun i h₁ h₂ => (keep.spare i (by omega) (spare i h₁ (by omega))).2⟩

theorem Stack.keep (h : Stack p H xp stk N j m tm s q) (keep : Kept stk lo j j' m m' tm tm') (le : lo ≤ q) :
    Stack p H xp stk N j' m' tm' s q := by
  induction h with
  | nil => exact .nil
  | push _ fn trf frame tr resume ih =>
    have := frame.size
    exact .push (ih (by omega)) fn trf (frame.keep keep le) tr resume

theorem Stack.bounds (h : Stack p H xp stk N j m tm s q) (al : N % 16 = 0) (pos : 0 ≤ N) :
    q % 16 = 0 ∧ 0 ≤ q ∧ q ≤ N := by
  induction h with
  | nil => exact ⟨al, pos, Int.le_refl _⟩
  | push _ _ _ frame _ _ ih =>
    have := frame.size
    exact ⟨frame.aligned, frame.low, by omega⟩

theorem inject_base {b : Block} {δ : Int} (h : j b = some (stk, δ)) :
    Val.inject j (.Vptr b POfs.zero) (.Vptr stk (POfs.repr δ)) :=
  .inject_ptr _ _ _ _ _ h (I64.add_zero_l _).symm

theorem Stack.parent_sp (h : Stack p H xp stk N j m tm s q) :
    Val.inject j (Mach.parent_sp s) (.Vptr stk (POfs.repr q)) := by
  cases h with
  | nil => exact .val_inject_undef _
  | push _ _ _ frame _ _ => exact inject_base frame.map

/-- Code addresses do not move, and a return address is never undefined. -/
theorem Stack.parent_ra (h : Stack p H xp stk N j m tm s q)
    (globals : ∀ b, Pos.lt b (Genv.globalenv p).genv_next → j b = some (b, 0)) :
    Val.inject j (Mach.parent_ra s) (Mach.parent_ra s) ∧
      (∀ v, Val.inject j (Mach.parent_ra s) v → v = Mach.parent_ra s) ∧ Val.has_type (Mach.parent_ra s) Tptr := by
  cases h with
  | nil =>
    refine ⟨.inject_long _, fun v hv => ?_, Val.Vnullptr_has_type⟩
    cases hv
    rfl
  | push _ fn _ _ _ _ =>
    have hb := globals _ ((Genv.globalenv p).genv_defs_range (Genv.find_funct_ptr_iff.mp fn))
    refine ⟨.inject_ptr _ _ _ _ _ hb (I64.add_zero _).symm, fun v hv => ?_, Val.Vptr_has_type _ _⟩
    cases hv with
    | inject_ptr _ _ _ _ _ h e =>
      cases hb.symm.trans h
      rw [e]
      exact congrArg _ (I64.add_zero _)

/-! ## Bytes in use -/

/-- Stack bytes of one activation of the function at `fb`. -/
def frameBytes (p : Mach.program) (fb : Block) : Int :=
  match Genv.find_funct_ptr (Genv.globalenv p) fb with
  | some (.Internal f) => extent f.fn_stacksize
  | _ => 0

def stackBytes (p : Mach.program) : List Mach.Stackframe → Int
  | [] => 0
  | .Stackframe fb _ _ _ :: s => frameBytes p fb + stackBytes p s

/-- Stack bytes of all live activations. -/
def usage (p : Mach.program) : Mach.State → Int
  | .State s fb _ _ _ _ => frameBytes p fb + stackBytes p s
  | .Callstate s _ _ _ | .Returnstate s _ _ => stackBytes p s

theorem frameBytes_eq {fb : Block} {f : Mach.Function}
    (fn : Genv.find_funct_ptr (Genv.globalenv p) fb = some (.Internal f)) :
    frameBytes p fb = extent f.fn_stacksize := by
  simp only [frameBytes, fn]

theorem Stack.usage (h : Stack p H xp stk N j m tm s q) : q = N - stackBytes p s := by
  induction h with
  | nil => simp [stackBytes]
  | push _ fn _ frame _ _ ih =>
    have := frame.extent
    rw [stackBytes, frameBytes_eq fn]
    omega

end LCC.AsmexpandProof.Static
