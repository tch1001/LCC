/-
  The output of `Asmexpand.expand_program` on the programs that the static
  proof covers: ordinary functions, whose frames keep the return address in
  the highest eight bytes, and the builtins of `Static/Builtin.lean`.
-/
import LCC.X86.AsmexpandProof.Static.Shape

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
  | .Pbuiltin ef args res => (inline ef args res).isSome
  | _ => true

def coveredFunction (f : Asm.Function) : Bool :=
  f.fn_sig.sig_cc.cc_vararg.isNone && f.fn_code.all covered &&
    decide (list_length_z (expandCode f.fn_code) ≤ POfs.max_unsigned)

/-- Volatile accesses are only covered if they are ordinary ones. -/
def calmProgram (p : Asm.program) : Bool :=
  (p.prog_defs.all fun
    | (_, .Gvar v) => !v.gvar_volatile
    | _ => true) ||
  p.prog_defs.all fun
    | (_, .Gfun (.Internal f)) => f.fn_code.all fun i => !watched i
    | _ => true

def coveredProgram (p : Asm.program) : Bool :=
  (p.prog_defs.all fun
    | (_, .Gfun (.Internal f)) => coveredFunction f
    | (_, .Gvar v) => decide (init_data_list_size v.gvar_init ≤ POfs.max_unsigned)
    | _ => true) && calmProgram p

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

theorem emits_nil : Emits [] (pure ()) := fun s _ => ⟨s.current_function_stacksize, rfl⟩

/-- A conditional instruction, with the rest after it. -/
theorem Emits.guard {q : Prop} [Decidable q] {c d : code} {m : EmitM Unit} {f : Unit → EmitM Unit}
    (h : q → Emits c m) (none : ¬q → c = []) (rest : Emits d (f ())) :
    Emits (c ++ d) (if q then m >>= f else f ()) := by
  split
  · next hq => exact (h hq).bind rest
  · next hq => rw [none hq]; exact rest

/-! ### Copies -/

theorem emits_address {a : BuiltinArg preg} {am : addrmode} (h : addressOf a = some am) :
    addressing_of_builtin_arg a = pure am := by
  unfold addressOf at h
  split at h <;> cases h <;> rfl

theorem emits_small (n : Nat) (h : n ≤ 32) (src dst : addrmode) :
    Emits (smallCopy src dst (widths n)) (memcpy_small_copy true src dst n) := by
  intro s _
  refine ⟨s.current_function_stacksize, ?_⟩
  have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨
      n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 19 ∨ n = 20 ∨ n = 21 ∨ n = 22 ∨
      n = 23 ∨ n = 24 ∨ n = 25 ∨ n = 26 ∨ n = 27 ∨ n = 28 ∨ n = 29 ∨ n = 30 ∨ n = 31 ∨ n = 32 := by omega
  rcases this with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
    h | h | h | h | h | h | h | h | h <;> subst h <;> rfl

theorem emits_lea {r : ireg} {am : addrmode} (whole : (Asmgen.normalize_addrmode_64 am).2 = none) :
    Emits [.Pleaq r am] (emit_lea r am) := by
  have : Asmgen.normalize_addrmode_64 am = (am, none) := by
    cases am with
    | Addrmode b x c =>
      unfold Asmgen.normalize_addrmode_64 at whole ⊢
      rcases c with n | ⟨id, n⟩ <;> dsimp only at whole ⊢ <;> split at whole <;> first
        | contradiction
        | (split <;> first | rfl | contradiction)
  unfold emit_lea emit_leaq
  rw [if_pos (show Archi.ptr64 = true from rfl), this]
  exact emits_one _

theorem emits_point {r : ireg} {a : BuiltinArg preg} {am : addrmode} {d : code} {f : Unit → EmitM Unit}
    (whole : (Asmgen.normalize_addrmode_64 am).2 = none) (rest : Emits d (f ())) :
    Emits (point r a am ++ d) (if a ≠ .BA (.IR r) then emit_lea r am >>= f else f ()) := by
  refine .guard (fun h => ?_) (fun h => if_pos (Classical.not_not.mp h)) rest
  unfold point
  rw [if_neg h]
  exact emits_lea whole

theorem emits_large {n : Nat} {src dst : BuiltinArg preg} {sa da : addrmode} (al : Int)
    (hs : addressOf src = some sa) (hd : addressOf dst = some da) (ok : largeOk n sa da = true) :
    Emits (largeCopy n src dst sa da) (expand_builtin_memcpy_big n al src dst) := by
  simp only [largeOk, Bool.and_eq_true, Option.isNone_iff_eq_none] at ok
  unfold expand_builtin_memcpy_big largeCopy
  simp only [emits_address hs, emits_address hd, pure_bind]
  refine emits_point ok.1.2 (emits_point ok.2 ?_)
  refine Emits.bind (c := [_]) (emits_one _) (Emits.bind (c := [_]) (emits_one _) ?_)
  have e₂ : (n % 4 ≥ 2) = ((n : Int) % 4 ≥ 2) := propext (by omega)
  have e₁ : (n % 2 ≥ 1) = ((n : Int) % 2 ≥ 1) := propext (by omega)
  simp only [e₂, e₁]
  refine .guard (fun h => ?_) (fun h => if_neg h) ?_
  · rw [if_pos h]
    exact emits_one _
  · split
    · exact emits_one _
    · exact emits_nil

theorem emits_move {r s : ireg} {i : Instruction} : Emits (moveTo r s ++ [i])
    (if s ≠ r then emit (.Pmov_rr r s) >>= fun _ => emit i else emit i) := by
  refine .guard (f := fun _ => emit i) (fun h => ?_) (fun h => if_neg h) (emits_one i)
  unfold moveTo
  rw [if_pos h]
  exact emits_one _

theorem emits_load {ch : MemoryChunk} {a : BuiltinArg preg} {am : addrmode} {r : preg} {i : Instruction}
    (h : addressOf a = some am) (e : loadOf ch r am = some i) : Emits [i] (expand_builtin_vload ch [a] (.BR r)) := by
  simp only [expand_builtin_vload, emits_address h, pure_bind]
  unfold loadOf at e
  split at e <;> cases e <;> exact emits_one _

theorem emits_store {ch : MemoryChunk} {a : BuiltinArg preg} {am : addrmode} {r : preg} {i : Instruction}
    (h : addressOf a = some am) (e : storeOf ch r am = some i) : Emits [i] (expand_builtin_vstore ch [a, .BA r]) := by
  simp only [expand_builtin_vstore, emits_address h, pure_bind]
  unfold storeOf at e
  split at e <;> cases e <;> exact emits_one _

theorem emits_inline [InternStringOracle] {ef : ExternalFunction} {args : List (BuiltinArg preg)}
    {res : BuiltinRes preg} {c : code} (h : inline ef args res = some c) :
    Emits c (expand_instruction (.Pbuiltin ef args res)) := by
  unfold inline at h
  split at h
  · next sz al d s =>
    split at h <;> try contradiction
    next sa da hs hd =>
    split at h <;> try contradiction
    next pos =>
    have nat : ((sz.toNat : Nat) : Int) = sz := Int.toNat_of_nonneg (by omega)
    split at h
    · next le =>
      split at h <;> try contradiction
      cases h
      show Emits _ (expand_builtin_memcpy sz al [d, s])
      simp only [expand_builtin_memcpy, pure_bind, if_pos le, expand_builtin_memcpy_small, emits_address hs, emits_address hd]
      have := emits_small sz.toNat (by omega) sa da
      rwa [nat] at this
    · next gt =>
      split at h <;> try contradiction
      next ok =>
      cases h
      show Emits _ (expand_builtin_memcpy sz al [d, s])
      simp only [expand_builtin_memcpy, pure_bind, if_neg gt]
      have := emits_large al hs hd ok
      rwa [nat] at this
  · next name sg a r =>
    split at h <;> try contradiction
    split at h <;> try contradiction
    next n =>
    cases h
    rcases n with rfl | rfl <;> exact emits_one _
  · next name sg a r =>
    split at h <;> try contradiction
    · split at h <;> try contradiction
      next n =>
      cases h
      rcases n with rfl | rfl <;> exact emits_move
    · split at h <;> try contradiction
      next n =>
      cases h
      cases n
      exact emits_move
  · split at h <;> try contradiction
    next ha =>
    obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.mp h
    exact emits_load ha hi
  · split at h <;> try contradiction
    next ha =>
    obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.mp h
    exact emits_store ha hi
  · contradiction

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
  case Pbuiltin ef args res =>
    obtain ⟨c, e⟩ := Option.isSome_iff_exists.mp h
    show Emits ((inline ef args res).getD _) _
    rw [e]
    exact emits_inline e
  all_goals exact emits_one _

theorem emits_code [InternStringOracle] {c : code} (h : ∀ i ∈ c, covered i = true) :
    Emits (expandCode c) (expand_simple expand_instruction c) := by
  induction c with
  | nil => exact fun s _ => ⟨s.current_function_stacksize, rfl⟩
  | cons i c ih =>
    have hi := h i (.head _)
    have := (emits_instruction hi).bind (ih fun j hj => h j (.tail _ hj))
    rw [← expandCode_cons] at this
    cases i <;> try exact this
    next ef _ _ => cases ef <;> first | exact this | cases hi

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
