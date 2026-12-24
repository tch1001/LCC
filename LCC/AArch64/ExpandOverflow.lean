/-
  Where a program uses more stack.

  A function that needs a new frame stores the back link and the return
  address into it. So an execution that takes more and more stack comes to a
  store further and further down (`touches_run`). If the memory below the
  stack may not be accessed, this store is a fault, and the program does not
  overwrite anything.
-/
import LCC.AArch64.ExpandCorrect

namespace LCC.AArch64.Expand
open Asm Asmgen Smallstep

variable {rel : Relocation} {ge : Genv}

/-- The next instruction stores two registers at offset `x` of the block `b`. -/
inductive Storing (rel : Relocation) (ge : Genv) (b : Block) (x : Int) : State → Prop where
  | intro {rs : Regset} {m : Mem} {fb : Block} {o : Ptrofs} {f : Asm.Function} {am : Asm.Addressing}
      (pc : rs .PC = .Vptr fb o) (fn : LCC.Genv.find_funct_ptr ge fb = some (.Internal f))
      (instr : find_instr (POfs.unsigned o) f.fn_code = some (.Pstp .X15 .X30 am))
      (aligned : Expanded.usesSP (.Pstp .X15 .X30 am) = true → Expanded.Aligned (rs .SP))
      (base : Expanded.writesBack am ≠ some (.IR .X15) ∧ Expanded.writesBack am ≠ some (.IR .X30))
      (address : (Expanded.address rel ge am rs).1 = .Vptr b (POfs.repr x)) : Storing rel ge b x (.State rs m)

/-- The code that allocates a frame gets to a store at the link slot. -/
theorem allocate_stores {sz top : Int} {link ra : Ptrofs} {b : Block} {rs : Regset} (m : Mem)
    (ok : frameOk sz link ra = true) (sp : rs .SP = .Vptr b (POfs.repr top))
    (fit : sz ≤ top) (hi : top ≤ POfs.max_unsigned) (al : top % 16 = 0) :
    ∃ c₁ am c₂ u, (allocate sz link).tail = c₁ ++ .Pstp .X15 .X30 am :: c₂ ∧ Exec rel ge c₁ rs m u m ∧
      (Expanded.usesSP (.Pstp .X15 .X30 am) = true → Expanded.Aligned (u .SP)) ∧
      (Expanded.writesBack am ≠ some (.IR .X15) ∧ Expanded.writesBack am ≠ some (.IR .X30)) ∧
      (Expanded.address rel ge am u).1 = .Vptr b (POfs.repr (top - sz + POfs.unsigned link)) := by
  obtain ⟨sz16, l8, -, lsz, _⟩ := frameOk_spec ok
  have l0 : 0 ≤ POfs.unsigned link := (I64.unsigned_range link).1
  unfold allocate
  simp only [List.tail_cons]
  clear ok
  generalize POfs.unsigned link = l at *
  split
  · refine ⟨[], _, _, rs, rfl, .nil, fun _ => sp ▸ aligned_ptr al (by omega) hi, by simp [Expanded.writesBack, preg_of_iregsp], ?_⟩
    simp only [Expanded.address, preg_of_iregsp, sp, addl_ptr]
    rw [show top + -(sz - l) = top - sz + l from by omega]
  · split
    · rename_i hl16
      obtain ⟨t₁, run₁, val₁, -⟩ := exec_moveSP (rel := rel) (ge := ge) sp (-(sz - l)) m
      rw [show top + -(sz - l) = top - sz + l from by omega] at val₁
      refine ⟨moveSP (-(sz - l)) ++ [.Pcfi_adjust (I32.repr (sz - l))], .ADimm .XSP I64.zero,
        if 0 < l then moveSP (-l) ++ [.Pcfi_adjust (I32.repr l)] else [], nextinstr t₁,
        by simp only [List.append_assoc, List.cons_append, List.nil_append], run₁.append (cfi_adjust _ _ _), fun _ => ?_,
        by simp [Expanded.writesBack], ?_⟩
      · change Expanded.Aligned (t₁ .SP)
        rw [val₁]
        exact aligned_ptr (by omega) (by omega) (by omega)
      · simp only [Expanded.address, Asm.eval_addressing, preg_of_iregsp]
        change Val.addl (t₁ .SP) _ = _
        rw [val₁, show I64.zero = I64.repr 0 from rfl, addl_ptr, Int.add_zero]
    · obtain ⟨t₁, run₁, val₁, -⟩ := exec_moveSP (rel := rel) (ge := ge) sp (-sz) m
      rw [show top + -sz = top - sz from by omega] at val₁
      split
      · refine ⟨moveSP (-sz) ++ [.Pcfi_adjust (I32.repr sz)], .ADimm .XSP (I64.repr l), [], nextinstr t₁,
          by simp only [List.append_assoc, List.cons_append, List.nil_append], run₁.append (cfi_adjust _ _ _), fun _ => ?_,
          by simp [Expanded.writesBack], ?_⟩
        · change Expanded.Aligned (t₁ .SP)
          rw [val₁]
          exact aligned_ptr (by omega) (by omega) (by omega)
        · simp only [Expanded.address, Asm.eval_addressing, preg_of_iregsp]
          change Val.addl (t₁ .SP) _ = _
          rw [val₁, addl_ptr]
      · obtain ⟨t₂, run₂, val₂, -⟩ := exec_addimm64 (rel := rel) (ge := ge) (.RR1 .X16) .XSP
          (I64.repr l) (by simp [preg_of_iregsp]) (nextinstr t₁) m
        have val₂ : t₂ (.IR .X16) = .Vptr b (POfs.repr (top - sz + l)) := by
          change t₂ (.IR .X16) = Val.addl (t₁ .SP) _ at val₂
          rw [val₂, val₁, addl_ptr]
        refine ⟨moveSP (-sz) ++ .Pcfi_adjust (I32.repr sz) :: addimm64 (.RR1 .X16) .XSP (I64.repr l) [], .ADimm (.RR1 .X16) I64.zero, [], t₂, ?_,
          run₁.append (.append (a := [_]) (cfi_adjust _ _ _) run₂), (fun h => by cases h), by simp [Expanded.writesBack], ?_⟩
        · rw [addimm64_append]
          simp only [List.append_assoc, List.cons_append]
        · simp only [Expanded.address, Asm.eval_addressing, preg_of_iregsp]
          rw [val₂, show I64.zero = I64.repr 0 from rfl, addl_ptr, Int.add_zero]

/-- Entry of a function: before it uses its frame, it gets to the store of the
    back link. -/
theorem At.stores [ExternalCalls] {abi : Archi.AbiKind} {tf : Asm.Function} {fb : Block} {rs : Regset} {k : Code}
    {j : Meminj} {m tm : Mem} {bound stk : Block} {N q sz : Int} {link ra : Ptrofs}
    (loc : At abi ge tf fb rs (.Pallocframe sz link ra :: k)) (shared : Shared bound stk N j m tm)
    (sp : rs .SP = .Vptr stk (POfs.repr q)) (al : q % 16 = 0) (hi : q ≤ POfs.max_unsigned)
    (room : sz + extra abi tf.fn_sig ≤ q) (free : ∀ x, 0 ≤ x → x < q → Spare j m tm stk x) :
    ∃ u, Star (Expanded.Step abi rel) ge (.State rs tm) E0 u ∧
      Storing rel ge stk (q - extra abi tf.fn_sig - sz + POfs.unsigned link) u ∧
      0 ≤ POfs.unsigned link ∧ POfs.unsigned link + 16 ≤ sz := by
  obtain ⟨xf, _, mid, suf, _, gr, _, _, hm, _, _, here, _⟩ := At.expose (p := [_]) loc
  have shape := (groups_shape gr).1.split.2
  obtain ⟨⟨i', c⟩, rfl⟩ : ∃ g, mid = [g] := by
    cases mid with
    | nil => cases hm
    | cons g mid =>
      cases mid with
      | nil => exact ⟨g, rfl⟩
      | cons => simp at hm
  obtain rfl : i' = _ := by simpa using hm
  rw [show flatten [(Instruction.Pallocframe sz link ra, c)] = c by simp [flatten]] at here
  cases shape with
  | cons ex _ =>
    obtain ⟨ok, rfl⟩ := frame_expansion ex
    have ext : extra abi tf.fn_sig % 16 = 0 ∧ 0 ≤ extra abi tf.fn_sig := by
      rcases extra_cases abi tf.fn_sig with e | e <;> rw [e] <;> decide
    obtain ⟨sz16, _, _, lsz, _⟩ := frameOk_spec ok
    have l0 : 0 ≤ POfs.unsigned link := (I64.unsigned_range link).1
    obtain ⟨c₀, t, tm', shape, -, run, tsp, -⟩ := exec_setup (rel := rel) (ge := ge) (e := envOf abi tf) (sz := sz) (link := link)
      shared sp al hi (by rw [extra_env]; omega) free
    rw [extra_env] at tsp
    obtain ⟨c₁, am, c₂, u, tail, run', aligned, base, address⟩ := allocate_stores (rel := rel) (ge := ge) tm' ok tsp
      (by omega) (by omega) (by omega)
    rw [shape, tail, ← List.append_assoc, List.append_assoc] at here
    obtain ⟨star, -, there, -⟩ := (run.append run').steps abi here
    obtain ⟨b, o, f, pc, fn, instr⟩ := there.fetch
    exact ⟨_, star, .intro pc fn instr aligned base address, l0, lsz⟩

/-! ## Executions -/

attribute [local instance] undefinedOrigin

variable [Caller] [ExternalCalls] {abi : Archi.AbiKind} {syms : Symbols} {N F g : Int} {p : Mach.program} {xp : Asm.Program}
  {stk : Block}

/-- Every frame has at most `F` bytes. -/
def Frames (abi : Archi.AbiKind) (p : Mach.program) (F : Int) : Prop :=
  ∀ fb, 0 ≤ frameBytes abi p fb ∧ frameBytes abi p fb ≤ F

omit [Caller] in
/-- Only the start of a function takes stack. -/
theorem usage_step [Mach.Origin] {rao : Mach.Function → Mach.code → Ptrofs → Prop} {s s' : Mach.State} {t : Trace} (frames : Frames abi p F)
    (step : Mach.Step abi rao (LCC.Genv.globalenv p) s t s') :
    usage abi p s' ≤ usage abi p s ∨ usage abi p s' ≤ usage abi p s + F ∧ t = E0 ∧ ∃ fs fb ms m, s = .Callstate fs fb ms m := by
  cases step with
  | exec_function_internal s fb rs m =>
    have := frames fb
    exact .inr ⟨by simp only [usage]; omega, rfl, _, _, _, _, rfl⟩
  | exec_Mtailcall s fb | exec_Mreturn s fb =>
    have := frames fb
    exact .inl (by simp only [usage]; omega)
  | exec_Mcall => exact .inl (by simp only [usage, stackBytes]; omega)
  | exec_return => exact .inl (by simp only [usage, stackBytes]; omega)
  | _ => exact .inl (by simp only [usage]; omega)

/-- An execution either stays above the lowest `g` bytes of the stack, but for
    one frame, or it has come to a store there. -/
theorem touches_run (rel : Relocation) (link : Linked syms abi p xp)
    (cover : ∀ fb f tf, LCC.Genv.find_funct_ptr (LCC.Genv.globalenv p) fb = some (.Internal f) →
      transf_function syms f = .ok tf → ∀ i ∈ tf.fn_code, covered i = true)
    (al : N % 16 = 0) (pos : 0 ≤ N) (small : N ≤ POfs.max_unsigned) (frames : Frames abi p F) (F0 : 0 ≤ F)
    (room : 2 * F + Expanded.libraryStack ≤ g) {s s' : Mach.State} {t : Trace} {u : State}
    (run : (mach abi syms p).Star s t s') (m : Matches syms abi p xp N stk s u) (low : usage abi p s ≤ N - g + F) :
    (usage abi p s' ≤ N - g + F ∧ ∃ u', Star (Expanded.Step abi rel) (LCC.Genv.globalenv xp) u t u' ∧ Matches syms abi p xp N stk s' u') ∨
      ∃ t₁ t₂ u' x, t = t₁ ** t₂ ∧ Star (Expanded.Step abi rel) (LCC.Genv.globalenv xp) u t₁ u' ∧
        Storing rel (LCC.Genv.globalenv xp) stk x u' ∧ 0 ≤ x ∧ x + 16 ≤ g := by
  induction run generalizing u with
  | refl s => exact .inl ⟨low, u, .refl _, m⟩
  | @step s s₁ _ t₁ _ _ step _ e ih =>
    have lib := show 0 ≤ Expanded.libraryStack by decide
    by_cases low' : usage abi p s₁ ≤ N - g + F
    · obtain ⟨u₁, first, m₁⟩ : ∃ u₁, Star (Expanded.Step abi rel) (LCC.Genv.globalenv xp) u t₁ u₁ ∧ Matches syms abi p xp N stk s₁ u₁ := by
        rcases step_run rel link cover al pos small step m (by omega) with ⟨u₁, plus, m₁⟩ | ⟨-, rfl, m₁⟩
        · exact ⟨u₁, plus_star _ plus, m₁⟩
        · exact ⟨u, .refl _, m₁⟩
      rcases ih m₁ low' with ⟨low, u', rest, m'⟩ | ⟨t₃, t₄, u', x, e', rest, h⟩
      · exact .inl ⟨low, u', star_trans _ first rest e, m'⟩
      · exact .inr ⟨t₁ ** t₃, t₄, u', x, by rw [e, e', Eapp_assoc], star_trans _ first rest rfl, h⟩
    · rcases usage_step frames step with same | ⟨most, -, fs, fb, ms, mem, rfl⟩
      · omega
      · cases step with
        | exec_function_external => simp only [usage] at low low'; omega
        | exec_function_internal _ _ _ _ f m₁ m₂ m₃ b ms' hfun alloc saveSP saveRA hrs =>
          cases m with
          | entry world regs fl sp pc ra =>
            obtain ⟨tf, xf, trf, ex, fn'⟩ := link.internal _ _ hfun
            obtain ⟨ac, tr, sig, code, _⟩ := transf_function_inv trf
            have loc := at_start fn' ex (code_pointer world.shared hfun pc)
            rw [code] at loc
            obtain ⟨q16, q0, qN⟩ := world.stack.bounds al pos
            have used := world.stack.usage
            simp only [usage, frameBytes_eq hfun] at low low' most
            have bytes := frames fb
            rw [frameBytes_eq hfun] at bytes
            obtain ⟨u', star, storing, l0, lsz⟩ := loc.stores (rel := rel) world.shared sp q16 (by omega) (by rw [sig]; omega) world.free
            rw [sig] at storing
            have ex0 : 0 ≤ extra abi f.fn_sig := by
              rcases extra_cases abi f.fn_sig with e | e <;> rw [e] <;> decide
            exact .inr ⟨E0, _, u', _, rfl, star, storing, by omega, by omega⟩

end LCC.AArch64.Expand
