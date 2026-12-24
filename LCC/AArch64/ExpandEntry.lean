/- Function entry and exit in expanded assembly, on the shared stack block. -/
import LCC.AArch64.ExpandState

namespace LCC.AArch64.Expand
open Asm Asmgen Smallstep

variable [ExternalCalls] {abi : Archi.AbiKind} {rel : Relocation} {ge : Genv} {tf : Asm.Function}
    {fb : Block} {rs : Regset} {k : Code}

/-- Run the whole replacement of an instruction. -/
theorem At.exec {i : Instruction} {m : Mem} {Q : Regset → Mem → Prop}
    (loc : At abi ge tf fb rs (i :: k))
    (x : ∀ l c, Expansion (envOf abi tf) l i c → ∃ t m', Exec rel ge c rs m t m' ∧ Q t m') :
    ∃ t m', Star (Expanded.Step abi rel) ge (.State rs m) E0 (.State t m') ∧
      ((∀ l c, Expansion (envOf abi tf) l i c → c ≠ []) →
        Plus (Expanded.Step abi rel) ge (.State rs m) E0 (.State t m')) ∧
      At abi ge tf fb t k ∧ Q t m' := by
  obtain ⟨xf, gp, mid, suf, fn, gr, code, _, hm, hs, pc, here, next⟩ := At.expose (p := [i]) loc
  have shape := (groups_shape gr).1.split.2
  obtain ⟨⟨i', c⟩, rfl⟩ : ∃ g, mid = [g] := by
    cases mid with
    | nil => cases hm
    | cons g mid =>
      cases mid with
      | nil => exact ⟨g, rfl⟩
      | cons => simp at hm
  obtain rfl : i' = i := by simpa using hm
  rw [show flatten [(i', c)] = c by simp [flatten]] at here code next
  cases shape with
  | cons ex _ =>
    obtain ⟨t, m', run, q⟩ := x _ _ ex
    obtain ⟨star, plus, after, same⟩ := run.steps abi here
    refine ⟨t, m', star, fun ne => plus (ne _ _ ex), next t ?_, q⟩
    exact located_after fn (by rw [code, List.append_assoc]) after (same fb ⟨_, pc⟩)

/-- One instruction that stands for itself. -/
theorem At.single {i : Instruction} {rs' : Regset} {m m' : Mem} (loc : At abi ge tf fb rs (i :: k))
    (s : Expand.single i = true) (al : Expanded.usesSP i = true → Expanded.Aligned (rs .SP))
    (run : ∀ f, Expanded.exec rel ge f i rs m = .Next rs' m')
    (pc : rs' .PC = Val.offset_ptr (rs .PC) POfs.one) :
    Plus (Expanded.Step abi rel) ge (.State rs m) E0 (.State rs' m') ∧ At abi ge tf fb rs' k :=
  ⟨plus_one _ (loc.step s al run), loc.next s pc⟩

omit [ExternalCalls]

theorem offset_at (b : Block) (a : Int) (o : Ptrofs) :
    Val.offset_ptr (.Vptr b (POfs.repr a)) o = .Vptr b (POfs.repr (a + POfs.unsigned o)) := by
  have h : POfs.repr (POfs.unsigned o) = o := I64.repr_unsigned o
  conv => lhs; rw [← h]
  simp only [Val.offset_ptr, POfs.add, POfs.repr, I64.add, I64.repr, BitVec.ofInt_add]

theorem Keeps.preg {l : List Preg} {rs t : Regset} (h : Keeps l rs t)
    (out : ∀ r ∈ l, r = .SP ∨ r = .IR .X16 ∨ r = .IR .X30) (r : Mreg) :
    t (preg_of r) = rs (preg_of r) := by
  have res := preg_not_reserved r
  refine h _ res.2.2.2.2 fun hm => ?_
  rcases out _ hm with e | e | e
  · exact res.2.2.2.1 e
  · exact res.1 e
  · exact res.2.2.1 e

theorem Keeps.flags {l : List Preg} {rs t : Regset} (h : Keeps l rs t) (fl : Flags rs)
    (out : ∀ c, .CR c ∉ l) : Flags t := fl.keep fun c => h _ (by simp) (out c)

theorem extra_env {abi : Archi.AbiKind} {tf : Asm.Function} : (envOf abi tf).extra = extra abi tf.fn_sig := rfl

theorem frame_expansion {e : Env} {l : Label} {sz : Int} {link ra : Ptrofs} {c : Code}
    (h : Expansion e l (.Pallocframe sz link ra) c) : frameOk sz link ra = true ∧ c = prologue e sz link := by
  cases h with
  | long h => cases h
  | direct h =>
    simp only [expandInstr] at h
    split at h
    · cases h
      exact ⟨by assumption, rfl⟩
    · contradiction

variable {j : Meminj} {m tm : Mem} {bound stk : Block} {N q : Int}

/-- Everything that the prologue does before it allocates the frame proper:
    save the old stack pointer in X15 and spill argument registers. -/
theorem exec_setup {e : Env} {sz : Int} {link : Ptrofs} (shared : Shared bound stk N j m tm)
    (sp : rs .SP = .Vptr stk (POfs.repr q)) (al : q % 16 = 0) (hi : q ≤ POfs.max_unsigned)
    (room : e.extra ≤ q) (free : ∀ x, 0 ≤ x → x < q → Spare j m tm stk x) :
    ∃ c t tm', prologue e sz link = c ++ (allocate sz link).tail ∧ c ≠ [] ∧
      Exec rel ge c rs tm t tm' ∧ t .SP = .Vptr stk (POfs.repr (q - e.extra)) ∧
      t (.IR .X15) = rs .SP ∧ Keeps [.SP, .IR .X15] rs t ∧
      Shared bound stk N j m tm' ∧ Spares stk j j m m tm tm' := by
  have first : Exec rel ge [.Pmov (.RR1 .X15) .XSP] rs tm (write rs (.IR .X15) (rs .SP)) tm :=
    .one (fun _ => rfl) (fun h => by cases h) rfl
  unfold prologue
  split
  · rename_i saves
    have ext : e.extra = saveArea := by unfold Env.extra; rw [if_pos saves]
    rw [ext] at room ⊢
    generalize next_arg_locations e.abi 0 0 0 (proj_sig_args e.sg) = locs
    obtain ⟨ir, fr, _⟩ := locs
    let u := write (write rs (.IR .X15) (rs .SP)) .SP (.Vptr stk (POfs.repr (q - saveArea)))
    have sub : Exec rel ge [.Psubimm .X .XSP .XSP saveArea] (write rs (.IR .X15) (rs .SP)) tm u tm := by
      refine .one (fun _ => ?_) (fun h => by cases h) rfl
      have value : Val.subl (rs .SP) (.Vlong (I64.repr saveArea)) = .Vptr stk (POfs.repr (q - saveArea)) := by
        rw [sp]
        simp only [Val.subl, LCC.Archi.ptr64, if_true, POfs.of_int64_eq, POfs.sub, POfs.repr, I64.sub,
          I64.repr]
        rw [Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.sub_eq_add_neg]
      exact congrArg (fun v => Outcome.Next (write (write rs (.IR .X15) (rs .SP)) .SP v) tm) value
    obtain ⟨t, tm', run, fills, keep⟩ := exec_spills (rel := rel) (ge := ge) (base := q - saveArea)
      (b := stk) (by omega) (by omega) (by simp only [saveArea]; omega)
      (c := saveInts ir ++ saveFloats fr) (rs := u) (m := tm) (saves_spill ir fr) rfl
      (fun x hx => (free x (by omega) (by omega)).1)
    obtain ⟨shared', spares⟩ := shared.fills fills (fun x h₁ h₂ => free x (by omega) (by omega))
    refine ⟨_, t, tm', by simp only [saveRegisters]; rfl, by simp,
      first.append (sub.append run), ?_, ?_, ?_, shared', spares⟩
    · exact keep _ (by simp) (by simp)
    · exact keep _ (by simp) (by simp)
    · exact (((Keeps.write rs _ _).wider (by simp)).trans ((Keeps.write _ _ _).wider (by simp))).trans
        (keep.wider (by simp))
  · rename_i saves
    have ext : e.extra = 0 := by unfold Env.extra; rw [if_neg saves]
    refine ⟨[.Pmov (.RR1 .X15) .XSP], _, tm, ?_, by simp, first, ?_, rfl,
      (Keeps.write rs _ _).wider (by simp), shared, fun _ h => h⟩
    · simp [allocate]
    · rw [ext, Int.sub_zero]
      exact sp

/-- A store into the new frame, on both sides. -/
private theorem frame_store {j : Meminj} {m m' tm : Mem} {b : Block} {δ : Int} {o : Ptrofs} {v v' : Val}
    (shared : Shared bound stk N j m tm) (at_b : j b = some (stk, δ)) (lo : 0 ≤ δ)
    (hi : δ + POfs.unsigned o + 8 ≤ POfs.max_unsigned)
    (s : Mach.store_stack m (.Vptr b POfs.zero) Tptr o v = some m') (hv : Val.inject j v v') :
    ∃ tm', Mem.store .Mint64 tm stk (δ + POfs.unsigned o) v' = some tm' ∧
      Shared bound stk N j m' tm' ∧ Spares stk j j m m' tm tm' := by
  obtain ⟨tm', s', shared', spares⟩ := shared.store s (Val.offset_ptr_inject _ _ _ _ (inject_base at_b)) hv
  refine ⟨tm', ?_, shared', spares⟩
  have pos := (I64.unsigned_range o).1
  rw [offset_at] at s'
  rw [← storev_at .Mint64 tm stk v' (by change 0 ≤ POfs.unsigned o at pos; omega) hi]
  exact s'

/-- Entry of a function: the frame is taken from the free bytes below the
    stack pointer. -/
theorem At.enter [ExternalCalls] {sz : Int} {link ra : Ptrofs} {n : Int32} {b : Block} {psp pra : Val}
    {m₁ m₂ m₃ : Mem}
    (loc : At abi ge tf fb rs (.Pallocframe sz link ra :: .Pcfi_rel_offset n :: k))
    (shared : Shared bound stk N j m tm) (small : N ≤ POfs.max_unsigned)
    (sp : rs .SP = .Vptr stk (POfs.repr q)) (al : q % 16 = 0) (hi : q ≤ N) (fl : Flags rs)
    (room : sz + extra abi tf.fn_sig ≤ q) (free : ∀ x, 0 ≤ x → x < q → Spare j m tm stk x)
    (alloc : Mem.alloc m 0 sz = (m₁, b))
    (saveSP : Mach.store_stack m₁ (.Vptr b POfs.zero) Tptr link psp = some m₂)
    (saveRA : Mach.store_stack m₂ (.Vptr b POfs.zero) Tptr ra pra = some m₃)
    (parent : Val.inject j psp (rs .SP)) (caller : Val.inject j pra (rs (.IR .X30))) :
    ∃ t tm' j' δ, Plus (Expanded.Step abi rel) ge (.State rs tm) E0 (.State t tm') ∧
      At abi ge tf fb t k ∧ δ + sz + extra abi tf.fn_sig = q ∧ 0 ≤ δ ∧ δ % 16 = 0 ∧ 0 ≤ sz ∧
      t .SP = .Vptr stk (POfs.repr δ) ∧ t (.IR .X15) = rs .SP ∧ Flags t ∧
      Shared bound stk N j' m₃ tm' ∧ inject_incr j j' ∧ j' b = some (stk, δ) ∧
      (∀ r, r ≠ .R15 → t (preg_of r) = rs (preg_of r)) ∧
      ∀ x, (x < δ ∨ δ + sz ≤ x) → Spare j m tm stk x → Spare j' m₃ tm' stk x := by
  have ext := extra_cases abi tf.fn_sig
  have body := loc.exec (rel := rel) (m := tm)
    (Q := fun t tm' => ∃ j' δ, δ + sz + extra abi tf.fn_sig = q ∧ 0 ≤ δ ∧ δ % 16 = 0 ∧ 0 ≤ sz ∧
      t .SP = .Vptr stk (POfs.repr δ) ∧ t (.IR .X15) = rs .SP ∧ Keeps [.SP, .IR .X16, .IR .X15] rs t ∧
      Shared bound stk N j' m₃ tm' ∧ inject_incr j j' ∧ j' b = some (stk, δ) ∧
      ∀ x, (x < δ ∨ δ + sz ≤ x) → Spare j m tm stk x → Spare j' m₃ tm' stk x) (by
    intro l c hc
    obtain ⟨ok, rfl⟩ := frame_expansion hc
    obtain ⟨sz16, _, hra, lsz, _⟩ := frameOk_spec ok
    have l0 : 0 ≤ POfs.unsigned link := (I64.unsigned_range link).1
    have sz0 : 0 ≤ sz := by omega
    have ex : extra abi tf.fn_sig % 16 = 0 ∧ 0 ≤ extra abi tf.fn_sig := by
      rcases ext with e | e <;> rw [e] <;> decide
    let δ := q - extra abi tf.fn_sig - sz
    obtain ⟨c, t, tm₁, shape, _, run, tsp, x15, keep, sh₁, sp₁⟩ :=
      exec_setup (rel := rel) (ge := ge) (e := envOf abi tf) (sz := sz) (link := link)
        shared sp al (by omega) (by rw [extra_env]; omega) free
    rw [extra_env] at tsp
    obtain ⟨j', sh₂, incr, at_b, sp₂⟩ := sh₁.alloc alloc (δ := δ) (by omega) (by omega) small
      (fun x h₁ h₂ => sp₁ x (free x (by omega) (by omega))) (by omega) sz0
    obtain ⟨tm₂, s₂, sh₃, sp₃⟩ := frame_store sh₂ at_b (by omega) (by omega) saveSP
      (val_inject_incr _ _ _ _ incr parent)
    obtain ⟨tm₃, s₃, sh₄, sp₄⟩ := frame_store sh₃ at_b (by omega) (by omega) saveRA
      (val_inject_incr _ _ _ _ incr caller)
    obtain ⟨u, run', usp, keep'⟩ := exec_allocate (rel := rel) (ge := ge) (rs := t)
      (top := q - extra abi tf.fn_sig) ok tsp (by omega) (by omega) (by omega)
      (by rw [x15]; exact s₂) (by rw [keep _ (by simp) (by simp)]; exact s₃)
    refine ⟨u, tm₃, shape ▸ run.append run', j', δ, by omega, by omega, by omega, sz0, usp,
      (keep' _ (by simp) (by simp)).trans x15, (keep.wider (by simp)).trans (keep'.wider (by simp)),
      sh₄, incr, at_b, fun x out h => sp₄ x (sp₃ x (sp₂ x out (sp₁ x h)))⟩)
  obtain ⟨t, tm', _, plus, next, j', δ, size, δ0, δ16, sz0, tsp, x15, keep, sh, incr, at_b, spares⟩ := body
  obtain ⟨one, last⟩ := next.single (rel := rel) (m := tm') rfl (fun h => by cases h) (fun _ => rfl) rfl
  have keep' := keep.trans ((Keeps.next t).wider (by simp))
  refine ⟨_, tm', j', δ, plus_trans _ (plus ?_) one rfl, last, size, δ0, δ16, sz0, ?_, ?_,
    keep'.flags fl (by simp), sh, incr, at_b, ?_, spares⟩
  · intro l c hc
    obtain ⟨_, rfl⟩ := frame_expansion hc
    unfold prologue allocate
    split <;> simp
  · exact tsp
  · exact x15
  · intro r hr
    have res := preg_not_reserved r
    refine keep' _ res.2.2.2.2 ?_
    have : preg_of r ≠ .IR .X15 := fun e => hr (preg_of_injective (e.trans (rfl : _ = preg_of .R15)))
    simp [res.1, res.2.2.2.1, this]

private theorem load_eq {rel : Relocation} {ge : Genv} {a : Asm.Addressing} {r : Preg} {u : Regset}
    {chunk : MemoryChunk} {x v : Val} (addr : Asm.eval_addressing rel ge a u = x)
    (l : Mem.loadv chunk tm x = some v) :
    exec_load rel ge chunk (fun v => v) a r u tm = .Next (write u r v) tm := by
  unfold exec_load
  rw [addr]
  simp only [l]

/-- The end of a function up to its last branch: reload the return address
    and release the frame, for which the target only moves SP. -/
theorem At.leave [ExternalCalls] {f : Mach.Function} {δ : Int} {v : Val}
    (loc : At abi ge tf fb rs (make_epilogue f k)) (fl : Flags rs)
    (sp : rs .SP = .Vptr stk (POfs.repr δ)) (al : Expanded.Aligned (rs .SP))
    (load : Mach.load_stack tm (.Vptr stk (POfs.repr δ)) Tptr f.fn_retaddr_ofs = some v) :
    ∃ t, Plus (Expanded.Step abi rel) ge (.State rs tm) E0 (.State t tm) ∧ At abi ge tf fb t k ∧
      t .SP = .Vptr stk (POfs.repr (δ + f.fn_stacksize + extra abi tf.fn_sig)) ∧ t (.IR .X30) = v ∧
      Flags t ∧ ∀ r, t (preg_of r) = rs (preg_of r) := by
  obtain ⟨pre, plain, shape⟩ := prefix_loadptr .XSP f.fn_retaddr_ofs .X30
  have nonempty : pre ≠ [] := by
    intro e
    have h := shape []
    rw [e] at h
    simp only [loadptr, indexed_memory_access] at h
    split at h
    · cases h
    · obtain ⟨q, _, hq⟩ := prefix_loadimm64 .X16 (POfs.to_int64 f.fn_retaddr_ofs)
      rw [hq] at h
      simp at h
  unfold make_epilogue at loc
  rw [shape] at loc
  obtain ⟨t, _, _, plus, next, tsp, fl', _, rfl, x30, kept⟩ := loc.replay (rel := rel) (m := tm)
    (Q := fun t m' => tm = m' ∧ t (.IR .X30) = v ∧ ∀ r, t (preg_of r) = rs (preg_of r)) plain al fl (by
      intro rel' ge' _ _ here
      have here : Located ge' rs (indexed_memory_access (.Pldrx .X30) 8 .XSP f.fn_retaddr_ofs []) := by
        have h := shape []
        rw [List.append_nil] at h
        change Located ge' rs (loadptr .XSP f.fn_retaddr_ofs .X30 [])
        rw [h]
        exact here
      obtain ⟨t, a, prep, ready, same, tsp, kept, addr⟩ :=
        indexed_prepare abi rel' tm (by decide) here sp
      refine ⟨write t (.IR .X30) v, tm, star_trans _ prep (star_one _ (ready.step abi fun _ => load_eq addr load)) rfl,
        ready.next rfl, fun b h => same_block_next (rs := t) rfl b (same b h), rfl, rfl, fun r => ?_⟩
      rw [← kept r]
      have res := preg_not_reserved r
      exact Keeps.write t _ v _ res.2.2.2.2 (by simp [res.2.2.1]))
  obtain ⟨u, _, star, _, last, rfl, usp, keep⟩ := next.exec (rel := rel) (m := tm)
    (Q := fun u m' => tm = m' ∧
      u .SP = .Vptr stk (POfs.repr (δ + f.fn_stacksize + extra abi tf.fn_sig)) ∧
      Keeps [.SP, .IR .X16] t u) (by
      intro l c hc
      have e : c = moveSP (f.fn_stacksize + extra abi tf.fn_sig) := by
        cases hc with
        | long h => cases h
        | direct h => cases h; rfl
      subst e
      obtain ⟨u, run, val, keep⟩ := exec_moveSP (rel := rel) (ge := ge) (tsp.trans sp)
        (f.fn_stacksize + extra abi tf.fn_sig) tm
      exact ⟨u, tm, run, rfl, by rw [val, Int.add_assoc], keep⟩)
  refine ⟨u, plus_star_trans _ (plus nonempty) star rfl, last, usp,
    (keep _ (by simp) (by simp)).trans x30, keep.flags fl' (by simp), fun r => ?_⟩
  rw [keep.preg (by simp) r, kept r]

end LCC.AArch64.Expand
