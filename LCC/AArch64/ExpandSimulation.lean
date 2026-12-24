/-
  Forward simulation from Mach to expanded assembly.

  The target keeps all frames in one stack block of `N` bytes. The source
  has a block for each frame and unlimited stack, so the simulation follows
  source steps whose stack usage stays within `N`, less what is reserved for
  library functions. The return addresses of the source are those of expanded code, and the back link of `main`, which
  the target fills with a real address, is undefined in the source.
-/
import LCC.AArch64.ExpandInject

namespace LCC.AArch64.Expand
open Asm Asmgen Smallstep

attribute [local instance] undefinedOrigin

variable [Caller]

section
variable (syms : Symbols) (abi : Archi.AbiKind) (p : Mach.program) (xp : Asm.Program) (N : Int)

/-- Memory and stack while `f` runs in the block `b`. -/
structure Running (stk : Block) (s : List Mach.Stackframe) (f : Mach.Function) (b : Block)
    (δ top : Int) (j : Meminj) (m tm : Mem) : Prop where
  shared : Shared (LCC.Genv.globalenv p).genv_next stk N j m tm
  stack : Stack syms abi p xp stk N j m tm s top
  frame : Frame stk abi j m tm f b δ top
  free : ∀ x, 0 ≤ x → x < δ → Spare j m tm stk x

/-- Between two functions: everything below `q` is free. -/
structure Waiting (stk : Block) (s : List Mach.Stackframe) (q : Int) (j : Meminj) (m tm : Mem) :
    Prop where
  shared : Shared (LCC.Genv.globalenv p).genv_next stk N j m tm
  stack : Stack syms abi p xp stk N j m tm s q
  free : ∀ x, 0 ≤ x → x < q → Spare j m tm stk x

/-- Corresponding states. The stack is the block `stk`. -/
inductive Matches (stk : Block) : Mach.State → State → Prop where
  | entry {s q j m tm fb ms} {rs : Regset} (world : Waiting syms abi p xp N stk s q j m tm)
      (regs : Related j ms (rs ∘ preg_of)) (fl : Flags rs) (sp : rs .SP = .Vptr stk (POfs.repr q))
      (pc : ∃ v, Val.inject j (.Vptr fb POfs.zero) v ∧
        rs .PC = Expanded.enter (LCC.Genv.globalenv xp) v)
      (ra : rs (.IR .X30) = Mach.parent_ra s) :
      Matches stk (.Callstate s fb ms m) (.State rs tm)
  | run {s f b δ top j m tm fb ms c before ac tf} {rs : Regset}
      (world : Running syms abi p xp N stk s f b δ top j m tm)
      (fn : LCC.Genv.find_funct_ptr (LCC.Genv.globalenv p) fb = some (.Internal f))
      (trf : transf_function syms f = .ok tf) (tr : transl_code syms f c before = .ok ac)
      (loc : At abi (LCC.Genv.globalenv xp) tf fb rs ac)
      (regs : Related j ms (rs ∘ preg_of)) (fl : Flags rs) (sp : rs .SP = .Vptr stk (POfs.repr δ))
      (cached : before = true → Val.inject j (Mach.parent_sp s) (rs (.IR .X15))) :
      Matches stk (.State s fb (.Vptr b POfs.zero) c ms m) (.State rs tm)
  | done {s q j m tm ms} {rs : Regset} (world : Waiting syms abi p xp N stk s q j m tm)
      (regs : Related j ms (rs ∘ preg_of)) (fl : Flags rs) (sp : rs .SP = .Vptr stk (POfs.repr q))
      (pc : rs .PC = Expanded.enter (LCC.Genv.globalenv xp) (Mach.parent_ra s)) :
      Matches stk (.Returnstate s ms m) (.State rs tm)
end

variable {syms : Symbols} {abi : Archi.AbiKind} {p : Mach.program} {xp : Asm.Program} {N : Int}
    {stk : Block} {s : List Mach.Stackframe} {f : Mach.Function} {b : Block} {δ top q : Int}
    {j j' : Meminj} {m m' tm tm' : Mem}

omit [Caller] in
theorem Running.update (h : Running syms abi p xp N stk s f b δ top j m tm)
    (sh : Shared (LCC.Genv.globalenv p).genv_next stk N j' m' tm') (incr : inject_incr j j')
    (sp : Spares stk j j' m m' tm tm') : Running syms abi p xp N stk s f b δ top j' m' tm' :=
  ⟨sh, h.stack.keep incr fun x _ => sp x, h.frame.keep incr fun x _ => sp x,
    fun x h₁ h₂ => sp x (h.free x h₁ h₂)⟩

omit [Caller] in
theorem Running.aligned (h : Running syms abi p xp N stk s f b δ top j m tm)
    (al : N % 16 = 0) (pos : 0 ≤ N) (small : N ≤ POfs.max_unsigned) :
    Expanded.Aligned (.Vptr stk (POfs.repr δ)) := by
  have := h.frame.le_top
  have := (h.stack.bounds al pos).2.2
  exact aligned_ptr h.frame.aligned h.frame.low (by omega)

omit [Caller] in
theorem storev_perm {chunk : MemoryChunk} {a v : Val} (s : Mem.storev chunk m a v = some m')
    {b x k p} (h : Mem.perm m b x k p) : Mem.perm m' b x k p := by
  cases a <;> simp only [Mem.storev] at s <;> try contradiction
  split at s
  · exact Mem.perm_store_1 _ _ _ _ _ _ s _ _ _ _ h
  · contradiction

omit [Caller] in
/-- A store of the source and the store that Asmgen's code performs. -/
theorem Running.stored (h : Running syms abi p xp N stk s f b δ top j m tm) {chunk : MemoryChunk}
    {a a' v v' : Val} (st : Mem.storev chunk m a v = some m') (ha : Val.inject j a a')
    (hv : Val.inject j v v') :
    ∃ m₁, Mem.storev chunk tm a' v' = some m₁ ∧
      ∀ tm', Bounded tm tm' → Mem.«extends» m₁ tm' →
        Running syms abi p xp N stk s f b δ top j m' tm' := by
  obtain ⟨m₁, st', sh, sp⟩ := h.shared.store st ha hv
  refine ⟨m₁, st', fun tm' less ext => ?_⟩
  obtain ⟨sh', sp'⟩ := sh.extended ext fun _ _ _ _ hp => storev_perm st' (less _ _ _ _ hp)
  exact h.update sh' (inject_incr_refl _) fun x hx => sp' x (sp x hx)

omit [Caller] in
/-- The code at a label. -/
theorem at_label {tf : Asm.Function} {lbl : Label} {c : Mach.code}
    (trf : transf_function syms f = .ok tf) (find : Mach.find_label lbl f.fn_code = some c) :
    ∃ ac pre, transl_code syms f c false = .ok ac ∧ tf.fn_code = pre ++ ac ∧
      label_pos lbl 0 tf.fn_code = some (list_length_z pre) := by
  obtain ⟨_, tr, _⟩ := transf_function_inv trf
  obtain ⟨_, ac, ht, pre, full, label⟩ := resolve_function (.of_translation tr) trf find
  exact ⟨ac, pre, ht, full, by simpa using label 0⟩

omit [Caller] in
theorem At.jump [ExternalCalls] {rel : Relocation} {ge : Genv} {tf : Asm.Function} {fb : Block}
    {rs temp : Regset} {i : Instruction} {k ac pre : Code} {lbl : Label} {m : Mem}
    (loc : At abi ge tf fb rs (i :: k)) (one : Expand.single i = true) (al : Expanded.usesSP i = false)
    (code : tf.fn_code = pre ++ ac) (label : label_pos lbl 0 tf.fn_code = some (list_length_z pre))
    (pc : temp .PC = rs .PC) (keep : ∀ r, r ≠ .PC → r ≠ .IR .X16 → temp r = rs r)
    (fire : ∀ f, Expanded.exec rel ge f i rs m = goto_label f lbl temp m) :
    ∃ t, Plus (Expanded.Step abi rel) ge (.State rs m) E0 (.State t m) ∧ At abi ge tf fb t ac ∧
      ∀ r, r ≠ .PC → r ≠ .IR .X16 → t r = rs r := by
  obtain ⟨xf, ofs, fn, go, next⟩ := loc.goto code label
  have block := loc.block
  obtain ⟨xf', gp, mid, suf, fn', gr, xcode, _, hm, hs, atPC, here, _⟩ := At.expose (p := [i]) loc
  cases fn.symm.trans fn'
  have gm : flatten mid = [i] := by
    have shape := (groups_shape gr).1.split.2.split.1
    rw [shape.single (fun j hj => by rw [hm] at hj; cases List.mem_singleton.mp hj; exact one), hm]
  rw [gm] at here
  obtain ⟨b, o, g, atPC', fn'', find⟩ := here.fetch
  cases (Val.Vptr.inj (atPC.symm.trans atPC')).1
  cases fn.symm.trans fn''
  refine ⟨Asm.set temp .PC (.Vptr fb ofs), plus_one _ (.internal fb o xf i rs m _ m atPC' fn find
    (by simp [al]) ((fire xf).trans (go temp m ?_))), next _ rfl, fun r hr hx => ?_⟩
  · obtain ⟨o, h⟩ := block
    exact ⟨o, pc.trans h⟩
  · rw [Asm.set, if_neg hr, keep r hr hx]

omit [Caller] in
theorem At.mem {ge : Genv} {tf : Asm.Function} {fb : Block} {rs : Regset} {i : Instruction} {k : Code}
    (loc : At abi ge tf fb rs (i :: k)) : i ∈ tf.fn_code := by
  obtain ⟨_, pre, suf, _, _, gr, map, _⟩ := loc
  rw [← (groups_shape gr).2, List.map_append, map]
  simp

omit [Caller] in
/-- A value that is used as a pointer has one image. -/
theorem pointer_unique {sp v x y : Val} {ty : Typ} {o : Ptrofs} (load : Mach.load_stack m sp ty o = some v)
    (hx : Val.inject j sp x) (hy : Val.inject j sp y) : x = y := by
  cases sp <;> try (cases load; done)
  cases hx with
  | inject_ptr _ _ _ _ _ h₁ e₁ =>
    cases hy with
    | inject_ptr _ _ _ _ _ h₂ e₂ =>
      cases h₁.symm.trans h₂
      rw [e₁, e₂]

omit [Caller] in
/-- The source releases its frame; the target memory does not change. -/
theorem Running.release (h : Running syms abi p xp N stk s f b δ top j m tm)
    (fr : Mem.free m b 0 f.fn_stacksize = some m') : Waiting syms abi p xp N stk s top j m' tm := by
  obtain ⟨sh, sp, own⟩ := h.shared.free fr h.frame.map
  refine ⟨sh, h.stack.keep (inject_incr_refl _) fun x _ => sp x, fun x h₁ h₂ => ?_⟩
  by_cases low : x < δ
  · exact sp x (h.free x h₁ low)
  by_cases mid : x < δ + f.fn_stacksize
  · exact own x (by omega) mid
  · exact sp x (h.frame.gap x (by omega) h₂)

/-- The return address in the frame is the caller's. -/
theorem Running.saved (h : Running syms abi p xp N stk s f b δ top j m tm) {o : Ptrofs}
    (load : Mach.load_stack m (.Vptr b POfs.zero) Tptr o = some (Mach.parent_ra s)) :
    Mach.load_stack tm (.Vptr stk (POfs.repr δ)) Tptr o = some (Mach.parent_ra s) := by
  obtain ⟨w, load', hw⟩ := Mem.loadv_inject h.shared.inj load
    (Val.offset_ptr_inject _ _ _ _ (inject_base h.frame.map))
  rw [(h.stack.parent_ra h.shared.globals).2 w hw] at load'
  exact load'

omit [Caller] in
theorem code_pointer {ge : Genv} {fb : Block} {fd : Mach.fundef} {v : Val} {bound size : _}
    (sh : Shared (LCC.Genv.globalenv p).genv_next bound size j m tm)
    (fn : LCC.Genv.find_funct_ptr (LCC.Genv.globalenv p) fb = some fd)
    (h : ∃ w, Val.inject j (.Vptr fb POfs.zero) w ∧ v = Expanded.enter ge w) : v = .Vptr fb POfs.zero := by
  obtain ⟨w, h, rfl⟩ := h
  have hb := sh.globals _ ((LCC.Genv.globalenv p).genv_defs_range (LCC.Genv.find_funct_ptr_iff.mp fn))
  cases h with
  | inject_ptr _ _ _ _ _ h e =>
    cases hb.symm.trans h
    rw [e, show POfs.add POfs.zero (POfs.repr 0) = POfs.zero from I64.add_zero _]
    exact Expanded.enter_function ge fb

omit [Caller] in
/-- The first instruction of a function. -/
theorem at_start {tf xf : Asm.Function} {fb : Block} {rs : Regset} {ge : Genv}
    (fn : LCC.Genv.find_funct_ptr ge fb = some (.Internal xf)) (ex : expand_function abi tf = .ok xf)
    (pc : rs .PC = .Vptr fb POfs.zero) : At abi ge tf fb rs tf.fn_code := by
  obtain ⟨gs, gr, _, _, _, _⟩ := expand_function_inv ex
  exact ⟨xf, [], gs, fn, ex, gr, (groups_shape gr).2, pc⟩

omit [Caller] in
theorem agree_pc {ms : Mach.regset} {rs : Regset} {v w : Val} (h : Agree ms (Asm.set rs .PC v)) :
    Agree ms (Asm.set rs .PC w) := by
  intro r
  have h := h r
  rw [Asm.set, if_neg (preg_not_reserved r).2.2.2.2] at h ⊢
  exact h

/-- A return from the intermediate state is silent. -/
def waits : Mach.State → Nat
  | .Returnstate .. => 1
  | _ => 0

section Step
variable [ExternalCalls] (rel : Relocation) (link : Linked syms abi p xp)
    (cover : ∀ fb f tf, LCC.Genv.find_funct_ptr (LCC.Genv.globalenv p) fb = some (.Internal f) →
      transf_function syms f = .ok tf → ∀ i ∈ tf.fn_code, covered i = true)
    (al : N % 16 = 0) (pos : 0 ≤ N) (small : N ≤ POfs.max_unsigned)
include link cover al pos small

/-- The simulation relation holds after one or more target steps, or the
    source has only returned from its `Returnstate`. -/
def Simulated (syms : Symbols) (abi : Archi.AbiKind) (p : Mach.program) (xp : Asm.Program) (N : Int)
    (rel : Relocation) (stk : Block) (s s' : Mach.State) (tr : Trace) (t : State) : Prop :=
  (∃ t', Plus (Expanded.Step abi rel) (LCC.Genv.globalenv xp) t tr t' ∧ Matches syms abi p xp N stk s' t') ∨
    (waits s' < waits s ∧ tr = E0 ∧ Matches syms abi p xp N stk s' t)

set_option maxHeartbeats 1000000 in
theorem step_run {s s' : Mach.State} {tr : Trace} {t : State}
    (step : Mach.Step abi (returnSite syms abi) (LCC.Genv.globalenv p) s tr s')
    (match_ : Matches syms abi p xp N stk s t) (fit : usage abi p s' ≤ N - Expanded.libraryStack) :
    Simulated syms abi p xp N rel stk s s' tr t := by
  have sym := link.symbols
  cases step with
  | exec_Mlabel s fb sp lbl c ms m =>
    cases match_ with
    | run world fn trf tr loc regs fl sp cached =>
      obtain ⟨k, hk, hi⟩ := transl_cons_inv tr
      change Res.ok (.Plabel lbl :: k) = .ok _ at hi
      cases hi
      obtain ⟨run, next⟩ := loc.single (rel := rel) rfl (fun h => by cases h) (fun _ => rfl) rfl
      exact .inl ⟨_, run, .run world fn trf hk next
        (regs.same fun r => if_neg (preg_not_reserved r).2.2.2.2) fl.next sp (by simp [it1_is_parent])⟩
  | exec_Mgetstack s fb sp o ty dst c ms m v load =>
    cases match_ with
    | run world fn trf tr loc regs fl sp cached =>
      obtain ⟨k, hk, hi⟩ := transl_cons_inv tr
      obtain ⟨w, load', hw⟩ := Mem.loadv_inject world.shared.inj load
        (Val.offset_ptr_inject _ _ _ _ (inject_base world.frame.map))
      obtain ⟨t, run, next, out⟩ := loc.getstack (rel := rel) hi (sp ▸ world.aligned al pos small) fl sp load'
      exact .inl ⟨_, run, .run world fn trf hk next ((regs.set hw dst).through out.agree) out.flags
        (out.sp.trans sp) (by simp [it1_is_parent])⟩
  | exec_Msetstack s fb sp src o ty c ms m m' ms' store hrs =>
    subst hrs
    cases match_ with
    | run world fn trf tr loc regs fl sp cached =>
      obtain ⟨k, hk, hi⟩ := transl_cons_inv tr
      obtain ⟨m₁, store', after⟩ := world.stored store
        (Val.offset_ptr_inject _ _ _ _ (inject_base world.frame.map)) (regs src)
      obtain ⟨t, tm', run, next, tsp, fl', kept, less, ext⟩ :=
        loc.setstack (rel := rel) hi (sp ▸ world.aligned al pos small) fl sp store'
      refine .inl ⟨_, run, .run (after _ less ext) fn trf hk next (regs.same kept) fl' (tsp.trans sp) ?_⟩
      intro h
      rw [show t (.IR .X15) = _ from kept .R15]
      exact cached h
  | exec_Mgetparam s fb f sp o ty dst c ms m v ms' hfun hlink load hrs =>
    subst hrs
    cases match_ with
    | run world fn trf tr loc regs fl sp cached =>
      cases fn.symm.trans hfun
      obtain ⟨k, hk, hi⟩ := transl_cons_inv tr
      obtain ⟨u, link', hu⟩ := Mem.loadv_inject world.shared.inj hlink
        (Val.offset_ptr_inject _ _ _ _ (inject_base world.frame.map))
      obtain ⟨w, load', hw⟩ := Mem.loadv_inject world.shared.inj load (Val.offset_ptr_inject _ _ _ _ hu)
      obtain ⟨t, run, next, out, cache⟩ := loc.getparam (rel := rel) hi (sp ▸ world.aligned al pos small) fl sp
        (fun h => pointer_unique load (cached h) hu) link' load'
      refine .inl ⟨_, run, .run world fn trf hk next
        (((regs.set (.val_inject_undef _) _).set hw dst).through out.agree) out.flags (out.sp.trans sp) ?_⟩
      intro h
      rw [cache h]
      exact hu
  | exec_Mop s fb sp op args dst c ms m v ms' eval hrs =>
    subst hrs
    cases match_ with
    | run world fn trf tr loc regs fl sp cached =>
      obtain ⟨k, hk, hi⟩ := transl_op_inv tr
      obtain ⟨w, eval', hw⟩ := eval_operation_inject (symbol_inject world.shared.globals)
        world.shared.inj (inject_base world.frame.map) (regs.args args) eval
      obtain ⟨t, run, next, out, kept⟩ := loc.op (rel := rel) hi (sp ▸ world.aligned al pos small) fl sp sym eval'
      refine .inl ⟨_, run, .run world fn trf hk next (((regs.undef _).set hw dst).through out.agree) out.flags
        (out.sp.trans sp) ?_⟩
      intro h
      simp only [it1_is_parent, Bool.and_eq_true] at h
      rw [show t (.IR .X15) = _ from kept .R15 (by rintro rfl; simp at h)]
      exact cached h.1
  | exec_Mload s fb sp chunk addr args dst c ms m a v ms' eval load hrs =>
    subst hrs
    cases match_ with
    | run world fn trf tr loc regs fl sp cached =>
      obtain ⟨k, hk, hi⟩ := transl_cons_inv tr
      obtain ⟨a', eval', ha⟩ := eval_addressing_inject (symbol_inject world.shared.globals)
        (inject_base world.frame.map) (regs.args args) eval
      obtain ⟨w, load', hw⟩ := Mem.loadv_inject world.shared.inj load ha
      obtain ⟨t, run, next, out⟩ := loc.load (rel := rel) hi (sp ▸ world.aligned al pos small) fl sym
        (by rw [sp]; exact eval') load'
      exact .inl ⟨_, run, .run world fn trf hk next (((regs.forget _).set hw dst).through out.agree) out.flags
        (out.sp.trans sp) (by simp [it1_is_parent])⟩
  | exec_Mstore s fb sp chunk addr args src c ms m m' a ms' eval store hrs =>
    subst hrs
    cases match_ with
    | run world fn trf tr loc regs fl sp cached =>
      obtain ⟨k, hk, hi⟩ := transl_cons_inv tr
      obtain ⟨a', eval', ha⟩ := eval_addressing_inject (symbol_inject world.shared.globals)
        (inject_base world.frame.map) (regs.args args) eval
      obtain ⟨m₁, store', after⟩ := world.stored store ha (regs src)
      obtain ⟨t, tm', run, next, tsp, fl', agree, less, ext⟩ :=
        loc.store (rel := rel) hi (sp ▸ world.aligned al pos small) fl sym (by rw [sp]; exact eval') store'
      exact .inl ⟨_, run, .run (after _ less ext) fn trf hk next (regs.through agree) fl'
        (tsp.trans sp) (by simp [it1_is_parent])⟩
  | exec_Mgoto s fb f sp lbl c ms m c' hfun find =>
    cases match_ with
    | run world fn trf tr loc regs fl sp cached =>
      cases fn.symm.trans hfun
      obtain ⟨k, hk, hi⟩ := transl_cons_inv tr
      change Res.ok (.Pb lbl :: k) = .ok _ at hi
      cases hi
      obtain ⟨ac, pre, ht, code, label⟩ := at_label trf find
      obtain ⟨t, run, next, kept⟩ := loc.jump (rel := rel) (m := _) rfl rfl code label rfl
        (fun _ _ _ => rfl) (fun _ => rfl)
      have res := preg_not_reserved
      exact .inl ⟨_, run, .run world fn trf ht next
        (regs.same fun r => kept _ (res r).2.2.2.2 (res r).1) (fl.keep fun c => kept _ (by simp) (by simp))
        ((kept _ (by simp) (by simp)).trans sp) (by simp)⟩
  | exec_Mcond_true s fb f sp cond args lbl c ms m c' ms' eval hfun find hrs =>
    subst hrs
    cases match_ with
    | run world fn trf tr loc regs fl sp cached =>
      cases fn.symm.trans hfun
      obtain ⟨k, hk, hi⟩ := transl_cons_inv tr
      obtain ⟨ac, pre, ht, code, label⟩ := at_label trf find
      obtain ⟨t, run, next, tsp, fl', kept⟩ := At.cond (rel := rel) hi loc
        (sp ▸ world.aligned al pos small) fl
        (eval_condition_inject (regs.args args) world.shared.inj eval) (fun _ => ⟨code, label⟩)
      exact .inl ⟨_, run, .run world fn trf ht next (regs.same kept) fl' (tsp.trans sp) (by simp)⟩
  | exec_Mcond_false s fb sp cond args lbl c ms m ms' eval hrs =>
    subst hrs
    cases match_ with
    | run world fn trf tr loc regs fl sp cached =>
      obtain ⟨k, hk, hi⟩ := transl_cons_inv tr
      obtain ⟨t, run, next, tsp, fl', kept⟩ := At.cond (rel := rel) (jc := []) (pre := []) hi loc
        (sp ▸ world.aligned al pos small) fl
        (eval_condition_inject (regs.args args) world.shared.inj eval) (fun h => by cases h)
      exact .inl ⟨_, run, .run world fn trf hk next (regs.same kept) fl' (tsp.trans sp)
        (by simp [it1_is_parent])⟩
  | exec_Mjumptable s fb f sp a tbl c ms m n lbl c' ms' harg nth hfun find hrs =>
    subst hrs
    cases match_ with
    | run world fn trf tr loc regs fl sp cached =>
      cases fn.symm.trans hfun
      obtain ⟨k, hk, hi⟩ := transl_cons_inv tr
      obtain ⟨r, hr, rfl⟩ := transl_table_inv hi
      obtain ⟨ac, pre, ht, code, label⟩ := at_label trf find
      have val : ∀ (j : Meminj) (rs : Regset), Related j ms (rs ∘ preg_of) →
          (rs ∘ preg_of) a = .Vint n := by
        intro j rs h
        have := h a
        rw [harg] at this
        generalize (rs ∘ preg_of) a = w at this ⊢
        cases this
        rfl
      obtain ⟨t, run, next, kept⟩ := loc.jump (rel := rel) (m := _) rfl rfl code label
        (temp := Asm.set _ (.IR .X16) .Vundef) rfl (fun _ _ hx => if_neg hx)
        (fun f => table_instr hr (val _ _ regs) nth (fun _ => .lessdef_refl _) rel (LCC.Genv.globalenv xp) _ f)
      have res := preg_not_reserved
      exact .inl ⟨_, run, .run world fn trf ht next
        ((regs.forget _).same fun r => kept _ (res r).2.2.2.2 (res r).1)
        (fl.keep fun c => kept _ (by simp) (by simp)) ((kept _ (by simp) (by simp)).trans sp) (by simp)⟩
  | exec_Mcall s fb sp sig ros c ms m f f' ra find hfun hra =>
    cases match_ with
    | run world fn trf tr loc regs fl sp cached =>
      cases fn.symm.trans hfun
      obtain ⟨k, hk, hi⟩ := transl_cons_inv tr
      obtain ⟨i, rfl, one, nosp, real, shape⟩ := call_shape hi rel (LCC.Genv.globalenv xp)
      obtain ⟨pc, hpc, exec⟩ := shape _ _ _ _ _ sym world.shared.globals regs find
      obtain ⟨back, resume⟩ := loc.returns one real trf hk (returnSite_spec (loc.site trf hk) hra)
      have res := preg_not_reserved
      refine .inl ⟨_, plus_one _ (loc.step_in one nosp (fun xf fx => (exec xf _).trans (by rw [back xf fx]))),
        .entry ⟨world.shared, .push world.stack fn trf world.frame hk resume, world.free⟩
          (regs.same fun r => ?_) ((fl.set (by simp)).set (by simp)) ?_ ⟨_, hpc, rfl⟩ rfl⟩
      · simp [Asm.set, (res r).2.2.2.2, (res r).2.2.1]
      · exact sp
  | exec_Mtailcall s fb b o sig ros c ms m f f' m' find hfun hlink load free =>
    cases match_ with
    | run world fn trf tr loc regs fl sp cached =>
      cases fn.symm.trans hfun
      obtain ⟨k, hk, hi⟩ := transl_cons_inv tr
      obtain ⟨i, rfl, one, nosp, shape⟩ := tailcall_shape hi rel (LCC.Genv.globalenv xp)
      obtain ⟨t, run, next, tsp, ra, fl', kept⟩ := loc.leave (rel := rel) fl sp
        (sp ▸ world.aligned al pos small) (world.saved load)
      have regs' := regs.same kept
      obtain ⟨pc, hpc, exec⟩ := shape _ _ _ _ _ sym world.shared.globals regs' find
      obtain ⟨_, _, sig, _⟩ := transf_function_inv trf
      refine .inl ⟨_, plus_star_trans _ run (star_one _ (next.step one (by simp [nosp]) (fun f => exec f _))) rfl,
        .entry (world.release free) (regs'.same fun r => ?_) (fl'.set (by simp)) ?_ ⟨_, hpc, rfl⟩ ra⟩
      · simp [Asm.set, (preg_not_reserved r).2.2.2.2]
      · change t .SP = _
        rw [tsp, sig, world.frame.size]
  | exec_Mreturn s fb b o c ms m f m' hfun hlink load free =>
    cases match_ with
    | run world fn trf tr loc regs fl sp cached =>
      cases fn.symm.trans hfun
      obtain ⟨k, hk, hi⟩ := transl_cons_inv tr
      change Res.ok (make_epilogue f (.Pret .X30 :: k)) = .ok _ at hi
      cases hi
      obtain ⟨t, run, next, tsp, ra, fl', kept⟩ := loc.leave (rel := rel) fl sp
        (sp ▸ world.aligned al pos small) (world.saved load)
      obtain ⟨_, _, sig, _⟩ := transf_function_inv trf
      have back : ∀ tm, Expanded.Step abi rel (LCC.Genv.globalenv xp) (.State t tm) E0
          (.State (Asm.set t .PC (Expanded.enter (LCC.Genv.globalenv xp) (t (.IR .X30)))) tm) :=
        fun _ => next.step rfl (fun h => by cases h) (fun _ => rfl)
      refine .inl ⟨_, plus_star_trans _ run (star_one _ (back _)) rfl,
        .done (world.release free) ((regs.same kept).same fun r => ?_) (fl'.set (by simp)) ?_ (congrArg (Expanded.enter _) ra)⟩
      · simp [Asm.set, (preg_not_reserved r).2.2.2.2]
      · change t .SP = _
        rw [tsp, sig, world.frame.size]
  | exec_Mbuiltin s fb sp ms m ef args res c vs _ v ms' m' hargs call hrs =>
    subst hrs
    cases match_ with
    | run world fn trf tr loc regs fl sp cached =>
      obtain ⟨k, hk, hi⟩ := transl_cons_inv tr
      change Res.ok (.Pbuiltin ef (args.map (map_builtin_arg preg_of)) (map_builtin_res preg_of res) :: k) =
        .ok _ at hi
      cases hi
      obtain ⟨ws, hargs', hws⟩ := builtin_args_inject hargs world.shared.globals
        (inject_base world.frame.map) regs world.shared.inj
      rw [← sp] at hargs'
      obtain ⟨ws', hargs'', le⟩ := builtin_args (fun _ => .lessdef_refl _) (Mem.extends_refl _) hargs'
      obtain ⟨j', w, tm', call', hw, sh, incr, sps⟩ := world.shared.external (Pos.le_refl _) link.senv call
        (inject_lessdef_list hws le)
      obtain ⟨t, run, next, eff⟩ := loc.builtin (rel := rel) (cover _ _ _ fn trf _ loc.mem)
        (sp ▸ world.aligned al pos small)
        (eval_builtin_args_preserved sym hargs'') call'
      exact .inl ⟨_, run, .run (world.update sh incr sps) fn trf hk next
        ((((regs.incr incr).undef _).set_res res hw).through eff.agree) (eff.flags fl) (eff.sp.trans sp)
        (by simp [it1_is_parent])⟩
  | exec_function_internal s fb ms m f m₁ m₂ m₃ b ms' hfun alloc saveSP saveRA hrs =>
    subst hrs
    cases match_ with
    | entry world regs fl sp pc ra =>
      obtain ⟨tf, xf, trf, ex, fn'⟩ := link.internal _ _ hfun
      obtain ⟨ac, tr, sig, code, _⟩ := transf_function_inv trf
      have loc := at_start fn' ex (code_pointer world.shared hfun pc)
      rw [code] at loc
      obtain ⟨q16, q0, qN⟩ := world.stack.bounds al pos
      have room := world.stack.usage
      simp only [usage, frameBytes_eq hfun] at fit
      have := show 0 ≤ Expanded.libraryStack by decide
      obtain ⟨t, tm', j', δ, run, next, size, δ0, δ16, sz0, tsp, x15, fl', sh, incr, at_b, kept, sps⟩ :=
        loc.enter (rel := rel) world.shared small sp q16 qN fl (by rw [sig]; omega) world.free alloc saveSP saveRA
          (sp ▸ world.stack.parent_sp) (ra ▸ (world.stack.parent_ra world.shared.globals).1)
      rw [sig] at size
      have ex0 : 0 ≤ extra abi f.fn_sig := by
        rcases extra_cases abi f.fn_sig with e | e <;> rw [e] <;> decide
      refine .inl ⟨_, run, .run ⟨sh, world.stack.keep incr fun x hx => sps x (.inr (by omega)),
        ⟨at_b, size, δ16, δ0, sz0, fun x h₁ h₂ => sps x (.inr h₁) (world.free x (by omega) h₂)⟩,
        fun x h₁ h₂ => sps x (.inl h₂) (world.free x h₁ (by omega))⟩ hfun trf tr next ?_ fl' tsp ?_⟩
      · intro r
        simp only [destroyed_at_function_entry, Mach.undef_regs, Mach.Regmap.set]
        split
        · exact .val_inject_undef _
        · rename_i h
          rw [show (t ∘ preg_of) r = _ from kept r h]
          exact regs.incr incr r
      · intro _
        rw [x15, sp]
        exact val_inject_incr _ _ _ _ incr world.stack.parent_sp
  | exec_function_external s fb ms m _ ms' ef args v m' hfun hargs call hrs =>
    subst hrs
    cases match_ with
    | @entry _ _ _ _ _ _ _ rs world regs fl sp pc ra =>
      obtain ⟨q16, q0, qN⟩ := world.stack.bounds al pos
      obtain ⟨ws, hargs', hws⟩ := external_args_inject regs (sp ▸ world.stack.parent_sp) world.shared.inj hargs
      have room := world.stack.usage
      simp only [usage] at fit
      obtain ⟨tm₁, hy, shared, spares⟩ := world.shared.yield (by omega) (by omega) world.free
      obtain ⟨j', w, tm', call', hw, sh, incr, sps⟩ := shared.external (Pos.le_refl _) link.senv call hws
      obtain ⟨_, tsp, agree⟩ := external_result (rs := rs) (ef_sig ef) (fun _ => .lessdef_refl _) (.lessdef_refl w)
      refine .inl ⟨_, plus_one _ (.external fb ef ws w _ _ tm₁ _ _ tm' (code_pointer world.shared hfun pc)
        (link.external _ _ hfun) (sp ▸ aligned_ptr q16 q0 (by omega)) hargs' (sp ▸ hy) call' rfl),
        .done ⟨sh, world.stack.keep incr fun x _ hx => sps x (spares x hx),
            fun x h₁ h₂ => sps x (spares x (world.free x h₁ h₂))⟩
          (((regs.incr incr).returned (ef_sig ef) hw).through (agree_pc agree)) ?_ (tsp.trans sp)
          (congrArg (Expanded.enter _) ra)⟩
      intro c
      obtain ⟨d, hd⟩ := loc_result_one (ef_sig ef)
      refine .inl ?_
      simp only [loc_external_result, hd, map_rpair, set_pair, Asm.set]
      rw [if_neg (by simp), if_neg (by cases d <;> simp [preg_of])]
      rfl
  | exec_return s fb sp ra c ms m =>
    cases match_ with
    | done world regs fl sp pc =>
      cases world.stack with
      | push below fn trf frame tr resume =>
        exact .inr ⟨Nat.zero_lt_succ 0, rfl, .run ⟨world.shared, below, frame, world.free⟩ fn trf tr
          (resume _ pc) regs fl sp (by simp)⟩

end Step

end LCC.AArch64.Expand
