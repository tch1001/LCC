/-
  Forward simulation from Mach to the expanded program.

  The target keeps all frames in one stack block of `stackSize` bytes. The
  source has a block for each frame and unlimited stack, so the simulation
  follows source steps whose stack usage leaves sixteen bytes. The return
  addresses of the source are those of the expanded code.
-/
import LCC.X86.AsmexpandProof.Static.Library
import LCC.X86.AsmexpandProof.Static.Copy

namespace LCC.AsmexpandProof.Static
open Asm Asmgen Asmgenproof Smallstep Ireg

attribute [local instance] origin

variable [Mode]

/-- The steps of the expanded program. -/
def Mode.Step (F : Open.Meaning) (H : Raw.Marks) : genv → Asm.State → Trace → Asm.State → Prop :=
  match Mode.writes with
  | some G => Write.Step G H
  | none => if Mode.heap then Heap.Step F H else Raw.Step F H

/-- Bytes that frames may use. The rest is for the return address of the next call. -/
def stackLimit : Int := stackSize - 16

/-- A call reaches code, or an external function that the expanded program
    may call. -/
def Proper (p : Mach.program) : Mach.State → Prop
  | .Callstate _ fb _ _ => ∀ ef, Genv.find_funct_ptr (Genv.globalenv p) fb = some (.External ef) → callable Mode.heap ef = true
  | _ => True

section
variable (p : Mach.program) (H : Raw.Marks) (xp : Asm.program)

/-- Memory and stack above `q`; everything below is free. -/
structure World (stk : Block) (s : List Mach.Stackframe) (q : Int) (j : Meminj) (m tm : Mem) : Prop where
  shared : Shared (Genv.globalenv p).genv_next stk stackSize j m tm
  stack : Stack p H xp stk stackSize j m tm s q
  free : ∀ x, 0 ≤ x → x < q → Spare j m tm stk x

/-- Memory and stack while `f` runs in the block `b`. -/
structure Running (stk : Block) (s : List Mach.Stackframe) (f : Mach.Function) (b : Block)
    (δ top : Int) (j : Meminj) (m tm : Mem) : Prop where
  shared : Shared (Genv.globalenv p).genv_next stk stackSize j m tm
  stack : Stack p H xp stk stackSize j m tm s top
  frame : Frame stk j m tm f b δ top (Mach.parent_ra s)
  free : ∀ x, 0 ≤ x → x < δ → Spare j m tm stk x

inductive Matches : Mach.State → Asm.State → Prop where
  | entry {stk s q j m tm fb ms} {rs : regset} (world : World p H xp stk s q j m tm) (room : 8 ≤ q)
      (pass : Passed j ms rs) (sp : rs (.IR RSP) = .Vptr stk (POfs.repr (q - 8)))
      (pc : Val.inject j (.Vptr fb POfs.zero) (rs .PC)) (held : Holds tm stk (q - 8) (Mach.parent_ra s))
      (known : ∀ ef, Genv.find_funct_ptr (Genv.globalenv p) fb = some (.External ef) → callable Mode.heap ef = true ∧
        ((ef_sig ef).sig_cc.cc_vararg.isSome = true → ∃ n : Fin 9, rs (.IR RAX) = .Vint (I32.repr n))) :
      Matches (.Callstate s fb ms m) (.State rs tm)
  | run {stk s f b δ top j m tm fb ms c before ac tf xf} {rs : regset}
      (world : Running p H xp stk s f b δ top j m tm)
      (fn : Genv.find_funct_ptr (Genv.globalenv p) fb = some (.Internal f))
      (trf : transf_function f = .ok tf) (tr : transl_code f c before = .ok ac)
      (cov : ∀ i ∈ ac, Within p i) (small : list_length_z (expandCode tf.fn_code) ≤ POfs.max_unsigned)
      (loc : At H (Genv.globalenv xp) xf fb rs ac) (code : Image H fb xf tf.fn_code)
      (regs : Related j ms (rs ∘ preg_of)) (sp : rs (.IR RSP) = .Vptr stk (POfs.repr δ))
      (cached : before = true → Val.inject j (Mach.parent_sp s) (rs (.IR RAX))) :
      Matches (.State s fb (.Vptr b POfs.zero) c ms m) (.State rs tm)
  | done {stk s q j m tm ms} {rs : regset} (world : World p H xp stk s q j m tm)
      (regs : Related j ms (rs ∘ preg_of)) (sp : rs (.IR RSP) = .Vptr stk (POfs.repr q))
      (pc : rs .PC = Mach.parent_ra s) :
      Matches (.Returnstate s ms m) (.State rs tm)
end

variable {p : Mach.program} {H : Raw.Marks} {xp : Asm.program} {stk : Block} {s : List Mach.Stackframe} {f : Mach.Function}
    {b : Block} {δ top q : Int} {j j' : Meminj} {m m' tm tm' : Mem}

theorem Running.update (h : Running p H xp stk s f b δ top j m tm)
    (sh : Shared (Genv.globalenv p).genv_next stk stackSize j m' tm')
    (kept : ∀ lo, Kept stk lo j j m m' tm tm') : Running p H xp stk s f b δ top j m' tm' :=
  ⟨sh, h.stack.keep (kept 0) (h.stack.bounds (by decide) (by decide)).2.1, h.frame.keep (kept 0) h.frame.low,
    fun x h₁ h₂ => Kept.all kept x (h.free x h₁ h₂)⟩

/-- Parallel stores. -/
theorem Running.stored (h : Running p H xp stk s f b δ top j m tm) {chunk : MemoryChunk}
    {a a' v v' : Val} (st : Mem.storev chunk m a v = some m') (ha : Val.inject j a a') (hv : Val.inject j v v') :
    ∃ tm', Mem.storev chunk tm a' v' = some tm' ∧ Running p H xp stk s f b δ top j m' tm' := by
  obtain ⟨tm', st', sh, k⟩ := h.shared.store st ha hv
  exact ⟨tm', st', h.update sh k⟩

omit [Mode] in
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

omit [Mode] in
/-- Bytes of a return address have one image. -/
theorem encoded_unique {v : Val} {l : List Memval} (h : ListForall2 (memval_inject j) (encode_val Mptr v) l)
    (only : ∀ w, Val.inject j v w → w = v) (ty : Val.has_type v Tptr) : l = encode_val Mptr v := by
  have same : ∀ {k l : List Memval}, ListForall2 (memval_inject j) k l →
      (∀ a ∈ k, (∃ n, a = .Byte n) ∨ ∃ q n, a = .Fragment v q n) → l = k := by
    intro k l h
    induction h with
    | nil => exact fun _ => rfl
    | cons hd _ ih =>
      intro all
      rw [ih fun a ha => all a (.tail _ ha)]
      congr 1
      rcases all _ (.head _) with ⟨n, rfl⟩ | ⟨q, n, rfl⟩
      · cases hd
        rfl
      · cases hd with
        | frag _ _ _ _ hv => rw [only _ hv]
  refine same h fun a ha => ?_
  cases v with
  | Vundef => cases only (.Vint 0) (.val_inject_undef _)
  | Vlong n =>
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp (show a ∈ (encode_int 8 (I64.unsigned n)).map Memval.Byte from ha)
    exact .inl ⟨x, rfl⟩
  | Vptr b o =>
    obtain ⟨n, h⟩ := in_inj_value a (.Vptr b o) .Q64 ha
    exact .inr ⟨_, n, h⟩
  | Vint | Vfloat | Vsingle => exact ty.elim

/-- The source releases its frame; the target memory does not change. The
    return address is still there. -/
theorem Running.release (h : Running p H xp stk s f b δ top j m tm)
    (slot : Mach.slot_intact f s m b)
    (fr : Mem.free m b 0 f.fn_stacksize = some m') :
    World p H xp stk s top j m' tm ∧ 8 ≤ top ∧ Holds tm stk (top - 8) (Mach.parent_ra s) ∧
      Mem.loadv Mptr tm (.Vptr stk (POfs.repr (top - 8))) = some (Mach.parent_ra s) := by
  have size := h.frame.size
  have low := h.frame.low
  obtain ⟨_, _, hi⟩ := h.stack.bounds (by decide) (by decide)
  have big : stackSize ≤ POfs.max_unsigned := by decide
  obtain ⟨ptr, only, tyra⟩ := h.stack.parent_ra h.shared.globals
  obtain ⟨sh, k, freed⟩ := h.shared.free fr h.frame.map
  have spare : ∀ x, 0 ≤ x → x < top → Spare j m' tm stk x := by
    intro x h₁ h₂
    by_cases a : x < δ
    · exact ⟨(h.free x h₁ a).1, fun b' d hj hp => (h.free x h₁ a).2 b' d hj
        (Mem.perm_free_3 _ _ _ _ _ fr _ _ _ _ hp)⟩
    by_cases c : x < δ + f.fn_stacksize
    · exact freed x (by omega) c
    · obtain ⟨gap, _⟩ := h.frame.gap (by omega)
      exact ⟨(gap x (by omega) h₂).1, fun b' d hj hp => (gap x (by omega) h₂).2 b' d hj
        (Mem.perm_free_3 _ _ _ _ _ fr _ _ _ _ hp)⟩
  have holds : Holds tm stk (top - 8) (Mach.parent_ra s) := by
    by_cases odd : f.fn_stacksize % 16 = 0
    · obtain ⟨s8, al8, _, hra, _⟩ := frameOk_spec h.frame.layout
      have slot : Mem.loadbytes m b (f.fn_stacksize - 8) (size_chunk Mptr) = some (encode_val Mptr (Mach.parent_ra s)) := by
        have : Mach.Origin.saved f.fn_stacksize (Mach.parent_ra s) = Mach.parent_ra s := if_pos odd
        rw [← hra, ← this]
        exact slot
      obtain ⟨l, hl, inj⟩ := Mem.loadbytes_inject h.shared.inj slot h.frame.map
      rw [encoded_unique inj only tyra] at hl
      unfold Mem.loadbytes at hl
      split at hl <;> try contradiction
      have hl := Option.some.inj hl
      rw [show f.fn_stacksize - 8 + δ = top - 8 by omega] at hl
      exact hl
    · exact (h.frame.gap odd).2
  refine ⟨⟨sh, h.stack.keep (k top) (Int.le_refl _), spare⟩, by omega, holds, ?_⟩
  rw [loadv_at _ _ _ (by omega) (by rw [pointer_size]; omega)]
  exact holds.load (by omega) (fun i h₁ h₂ => Mem.perm_implies _ _ _ _ _ _ (spare i (by omega) (by omega)).1
    (by constructor)) tyra

/-- A return from the intermediate state is silent. -/
def waits : Mach.State → Nat
  | .Returnstate .. => 1
  | _ => 0

omit [Mode] in
theorem transl_cons {i : Mach.Instruction} {c : Mach.code} {before : Bool} {ac : code}
    (h : transl_code f (i :: c) before = .ok ac) :
    ∃ k, transl_code f c (it1_is_parent before i) = .ok k ∧ transl_instr f i before k = .ok ac := by
  simp only [transl_code] at h
  exact Res.bind_inversion h

omit [Mode] in
theorem label_covered {l : label} {c c' : code} (h : find_label l c = some c') (cov : ∀ i ∈ c, Within p i) :
    ∀ i ∈ c', Within p i := by
  induction c with
  | nil => cases h
  | cons i c ih =>
    rw [find_label] at h
    split at h
    · cases h
      exact fun j hj => cov j (.tail _ hj)
    · exact ih h fun j hj => cov j (.tail _ hj)

/-- A known function is at its own address in the target. -/
theorem code_pointer {fd : Mach.fundef} {fb bound : Block} {size : Int} {v : Val}
    (sh : Shared (Genv.globalenv p).genv_next bound size j m tm)
    (fn : Genv.find_funct_ptr (Genv.globalenv p) fb = some fd) (h : Val.inject j (.Vptr fb POfs.zero) v) :
    v = .Vptr fb POfs.zero := by
  have hb := sh.globals _ ((Genv.globalenv p).genv_defs_range (Genv.find_funct_ptr_iff.mp fn))
  cases h with
  | inject_ptr _ _ _ _ _ h e =>
    cases hb.symm.trans h
    rw [e]
    exact congrArg _ (I64.add_zero _)

omit [Mode] in
/-- The first instruction of a function. -/
theorem at_start {H : Raw.Marks} {ge : genv} {xf : Asm.Function} {fb : Block} {rs : regset} {c : code}
    (fn : Genv.find_funct_ptr ge fb = some (.Internal xf)) (code : Image H fb xf c)
    (small : list_length_z (expandCode c) ≤ POfs.max_unsigned) (pc : rs .PC = .Vptr fb POfs.zero) : At H ge xf fb rs c :=
  ⟨fn, code.text ▸ small, _, pc, code.here (p := []) (code.text ▸ .code_tail_0 _)⟩

omit [Mode] in
theorem mem_after {k ac : code} (h : k <:+ ac) (cov : ∀ i ∈ ac, Within p i) : ∀ i ∈ k, Within p i :=
  fun i hi => cov i (h.subset hi)

omit [Mode] in
/-- The register of an indirect call is not the one that has the bound on
    vector registers. -/
theorem covered_register {r : ireg} {sg : Signature} (h : (decide (r ≠ .RAX) || (fixup sg).isEmpty) = true) :
    (Preg.IR r ≠ .IR RAX ∨ fixup sg = []) := by
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.isEmpty_iff] at h
  exact h.imp (fun h e => h (Preg.IR.inj e)) id

omit [Mode] in
theorem Linked.covered (link : Linked p H xp) {fb : Block} {f : Mach.Function} {tf : Asm.Function}
    (fn : Genv.find_funct_ptr (Genv.globalenv p) fb = some (.Internal f)) (trf : transf_function f = .ok tf) :
    (∀ i ∈ tf.fn_code, Within p i) ∧ list_length_z (expandCode tf.fn_code) ≤ POfs.max_unsigned := by
  obtain ⟨tf', _, trf', c, _, _, calm⟩ := link.internal _ _ fn
  cases trf.symm.trans trf'
  exact ⟨fun i hi => ⟨(covered_spec trf c).2.1 i hi, calm i hi⟩, (covered_spec trf c).2.2⟩

omit [Mode] in
theorem _root_.LCC.Mach.has_signature.external {ge : Mach.genv} {b : Block} {sg : Signature} (h : Mach.has_signature ge b sg)
    {ef : ExternalFunction} (hf : Genv.find_funct_ptr ge b = some (.External ef)) : ef_sig ef = sg := by
  obtain ⟨_, h, e⟩ := h
  cases h.symm.trans hf
  exact e

/-- A call: the callee is entered with the return address on the stack. -/
theorem Running.call {F : Open.Meaning} {xf : Asm.Function} {fb fb' : Block} {rs : regset} {sg : Signature}
    {i : Instruction} {k : code} {c : Mach.code} {ms : Mach.regset} {tf : Asm.Function} {ra : Ptrofs} {dst : Val}
    (world : Running p H xp stk s f b δ top j m tm)
    (fn : Genv.find_funct_ptr (Genv.globalenv p) fb = some (.Internal f))
    (trf : transf_function f = .ok tf) (tr : transl_code f c false = .ok k)
    (cov : ∀ i ∈ k, Within p i) (small : list_length_z (expandCode tf.fn_code) ≤ POfs.max_unsigned)
    (loc : At H (Genv.globalenv xp) xf fb rs (i :: k)) (code : Image H fb xf tf.fn_code)
    (regs : Related j ms (rs ∘ preg_of)) (sp : rs (.IR RSP) = .Vptr stk (POfs.repr δ))
    (shape : group i = fixup sg ++ [i]) (un : marksOf i = (group i).map fun _ => false) (hra : returns f c ra) (room : 16 ≤ δ)
    (exec_call : ∀ t : regset, (∀ r, data_preg r = true → (r ≠ .IR RAX ∨ fixup sg = []) → t r = rs r) →
      exec (Genv.globalenv xp) xf i t tm = pushReturn dst t tm)
    (at_dst : Val.inject j (.Vptr fb' POfs.zero) dst) (sig : Mach.has_signature (Genv.globalenv p) fb' sg)
    (ok : ∀ ef, Genv.find_funct_ptr (Genv.globalenv p) fb' = some (.External ef) → callable Mode.heap ef = true) :
    ∃ t, Plus (Raw.Step F H) (Genv.globalenv xp) (.State rs tm) E0 t ∧
      Matches p H xp (.Callstate (.Stackframe fb (.Vptr b POfs.zero) (.Vptr fb ra) c :: s) fb' ms m) t := by
  obtain ⟨t₁, run₁, next, keep₁, vec⟩ := loc.fixup (F := F) (tm := tm) shape un
  obtain ⟨_, _, hi⟩ := world.stack.bounds (by decide) (by decide)
  have size := world.frame.size
  obtain ⟨hf, len, o, pc, tail⟩ := next
  have back : ra = POfs.add o POfs.one := by
    have after := code_tail_next_int len tail.tail
    have h := hra tf k trf small tr
    rw [← code.text] at h
    rw [← I64.repr_unsigned ra, ← I64.repr_unsigned (POfs.add o POfs.one)]
    exact congrArg _ (code_tail_unique h after)
  have al := world.frame.aligned
  obtain ⟨t, tm', push, at_dst', sp', keep, sh, kept, spare, holds⟩ := push_call (q := δ) (dst := dst) world.shared
    (by decide) ((keep₁ _ rfl (.inl (by simp))).trans sp) (by omega) (by omega) (by omega) pc world.free
  have step := Next.step (F := F) ⟨hf, len, o, pc, tail⟩ ((exec_call _ keep₁).trans push)
  refine ⟨_, star_plus_trans _ run₁ (plus_one _ step) rfl, .entry (q := δ)
    ⟨sh, .push (world.stack.keep kept (by omega)) fn trf (world.frame.keep kept (Int.le_refl _)) ⟨tr, cov⟩
      ⟨xf, fun u hu => ⟨⟨hf, len, _, hu, back ▸ (tail.next len).1⟩, code⟩⟩, fun x h₁ h₂ => spare x (world.free x h₁ h₂)⟩
    (by omega) (.of regs fun r hr hs ha => ?_) sp' (at_dst' ▸ at_dst) (back ▸ holds) fun ef hef => ?_⟩
  · exact (keep r (data_diff hr rfl) hs).trans (keep₁ r hr (.inl ha))
  · refine ⟨ok ef hef, fun v => ?_⟩
    obtain ⟨n, hn⟩ := vec (sig.external hef ▸ v)
    exact ⟨n, (keep _ (by simp) (by simp)).trans hn⟩

/-- A tail call: the callee returns to the caller of the current function. -/
theorem Running.tail_call {F : Open.Meaning} {xf : Asm.Function} {fb fb' : Block} {rs : regset} {sg : Signature}
    {i : Instruction} {k : code} {ms : Mach.regset} {dst : regset → Val}
    (world : Running p H xp stk s f b δ top j m tm)
    (slot : Mach.slot_intact f s m b) (fr : Mem.free m b 0 f.fn_stacksize = some m')
    (loc : At H (Genv.globalenv xp) xf fb rs (.Pfreeframe f.fn_stacksize f.fn_retaddr_ofs f.fn_link_ofs :: i :: k))
    (regs : Related j ms (rs ∘ preg_of)) (sp : rs (.IR RSP) = .Vptr stk (POfs.repr δ))
    (shape : group i = fixup sg ++ [i]) (un : marksOf i = (group i).map fun _ => false)
    (exec_jump : ∀ t : regset, exec (Genv.globalenv xp) xf i t tm = .Next (Pregmap.set .PC (dst t) t) tm)
    (at_dst : ∀ t : regset, (∀ r, data_preg r = true → r ≠ .IR RSP → (r ≠ .IR RAX ∨ fixup sg = []) → t r = rs r) →
      Val.inject j (.Vptr fb' POfs.zero) (dst t)) (sig : Mach.has_signature (Genv.globalenv p) fb' sg)
    (ok : ∀ ef, Genv.find_funct_ptr (Genv.globalenv p) fb' = some (.External ef) → callable Mode.heap ef = true) :
    ∃ t, Plus (Raw.Step F H) (Genv.globalenv xp) (.State rs tm) E0 t ∧ Matches p H xp (.Callstate s fb' ms m') t := by
  obtain ⟨world', room, holds, _⟩ := world.release slot fr
  obtain ⟨t₀, run₀, next₀, sp₀, keep₀⟩ := loc.leave (F := F) (tm := tm) sp world.frame.extent
  obtain ⟨t₁, run₁, next, keep₁, vec⟩ := next₀.fixup (F := F) (tm := tm) shape un
  have step := next.step (F := F) (exec_jump t₁)
  refine ⟨_, plus_star_trans _ run₀ (star_trans _ run₁ (star_one _ step) rfl) rfl, .entry world' room
    (.of regs fun r hr hs ha => ?_) ?_ (at_dst t₁ fun r hr hs ha => (keep₁ r hr ha).trans (keep₀ r hr hs)) holds
    fun ef hef => ?_⟩
  · exact (Pregmap.gso _ _ _ _ (data_diff hr rfl)).trans ((keep₁ r hr (.inl ha)).trans (keep₀ r hr hs))
  · exact (keep₁ _ rfl (.inl (by simp))).trans sp₀
  · exact ⟨ok ef hef, fun v => vec (sig.external hef ▸ v)⟩

omit [Mode] in
/-- Run the translation of one instruction, up to the code of the rest. -/
theorem At.straight {F : Open.Meaning} {H : Raw.Marks} {ge : genv} {xf : Asm.Function} {fb : Block} {rs t : regset} {ac k : code}
    (loc : At H ge xf fb rs ac) (adds : ∃ q, ac = q ++ k ∧ ∀ i ∈ q, Static.plain i = true)
    (run : exec_straight ge xf ac rs m k t m') :
    Plus (Raw.Step F H) ge (.State rs m) E0 (.State t m') ∧ At H ge xf fb t k ∧ k <:+ ac := by
  obtain ⟨q, rfl, pl⟩ := adds
  obtain ⟨steps, next⟩ := loc.plain (F := F) pl run
  exact ⟨steps, next, List.suffix_append _ _⟩

section Step
variable [ExternalCalls] {F : Open.Meaning} (allowed : Allowed F) (link : Linked p H xp)

/-- The simulation relation holds after one or more target steps, or the
    source has only returned from its `Returnstate`. -/
def Simulated (F : Open.Meaning) (p : Mach.program) (H : Raw.Marks) (xp : Asm.program) (s s' : Mach.State) (tr : Trace)
    (t : Asm.State) : Prop :=
  (∃ t', Plus (Raw.Step F H) (Genv.globalenv xp) t tr t' ∧ Matches p H xp s' t') ∨
    (waits s' < waits s ∧ tr = E0 ∧ Matches p H xp s' t)

include allowed link

set_option maxHeartbeats 1000000 in
theorem step_run {s s' : Mach.State} {tr : Trace} {t : Asm.State}
    (other : ∀ st fb ms m ef, s = .Callstate st fb ms m → Genv.find_funct_ptr (Genv.globalenv p) fb = some (.External ef) →
      Heap.allocator ef = false)
    (plain : ∀ st fb ms m ef, s = .Callstate st fb ms m → Genv.find_funct_ptr (Genv.globalenv p) fb = some (.External ef) →
      Mode.writes = none ∨ Open.foreign ef = none)
    (step : Mach.Step returns (Genv.globalenv p) s tr s') (match_ : Matches p H xp s t)
    (fit : usage p s' ≤ stackLimit) (proper : Proper p s') : Simulated F p H xp s s' tr t := by
  cases step with
  | exec_Mlabel s fb sp lbl c ms m =>
    cases match_ with
    | run world fn trf tr cov small loc code regs sp cached =>
      obtain ⟨k, hk, hi⟩ := transl_cons tr
      change Res.ok (.Plabel lbl :: k) = .ok _ at hi
      cases hi
      obtain ⟨run, next⟩ := loc.skip (F := F) (m := _) rfl rfl
      exact .inl ⟨_, run, .run world fn trf hk (fun i hi => cov i (.tail _ hi)) small next code
        (regs.same fun r hr _ => nextinstr_other _ _ hr) sp (by simp [it1_is_parent])⟩
  | exec_Mgetstack s fb sp o ty dst c ms m v load =>
    cases match_ with
    | @run _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ xf rs world fn trf tr cov small loc code regs sp cached =>
      obtain ⟨k, hk, hi⟩ := transl_cons tr
      obtain ⟨w, load', hw⟩ := Mem.loadv_inject world.shared.inj load
        (Val.offset_ptr_inject _ _ _ _ (inject_base world.frame.map))
      rw [← sp] at load'
      obtain ⟨t, run, res, other⟩ := loadind_correct (genv := Genv.globalenv xp) (fn := xf) hi load'
      obtain ⟨run, next, suf⟩ := loc.straight (F := F) (adds_loadind k _ _ _ _ _ hi) run
      exact .inl ⟨_, run, .run world fn trf hk (mem_after suf cov) small next code
        (regs.result (l := []) hw (res ▸ .lessdef_refl _) fun r h₁ h₂ _ => other r h₁ h₂)
        ((other _ rfl (preg_of_not_SP _).symm).trans sp) (by simp [it1_is_parent])⟩
  | exec_Msetstack s fb sp src o ty c ms m m' ms' store hrs =>
    subst hrs
    cases match_ with
    | @run _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ xf rs world fn trf tr cov small loc code regs sp cached =>
      obtain ⟨k, hk, hi⟩ := transl_cons tr
      obtain ⟨tm', store', world'⟩ := world.stored store
        (Val.offset_ptr_inject _ _ _ _ (inject_base world.frame.map)) (regs src)
      rw [← sp] at store'
      obtain ⟨t, run, other⟩ := storeind_correct (genv := Genv.globalenv xp) (fn := xf) hi store'
      obtain ⟨run, next, suf⟩ := loc.straight (F := F) (adds_storeind k _ _ _ _ _ hi) run
      refine .inl ⟨_, run, .run world' fn trf hk (mem_after suf cov) small next code
        (regs.undef other) ((other _ rfl ?_).trans sp) fun h => ?_⟩
      · cases ty <;> simp [destroyed_by_setstack, preg_notin, preg_of]
      · rw [other (.IR RAX) rfl (by cases ty <;> simp [destroyed_by_setstack, preg_notin, preg_of])]
        exact cached h
  | exec_Mgetparam s fb f sp o ty dst c ms m v ms' hfun hlink load hrs =>
    subst hrs
    cases match_ with
    | @run _ _ _ _ _ _ _ _ _ _ _ _ before _ _ xf rs world fn trf tr cov small loc code regs sp cached =>
      cases fn.symm.trans hfun
      obtain ⟨k, hk, hi⟩ := transl_cons tr
      cases before with
      | true =>
        obtain ⟨w, load', hw⟩ := Mem.loadv_inject world.shared.inj load
          (Val.offset_ptr_inject _ _ _ _ (cached rfl))
        obtain ⟨t, run, res, other⟩ := loadind_correct (genv := Genv.globalenv xp) (fn := xf) hi load'
        obtain ⟨run, next, suf⟩ := loc.straight (F := F) (adds_loadind k _ _ _ _ _ hi) run
        refine .inl ⟨_, run, .run world fn trf hk (mem_after suf cov) small next code
          (regs.result (l := [.AX]) hw (res ▸ .lessdef_refl _) fun r h₁ h₂ _ => other r h₁ h₂)
          ((other _ rfl (preg_of_not_SP _).symm).trans sp) fun h => ?_⟩
        have h : dst ≠ .AX := of_decide_eq_true h
        rw [show t (.IR .RAX) = _ from other _ rfl fun e => h (preg_of_injective (r₂ := .AX) e.symm)]
        exact cached rfl
      | false =>
        obtain ⟨k₁, hk₁, hi⟩ := Res.bind_inversion (show (loadind .RAX o ty dst k >>= fun k₁ =>
          loadind .RSP _ Tptr .AX k₁) = .ok _ from hi)
        obtain ⟨u, link', hu⟩ := Mem.loadv_inject world.shared.inj hlink
          (Val.offset_ptr_inject _ _ _ _ (inject_base world.frame.map))
        rw [← sp] at link'
        obtain ⟨t₁, run₁, res₁, other₁⟩ := loadind_correct (genv := Genv.globalenv xp) (fn := xf) hi link'
        obtain ⟨run₁, next₁, suf₁⟩ := loc.straight (F := F) (adds_loadind k₁ _ _ _ _ _ hi) run₁
        have res₁ : t₁ (.IR .RAX) = u := res₁
        obtain ⟨w, load', hw⟩ := Mem.loadv_inject world.shared.inj load (Val.offset_ptr_inject _ _ _ _ hu)
        rw [← res₁] at load'
        obtain ⟨t, run, res, other⟩ := loadind_correct (genv := Genv.globalenv xp) (fn := xf) hk₁ load'
        obtain ⟨run, next, suf⟩ := next₁.straight (F := F) (adds_loadind k _ _ _ _ _ hk₁) run
        refine .inl ⟨_, plus_trans _ run₁ run rfl, .run world fn trf hk (mem_after (suf.trans suf₁) cov) small next code
          (regs.result (l := [.AX]) hw (res ▸ .lessdef_refl _) fun r h₁ h₂ h₃ => (other r h₁ h₂).trans (other₁ r h₁ h₃))
          (((other _ rfl (preg_of_not_SP _).symm).trans (other₁ _ rfl (by simp [preg_of]))).trans sp) fun h => ?_⟩
        have h : dst ≠ .AX := of_decide_eq_true h
        rw [show t (.IR .RAX) = _ from other _ rfl fun e => h (preg_of_injective (r₂ := .AX) e.symm), res₁]
        exact hu
  | exec_Mop s fb sp op args dst c ms m v ms' eval hrs =>
    subst hrs
    cases match_ with
    | @run _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ xf rs world fn trf tr cov small loc code regs sp cached =>
      obtain ⟨k, hk, hi⟩ := transl_cons tr
      obtain ⟨w, eval', hw⟩ := link.operation world.shared.globals world.shared.inj
        (inject_base world.frame.map) (regs.args args) eval
      rw [← sp] at eval'
      obtain ⟨t, run, res, other⟩ := transl_op_correct (genv := Genv.globalenv xp) (fn := xf) _ _ _ _ _ _ _ _ hi eval'
      obtain ⟨run, next, suf⟩ := loc.straight (F := F) (adds_op k _ _ _ _ hi) run
      refine .inl ⟨_, run, .run world fn trf hk (mem_after suf cov) small next code
        (regs.result hw res other) ((other _ rfl (preg_of_not_SP _).symm ?_).trans sp) (by simp [it1_is_parent])⟩
      exact (preg_notin_charact _ _).mpr fun r _ e => preg_of_not_SP r e.symm
  | exec_Mload s fb sp chunk addr args dst c ms m a v ms' eval load hrs =>
    subst hrs
    cases match_ with
    | @run _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ xf rs world fn trf tr cov small loc code regs sp cached =>
      obtain ⟨k, hk, hi⟩ := transl_cons tr
      obtain ⟨a', eval', ha⟩ := link.addressing world.shared.globals
        (inject_base world.frame.map) (regs.args args) eval
      obtain ⟨w, load', hw⟩ := Mem.loadv_inject world.shared.inj load ha
      rw [← sp] at eval'
      obtain ⟨t, run, res, other⟩ := transl_load_correct (genv := Genv.globalenv xp) (fn := xf) hi eval' load'
      obtain ⟨run, next, suf⟩ := loc.straight (F := F) (adds_load k _ _ _ _ _ hi) run
      exact .inl ⟨_, run, .run world fn trf hk (mem_after suf cov) small next code
        (regs.result hw (res ▸ .lessdef_refl _) fun r h₁ h₂ _ => other r h₁ h₂)
        ((other _ rfl (preg_of_not_SP _).symm).trans sp) (by simp [it1_is_parent])⟩
  | exec_Mstore s fb sp chunk addr args src c ms m m' a ms' eval store hrs =>
    subst hrs
    cases match_ with
    | @run _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ xf rs world fn trf tr cov small loc code regs sp cached =>
      obtain ⟨k, hk, hi⟩ := transl_cons tr
      obtain ⟨a', eval', ha⟩ := link.addressing world.shared.globals
        (inject_base world.frame.map) (regs.args args) eval
      obtain ⟨tm', store', world'⟩ := world.stored store ha (regs src)
      rw [← sp] at eval'
      obtain ⟨t, run, other⟩ := transl_store_correct (genv := Genv.globalenv xp) (fn := xf) hi eval' store'
      obtain ⟨run, next, suf⟩ := loc.straight (F := F) (adds_store k _ _ _ _ _ hi) run
      refine .inl ⟨_, run, .run world' fn trf hk (mem_after suf cov) small next code
        (regs.undef other) ((other _ rfl ?_).trans sp) (by simp [it1_is_parent])⟩
      exact (preg_notin_charact _ _).mpr fun r _ e => preg_of_not_SP r e.symm
  | exec_Mgoto s fb f sp lbl c ms m c' hfun find =>
    cases match_ with
    | @run _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ xf rs world fn trf tr cov small loc code regs sp cached =>
      cases fn.symm.trans hfun
      obtain ⟨k, hk, hi⟩ := transl_cons tr
      change Res.ok (.Pjmp_l lbl :: k) = .ok _ at hi
      cases hi
      have target := transl_find_label lbl trf
      rw [find] at target
      obtain ⟨ac', find', ht⟩ := target
      obtain ⟨t, run, next, other⟩ := loc.jump (F := F) (m := _) rfl code find' rfl
      exact .inl ⟨_, run, .run world fn trf ht (label_covered find' (link.covered fn trf).1) small next code
        (regs.same fun r hr _ => other r hr) ((other _ rfl).trans sp) (by simp)⟩
  | exec_Mcond_true s fb f sp cond args lbl c ms m c' ms' eval hfun find hrs =>
    subst hrs
    cases match_ with
    | @run _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ xf rs world fn trf tr cov small loc code regs sp cached =>
      cases fn.symm.trans hfun
      obtain ⟨k, hk, hi⟩ := transl_cons tr
      have target := transl_find_label lbl trf
      rw [find] at target
      obtain ⟨ac', find', ht⟩ := target
      obtain ⟨t₁, run₁, holds, other₁⟩ := transl_cond_correct (genv := Genv.globalenv xp) (fn := xf) (rs := rs)
        (m := _) hi
      rw [condition_inject world.shared.inj (regs.args args) eval] at holds
      obtain ⟨run₁, next₁, _⟩ := loc.straight (F := F) (adds_cond _ _ _ _ hi) run₁
      obtain ⟨t, run, next, other⟩ := next₁.branch (F := F) (m := _) holds.1 code find'
      exact .inl ⟨_, plus_trans _ run₁ run rfl, .run world fn trf ht (label_covered find' (link.covered fn trf).1) small next code
        (regs.same fun r hr _ => (other r hr).trans (other₁ r hr)) (((other _ rfl).trans (other₁ _ rfl)).trans sp) (by simp)⟩
  | exec_Mcond_false s fb sp cond args lbl c ms m ms' eval hrs =>
    subst hrs
    cases match_ with
    | @run _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ xf rs world fn trf tr cov small loc code regs sp cached =>
      obtain ⟨k, hk, hi⟩ := transl_cons tr
      obtain ⟨t₁, run₁, holds, other₁⟩ := transl_cond_correct (genv := Genv.globalenv xp) (fn := xf) (rs := rs)
        (m := _) hi
      rw [condition_inject world.shared.inj (regs.args args) eval] at holds
      obtain ⟨run₁, next₁, suf₁⟩ := loc.straight (F := F) (adds_cond _ _ _ _ hi) run₁
      obtain ⟨t, run, next, other⟩ := next₁.pass (F := F) (m := _) holds.1
      obtain ⟨q, e, _⟩ := adds_jcc k (testcond_for_condition cond) lbl _ rfl
      exact .inl ⟨_, plus_trans _ run₁ run rfl, .run world fn trf hk
        (mem_after ((e ▸ List.suffix_append _ _ : k <:+ mk_jcc (testcond_for_condition cond) lbl k).trans suf₁) cov)
        small next code (regs.same fun r hr _ => (other r hr).trans (other₁ r hr))
        (((other _ rfl).trans (other₁ _ rfl)).trans sp) (by simp [it1_is_parent])⟩
  | exec_Mjumptable s fb f sp a tbl c ms m n lbl c' ms' harg nth hfun find hrs =>
    subst hrs
    cases match_ with
    | @run _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ xf rs world fn trf tr cov small loc code regs sp cached =>
      cases fn.symm.trans hfun
      obtain ⟨k, hk, hi⟩ := transl_cons tr
      obtain ⟨r, hr, hi⟩ := Res.bind_inversion (show (ireg_of a >>= fun r => .ok (.Pjmptbl r tbl :: k)) = .ok _ from hi)
      cases hi
      have target := transl_find_label lbl trf
      rw [find] at target
      obtain ⟨ac', find', ht⟩ := target
      have val : rs (.IR r) = .Vint n := by
        have h : Val.inject _ (ms a) (rs (preg_of a)) := regs a
        rw [harg, ireg_of_eq hr] at h
        generalize rs (.IR r) = w at h ⊢
        cases h
        rfl
      obtain ⟨t, run, next, other⟩ := loc.table (F := F) (m := _) val nth code find'
      exact .inl ⟨_, run, .run world fn trf ht (label_covered find' (link.covered fn trf).1) small next code
        (regs.undef fun r hr h => other r hr h.1 h.2) ((other _ rfl (by simp) (by simp)).trans sp) (by simp)⟩
  | exec_Mcall s fb sp sig ros c ms m f f' ra find hfun hra sig' =>
    cases match_ with
    | @run _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ xf rs world fn trf tr cov small loc code regs sp cached =>
      cases fn.symm.trans hfun
      obtain ⟨k, hk, hi⟩ := transl_cons tr
      have callee := link.callee world.shared.globals regs find
      have room := world.stack.usage
      simp only [usage, stackBytes, frameBytes_eq fn] at fit
      have ext := world.frame.extent
      have limit : stackLimit = stackSize - 16 := rfl
      refine .inl ?_
      cases ros with
      | inl reg =>
        obtain ⟨r, hr, hi⟩ := Res.bind_inversion (show (ireg_of reg >>= fun r => .ok (.Pcall_r r sig :: k)) = .ok _ from hi)
        cases hi
        have free := covered_register (cov (.Pcall_r r sig) (.head _)).1
        exact world.call fn trf hk (fun i hi => cov i (.tail _ hi)) small loc code regs sp rfl rfl hra (by omega)
          (fun t keep => congrArg (pushReturn · t _) (keep _ rfl free)) (ireg_of_eq hr ▸ callee) (sig' trivial) proper
      | inr id =>
        cases hi
        exact world.call fn trf hk (fun i hi => cov i (.tail _ hi)) small loc code regs sp rfl rfl hra (by omega)
          (fun t _ => rfl) callee (sig' trivial) proper
  | exec_Mtailcall s fb b o sig ros c ms m f f' m' find hfun hlink load slot free sig' =>
    cases match_ with
    | @run _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ xf rs world fn trf tr cov small loc code regs sp cached =>
      cases fn.symm.trans hfun
      obtain ⟨k, hk, hi⟩ := transl_cons tr
      have callee := link.callee world.shared.globals regs find
      refine .inl ?_
      cases ros with
      | inl reg =>
        obtain ⟨r, hr, hi⟩ := Res.bind_inversion (show (ireg_of reg >>= fun r =>
          .ok (.Pfreeframe f.fn_stacksize f.fn_retaddr_ofs f.fn_link_ofs :: .Pjmp_r r sig :: k)) = .ok _ from hi)
        cases hi
        have away := covered_register (cov (.Pjmp_r r sig) (.tail _ (.head _))).1
        have callee : Val.inject _ (.Vptr f' POfs.zero) (rs (preg_of reg)) := callee
        rw [ireg_of_eq hr] at callee
        have ne : Preg.IR r ≠ .IR RSP := ireg_of_eq hr ▸ preg_of_not_SP reg
        exact world.tail_call (dst := fun t => t (.IR r)) (slot trivial) free loc regs sp rfl rfl (fun _ => rfl)
          (fun t keep => keep _ rfl ne away ▸ callee) (sig' trivial) proper
      | inr id =>
        cases hi
        exact world.tail_call (dst := fun _ => _) (slot trivial) free loc regs sp rfl rfl (fun _ => rfl)
          (fun _ _ => callee) (sig' trivial) proper
  | exec_Mreturn s fb b o c ms m f m' hfun hlink load slot free =>
    cases match_ with
    | @run _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ xf rs world fn trf tr cov small loc code regs sp cached =>
      cases fn.symm.trans hfun
      obtain ⟨k, hk, hi⟩ := transl_cons tr
      cases hi
      obtain ⟨world', room, _, load⟩ := world.release (slot trivial) free
      obtain ⟨t₀, run₀, next₀, sp₀, keep₀⟩ := loc.leave (F := F) (tm := _) sp world.frame.extent
      obtain ⟨t, step, pc, sp', keep⟩ := next₀.ret (F := F) sp₀ load
      exact .inl ⟨_, plus_star_trans _ run₀ (star_one _ step) rfl,
        .done world' (regs.same fun r hr hs => (keep r hr hs).trans (keep₀ r hr hs)) sp' pc⟩
  | exec_Mbuiltin s fb sp ms m ef args res c vs _ v ms' m' hargs call hrs =>
    subst hrs
    cases match_ with
    | @run _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ xf rs world fn trf tr cov small loc code regs sp cached =>
      obtain ⟨k, hk, hi⟩ := transl_cons tr
      cases hi
      obtain ⟨t, tm', rfl, run, next, sh, kept, regs', sp'⟩ := loc.builtin (F := F) link (cov _ (.head _)) world.shared
        regs sp world.frame.map hargs call
      exact .inl ⟨_, run, .run (world.update sh kept) fn trf hk (fun i hi => cov i (.tail _ hi)) small next code
        regs' (sp'.trans sp) (by simp [it1_is_parent])⟩
  | exec_function_internal s fb ms m f m₁ m₂ m₃ b ms' hfun alloc saveSP saveRA hrs =>
    subst hrs
    cases match_ with
    | @entry stk _ q j _ tm _ _ rs world room pass sp pc held known =>
      obtain ⟨tf, xf, trf, c, code, fn', calm⟩ := link.internal _ _ hfun
      obtain ⟨layout, cov, small⟩ := covered_spec trf c
      obtain ⟨ac, tr, _, shape⟩ := transf_shape trf
      have loc := at_start fn' code small (code_pointer world.shared hfun pc)
      rw [shape] at loc
      obtain ⟨q16, q0, qN⟩ := world.stack.bounds (by decide) (by decide)
      have used := world.stack.usage
      simp only [usage, frameBytes_eq hfun] at fit
      have limit : stackLimit = stackSize - 16 := rfl
      obtain ⟨t, tm', j', δ, run, next, sp', ax, keep, sh, frame, kept, free⟩ :=
        loc.enter (F := F) layout world.shared (by decide) sp q16 qN (by omega) world.free held
          (world.stack.parent_ra world.shared.globals).1 alloc saveSP saveRA world.stack.parent_sp
      refine .inl ⟨_, run, .run ⟨sh, world.stack.keep kept (Int.le_refl _), frame, free⟩ hfun trf tr
        (fun i hi => have h : i ∈ tf.fn_code := by rw [shape]; exact .tail _ hi
          ⟨cov i h, calm i h⟩) small next code (fun r => ?_) sp' fun _ => ?_⟩
      · by_cases h : r ∈ destroyed_at_function_entry
        · rw [Mach.undef_regs_same r _ ms h]
          exact .val_inject_undef _
        · have ha : r ≠ .AX := fun e => h (e ▸ .head _)
          rw [Mach.undef_regs_other r _ ms h]
          change Val.inject j' (ms r) (t (preg_of r))
          rw [keep _ (preg_of_data r) (preg_of_not_SP r) fun e => ha (preg_of_injective (r₂ := .AX) e)]
          exact val_inject_incr _ _ _ _ kept.incr (pass r ha)
      · rw [ax]
        exact val_inject_incr _ _ _ _ kept.incr world.stack.parent_sp
  | exec_function_external s fb ms m _ ms' ef args v m' hfun hargs call below blind hrs =>
    subst hrs
    cases match_ with
    | @entry stk _ q j _ tm _ _ rs world room pass sp pc held known =>
      obtain ⟨ok, vec⟩ := known ef hfun
      have ok : okExternal ef = true := by
        simpa only [callable, other _ _ _ _ _ rfl hfun, Bool.and_false, Bool.or_false] using ok
      obtain ⟨rs', tm', step, rfl, pc', sp', regs', sh, kept, spare⟩ := external_step allowed world.shared world.stack
        world.free room held sp (code_pointer world.shared hfun pc) (link.external _ _ hfun) ok (plain _ _ _ _ _ rfl hfun) pass vec hargs
        (below trivial) call (blind trivial)
      exact .inl ⟨_, plus_one _ step, .done ⟨sh, world.stack.keep kept (Int.le_refl _),
        fun x h₁ h₂ => spare x (world.free x h₁ h₂)⟩ regs' sp' pc'⟩
  | exec_return s fb sp ra c ms m =>
    cases match_ with
    | done world regs sp pc =>
      cases world.stack with
      | push below fn trf frame tr resume =>
        obtain ⟨xf, h⟩ := resume
        obtain ⟨loc, code⟩ := h _ pc
        exact .inr ⟨Nat.zero_lt_succ 0, rfl, .run ⟨world.shared, below, frame, world.free⟩ fn trf tr.1 tr.2
          (link.covered fn trf).2 loc code regs sp (by simp)⟩

omit allowed in
/-- `malloc` and `free` do the same in the target, and return to the caller. -/
theorem step_allocator (heap : Mode.heap = true) {st : List Mach.Stackframe} {fb : Block} {ms : Mach.regset} {m : Mem}
    {s' : Mach.State} {tr : Trace} {t : Asm.State} {ef : ExternalFunction}
    (fn : Genv.find_funct_ptr (Genv.globalenv p) fb = some (.External ef)) (alloc : Heap.allocator ef = true)
    (step : Mach.Step returns (Genv.globalenv p) (.Callstate st fb ms m) tr s')
    (match_ : Matches p H xp (.Callstate st fb ms m) t) :
    ∃ t', Heap.Step F H (Genv.globalenv xp) t tr t' ∧ Matches p H xp s' t' := by
  cases step with
  | exec_function_internal _ _ _ _ _ _ _ _ _ _ hfun =>
    cases fn.symm.trans hfun
  | exec_function_external _ _ _ _ _ _ ef' args v m' hfun hargs call below blind hrs =>
    cases fn.symm.trans hfun
    subst hrs
    cases Heap.silent alloc call
    cases match_ with
    | @entry stk _ q j _ tm _ _ rs world room pass sp pc held known =>
      have pl : ∃ ps, Open.places (ef_sig ef) = some ps := by
        cases ef <;> first | contradiction | exact ⟨_, rfl⟩
      obtain ⟨ps, pl⟩ := pl
      obtain ⟨_, vec⟩ := known ef hfun
      have big : stackSize ≤ POfs.max_unsigned := by decide
      obtain ⟨q16, _, qN⟩ := world.stack.bounds (by decide) (by decide)
      obtain ⟨ws, read, avs⟩ := external_args pass world.stack world.shared room (below trivial) pl hargs
      obtain ⟨j', w, tm', call', hw, sh, kept⟩ := world.shared.allocator alloc heap
        (meminj_preserves_globals_symbols_inject (world.shared.symbols (Pos.le_refl _))) call avs
      have stack := world.stack.keep (kept 0) (world.stack.bounds (by decide) (by decide)).2.1
      have free := fun x h₁ h₂ => Kept.all kept x (world.free x h₁ h₂)
      obtain ⟨ptr, _, tyra⟩ := world.stack.parent_ra world.shared.globals
      have sp_val : POfs.unsigned (POfs.repr (q - 8)) = q - 8 := unsigned_small (by omega) (by omega)
      have load : Mem.loadv Mptr tm (.Vptr stk (POfs.repr (q - 8))) = some (Mach.parent_ra st) := by
        rw [loadv_at _ _ _ (by omega) (by rw [pointer_size]; omega)]
        exact held.load (by omega) (fun i h₁ h₂ => Mem.perm_implies _ _ _ _ _ _ (world.free i (by omega) (by omega)).1
          (by constructor)) tyra
      obtain ⟨sh', kept', keep⟩ := sh.forget (q := q - 8) fun x h₁ h₂ => free x h₁ (by omega)
      have pc := code_pointer world.shared hfun pc
      refine ⟨_, ?_, .done (rs := Pregmap.set .PC (Mach.parent_ra st) (Pregmap.set (.IR .RSP)
          (.Vptr stk (POfs.add (POfs.repr (q - 8)) (POfs.repr 8)))
          (Pregmap.set (Open.outcome (ef_sig ef)) w (Asm.undef_caller_save_regs rs))))
        ⟨sh', stack.keep kept' (by omega), fun x h₁ h₂ => keep x (free x h₁ h₂)⟩ ?_ (congrArg (Val.Vptr stk) (caller_at q)) rfl⟩
      · have at_ : Heap.served (Genv.globalenv xp) rs = some ef :=
          Heap.served_iff.mpr ⟨alloc, fb, pc, link.external _ _ hfun⟩
        change Heap.tick F H _ _ = _
        simp only [Heap.tick, at_]
        refine Option.map_eq_some_iff.mpr ⟨_, ?_, rfl⟩
        unfold Heap.serve
        rw [sp, pl]
        dsimp only [Option.bind_some]
        rw [read]
        dsimp only
        rw [if_pos ⟨by omega, vec⟩, (Heap.act_iff alloc).mpr call', load]
        dsimp only
        unfold Open.resumed
        rw [sp_val]
      · obtain ⟨loc, reg⟩ := Open.outcome_cases (ef_sig ef)
        unfold loc_external_result at loc
        cases res : loc_result (ef_sig ef) with
        | Twolong => rw [res] at loc; cases loc
        | One d =>
          rw [res] at loc
          have loc : preg_of d = Open.outcome (ef_sig ef) := by injection loc
          have pass' : Passed j' ms rs := fun r hr => val_inject_incr _ _ _ _ (kept 0).incr (pass r hr)
          refine pass'.returned hw ?_ fun r hr ha hs => ?_
          · rw [loc]
            rcases reg with reg | reg <;> rw [reg] <;> rfl
          · rw [loc] at ha
            exact ((Pregmap.gso _ _ _ _ (data_diff hr rfl)).trans (Pregmap.gso _ _ _ _ hs)).trans (Pregmap.gso _ _ _ _ ha)

omit allowed link in
/-- What remains of a call after the function has done its work in the target:
    the free stack is forgotten, and control goes back to the caller. -/
theorem return_external {st : List Mach.Stackframe} {ms : Mach.regset} {rs : regset} {v w : Val} {sg : Signature}
    (world : World p H xp stk st q j m tm) (room : 8 ≤ q) (held : Holds tm stk (q - 8) (Mach.parent_ra st))
    (pass : Passed j ms rs) (hw : Val.inject j' v w)
    (sh : Shared (Genv.globalenv p).genv_next stk stackSize j' m' tm') (kept : ∀ lo, Kept stk lo j j' m m' tm tm') :
    Mem.loadv Mptr tm (.Vptr stk (POfs.repr (q - 8))) = some (Mach.parent_ra st) ∧
    Matches p H xp (.Returnstate st (Mach.set_pair (loc_result sg) v (Mach.undef_caller_save_regs ms)) m')
      (Open.resumed (Open.outcome sg) w (Mach.parent_ra st) stk (POfs.repr (q - 8)) rs tm') := by
  have big : stackSize ≤ POfs.max_unsigned := by decide
  obtain ⟨q16, _, qN⟩ := world.stack.bounds (by decide) (by decide)
  have stack := world.stack.keep (kept 0) (world.stack.bounds (by decide) (by decide)).2.1
  have free := fun x h₁ h₂ => Kept.all kept x (world.free x h₁ h₂)
  obtain ⟨ptr, _, tyra⟩ := world.stack.parent_ra world.shared.globals
  have sp_val : POfs.unsigned (POfs.repr (q - 8)) = q - 8 := unsigned_small (by omega) (by omega)
  refine ⟨?_, ?_⟩
  · rw [loadv_at _ _ _ (by omega) (by rw [pointer_size]; omega)]
    exact held.load (by omega) (fun i h₁ h₂ => Mem.perm_implies _ _ _ _ _ _ (world.free i (by omega) (by omega)).1
      (by constructor)) tyra
  obtain ⟨sh', kept', keep⟩ := sh.forget (q := q - 8) fun x h₁ h₂ => free x h₁ (by omega)
  unfold Open.resumed
  rw [sp_val]
  refine .done ⟨sh', stack.keep kept' (by omega), fun x h₁ h₂ => keep x (free x h₁ h₂)⟩ ?_ (congrArg (Val.Vptr stk) (caller_at q)) rfl
  obtain ⟨loc, reg⟩ := Open.outcome_cases sg
  unfold loc_external_result at loc
  cases res : loc_result sg with
  | Twolong => rw [res] at loc; cases loc
  | One d =>
    rw [res] at loc
    have loc : preg_of d = Open.outcome sg := by injection loc
    have pass' : Passed j' ms rs := fun r hr => val_inject_incr _ _ _ _ (kept 0).incr (pass r hr)
    refine pass'.returned hw ?_ fun r hr ha hs => ?_
    · rw [loc]
      rcases reg with reg | reg <;> rw [reg] <;> rfl
    · rw [loc] at ha
      exact ((Pregmap.gso _ _ _ _ (data_diff hr rfl)).trans (Pregmap.gso _ _ _ _ hs)).trans (Pregmap.gso _ _ _ _ ha)

/-- A foreign function writes the same in the target, and returns to the caller. -/
theorem step_writer {G : Open.Change} (writes : Mode.writes = some G) {st : List Mach.Stackframe} {fb : Block}
    {ms : Mach.regset} {m : Mem} {s' : Mach.State} {tr : Trace} {t : Asm.State} {ef : ExternalFunction} {name : String}
    {sg : Signature} (fn : Genv.find_funct_ptr (Genv.globalenv p) fb = some (.External ef))
    (foreign : Open.foreign ef = some (name, sg))
    (step : Mach.Step returns (Genv.globalenv p) (.Callstate st fb ms m) tr s')
    (match_ : Matches p H xp (.Callstate st fb ms m) t) :
    ∃ t', Write.Step G H (Genv.globalenv xp) t tr t' ∧ Matches p H xp s' t' := by
  have changes := allowed.changes writes
  have sig := Open.foreign_sig foreign
  subst sig
  cases step with
  | exec_function_internal _ _ _ _ _ _ _ _ _ _ hfun =>
    cases fn.symm.trans hfun
  | exec_function_external _ _ _ _ _ _ ef' args v m' hfun hargs call below blind hrs =>
    cases fn.symm.trans hfun
    subst hrs
    cases match_ with
    | @entry stk _ q j _ tm _ _ rs world room pass sp pc held known =>
      obtain ⟨ok, vec⟩ := known ef hfun
      obtain ⟨ps, pl⟩ : ∃ ps, Open.places (ef_sig ef) = some ps := by
        have no : Heap.allocator ef = false := by cases ef <;> first | rfl | cases foreign
        rw [callable, no, Bool.and_false, Bool.or_false, okExternal, foreign] at ok
        exact Option.isSome_iff_exists.mp ok
      have big : stackSize ≤ POfs.max_unsigned := by decide
      obtain ⟨q16, _, qN⟩ := world.stack.bounds (by decide) (by decide)
      -- The function in the source, without the hidden bytes.
      obtain ⟨b, lost, same, inj⟩ := concealed_source world.stack world.shared world.free
      obtain ⟨v₀, m₀', call₀⟩ := blind trivial _ same
      rw [Open.foreign_call foreign] at call call₀
      obtain ⟨ws, run, writes', _⟩ := changes.known call
      obtain ⟨ws₀, run₀, writes₀, _⟩ := changes.known call₀
      cases run.symm.trans (changes.same run₀)
      -- The function in the target.
      obtain ⟨us, read, avs⟩ := external_args pass world.stack world.shared room (below trivial) pl hargs
      obtain ⟨w, us', run', hw, r⟩ := changes.inject inj avs run₀ writes₀
      obtain ⟨m₁, seen₁⟩ := patch_inject r inj writes₀
      obtain ⟨_, _, _, call₁, _⟩ := (ExternalCalls.external_functions_properties name (ef_sig ef)).ec_mem_inject _ _ _ _ _ _ _ _ _ _
        (meminj_preserves_globals_symbols_inject (world.shared.symbols (Pos.le_refl _))) call₀ inj avs
      obtain ⟨_, _, _, typed⟩ := changes.known call₁
      obtain ⟨tm', writes₁, sh, kept⟩ := world.shared.patch r writes'
      obtain ⟨load, done⟩ := return_external (sg := ef_sig ef) world room held pass hw sh kept
      refine ⟨_, ?_, done⟩
      have pc := code_pointer world.shared hfun pc
      have enter : Open.entered (Genv.globalenv xp) rs = some (name, ef_sig ef) :=
        Open.entered_iff.mpr ⟨fb, ef, pc, link.external _ _ hfun, foreign⟩
      have sp_val : POfs.unsigned (POfs.repr (q - 8)) = q - 8 := unsigned_small (by omega) (by omega)
      have seen : Write.seen stk (POfs.repr (q - 8)) tm = conceal stk (Open.hidden (q - 8)) tm := by
        unfold Write.seen
        rw [sp_val]
      change Write.tick G H _ _ = _
      simp only [Write.tick, enter]
      refine Write.serve_iff.mpr ⟨stk, _, ps, us, w, us', m₁, tm', _, sp, pl, read, ⟨by omega, vec⟩, typed, ?_, ?_, writes₁, load, rfl⟩
      · rw [seen]
        exact run'
      · rw [seen]
        exact seen₁

/-- One step of the source that is not a call of a function that writes. -/
theorem step_plain {s s' : Mach.State} {tr : Trace} {t : Asm.State}
    (plain : ∀ st fb ms m ef, s = .Callstate st fb ms m → Genv.find_funct_ptr (Genv.globalenv p) fb = some (.External ef) →
      Mode.writes = none ∨ Open.foreign ef = none)
    (step : Mach.Step returns (Genv.globalenv p) s tr s') (match_ : Matches p H xp s t)
    (fit : usage p s' ≤ stackLimit) (proper : Proper p s') :
    (∃ t', Plus (if Mode.heap then Heap.Step F H else Raw.Step F H) (Genv.globalenv xp) t tr t' ∧ Matches p H xp s' t') ∨
      (waits s' < waits s ∧ tr = E0 ∧ Matches p H xp s' t) := by
  by_cases other : ∀ st fb ms m ef, s = .Callstate st fb ms m → Genv.find_funct_ptr (Genv.globalenv p) fb = some (.External ef) →
      Heap.allocator ef = false
  · rcases step_run (F := F) allowed link other plain step match_ fit proper with ⟨t', run, m⟩ | h
    · refine .inl ⟨t', ?_, m⟩
      split
      · exact Heap.plus_of_raw run
      · exact run
    · exact .inr h
  · simp only [Classical.not_forall] at other
    obtain ⟨st, fb, ms, m, ef, rfl, fn, alloc⟩ := other
    have alloc : Heap.allocator ef = true := by simpa using alloc
    have heap : Mode.heap = true := by
      cases match_ with
      | entry _ _ _ _ _ _ known =>
        have := (known ef fn).1
        rw [callable, okExternal_allocator alloc, Bool.false_or, Bool.and_eq_true] at this
        exact this.1
    obtain ⟨t', run, m⟩ := step_allocator (F := F) link heap fn alloc step match_
    refine .inl ⟨t', plus_one _ ?_, m⟩
    rw [if_pos heap]
    exact run

/-- One step of the source in any of the machines. -/
theorem step_mode {s s' : Mach.State} {tr : Trace} {t : Asm.State}
    (step : Mach.Step returns (Genv.globalenv p) s tr s') (match_ : Matches p H xp s t)
    (fit : usage p s' ≤ stackLimit) (proper : Proper p s') :
    (∃ t', Plus (Mode.Step F H) (Genv.globalenv xp) t tr t' ∧ Matches p H xp s' t') ∨
      (waits s' < waits s ∧ tr = E0 ∧ Matches p H xp s' t) := by
  cases writes : Mode.writes with
  | none =>
    have : Mode.Step F H = if Mode.heap then Heap.Step F H else Raw.Step F H := by
      unfold Mode.Step
      rw [writes]
    rw [this]
    exact step_plain allowed link (fun _ _ _ _ _ _ _ => .inl writes) step match_ fit proper
  | some G =>
    have : Mode.Step F H = Write.Step G H := by
      unfold Mode.Step
      rw [writes]
    rw [this]
    by_cases plain : ∀ st fb ms m ef, s = .Callstate st fb ms m → Genv.find_funct_ptr (Genv.globalenv p) fb = some (.External ef) →
        Mode.writes = none ∨ Open.foreign ef = none
    · have some_ : Mode.writes ≠ none := by rw [writes]; exact nofun
      have allowed : Allowed Open.silent := ⟨fun no => absurd no some_, fun no => absurd no some_, allowed.changes⟩
      refine (step_plain allowed link plain step match_ fit proper).imp_left ?_
      rintro ⟨t', run, m⟩
      refine ⟨t', Write.plus_of_heap ?_, m⟩
      split at run
      · exact run
      · exact Heap.plus_of_raw run
    · simp only [Classical.not_forall] at plain
      obtain ⟨st, fb, ms, m, ef, rfl, fn, foreign⟩ := plain
      cases known : Open.foreign ef with
      | none => exact absurd (.inr known) foreign
      | some x =>
        obtain ⟨t', run, m⟩ := step_writer allowed link writes fn known step match_
        exact .inl ⟨t', plus_one _ run, m⟩

end Step

end LCC.AsmexpandProof.Static
