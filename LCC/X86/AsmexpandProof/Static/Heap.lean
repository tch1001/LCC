/-
  Calls of `malloc` and `free`. A block from `malloc` is a block of its own
  in the target memory too, so its pointers do not change. The source could
  also give a piece of another object to `free`, which has no meaning in the
  target. Then the target stops at the entry of `free`.
-/
import LCC.X86.AsmexpandProof.Static.Library
import LCC.X86.AsmexpandProof.Raw

namespace LCC.AsmexpandProof.Static
open Asm Asmgen Asmgenproof Smallstep Ireg

attribute [local instance] origin

variable {j j' : Meminj} {m m' tm tm₁ : Mem} {p : Mach.program} {H : Raw.Marks} {xp : Asm.program} {stk bound : Block}
    {q : Int} {s : List Mach.Stackframe}

/-- The return of an external function, whose result is in `d`. -/
theorem returned {ms : Mach.regset} {rs : regset} {v w ra : Val} {sg : Signature} (shared : Shared bound stk stackSize j' m' tm₁)
    (free : ∀ x, 0 ≤ x → x < q → Spare j' m' tm₁ stk x) (lo : 8 ≤ q) (hi : q ≤ stackSize) (pass : Passed j ms rs)
    (incr : inject_incr j j') (hw : Val.inject j' v w) :
    ∃ rs' tm', Open.resumed (Open.outcome sg) w ra stk (POfs.repr (q - 8)) rs tm₁ = .State rs' tm' ∧
      rs' .PC = ra ∧ rs' (.IR RSP) = .Vptr stk (POfs.repr q) ∧
      Related j' (Mach.set_pair (loc_result sg) v (Mach.undef_caller_save_regs ms)) (rs' ∘ preg_of) ∧
      Shared bound stk stackSize j' m' tm' ∧ Kept stk q j' j' m' m' tm₁ tm' ∧
      ∀ x, Spare j' m' tm₁ stk x → Spare j' m' tm' stk x := by
  have big : stackSize ≤ POfs.max_unsigned := by decide
  have sp_val : POfs.unsigned (POfs.repr (q - 8)) = q - 8 := unsigned_small (by omega) (by omega)
  obtain ⟨sh, kept, keep⟩ := shared.forget (q := q - 8) fun x h₁ h₂ => free x h₁ (by omega)
  refine ⟨_, _, by unfold Open.resumed; rw [sp_val], rfl, congrArg (Val.Vptr stk) (caller_at q), ?_, sh, kept.weaken (by omega), keep⟩
  obtain ⟨loc, reg⟩ := Open.outcome_cases sg
  unfold loc_external_result at loc
  cases res : loc_result sg with
  | Twolong => rw [res] at loc; cases loc
  | One d =>
    rw [res] at loc
    have loc : preg_of d = Open.outcome sg := by injection loc
    have pass : Passed j' ms rs := fun r hr => val_inject_incr _ _ _ _ incr (pass r hr)
    refine pass.returned hw ?_ fun r hr ha hs => ?_
    · rw [loc]
      rcases reg with reg | reg <;> rw [reg] <;> rfl
    · rw [loc] at ha
      exact ((Pregmap.gso _ _ _ _ (data_diff hr rfl)).trans (Pregmap.gso _ _ _ _ hs)).trans (Pregmap.gso _ _ _ _ ha)

theorem release_pointer {b : Block} {o : Ptrofs} {v : Val} (h : Open.release [.Vptr b o] m = some (v, m')) :
    o = POfs.zero ∧ ∃ n, Mem.load Mptr m b (-8) = some (.Vlong n) ∧
      Mem.free m b (-8) (I64.unsigned n) = some m' ∧ v = .Vundef := by
  unfold Open.release at h
  dsimp only at h
  split at h
  · next zero =>
    split at h
    · next n load =>
      obtain ⟨_, hf, e⟩ := Option.map_eq_some_iff.mp h
      cases e
      exact ⟨zero, n, load, hf, rfl⟩
    · cases h
  · cases h

/-- A call of `malloc` or `free`, or a stop at the entry of `free`. -/
theorem heap_step [ExternalCalls] {ef : ExternalFunction} {sg : Signature} {f : List Val → Mem → Option (Val × Mem)}
    {rs : regset} {ms : Mach.regset} {vs : List Val} {t : Trace} {v : Val} (is : Open.manager ef = some (sg, f))
    (shared : Shared (Genv.globalenv p).genv_next stk stackSize j m tm)
    (stack : Stack p H xp stk stackSize j m tm s q) (free : ∀ x, 0 ≤ x → x < q → Spare j m tm stk x)
    (room : 8 ≤ q) (held : Holds tm stk (q - 8) (Mach.parent_ra s))
    (sp : rs (.IR RSP) = .Vptr stk (POfs.repr (q - 8))) (pass : Passed j ms rs)
    (args : Mach.extcall_arguments ms m (Mach.parent_sp s) (ef_sig ef) vs)
    (below : Mach.args_below (Genv.globalenv p) (ef_sig ef) s)
    (call : external_call ef (Genv.to_senv (Genv.globalenv p)) vs m t v m') :
    t = E0 ∧ ((∃ rs' tm' j', Open.manage sg f rs tm = some (.State rs' tm', E0) ∧
      rs' .PC = Mach.parent_ra s ∧ rs' (.IR RSP) = .Vptr stk (POfs.repr q) ∧
      Related j' (Mach.set_pair (loc_result (ef_sig ef)) v (Mach.undef_caller_save_regs ms)) (rs' ∘ preg_of) ∧
      Shared (Genv.globalenv p).genv_next stk stackSize j' m' tm' ∧ Kept stk q j j' m m' tm tm' ∧
      ∀ x, Spare j m tm stk x → Spare j' m' tm' stk x) ∨ ef = .EF_free ∧ f [rs (.IR .RDI)] tm = none) := by
  have big : stackSize ≤ POfs.max_unsigned := by decide
  obtain ⟨q16, _, qN⟩ := stack.bounds (by decide) (by decide)
  obtain ⟨_, _, tyra⟩ := stack.parent_ra shared.globals
  have sp_val : POfs.unsigned (POfs.repr (q - 8)) = q - 8 := unsigned_small (by omega) (by omega)
  have load : Mem.loadv Mptr tm (.Vptr stk (POfs.repr (q - 8))) = some (Mach.parent_ra s) := by
    rw [loadv_at _ _ _ (by omega) (by rw [pointer_size]; omega)]
    exact held.load (by omega) (fun i h₁ h₂ => Mem.perm_implies _ _ _ _ _ _ (free i (by omega) (by omega)).1
      (by constructor)) tyra
  -- the argument
  have arg : ∃ w, rs (.IR .RDI) = w ∧ Val.inject_list j vs [w] := by
    obtain ⟨ws, read, avs⟩ := external_args pass stack shared room below
      (show Open.places (ef_sig ef) = some [.int .RDI] by cases ef <;> first | (cases is; done) | rfl) args
    have e : ws = [rs (.IR .RDI)] := (Option.some.inj read).symm
    subst e
    exact ⟨_, rfl, avs⟩
  obtain ⟨w, rdi, avs⟩ := arg
  have sig : ef_sig ef = sg := by cases ef <;> cases is <;> rfl
  -- what follows a defined result
  have finish : ∀ {w' tm₁ j'}, f [w] tm = some (w', tm₁) →
      Shared (Genv.globalenv p).genv_next stk stackSize j' m' tm₁ → (∀ lo, Kept stk lo j j' m m' tm tm₁) → Val.inject j' v w' →
      ∃ rs' tm' j', Open.manage sg f rs tm = some (.State rs' tm', E0) ∧
      rs' .PC = Mach.parent_ra s ∧ rs' (.IR RSP) = .Vptr stk (POfs.repr q) ∧
      Related j' (Mach.set_pair (loc_result (ef_sig ef)) v (Mach.undef_caller_save_regs ms)) (rs' ∘ preg_of) ∧
      Shared (Genv.globalenv p).genv_next stk stackSize j' m' tm' ∧ Kept stk q j j' m m' tm tm' ∧
      ∀ x, Spare j m tm stk x → Spare j' m' tm' stk x := by
    intro w' tm₁ j' run sh k hw
    obtain ⟨rs', tm', res, pc, rsp, rel, sh', k', keep⟩ := returned (ra := Mach.parent_ra s) (sg := ef_sig ef) sh
      (fun x h₁ h₂ => Kept.all k x (free x h₁ h₂)) room qN pass (k 0).incr hw
    refine ⟨rs', tm', j', ?_, pc, rsp, rel, sh', (k q).trans k' (Int.le_refl _) (Int.le_refl _),
      fun x hx => keep x (Kept.all k x hx)⟩
    unfold Open.manage
    rw [sp, rdi]
    dsimp only
    rw [sp_val, if_pos (by omega), run, load]
    dsimp only
    rw [← sig, res]
  rw [rdi]
  cases ef <;> try (cases is; done)
  · -- `malloc`
    cases is
    cases call with
    | intro sz _ m₁ b _ ha hs =>
    refine ⟨rfl, .inl ?_⟩
    have e : w = .Vlong (POfs.to_int64 sz) := by
      cases avs with
      | inject_list_cons h _ => cases h; rfl
    subst e
    obtain ⟨j', tm₁, tm', b', ha', hs', at_b, sh, k⟩ := shared.malloc ha hs
    refine finish (w' := .Vptr b' POfs.zero) (tm₁ := tm') ?_ sh k (.inject_ptr _ _ _ _ _ at_b (I64.add_zero _).symm)
    exact (Open.allocate_iff (ge := Genv.to_senv (Genv.globalenv p)) (vs := [Vptrofs sz]).mp (.intro sz _ _ _ _ ha' hs')).1
  · -- `free`
    cases is
    cases stop : Open.release [w] tm with
    | none =>
      refine ⟨?_, .inr ⟨rfl, rfl⟩⟩
      cases call <;> rfl
    | some r =>
      obtain ⟨w', tm₁⟩ := r
      cases call with
      | null =>
        refine ⟨rfl, .inl ?_⟩
        have e : w = Vnullptr := by
          cases avs with
          | inject_list_cons h _ => cases h; rfl
        subst e
        have : Open.release [Vnullptr] tm = some (.Vundef, tm) := rfl
        cases this.symm.trans stop
        exact finish this shared (fun _ => .refl) (.val_inject_undef _)
      | ptr b lo sz _ _ hl hf =>
        refine ⟨rfl, .inl ?_⟩
        obtain ⟨b', d, hj, e⟩ : ∃ b' d, j b = some (b', d) ∧ w = .Vptr b' (POfs.add lo (POfs.repr d)) := by
          cases avs with
          | inject_list_cons h _ => cases h with | inject_ptr _ _ _ _ _ h e => exact ⟨_, _, h, by rw [e]⟩
        subst e
        obtain ⟨zero, n, hl', hf', e⟩ := release_pointer stop
        subst e
        have ne : b' ≠ stk := by
          rintro rfl
          have low : Mem.perm tm b' (-8) .Cur .Readable :=
            (Mem.load_valid_access _ _ _ _ _ hl').1 (-8) ⟨Int.le_refl _, by rw [pointer_size]; omega⟩
          have low := (shared.range _ _ _ low).1
          exact absurd low (by omega)
        cases shared.flat _ _ _ hj ne
        rw [show POfs.add lo (POfs.repr 0) = lo from I64.add_zero _] at zero
        subst zero
        obtain ⟨x, hx, inj⟩ := Mem.load_inject shared.inj hl hj
        have start : POfs.unsigned POfs.zero = 0 := by decide
        rw [start, pointer_size, show (0 : Int) - 8 + 0 = -8 by omega] at hx
        cases (show Mem.load Mptr tm b' (-8) = some (.Vlong n) from hl').symm.trans hx
        have size : POfs.unsigned sz = I64.unsigned n := by
          cases inj
          rw [POfs.to_int64_eq]
          rfl
        rw [start, pointer_size, show (0 : Int) - 8 = -8 by omega, Int.zero_add, size] at hf
        obtain ⟨tm₃, hf₃, sh, k⟩ := shared.release hf hj ne
        cases hf₃.symm.trans hf'
        exact finish stop sh k (.val_inject_undef _)
  all_goals cases is

/-- Such a call is a step of the expanded program. -/
theorem manage_step {F : Open.Meaning} {H : Raw.Marks} {ge : genv} {ef : ExternalFunction} {sg : Signature}
    {f : List Val → Mem → Option (Val × Mem)} {rs : regset} {t : Trace} {fb : Block} {u : Asm.State}
    (is : Open.manager ef = some (sg, f)) (pc : rs .PC = .Vptr fb POfs.zero)
    (fn : Genv.find_funct_ptr ge fb = some (.External ef)) (run : Open.manage sg f rs m = some (u, t)) :
    Raw.Step F H ge (.State rs m) t u := by
  refine Raw.step_external pc fn ?_
  have here := Open.arrived_iff.mpr ⟨fb, pc, fn⟩
  have h₁ : Open.entered ge rs = none := by
    unfold Open.entered
    rw [here]
    cases ef <;> first | (cases is; done) | rfl
  have h₂ : Open.assisted ge rs = none := by
    unfold Open.assisted
    rw [here]
    cases ef <;> first | (cases is; done) | rfl
  have h₃ : Open.managed ge rs = some (sg, f) := by
    unfold Open.managed
    rw [here]
    exact is
  change Open.tick F _ _ = _
  simp only [Open.tick, h₁, h₂, h₃]
  exact run

end LCC.AsmexpandProof.Static

/-- The program is at the entry of `free` with an argument that is no null
    pointer and does not come from `malloc`. -/
def LCC.AsmexpandProof.Open.Misused (q : Asm.program) : Asm.State → Prop
  | .State rs m => ∃ fb, rs .PC = .Vptr fb POfs.zero ∧
      Genv.find_funct_ptr (Genv.globalenv q) fb = some (.External .EF_free) ∧ Open.release [rs (.IR .RDI)] m = none
