/-
  Registers of Mach and of the expanded program under a memory injection:
  operations, addresses, conditions and callees.
-/
import LCC.X86.AsmexpandProof.Static.State

namespace LCC.AsmexpandProof.Static
open Asm Asmgen Asmgenproof

attribute [local instance] origin

variable {j j' : Meminj} {ms ms' : Mach.regset} {rs rs' : regset} {m tm : Mem}

def Related (j : Meminj) (ms ms' : Mach.regset) : Prop := ∀ r, Val.inject j (ms r) (ms' r)

theorem Related.same (h : Related j ms (rs ∘ preg_of)) (k : ∀ r, data_preg r = true → r ≠ .IR .RSP → rs' r = rs r) :
    Related j ms (rs' ∘ preg_of) := fun r => by
  change Val.inject j (ms r) (rs' (preg_of r))
  rw [k _ (preg_of_data r) (preg_of_not_SP r)]
  exact h r

theorem Related.incr (h : Related j ms ms') (i : inject_incr j j') : Related j' ms ms' :=
  fun r => val_inject_incr _ _ _ _ i (h r)

/-- Registers that the source forgets may keep any value in the target. -/
theorem Related.undef (h : Related j ms (rs ∘ preg_of)) {l : List mreg}
    (k : ∀ r, data_preg r = true → preg_notin r l → rs' r = rs r) :
    Related j (Mach.undef_regs l ms) (rs' ∘ preg_of) := by
  intro r
  by_cases hr : r ∈ l
  · rw [Mach.undef_regs_same r l ms hr]
    exact .val_inject_undef _
  · rw [Mach.undef_regs_other r l ms hr]
    change Val.inject j (ms r) (rs' (preg_of r))
    rw [k _ (preg_of_data r) ((preg_notin_charact _ _).mpr fun mr hm e => hr (by rwa [preg_of_injective e]))]
    exact h r

/-- An instruction with a result. -/
theorem Related.result (h : Related j ms (rs ∘ preg_of)) {l : List mreg} {d : mreg} {v w : Val}
    (hv : Val.inject j v w) (hw : Val.lessdef w (rs' (preg_of d)))
    (k : ∀ r, data_preg r = true → r ≠ preg_of d → preg_notin r l → rs' r = rs r) :
    Related j (Mach.Regmap.set d v (Mach.undef_regs l ms)) (rs' ∘ preg_of) := by
  intro r
  simp only [Mach.Regmap.set]
  split
  · next e =>
    subst e
    exact Mem.val_inject_lessdef_compose hv hw
  · next e =>
    have u : Related j (Mach.undef_regs l ms) (Pregmap.set (preg_of d) (rs (preg_of d)) rs' ∘ preg_of) := by
      refine h.undef fun q hq hn => ?_
      unfold Pregmap.set
      split
      · next e => rw [e]
      · next e => exact k q hq e hn
    have := u r
    simp only [Function.comp, Pregmap.set, if_neg fun e' => e (preg_of_injective e')] at this
    exact this

theorem Related.args (h : Related j ms (rs ∘ preg_of)) (l : List mreg) :
    Val.inject_list j (l.map ms) ((l.map preg_of).map rs) := by
  induction l with
  | nil => exact .inject_list_nil
  | cons a l ih => exact .inject_list_cons (h a) ih

/-- Between functions RAX carries nothing for the source. The target has the
    bound on vector registers there. -/
def Passed (j : Meminj) (ms : Mach.regset) (rs : regset) : Prop :=
  ∀ r, r ≠ .AX → Val.inject j (ms r) (rs (preg_of r))

theorem Passed.of (h : Related j ms (rs ∘ preg_of)) (k : ∀ r, data_preg r = true → r ≠ .IR .RSP → r ≠ .IR .RAX →
    rs' r = rs r) : Passed j ms rs' := fun r hr => by
  rw [k _ (preg_of_data r) (preg_of_not_SP r) fun e => hr (preg_of_injective (r₂ := .AX) e)]
  exact h r

/-- The state after a call, whose result is in `d`. -/
theorem Passed.returned (h : Passed j ms rs) {v w : Val} {d : mreg} (hv : Val.inject j v w)
    (hr : rs' (preg_of d) = w) (k : ∀ r, data_preg r = true → r ≠ preg_of d → r ≠ .IR .RSP →
      rs' r = Asm.undef_caller_save_regs rs r) :
    Related j (Mach.set_pair (.One d) v (Mach.undef_caller_save_regs ms)) (rs' ∘ preg_of) := by
  intro r
  simp only [Mach.set_pair, Mach.Regmap.set]
  split
  · next e =>
    subst e
    change Val.inject j v (rs' (preg_of r))
    rwa [hr]
  · next e =>
    change Val.inject j _ (rs' (preg_of r))
    rw [k _ (preg_of_data r) (fun e' => e (preg_of_injective e')) (preg_of_not_SP r)]
    simp only [Mach.undef_caller_save_regs]
    split
    · next cs =>
      have : preg_of r ∈ (all_mregs.filter is_callee_save).map preg_of :=
        List.mem_map_of_mem (List.mem_filter.mpr ⟨by cases r <;> decide, cs⟩)
      unfold Asm.undef_caller_save_regs
      rw [if_pos (by simp [this])]
      exact h r fun e => by subst e; cases cs
    · exact .val_inject_undef _

/-! ## Symbols, operations and conditions -/

variable {p : Mach.program} {H : Raw.Marks} {xp : Asm.program}

theorem Linked.symbol (link : Linked p H xp)
    (g : ∀ b, Pos.lt b (Genv.globalenv p).genv_next → j b = some (b, 0)) (id : Ident) (o : Ptrofs) :
    Val.inject j (Genv.symbol_address (Genv.globalenv p) id o) (Genv.symbol_address (Genv.globalenv xp) id o) := by
  unfold Genv.symbol_address
  rw [link.symbols id]
  split
  · rename_i b hb
    exact .inject_ptr _ _ _ _ _ (g _ ((Genv.globalenv p).genv_symb_range hb)) (I64.add_zero _).symm
  · exact .val_inject_undef _

theorem Linked.operation (link : Linked p H xp)
    (g : ∀ b, Pos.lt b (Genv.globalenv p).genv_next → j b = some (b, 0)) (hm : Mem.inject j m tm)
    {op : Operation} {sp sp' v : Val} {vl vl' : List Val} (hs : Val.inject j sp sp') (hv : Val.inject_list j vl vl')
    (h : eval_operation (Genv.globalenv p) sp op vl m = some v) :
    ∃ w, eval_operation (Genv.globalenv xp) sp' op vl' tm = some w ∧ Val.inject j v w :=
  eval_operation_inj _ _
    (fun _ _ _ _ hf hp => Mem.valid_pointer_inject_val hm hp (.inject_ptr _ _ _ _ _ hf rfl))
    (fun _ _ _ _ hf hp => Mem.weak_valid_pointer_inject_val hm hp (.inject_ptr _ _ _ _ _ hf rfl))
    (fun _ _ _ _ hf hp => Mem.weak_valid_pointer_inject_no_overflow hm hp hf)
    (fun _ _ _ _ _ _ _ _ ne h₁ h₂ f₁ f₂ => Mem.different_pointers_inject hm ne h₁ h₂ f₁ f₂)
    (fun id o _ => link.symbol g id o) hs hv h

theorem Linked.addressing (link : Linked p H xp)
    (g : ∀ b, Pos.lt b (Genv.globalenv p).genv_next → j b = some (b, 0))
    {a : Addressing} {sp sp' v : Val} {vl vl' : List Val} (hs : Val.inject j sp sp') (hv : Val.inject_list j vl vl')
    (h : eval_addressing (Genv.globalenv p) sp a vl = some v) :
    ∃ w, eval_addressing (Genv.globalenv xp) sp' a vl' = some w ∧ Val.inject j v w :=
  eval_addressing_inj _ _ (fun id o _ => link.symbol g id o) hs hv h

theorem condition_inject (hm : Mem.inject j m tm) {c : Condition} {vl vl' : List Val} {b : Bool}
    (hv : Val.inject_list j vl vl') (h : eval_condition c vl m = some b) : eval_condition c vl' tm = some b :=
  eval_condition_inj
    (fun _ _ _ _ hf hp => Mem.valid_pointer_inject_val hm hp (.inject_ptr _ _ _ _ _ hf rfl))
    (fun _ _ _ _ hf hp => Mem.weak_valid_pointer_inject_val hm hp (.inject_ptr _ _ _ _ _ hf rfl))
    (fun _ _ _ _ hf hp => Mem.weak_valid_pointer_inject_no_overflow hm hp hf)
    (fun _ _ _ _ _ _ _ _ ne h₁ h₂ f₁ f₂ => Mem.different_pointers_inject hm ne h₁ h₂ f₁ f₂) hv h

/-! ## Callees -/

/-- The address in an indirect or direct call is that of the callee. -/
theorem Linked.callee (link : Linked p H xp)
    (g : ∀ b, Pos.lt b (Genv.globalenv p).genv_next → j b = some (b, 0)) (h : Related j ms (rs ∘ preg_of))
    {ros : Sum mreg Ident} {fb : Block} (find : Mach.find_function_ptr (Genv.globalenv p) ros ms = some fb) :
    match ros with
    | .inl r => Val.inject j (.Vptr fb POfs.zero) (rs (preg_of r))
    | .inr id => Val.inject j (.Vptr fb POfs.zero) (Genv.symbol_address (Genv.globalenv xp) id POfs.zero) := by
  cases ros with
  | inl r =>
    have hr : Val.inject j (ms r) (rs (preg_of r)) := h r
    simp only [Mach.find_function_ptr] at find
    split at find
    · rename_i b o e
      split at find
      · rename_i ho
        cases find
        rw [e, show o = POfs.zero from I64.same_if_eq _ _ ho] at hr
        exact hr
      · contradiction
    · contradiction
  | inr id =>
    change Genv.find_symbol (Genv.globalenv p) id = some fb at find
    have := link.symbol g id POfs.zero
    simp only [Genv.symbol_address, find] at this ⊢
    exact this

end LCC.AsmexpandProof.Static
