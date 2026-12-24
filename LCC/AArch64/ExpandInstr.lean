/-
  Ordinary Mach instructions in expanded assembly. Asmgen's simulation
  lemmas are applied to the registers and the memory of the target itself.
-/
import LCC.AArch64.ExpandBuiltin
import LCC.AArch64.ExpandShapeOp

namespace LCC.AArch64.Expand
open Asm Asmgen Smallstep

variable [ExternalCalls] {abi : Archi.AbiKind} {rel : Relocation} {ge : Genv} {tf : Asm.Function}
    {fb : Block} {rs : Regset} {k ac : Code} {m : Mem} {pge : Mach.genv} {b : Block} {o : Ptrofs}

omit [ExternalCalls] in
private theorem self (rs : Regset) : Agree (rs ∘ preg_of) rs := fun _ => .lessdef_refl _

/-- What an instruction does to the target when its only register result is
    `v` in `dst`. -/
structure Writes (rs t : Regset) (ms : Mach.regset) (dst : Mreg) (v : Val) : Prop where
  sp : t .SP = rs .SP
  flags : Flags t
  agree : Agree (Mach.Regmap.set dst v ms) t

theorem At.op {op : Operation} {args : List Mreg} {dst : Mreg} {reloc : Ident → Bool} {v : Val}
    (tr : transl_op reloc op args dst k = .ok ac) (loc : At abi ge tf fb rs ac)
    (al : Expanded.Aligned (rs .SP)) (fl : Flags rs) (sp : rs .SP = .Vptr b o)
    (sym : ∀ id, LCC.Genv.find_symbol ge id = LCC.Genv.find_symbol pge id)
    (eval : eval_operation pge (.Vptr b o) op (Mach.reglist (rs ∘ preg_of) args) m = some v) :
    ∃ t, Plus (Expanded.Step abi rel) ge (.State rs m) E0 (.State t m) ∧ At abi ge tf fb t k ∧
      Writes rs t (Mach.undef_regs (destroyed_by_op op) (rs ∘ preg_of)) dst v ∧
      ∀ r, r ≠ dst → t (preg_of r) = rs (preg_of r) := by
  obtain ⟨p, rfl, plain, all⟩ := emits_op reloc op args dst _ _ tr
  have tr' := all []
  rw [List.append_nil] at tr'
  obtain ⟨t, m', run, next, tsp, fl', _, rfl, agree, kept⟩ := loc.replay_plus (rel := rel) (m := m)
    (Q := fun t m' => m = m' ∧
      Agree (Mach.Regmap.set dst v (Mach.undef_regs (destroyed_by_op op) (rs ∘ preg_of))) t ∧
      ∀ r, r ≠ dst → t (preg_of r) = rs (preg_of r)) plain al fl (by
      intro rel' ge' sym' here
      obtain ⟨t, run, done, _, same, kept, agree⟩ := (SupportedOp.of_translation tr').simulate abi rel' m
        (fun id => (sym' id).trans (sym id)) sp (Mem.extends_refl m) eval tr' here (self rs)
      exact ⟨t, m, run, done, same, rfl, agree, kept⟩)
  exact ⟨t, run, next, ⟨tsp, fl', agree⟩, kept⟩

theorem At.getstack {ofs : Ptrofs} {ty : Typ} {dst : Mreg} {v : Val}
    (tr : loadind .XSP ofs ty dst k = .ok ac) (loc : At abi ge tf fb rs ac)
    (al : Expanded.Aligned (rs .SP)) (fl : Flags rs) (sp : rs .SP = .Vptr b o)
    (load : Mach.load_stack m (.Vptr b o) ty ofs = some v) :
    ∃ t, Plus (Expanded.Step abi rel) ge (.State rs m) E0 (.State t m) ∧ At abi ge tf fb t k ∧
      Writes rs t (rs ∘ preg_of) dst v := by
  obtain ⟨p, rfl, plain, all⟩ := emits_loadind _ _ _ _ _ _ tr
  have tr' := all []
  rw [List.append_nil] at tr'
  obtain ⟨t, m', run, next, tsp, fl', _, rfl, agree⟩ := loc.replay_plus (rel := rel) (m := m)
    (Q := fun t m' => m = m' ∧ Agree (Mach.Regmap.set dst v (rs ∘ preg_of)) t) plain al fl (by
      intro rel' ge' _ here
      obtain ⟨t, run, done, _, same, _, agree⟩ := loadind_steps abi rel' (by decide) tr' here sp
        (self rs) (Mem.extends_refl m) load
      exact ⟨t, m, run, done, same, rfl, agree⟩)
  exact ⟨t, run, next, tsp, fl', agree⟩

theorem At.load {syms : Symbols} {chunk : MemoryChunk} {addr : AArch64.Addressing} {args : List Mreg}
    {dst : Mreg} {a v : Val}
    (tr : transl_load syms chunk addr args dst k = .ok ac) (loc : At abi ge tf fb rs ac)
    (al : Expanded.Aligned (rs .SP)) (fl : Flags rs)
    (sym : ∀ id, LCC.Genv.find_symbol ge id = LCC.Genv.find_symbol pge id)
    (eval : AArch64.eval_addressing pge (rs .SP) addr (Mach.reglist (rs ∘ preg_of) args) = some a)
    (load : Mem.loadv chunk m a = some v) :
    ∃ t, Plus (Expanded.Step abi rel) ge (.State rs m) E0 (.State t m) ∧ At abi ge tf fb t k ∧
      Writes rs t (rs ∘ preg_of) dst v := by
  obtain ⟨p, rfl, plain, all⟩ := emits_load _ _ _ _ _ _ _ tr
  have tr' := all []
  rw [List.append_nil] at tr'
  obtain ⟨t, m', run, next, tsp, fl', _, rfl, agree⟩ := loc.replay_plus (rel := rel) (m := m)
    (Q := fun t m' => m = m' ∧ Agree (Mach.Regmap.set dst v (rs ∘ preg_of)) t) plain al fl (by
      intro rel' ge' sym' here
      obtain ⟨t, run, done, _, same, agree⟩ := transl_load_steps abi rel'
        (fun id => (sym' id).trans (sym id)) tr' here rfl (self rs) (Mem.extends_refl m) eval load
      exact ⟨t, m, run, done, same, rfl, agree⟩)
  exact ⟨t, run, next, tsp, fl', agree⟩

/-- The final memory is only known up to `extends`, which is what
    `Shared.extended` needs. -/
theorem At.store {syms : Symbols} {chunk : MemoryChunk} {addr : AArch64.Addressing} {args : List Mreg}
    {src : Mreg} {a : Val} {m₁ : Mem}
    (tr : transl_store syms chunk addr args src k = .ok ac) (loc : At abi ge tf fb rs ac)
    (al : Expanded.Aligned (rs .SP)) (fl : Flags rs)
    (sym : ∀ id, LCC.Genv.find_symbol ge id = LCC.Genv.find_symbol pge id)
    (eval : AArch64.eval_addressing pge (rs .SP) addr (Mach.reglist (rs ∘ preg_of) args) = some a)
    (store : Mem.storev chunk m a (rs (preg_of src)) = some m₁) :
    ∃ t m', Plus (Expanded.Step abi rel) ge (.State rs m) E0 (.State t m') ∧ At abi ge tf fb t k ∧
      t .SP = rs .SP ∧ Flags t ∧ Agree (rs ∘ preg_of) t ∧ Bounded m m' ∧ Mem.«extends» m₁ m' := by
  obtain ⟨p, rfl, plain, all⟩ := emits_store _ _ _ _ _ _ _ tr
  have tr' := all []
  rw [List.append_nil] at tr'
  obtain ⟨t, m', run, next, tsp, fl', less, agree, ext⟩ := loc.replay_plus (rel := rel) (m := m)
    (Q := fun t m' => Agree (rs ∘ preg_of) t ∧ Mem.«extends» m₁ m') plain al fl (by
      intro rel' ge' sym' here
      obtain ⟨t, m', run, done, _, same, agree, ext⟩ := transl_store_steps abi rel'
        (fun id => (sym' id).trans (sym id)) tr' here rfl (self rs) (Mem.extends_refl m) eval store
      exact ⟨t, m', run, done, same, agree, ext⟩)
  exact ⟨t, m', run, next, tsp, fl', agree, less, ext⟩

theorem At.setstack {ofs : Ptrofs} {ty : Typ} {src : Mreg} {m₁ : Mem}
    (tr : storeind src .XSP ofs ty k = .ok ac) (loc : At abi ge tf fb rs ac)
    (al : Expanded.Aligned (rs .SP)) (fl : Flags rs) (sp : rs .SP = .Vptr b o)
    (store : Mach.store_stack m (.Vptr b o) ty ofs (rs (preg_of src)) = some m₁) :
    ∃ t m', Plus (Expanded.Step abi rel) ge (.State rs m) E0 (.State t m') ∧ At abi ge tf fb t k ∧
      t .SP = rs .SP ∧ Flags t ∧ (∀ r, t (preg_of r) = rs (preg_of r)) ∧ Bounded m m' ∧
      Mem.«extends» m₁ m' := by
  obtain ⟨p, rfl, plain, all⟩ := emits_storeind _ _ _ _ _ _ tr
  have tr' := all []
  rw [List.append_nil] at tr'
  obtain ⟨t, m', run, next, tsp, fl', less, kept, ext⟩ := loc.replay_plus (rel := rel) (m := m)
    (Q := fun t m' => (∀ r, t (preg_of r) = rs (preg_of r)) ∧ Mem.«extends» m₁ m') plain al fl (by
      intro rel' ge' _ here
      obtain ⟨t, m', run, done, _, same, kept, _, ext⟩ := storeind_steps abi rel' tr' here sp
        (self rs) (Mem.extends_refl m) store
      exact ⟨t, m', run, done, same, kept, ext⟩)
  exact ⟨t, m', run, next, tsp, fl', kept, less, ext⟩

theorem At.getparam {syms : Symbols} {f : Mach.Function} {ofs : Ptrofs} {ty : Typ} {dst : Mreg}
    {before : Bool} {parent v : Val}
    (tr : transl_instr syms f (.Mgetparam ofs ty dst) before k = .ok ac)
    (loc : At abi ge tf fb rs ac) (al : Expanded.Aligned (rs .SP)) (fl : Flags rs)
    (sp : rs .SP = .Vptr b o) (cached : before = true → rs (.IR .X15) = parent)
    (link : Mach.load_stack m (.Vptr b o) Tptr f.fn_link_ofs = some parent)
    (load : Mach.load_stack m parent ty ofs = some v) :
    ∃ t, Plus (Expanded.Step abi rel) ge (.State rs m) E0 (.State t m) ∧ At abi ge tf fb t k ∧
      Writes rs t (Mach.Regmap.set temp_for_parent_frame .Vundef (rs ∘ preg_of)) dst v ∧
      (it1_is_parent before (.Mgetparam ofs ty dst) = true → t (.IR .X15) = parent) := by
  obtain ⟨p, rfl, plain, all⟩ := emits_getparam syms f ofs ty dst before _ _ tr
  have tr' := all []
  rw [List.append_nil] at tr'
  obtain ⟨t, m', run, next, tsp, fl', _, rfl, cache, agree⟩ := loc.replay_plus (rel := rel) (m := m)
    (Q := fun t m' => m = m' ∧
      (it1_is_parent before (.Mgetparam ofs ty dst) = true → t (.IR .X15) = parent) ∧
      Agree (Mach.Regmap.set dst v
        (Mach.Regmap.set temp_for_parent_frame .Vundef (rs ∘ preg_of))) t) plain al fl (by
      intro rel' ge' _ here
      obtain ⟨t, run, done, _, same, cache, agree⟩ := getparam_steps abi rel' tr' here sp cached
        (self rs) (Mem.extends_refl m) link load
      exact ⟨t, m, run, done, same, rfl, cache, agree⟩)
  exact ⟨t, run, next, ⟨tsp, fl', agree⟩, cache⟩

end LCC.AArch64.Expand
