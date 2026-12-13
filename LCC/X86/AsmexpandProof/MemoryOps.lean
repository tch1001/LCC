/-
  Executable silent cases of the memory builtin specifications. In
  particular, accesses to genuinely volatile blocks cannot pass this check.
-/
import LCC.X86.AsmexpandProof.Machine

namespace LCC.AsmexpandProof

open Asm

def argument (ge : Senv.T) (rs : regset) (m : Mem) : BuiltinArg preg → Option Val
  | .BA r => some (rs r)
  | .BA_int n => some (.Vint n)
  | .BA_long n => some (.Vlong n)
  | .BA_float n => some (.Vfloat n)
  | .BA_single n => some (.Vsingle n)
  | .BA_loadstack ch o => Mem.loadv ch m (Val.offset_ptr (rs (.IR .RSP)) o)
  | .BA_addrstack o => some (Val.offset_ptr (rs (.IR .RSP)) o)
  | .BA_loadglobal ch id o => Mem.loadv ch m (Senv.symbol_address ge id o)
  | .BA_addrglobal id o => some (Senv.symbol_address ge id o)
  | .BA_splitlong a b => do return Val.longofwords (← argument ge rs m a) (← argument ge rs m b)
  | .BA_addptr a b => do return Val.addl (← argument ge rs m a) (← argument ge rs m b)

theorem argument_sound {ge : Senv.T} {rs : regset} {m : Mem} {a : BuiltinArg preg} {v : Val}
    (h : argument ge rs m a = some v) : EvalBuiltinArg ge rs (rs (.IR .RSP)) m a v := by
  induction a generalizing v with
  | BA_loadstack => exact .eval_BA_loadstack _ _ _ h
  | BA_loadglobal => exact .eval_BA_loadglobal _ _ _ _ h
  | BA_splitlong a b ha hb =>
    simp only [argument, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨x, hx, y, hy, rfl⟩ := h
    exact .eval_BA_splitlong _ _ _ _ (ha hx) (hb hy)
  | BA_addptr a b ha hb =>
    simp only [argument, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨x, hx, y, hy, rfl⟩ := h
    exact .eval_BA_addptr _ _ _ _ (ha hx) (hb hy)
  | _ => cases h; constructor

def arguments (ge : Senv.T) (rs : regset) (m : Mem) :
    List (BuiltinArg preg) → Option (List Val)
  | [] => some []
  | a :: l => do return (← argument ge rs m a) :: (← arguments ge rs m l)

theorem arguments_sound {ge : Senv.T} {rs : regset} {m : Mem}
    {args : List (BuiltinArg preg)} {vs : List Val} (h : arguments ge rs m args = some vs) :
    EvalBuiltinArgs ge rs (rs (.IR .RSP)) m args vs := by
  induction args generalizing vs with
  | nil => cases h; exact .nil
  | cons a rest ih =>
    simp only [arguments, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨v, hv, vs, hvs, rfl⟩ := h
    exact .cons (argument_sound hv) (ih hvs)

/-- The full source memcpy precondition, including the equal-address case.
    Source operands are destination first. -/
def memcpy (size al : Int) (m : Mem) (d : Block) (dst : Ptrofs) (s : Block)
    (src : Ptrofs) : Option (Val × Mem) :=
  let x := POfs.unsigned src
  let y := POfs.unsigned dst
  if (al = 1 ∨ al = 2 ∨ al = 4 ∨ al = 8) ∧ 0 ≤ size ∧ al ∣ size ∧
      (0 < size → al ∣ x) ∧ (0 < size → al ∣ y) ∧
      (s ≠ d ∨ x = y ∨ x + size ≤ y ∨ y + size ≤ x) then do
    let bytes ← Mem.loadbytes m s x size
    let m' ← Mem.storebytes m d y bytes
    return (.Vundef, m')
  else none

theorem memcpy_sound (ge : Senv.T) {size al : Int} {m m' : Mem} {v : Val}
    {d s : Block} {dst src : Ptrofs} (h : memcpy size al m d dst s src = some (v, m')) :
    ExtcallMemcpySem size al ge [.Vptr d dst, .Vptr s src] m E0 v m' := by
  unfold memcpy at h
  dsimp only at h
  split at h <;> try contradiction
  rename_i valid
  obtain ⟨hal, hsz, hd, hs, hd', hsep⟩ := valid
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨bytes, hl, _, hw, rfl, rfl⟩ := h
  exact .intro _ _ _ _ _ _ _ hal hsz hd hs hd' hsep hl hw

def memoryResult (ge : Senv.T) (m : Mem) :
    ExternalFunction → List Val → Option (Val × Mem)
  | .EF_memcpy size al, [.Vptr d dst, .Vptr s src] => memcpy size al m d dst s src
  | .EF_vload ch, [.Vptr b o] =>
    if ge.block_is_volatile b then none
    else (Mem.loadv ch m (.Vptr b o)).map (·, m)
  | .EF_vstore ch, [.Vptr b o, v] =>
    if ge.block_is_volatile b then none
    else (Mem.storev ch m (.Vptr b o) v).map (.Vundef, ·)
  | _, _ => none

theorem memoryResult_sound [ExternalCalls] {ge : Senv.T} {m m' : Mem}
    {ef : ExternalFunction} {vs : List Val} {v : Val}
    (h : memoryResult ge m ef vs = some (v, m')) :
    external_call ef ge vs m E0 v m' := by
  unfold memoryResult at h
  split at h <;> try contradiction
  · exact memcpy_sound ge h
  · split at h <;> try contradiction
    rename_i hn
    simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨_, hload, rfl, rfl⟩ := h
    exact VolatileLoadSem.intro _ _ _ _ _ (.volatile_load_nonvol _ _ _ _ _
      (Bool.eq_false_iff.mpr hn) hload)
  · split at h <;> try contradiction
    rename_i hn
    simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨_, hstore, rfl, rfl⟩ := h
    exact VolatileStoreSem.intro _ _ _ _ _ _ (.volatile_store_nonvol _ _ _ _ _ _
      (Bool.eq_false_iff.mpr hn) hstore)

def memoryCall (ge : genv) (rs : regset) (m : Mem) (ef : ExternalFunction)
    (args : List (BuiltinArg preg)) (res : BuiltinRes preg) : Outcome :=
  match arguments (Genv.to_senv ge) rs m args with
  | none => .Stuck
  | some vs =>
    match memoryResult (Genv.to_senv ge) m ef vs with
    | none => .Stuck
    | some (v, m') =>
      .Next (nextinstr_nf (set_res res v
        (undef_regs ((destroyed_by_builtin ef).map preg_of) rs))) m'

theorem memoryCall_step [ExternalCalls] {ge : genv} {b : Block} {ofs : Ptrofs}
    {f : Asm.Function} {rs rs' : regset} {m m' : Mem} {ef : ExternalFunction}
    {args : List (BuiltinArg preg)} {res : BuiltinRes preg}
    (hpc : rs .PC = .Vptr b ofs) (hf : Genv.find_funct_ptr ge b = some (.Internal f))
    (hi : find_instr (POfs.unsigned ofs) f.fn_code = some (.Pbuiltin ef args res))
    (h : memoryCall ge rs m ef args res = .Next rs' m') :
    Asm.Step ge (.State rs m) E0 (.State rs' m') := by
  unfold memoryCall at h
  split at h <;> try contradiction
  rename_i vs hv
  split at h <;> try contradiction
  rename_i v _ he
  cases h
  exact .exec_step_builtin b ofs f ef args res rs m vs E0 v _ _ hpc hf hi
    (arguments_sound hv) (memoryResult_sound he) rfl

end LCC.AsmexpandProof
