/-
  Pure register-argument builtins in the closed-program validator. Dispatch
  requires a successful lookup by both symbol name and signature. No call
  to an external semantics is evaluated by the checker.
-/
import LCC.X86.AsmexpandProof.Frame
import LCC.X86.AsmexpandProof.MemoryOps

namespace LCC.AsmexpandProof

open Asm Asmexpand Asmexpandaux

def registerArgs (rs : regset) : List (BuiltinArg preg) → Option (List Val)
  | [] => some []
  | .BA r :: rest => (registerArgs rs rest).map (rs r :: ·)
  | _ => none

theorem registerArgs_sound (ge : Senv.T) (rs : regset) (m : Mem)
    {args : List (BuiltinArg preg)} {vs : List Val}
    (h : registerArgs rs args = some vs) :
    EvalBuiltinArgs ge rs (rs (.IR .RSP)) m args vs := by
  induction args generalizing vs with
  | nil => cases h; exact .nil
  | cons a rest ih =>
    cases a <;> try contradiction
    simp only [registerArgs] at h
    cases hr : registerArgs rs rest with
    | none => simp [hr] at h
    | some vals =>
      simp only [hr, Option.map_some] at h
      cases h
      exact .cons (.eval_BA _) (ih hr)

def pureCall (rs : regset) (m : Mem) (name : String) (sg : Signature)
    (args : List (BuiltinArg preg)) (res : BuiltinRes preg) : Outcome :=
  match lookup_builtin_function name sg, registerArgs rs args with
  | some bf, some vs =>
    match builtin_function_sem bf vs with
    | some v =>
      let clobbered := (destroyed_by_builtin (.EF_builtin name sg)).map preg_of
      .Next (nextinstr_nf (set_res res v (undef_regs clobbered rs))) m
    | none => .Stuck
  | _, _ => .Stuck

def sourceExec : Execute := fun ge f i rs m =>
  match i with
  | .Pbuiltin (.EF_builtin name sg) args res => pureCall rs m name sg args res
  | .Pbuiltin ef args res => memoryCall ge rs m ef args res
  | _ => exec_instr ge f i rs m

theorem sourceExec_internal {ge : genv} {f : Asm.Function} {i : Instruction}
    {rs rs' : regset} {m m' : Mem} (h : exec_instr ge f i rs m = .Next rs' m') :
    sourceExec ge f i rs m = .Next rs' m' := by
  unfold sourceExec
  split
  · contradiction
  · contradiction
  · exact h

theorem sourceStep_sound [ExternalCalls] {ge : genv} {s s' : Asm.State}
    (h : tick sourceExec ge s = some s') : Asm.Step ge s E0 s' := by
  cases s with
  | State rs m =>
    obtain ⟨b, ofs, f, i, rs', m', hpc, hf, hi, he, rfl⟩ := tick_internal h
    unfold sourceExec at he
    split at he
    · rename_i name sg args res
      unfold pureCall at he
      split at he <;> try contradiction
      rename_i bf vs hbf hvs
      split at he <;> try contradiction
      rename_i v hv
      cases he
      refine .exec_step_builtin b ofs f (.EF_builtin name sg) args res rs m vs E0 v _ m
        hpc hf hi (registerArgs_sound _ _ _ hvs) ?_ rfl
      simp only [external_call, builtin_or_external_sem, hbf]
      exact .intro _ _ _ hv
    · exact memoryCall_step hpc hf hi he
    · exact .exec_step_internal b ofs f i rs m rs' m' hpc hf hi he

/-- Both spellings of the 32-bit operation are emitted by the frontend. -/
inductive Swap where
  | word | dword | dwordAlias | qword

namespace Swap

def name : Swap → String
  | .word => "__builtin_bswap16"
  | .dword => "__builtin_bswap32"
  | .dwordAlias => "__builtin_bswap"
  | .qword => "__builtin_bswap64"

def builtin : Swap → standard_builtin
  | .word => .BI_i16_bswap
  | .dword | .dwordAlias => .BI_i32_bswap
  | .qword => .BI_i64_bswap

def sig (k : Swap) := standard_builtin_sig k.builtin

def pseudo (k : Swap) (src dst : ireg) : Instruction :=
  .Pbuiltin (.EF_builtin k.name k.sig) [.BA (.IR src)] (.BR (.IR dst))

def opcode (k : Swap) (dst : ireg) : Instruction :=
  match k with
  | .word => .Pbswap16 dst
  | .dword | .dwordAlias => .Pbswap32 dst
  | .qword => .Pbswap64 dst

def block (k : Swap) (src dst : ireg) : Asm.code :=
  if src ≠ dst then [.Pmov_rr dst src, k.opcode dst] else [k.opcode dst]

def value : Swap → Val → Val
  | .word => swap16
  | .dword | .dwordAlias => swap32
  | .qword => swap64

/-- ROLW preserves high bits. A 16-bit argument must have been
    zero-extended. Typed 32- and 64-bit swaps have no such condition. -/
def normalized : Swap → Val → Prop
  | .word, .Vint n => I32.and n (I32.repr 0xffff0000) = I32.zero
  | _, _ => True

theorem lookup (k : Swap) :
    lookup_builtin_function k.name k.sig = some (.BI_standard k.builtin) := by
  cases k <;> decide

theorem semantics (k : Swap) {v : Val} (hn : k.normalized v) :
    builtin_function_sem (.BI_standard k.builtin) [v] = some (k.value v) := by
  cases k <;> cases v <;> try rfl
  case word.Vint x =>
    change I32.and x (I32.repr 0xffff0000) = I32.zero at hn
    change _ = some (swap16 (.Vint x))
    rw [swap16, hn, I32.or_commut, I32.or_zero]
    rfl

theorem emitted [InternStringOracle] (s : Emitter) (k : Swap) (src dst : ireg) :
    (expand_instruction (k.pseudo src dst)).run s =
      .ok ((), {s with current_code := (k.block src dst).reverse ++ s.current_code}) := by
  have eq : expand_instruction (k.pseudo src dst) = (do
      if src ≠ dst then emit (.Pmov_rr dst src)
      emit (k.opcode dst) : EmitM Unit) := by
    cases k <;> rfl
  rw [eq]
  unfold block
  split <;> rfl

theorem source (ge : genv) (f : Asm.Function) (rs : regset) (m : Mem)
    (k : Swap) (src dst : ireg) (hn : k.normalized (rs (.IR src))) :
    sourceExec ge f (k.pseudo src dst) rs m =
    .Next (nextinstr_nf (Pregmap.set (.IR dst) (k.value (rs (.IR src))) rs)) m := by
  have hd : destroyed_by_builtin (.EF_builtin k.name k.sig) = [] := by
    cases k <;> decide
  simp only [pseudo, sourceExec, pureCall, lookup, registerArgs,
    Option.map_some, semantics k hn, hd]
  rfl

private theorem one (ge : genv) (f : Asm.Function) (rs : regset) (m : Mem)
    (k : Swap) (dst : ireg) :
    ∃ rs', Straight ge f [k.opcode dst] rs m rs' m ∧
      rs' (.IR dst) = k.value (rs (.IR dst)) ∧
      ∀ r, data_preg r = true → r ≠ .IR dst → rs' r = rs r := by
  let updated := Pregmap.set (.IR dst) (k.value (rs (.IR dst))) rs
  let rs' := match k with
    | .word => nextinstr_nf updated
    | _ => nextinstr updated
  have same : ∀ r, data_preg r = true → rs' r = updated r := by
    intro r hd
    dsimp only [rs']
    split
    · exact Asmgenproof.nextinstr_nf_inv1 hd
    · exact Asmgenproof.nextinstr_inv1 hd
  refine ⟨rs', ?_, ?_, ?_⟩
  · cases k <;> exact .one rfl rfl
  · rw [same _ rfl]
    exact Pregmap.gss _ _ _
  · exact fun r hd hn => (same r hd).trans (Pregmap.gso _ _ _ _ hn)

theorem execute (ge : genv) (f : Asm.Function) (rs : regset) (m : Mem)
    (k : Swap) (src dst : ireg) :
    ∃ rs', Straight ge f (k.block src dst) rs m rs' m ∧
      rs' (.IR dst) = k.value (rs (.IR src)) ∧
      ∀ r, data_preg r = true → r ≠ .IR dst → rs' r = rs r := by
  unfold block
  split
  · let tmp := nextinstr (Pregmap.set (.IR dst) (rs (.IR src)) rs)
    obtain ⟨rs', h, hdst, ho⟩ := one ge f tmp m k dst
    refine ⟨rs', .cons (r := tmp) (t := m) rfl rfl h, ?_, ?_⟩
    · rw [hdst, show tmp (.IR dst) = rs (.IR src) from Pregmap.gss _ _ _]
    · intro r hd hn
      rw [ho r hd hn]
      unfold tmp
      rw [Asmgenproof.nextinstr_inv1 hd]
      exact Pregmap.gso _ _ _ _ hn
  · rename_i hn
    have he := Classical.byContradiction hn
    subst dst
    exact one _ _ _ _ _ _

/-- In-place and destructive two-instruction forms compute the same result
    as the actual known-builtin semantics. Non-destination data registers
    and memory are preserved on each side. -/
theorem simulation (ge tge : genv) (f tf : Asm.Function) (rs trs : regset) (m tm : Mem)
    (k : Swap) (src dst : ireg)
    (hn : k.normalized (rs (.IR src))) (ha : rs (.IR src) = trs (.IR src)) :
    ∃ rs' trs', sourceExec ge f (k.pseudo src dst) rs m = .Next rs' m ∧
      Straight tge tf (k.block src dst) trs tm trs' tm ∧
      rs' (.IR dst) = trs' (.IR dst) ∧
      ∀ r, data_preg r = true → r ≠ .IR dst → rs' r = rs r ∧ trs' r = trs r := by
  obtain ⟨trs', he, hd, ho⟩ := execute tge tf trs tm k src dst
  refine ⟨_, trs', source ge f rs m k src dst hn, he, ?_, ?_⟩
  · rw [Asmgenproof.nextinstr_nf_inv1 rfl, hd, ha]
    exact Pregmap.gss _ _ _
  · intro r hdata hne
    rw [Asmgenproof.nextinstr_nf_inv1 hdata]
    exact ⟨Pregmap.gso _ _ _ _ hne, ho _ hdata hne⟩

end Swap

namespace SquareRoot

def pseudo (aliasName : Bool) (src dst : freg) : Instruction :=
  .Pbuiltin (.EF_builtin (if aliasName then "__builtin_sqrt" else "__builtin_fsqrt")
    (standard_builtin_sig .BI_fsqrt)) [.BA (.FR src)] (.BR (.FR dst))

theorem emitted [InternStringOracle] (s : Emitter) (aliasName : Bool) (src dst : freg) :
    (expand_instruction (pseudo aliasName src dst)).run s =
      .ok ((), {s with current_code := .Psqrtsd dst src :: s.current_code}) := by
  cases aliasName <;> rfl

theorem simulation (ge tge : genv) (f tf : Asm.Function) (rs trs : regset) (m tm : Mem)
    (aliasName : Bool) (src dst : freg) (ha : rs (.FR src) = trs (.FR src)) :
    ∃ rs' trs', sourceExec ge f (pseudo aliasName src dst) rs m = .Next rs' m ∧
      Straight tge tf [.Psqrtsd dst src] trs tm trs' tm ∧
      rs' (.FR dst) = trs' (.FR dst) ∧
      ∀ r, data_preg r = true → r ≠ .FR dst → rs' r = rs r ∧ trs' r = trs r := by
  have hl : lookup_builtin_function (if aliasName then "__builtin_sqrt" else "__builtin_fsqrt")
      (standard_builtin_sig .BI_fsqrt) = some (.BI_standard .BI_fsqrt) := by
    cases aliasName <;> decide
  have hd : destroyed_by_builtin
      (.EF_builtin (if aliasName then "__builtin_sqrt" else "__builtin_fsqrt")
        (standard_builtin_sig .BI_fsqrt)) = [] := by
    cases aliasName <;> decide
  have hv (v : Val) : builtin_function_sem (.BI_standard .BI_fsqrt) [v] =
      some (sqrt64 v) := by cases v <;> rfl
  refine ⟨nextinstr_nf (Pregmap.set (.FR dst) (sqrt64 (rs (.FR src))) rs),
    nextinstr (Pregmap.set (.FR dst) (sqrt64 (trs (.FR src))) trs),
    ?_, .one rfl rfl, ?_, ?_⟩
  · simp only [pseudo, sourceExec, pureCall, hl, registerArgs, Option.map_some, hv, hd]
    rfl
  · rw [Asmgenproof.nextinstr_nf_inv1 rfl, Asmgenproof.nextinstr_inv1 rfl, ha]
    simp [Pregmap.set]
  · intro r hd' hn
    rw [Asmgenproof.nextinstr_nf_inv1 hd', Asmgenproof.nextinstr_inv1 hd']
    exact ⟨Pregmap.gso _ _ _ _ hn, Pregmap.gso _ _ _ _ hn⟩

end SquareRoot
end LCC.AsmexpandProof
