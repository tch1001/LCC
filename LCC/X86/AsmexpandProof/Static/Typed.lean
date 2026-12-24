/-
  External functions of a library that refuse arguments which do not have
  the declared types. The expanded program makes such calls only. RTL is
  typed, so every program behaves the same with these functions.
-/
import LCC.X86.AsmexpandProof.Static.Library
import LCC.X86.AsmexpandProof.Library
import LCC.Backend.RTLtyping

namespace LCC.AsmexpandProof.Static
open Smallstep
open LCC.Cparser.CSemantics.Objects (Library Arg Reader numeric)

def argHas : Arg → Typ → Bool
  | .int _, .Tint | .int _, .Tany32 | .long _, .Tlong | .float _, .Tfloat | .single _, .Tsingle
  | .single _, .Tany32 | .pointer, .Tlong | _, .Tany64 => true
  | _, _ => false

def argsHave : List Arg → List Typ → Bool
  | [], [] => true
  | a :: as, t :: ts => argHas a t && argsHave as ts
  | _, _ => false

theorem argHas_iff {v : Val} {a : Arg} {t : Typ} (h : Arg.of v = some a) : argHas a t = true ↔ Val.has_type v t := by
  cases v <;> cases h <;> cases t <;> simp [argHas, Val.has_type, Archi.ptr64]

theorem argsHave_iff : ∀ {vs : List Val} {as : List Arg} {ts : List Typ}, vs.mapM Arg.of = some as →
    (argsHave as ts = true ↔ Val.has_type_list vs ts)
  | [], _, ts, h => by
    cases h
    cases ts <;> simp [argsHave, Val.has_type_list]
  | v :: vs, _, ts, h => by
    simp only [List.mapM_cons] at h
    obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨as, has, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    cases ts <;> simp [argsHave, Val.has_type_list, argHas_iff ha, argsHave_iff has]

/-- The library for arguments of the declared types. -/
def guarded (L : Library) : Library := fun name sg as =>
  if argsHave as (proj_sig_args sg) then L name sg as else .fail

variable {L : Library} {name : String} {sg : Signature} {ge : Senv.T} {vs : List Val} {m m' : Mem} {t : Trace} {v : Val}

theorem guarded_iff : (guarded L).sem name sg ge vs m t v m' ↔
    L.sem name sg ge vs m t v m' ∧ Val.has_type_list vs (proj_sig_args sg) := by
  rw [Library.sem_iff, Library.sem_iff]
  constructor
  · rintro ⟨as, a, Y, has, hr, rest⟩
    unfold guarded at hr
    split at hr
    · next typed => exact ⟨⟨as, a, Y, has, hr, rest⟩, (argsHave_iff has).mp typed⟩
    · cases hr
  · rintro ⟨⟨as, a, Y, has, hr, rest⟩, typed⟩
    refine ⟨as, a, Y, has, ?_, rest⟩
    unfold guarded
    rw [if_pos ((argsHave_iff has).mpr typed)]
    exact hr

theorem numeric_number (num : numeric v sg.sig_res = true) : Open.number v = true := by
  cases v with
  | Vptr => cases sg.sig_res <;> cases num
  | _ => rfl

/-- What is there after some bytes are lost was there before. -/
theorem remembered {b b' : Block} {lost : Int → Bool} {o : Int} {c : Byte}
    (h : Mem.loadbytes (forget b lost m) b' o 1 = some [.Byte c]) : Mem.loadbytes m b' o 1 = some [.Byte c] := by
  obtain ⟨perm, val, _⟩ := forget_byte h
  unfold Mem.loadbytes
  have range : Mem.range_perm m b' o (o + 1) .Cur .Readable := by
    intro i hi
    rw [show i = o by omega]
    exact perm
  rw [if_pos range]
  exact congrArg (fun x => some [x]) val

/-- The meaning of a library, for the calls that the source makes. -/
theorem allowed_meaning [Mode] (plain : Mode.writes = none) (L : Library) : @Allowed _ (guarded L).calls (Open.meaning L) := by
  letI := (guarded L).calls
  refine ⟨fun _ {name sg ge vs m t v m'} h => ?_, fun _ {name sg vs m b lost v t v' t'} h h' => ?_,
    fun h => absurd (h.symm.trans plain) nofun⟩
  · obtain ⟨h, typed⟩ := guarded_iff.mp h
    obtain ⟨run, same⟩ := Open.meaning_iff.mp h
    obtain ⟨_, _, _, _, _, num, rfl, _, _⟩ := Library.sem_iff.mp h
    exact ⟨run, same, typed, numeric_number num⟩
  · let ge : Senv.T := Genv.to_senv (Genv.empty_genv (F := Unit) (V := Unit) [])
    obtain ⟨as, a, Y, has, hr, _, rfl, _, _⟩ := Library.sem_iff.mp (Open.meaning_iff (ge := ge).mpr ⟨h, rfl⟩)
    obtain ⟨as', a', Y', has', hr', _, rfl, _, _⟩ :=
      Library.sem_iff.mp (Open.meaning_iff (ge := ge).mpr ⟨h', rfl⟩)
    cases has.symm.trans has'
    obtain ⟨Z, hz⟩ := Reader.run_of_byte (m' := m) (vs' := vs) (fun hb => by
      obtain ⟨b', q, hv, hl, rfl⟩ := Reader.byte_iff.mp hb
      exact ⟨_, Reader.byte_iff.mpr ⟨b', q, hv, remembered hl, rfl⟩⟩) _ hr
    cases hz.symm.trans hr'
    rfl

/-! ## RTL -/

open RTL RTLtyping

theorem builtin_arg_typed {env : regenv} {rs : regset} (wt : wt_regset env rs) {sp : Val} {a : BuiltinArg reg} {v : Val}
    (h : EvalBuiltinArg ge (fun r => rs # r) sp m a v) : Val.has_type v (type_of_builtin_arg env a) := by
  have loaded : ∀ {ch a v}, Mem.loadv ch m a = some v → Val.has_type v (type_of_chunk ch) := by
    intro ch a v h
    cases a <;> try cases h
    exact Mem.load_type _ _ _ _ _ (Mem.loadv_load _ _ _ _ _ h)
  cases h with
  | eval_BA r => exact wt r
  | eval_BA_loadstack _ _ _ h | eval_BA_loadglobal _ _ _ _ h => exact loaded h
  | eval_BA_addrstack => cases sp <;> trivial
  | eval_BA_addrglobal id o =>
    change Val.has_type (Senv.symbol_address ge id o) Tptr
    unfold Senv.symbol_address
    split <;> trivial
  | eval_BA_splitlong _ _ x y => cases x <;> cases y <;> trivial
  | eval_BA_addptr _ _ x y =>
    change Val.has_type (Val.addl x y) .Tlong
    cases x <;> cases y <;> trivial
  | _ => trivial

theorem builtin_args_typed {env : regenv} {rs : regset} (wt : wt_regset env rs) {sp : Val} {al : List (BuiltinArg reg)}
    (h : EvalBuiltinArgs ge (fun r => rs # r) sp m al vs) : Val.has_type_list vs (al.map (type_of_builtin_arg env)) := by
  induction h with
  | nil => trivial
  | cons h _ ih => exact ⟨builtin_arg_typed wt h, ih⟩

/-- `C'` has the calls of `C` whose arguments have the declared types. -/
def Restricts (C C' : ExternalCalls) : Prop :=
  (∀ {name sg ge vs m t v m'}, C.external_functions_sem name sg ge vs m t v m' →
    Val.has_type_list vs (proj_sig_args sg) → C'.external_functions_sem name sg ge vs m t v m') ∧
  ∀ {text sg ge vs m t v m'}, C.inline_assembly_sem text sg ge vs m t v m' → C'.inline_assembly_sem text sg ge vs m t v m'

theorem restricts_guarded (L : Library) : Restricts L.calls (guarded L).calls :=
  ⟨fun h typed => guarded_iff.mpr ⟨h, typed⟩, id⟩

variable {C C' : ExternalCalls} (less : Restricts C C')
include less

/-- An external call with typed arguments. -/
theorem external_guarded {ef : ExternalFunction}
    (typed : match ef with
      | .EF_annot _ _ _ | .EF_debug _ _ _ => True
      | _ => Val.has_type_list vs (proj_sig_args (ef_sig ef))) (h : @external_call C ef ge vs m t v m') :
    @external_call C' ef ge vs m t v m' := by
  cases ef with
  | EF_external name sg => exact less.1 h typed
  | EF_inline_asm => exact less.2 h
  | EF_builtin name sg | EF_runtime name sg =>
    simp only [external_call, builtin_or_external_sem] at h ⊢
    cases hb : lookup_builtin_function name sg with
    | some f =>
      rw [hb] at h
      exact h
    | none =>
      rw [hb] at h
      exact less.1 h typed
  | _ => exact h

theorem rtl_typed {p : RTL.program} (wt : wt_program p) :
    ForwardSimulation (@RTL.semantics C p) (@RTL.semantics C' p) := by
  refine forward_simulation_step (L₁ := @RTL.semantics C p) (L₂ := @RTL.semantics C' p)
    (fun _ => rfl) (fun s s' => s = s' ∧ wt_state s) (fun s h => ⟨s, h, rfl, wt_initial_state p wt h⟩)
    (fun _ _ _ m h => m.1 ▸ h) ?_
  rintro s t s' h _ ⟨rfl, ws⟩
  refine ⟨s', ?_, rfl, letI := C; subject_reduction p wt h ws⟩
  letI := C'
  cases h with
  | exec_Ibuiltin s f sp pc rs m ef args res pc' vargs t vres m' code args call =>
    refine .exec_Ibuiltin s f sp pc rs m ef _ res pc' vargs t vres m' code args (external_guarded less ?_ call)
    obtain ⟨env, wi, wr⟩ := wt_instr_inv ws code
    cases wi with
    | wt_Ibuiltin _ _ _ _ types =>
      have typed := builtin_args_typed wr args
      cases ef <;> first | trivial | exact types ▸ typed
  | exec_function_external s ef args res t m m' call =>
    refine .exec_function_external s ef args res t m m' (external_guarded less ?_ call)
    cases ws with
    | wt_state_call _ _ _ _ _ _ typed => cases ef <;> first | trivial | exact typed
  | exec_Inop _ _ _ _ _ _ _ h => exact .exec_Inop (hcode := h) ..
  | exec_Iop _ _ _ _ _ _ _ _ _ _ _ h₁ h₂ => exact .exec_Iop (hcode := h₁) (heval := h₂) ..
  | exec_Iload _ _ _ _ _ _ _ _ _ _ _ _ _ h₁ h₂ h₃ => exact .exec_Iload (hcode := h₁) (haddr := h₂) (hload := h₃) ..
  | exec_Istore _ _ _ _ _ _ _ _ _ _ _ _ _ h₁ h₂ h₃ => exact .exec_Istore (hcode := h₁) (haddr := h₂) (hstore := h₃) ..
  | exec_Icall _ _ _ _ _ _ _ _ _ _ _ _ h₁ h₂ h₃ => exact .exec_Icall (hcode := h₁) (hfind := h₂) (hsig := h₃) ..
  | exec_Itailcall _ _ _ _ _ _ _ _ _ _ _ h₁ h₂ h₃ h₄ =>
    exact .exec_Itailcall (hcode := h₁) (hfind := h₂) (hsig := h₃) (hfree := h₄) ..
  | exec_Icond _ _ _ _ _ _ _ _ _ _ _ _ h₁ h₂ h₃ => exact .exec_Icond (hcode := h₁) (heval := h₂) (hpc := h₃) ..
  | exec_Ijumptable _ _ _ _ _ _ _ _ _ _ h₁ h₂ h₃ => exact .exec_Ijumptable (hcode := h₁) (harg := h₂) (hnth := h₃) ..
  | exec_Ireturn _ _ _ _ _ _ _ _ h₁ h₂ => exact .exec_Ireturn (hcode := h₁) (hfree := h₂) ..
  | exec_function_internal _ _ _ _ _ _ h₁ h₂ => exact .exec_function_internal (hargs := h₁) (halloc := h₂) ..
  | exec_return => exact .exec_return ..

end LCC.AsmexpandProof.Static
