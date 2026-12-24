/- External calls of the passes above LTL, as those of the backend. A call
   that has a meaning above has the same meaning below: on the same blocks,
   with the same event, the same result and the same bytes in memory. -/
import LCC.ARM.Events
import LCC.ARM.Upper.Events
import LCC.ARM.Upper.BridgeMemory

namespace LCC.ARM.Upper.Bridge

variable [Conf]
set_option linter.unusedSectionVars false

/-! ## Symbol environments -/

structure SameSymbols (se : Senv.T) (se' : ARM.Senv) : Prop where
  find : ∀ id, se'.symbols id = se.find_symbol id
  pub : ∀ id, se'.public_symbol id = se.public_symbol id
  vol : ∀ b, se'.volatile b = se.block_is_volatile b

theorem same_symbols {F : Type} (ge : Genv.T F Unit) : SameSymbols (Genv.to_senv ge) (env ge).toSenv where
  find _ := rfl
  pub _ := rfl
  vol b := block_is_volatile_eq ge b

variable {se : Senv.T} {se' : ARM.Senv} {ev : Eventval} {ty : Typ} {v : Val} {m m' : Mem} {t : Trace}

theorem SameSymbols.names (h : SameSymbols se se') {id : Ident} {b : Block} (f : se.find_symbol id = some b) :
    ARM.Events.Names se' id b :=
  ⟨(h.find id).trans f, fun id' f' => se.find_symbol_injective ((h.find id').symm.trans f') f⟩

theorem SameSymbols.value (h : SameSymbols se se') (g : EventvalMatch se ev ty v) :
    ARM.Events.EventvalMatch se' ev ty v := by
  cases g with
  | ev_match_ptr id b ofs p f => exact .ptr id b ofs ((h.pub id).trans p) ((h.find id).trans f)
  | _ => constructor

theorem SameSymbols.shown (h : SameSymbols se se') (g : EventvalMatch se ev ty v) : ARM.Events.Shown se' ev ty v :=
  ⟨h.value g, fun id _ _ b f => h.names ((h.find id).symm.trans f)⟩

theorem SameSymbols.shown_list (h : SameSymbols se se') {evs : List Eventval} {tys : List Typ} {vs : List Val}
    (g : EventvalListMatch se evs tys vs) : ARM.Events.ShownList se' evs tys vs := by
  induction g with
  | evl_match_nil => exact .nil
  | evl_match_cons g _ ih => exact .cons (h.shown g) ih

/-- The same public symbols. Competing traces are compared with these alone. -/
def SamePublic (se : Senv.T) (se' : ARM.Senv) : Prop := ∀ id, se'.public_symbol id = se.public_symbol id

theorem SamePublic.valid (h : SamePublic se se') : ARM.eventval_valid se' ev ↔ eventval_valid se ev := by
  cases ev <;> simp only [ARM.eventval_valid, eventval_valid, h _]

theorem type_eq : ARM.eventval_type ev = eventval_type ev := by cases ev <;> rfl

theorem SamePublic.matching (h : SamePublic se se') {t t' : Trace} :
    ARM.MatchTraces se' t t' ↔ MatchTraces se t t' := by
  constructor
  · intro g
    cases g with
    | silent => exact .match_traces_E0
    | syscall n a r₁ r₂ v₁ v₂ ty =>
      exact .match_traces_syscall n a r₁ r₂ (h.valid.mp v₁) (h.valid.mp v₂) (by rw [← type_eq, ← type_eq]; exact ty)
    | vload c id ofs r₁ r₂ v₁ v₂ ty =>
      exact .match_traces_vload c id ofs r₁ r₂ (h.valid.mp v₁) (h.valid.mp v₂) (by rw [← type_eq, ← type_eq]; exact ty)
    | vstore => exact .match_traces_vstore ..
    | annot => exact .match_traces_annot ..
  · intro g
    cases g with
    | match_traces_E0 => exact .silent
    | match_traces_syscall n a r₁ r₂ v₁ v₂ ty =>
      exact .syscall n a r₁ r₂ (h.valid.mpr v₁) (h.valid.mpr v₂) (by rw [type_eq, type_eq]; exact ty)
    | match_traces_vload c id ofs r₁ r₂ v₁ v₂ ty =>
      exact .vload c id ofs r₁ r₂ (h.valid.mpr v₁) (h.valid.mpr v₂) (by rw [type_eq, type_eq]; exact ty)
    | match_traces_vstore => exact .vstore ..
    | match_traces_annot => exact .annot ..

/-! ## Calls with a definite meaning -/

theorem vload_mem (h : SameSymbols se se') {c : MemoryChunk} {vs : List Val}
    (g : VolatileLoadSem c se vs m t v m') : ARM.Events.vload Conf.cfg c se' vs (mem m) t v (mem m') := by
  obtain ⟨b, ofs, m, t, v, g⟩ := g
  refine .intro ?_
  cases g with
  | volatile_load_vol id ev v hv f g => exact .vol ((h.vol b).trans hv) (h.names f) (h.value g)
  | volatile_load_nonvol v hv g => exact .nonvol ((h.vol b).trans hv) (loadv_mem g)

theorem vstore_mem (h : SameSymbols se se') {c : MemoryChunk} {vs : List Val}
    (g : VolatileStoreSem c se vs m t v m') : ARM.Events.vstore Conf.cfg c se' vs (mem m) t v (mem m') := by
  obtain ⟨b, ofs, m, v, t, m', g⟩ := g
  refine .intro ?_
  cases g with
  | volatile_store_vol id ev v hv f g => exact .vol ((h.vol b).trans hv) (h.names f) (h.shown g)
  | volatile_store_nonvol v m' hv g => exact .nonvol ((h.vol b).trans hv) (storev_mem g)

theorem malloc_mem {vs : List Val} (g : ExtcallMallocSem se vs m t v m') :
    ARM.Events.malloc Conf.cfg se' vs (mem m) t v (mem m') := by
  obtain ⟨sz, m, m₁, b, m₂, ha, hs⟩ := g
  exact .intro (alloc_mem ha) ((store_eq ..).trans (congrArg (Option.map mem) hs))

theorem free_call_mem {vs : List Val} (g : ExtcallFreeSem se vs m t v m') :
    ARM.Events.free Conf.cfg se' vs (mem m) t v (mem m') := by
  cases g with
  | ptr b lo sz m m' hl hf => exact .ptr ((load_eq ..).trans hl) (free_mem hf)
  | null => exact .null

theorem memcpy_mem {sz al : Int} {vs : List Val} (g : ExtcallMemcpySem sz al se vs m t v m') :
    ARM.Events.memcpy sz al se' vs (mem m) t v (mem m') := by
  obtain ⟨bdst, odst, bsrc, osrc, m, bytes, m', hal, hsz, halSz, hsrc, hdst, hsep, hl, hs⟩ := g
  exact .intro hal hsz halSz hsrc hdst hsep ((loadbytes_eq ..).trans (congrArg _ hl))
    ((storebytes_eq ..).trans (congrArg _ hs))

theorem known_mem {b : standard_builtin} {vs : List Val} (g : KnownBuiltinSem (.BI_standard b) se vs m t v m') :
    ARM.Events.builtin Conf.cfg b se' vs (mem m) t v (mem m') := by
  cases g with
  | intro _ _ g => exact .intro g

theorem annot_mem (h : SameSymbols se se') {text : String} {targs : List Typ} {vs : List Val}
    (g : ExtcallAnnotSem text targs se vs m t v m') :
    ARM.Events.annot text targs se' vs (mem m) t v (mem m') := by
  cases g with
  | intro _ g => exact .intro (h.shown_list g)

theorem annot_val_mem (h : SameSymbols se se') {text : String} {targ : Typ} {vs : List Val}
    (g : ExtcallAnnotValSem text targ se vs m t v m') :
    ARM.Events.annotVal text targ se' vs (mem m) t v (mem m') := by
  cases g with
  | intro => next g => exact .intro (h.shown g)

/-! ## Calls whose meaning is a parameter -/

/-- The meaning of the functions defined elsewhere and of inline assembly
    above LTL is included in the one below. -/
structure Agree [calls : ExternalCalls] (C : ARM.Calls) : Prop where
  functions : ∀ {name sg se se' vs m t v m'}, SameSymbols se se' →
    calls.external_functions_sem name sg se vs m t v m' → C.functions name sg se' vs (mem m) t v (mem m')
  assembly : ∀ {text sg se se' vs m t v m'}, SameSymbols se se' →
    calls.inline_assembly_sem text sg se vs m t v m' → C.assembly text sg se' vs (mem m) t v (mem m')

variable [calls : ExternalCalls] {C : ARM.Calls}

theorem named_mem (A : Agree C) (h : SameSymbols se se') {name : String} {sg : Signature} {vs : List Val}
    (g : builtin_or_external_sem name sg se vs m t v m') :
    ARM.Events.named Conf.cfg C name sg se' vs (mem m) t v (mem m') := by
  unfold ARM.Events.named
  unfold builtin_or_external_sem lookup_builtin_function at g
  rw [show ARM.Builtins.known name sg = lookup_builtin standard_builtin_sig name sg standard_builtin_table from rfl]
  cases e : lookup_builtin standard_builtin_sig name sg standard_builtin_table with
  | some b => rw [e] at g; exact known_mem g
  | none => rw [e] at g; exact A.functions h g

theorem external_call_mem (A : Agree C) (h : SameSymbols se se') {ef : ExternalFunction} {vs : List Val}
    (g : external_call ef se vs m t v m') :
    ARM.Events.external_call Conf.cfg C ef se' vs (mem m) t v (mem m') := by
  cases ef with
  | EF_external => exact A.functions h g
  | EF_builtin => exact named_mem A h g
  | EF_runtime => exact named_mem A h g
  | EF_vload => exact vload_mem h g
  | EF_vstore => exact vstore_mem h g
  | EF_malloc => exact malloc_mem g
  | EF_free => exact free_call_mem g
  | EF_memcpy => exact memcpy_mem g
  | EF_annot => exact annot_mem h g
  | EF_annot_val => exact annot_val_mem h g
  | EF_inline_asm => exact A.assembly h g
  | EF_debug => cases g; exact .intro

end LCC.ARM.Upper.Bridge
