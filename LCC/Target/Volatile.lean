/-
  Executable volatile reads and writes. A user-provided input stream may
  answer a volatile read. The selected type and symbol map still constrain
  which answers produce a valid step.
-/
import LCC.Target.EventValues
import LCC.Target.CminorRun

namespace LCC.Target.Cminor

open ExternalMemory EventValues

abbrev VolatileInput := MemoryChunk → Ident → LCC.Ptrofs → Option Eventval

def loadIn (t : Target) (m : Mem) (c : MemoryChunk) (a : Val) : Option Val :=
  (readValue t a).bind fun addr => (Memory.loadv ⟨m⟩ c addr).map Value.toVal

theorem loadIn_built (m : Mem) (c : MemoryChunk) (a : Val) :
    loadIn built m c a = Mem.loadv c m a := by
  unfold loadIn
  rw [readValue_built]
  change (Memory.loadv ⟨m⟩ c (Value.ofVal built a)).map Value.toVal = _
  rw [Memory.loadv_built, Value.toVal_ofVal_built]

def normalize (t : Target) (c : MemoryChunk) (v : Val) : Val :=
  (t.load_result c (Value.ofVal t v)).toVal

theorem normalize_built (c : MemoryChunk) (v : Val) :
    normalize built c v = Val.load_result c v := by
  rw [normalize, load_result_built, Value.toVal_ofVal_built]

def vload (t : Target) (ge : Senv.T) (input : VolatileInput) (c : MemoryChunk)
    (m : Mem) (b : Block) (d : LCC.Ptrofs) : Option (Trace × Val) :=
  if Fits t d then
    if ge.block_is_volatile b then do
      let id ← ge.invert_symbol b
      let ev ← input c id d
      let v ← decode t ge (type_of_chunk c) ev
      some ([.Event_vload c id d ev], normalize t c v)
    else (loadIn t m c (Vptr b d)).map (fun v => (E0, v))
  else none

def vstore (t : Target) (ge : Senv.T) (c : MemoryChunk)
    (m : Mem) (b : Block) (d : LCC.Ptrofs) (v : Val) : Option (Trace × Mem) :=
  if Fits t d then
    if ge.block_is_volatile b then do
      let id ← ge.invert_symbol b
      let ev ← encode t ge (type_of_chunk c) (normalize t c v)
      some ([.Event_vstore c id d ev], m)
    else (storeIn t m c (Vptr b d) v).map (fun m' => (E0, m'))
  else none

variable {ge : Senv.T} {input : VolatileInput} {c : MemoryChunk} {m m' : Mem}
  {b : Block} {d : LCC.Ptrofs} {tr : Trace} {v : Val}

theorem vload_sound (h : vload built ge input c m b d = some (tr, v)) :
    VolatileLoad ge c m b d tr v := by
  simp only [vload, if_pos (fits_built _), loadIn_built, normalize_built] at h
  split at h
  · rename_i hv
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, decode_built] at h
    obtain ⟨id, hi, ev, _, x, hx, he⟩ := h
    cases he
    exact .volatile_load_vol _ _ _ _ id ev x hv (ge.invert_find_symbol hi) hx
  · rename_i hv
    obtain ⟨_, hl, he⟩ := Option.map_eq_some_iff.mp h
    cases he
    exact .volatile_load_nonvol _ _ _ _ _ (by simpa using hv) hl

/-- Every permitted volatile load is obtainable for some input. This does
    not require pinning down an external environment in the semantics. -/
theorem vload_built :
    (∃ input, vload built ge input c m b d = some (tr, v)) ↔ VolatileLoad ge c m b d tr v := by
  constructor
  · rintro ⟨_, h⟩
    exact vload_sound h
  · intro h
    cases h with
    | volatile_load_vol id ev x hv hf he =>
      exact ⟨fun _ _ _ => some ev, by
        simp [vload, fits_built, hv, ge.find_invert_symbol hf, decode_built.mpr he, normalize_built]⟩
    | volatile_load_nonvol x hv hl =>
      exact ⟨fun _ _ _ => none, by simp [vload, fits_built, hv, loadIn_built, hl]⟩

theorem vstore_built :
    vstore built ge c m b d v = some (tr, m') ↔ VolatileStore ge c m b d v tr m' := by
  simp only [vstore, if_pos (fits_built _), storeIn_built, normalize_built]
  constructor
  · intro h
    split at h
    · rename_i hv
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, encode_built] at h
      obtain ⟨id, hi, ev, hx, he⟩ := h
      cases he
      exact .volatile_store_vol _ _ _ _ id ev _ hv (ge.invert_find_symbol hi) hx
    · rename_i hv
      obtain ⟨_, hs, he⟩ := Option.map_eq_some_iff.mp h
      cases he
      exact .volatile_store_nonvol _ _ _ _ _ _ (by simpa using hv) hs
  · intro h
    cases h with
    | volatile_store_vol id ev _ hv hf he =>
      simp [hv, ge.find_invert_symbol hf, encode_built.mpr he]
    | volatile_store_nonvol _ _ hv hs => simp [hv, hs]

end LCC.Target.Cminor
