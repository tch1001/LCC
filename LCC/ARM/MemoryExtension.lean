/- Store and load simulation when assembly refines a Mach undefined
   register. The common byte memory's injection connects the two memories
   and their permissions remain identical for internal steps. -/
import LCC.ARM.Simulation

namespace LCC.ARM.Asmgen

variable {cfg : Config} {m tm m' : Mem} {b : Block} {lo hi : Int}
  {c : MemoryChunk} {v v' addr : Val}

theorem Lessdef.trans {u : Val} (h : Lessdef u v) (g : Lessdef v v') : Lessdef u v' := by
  obtain h|rfl := h
  · exact .inl h
  · exact g

theorem encode_val_lessdef (cfg : Config) (c : MemoryChunk) (h : Lessdef v v') :
    ListForall2 memval_lessdef (cfg.target.encode_val c (v.toTarget cfg))
      (cfg.target.encode_val c (v'.toTarget cfg)) := by
  obtain rfl|rfl := h
  · have undef := repeat_Undef_inject_any inject_id (cfg.target.encode_val c (v'.toTarget cfg))
    rw [Target.encode_val_length] at undef
    cases c <;> first
      | exact undef
      | cases v' <;> exact inj_value_inject _ _ _ _ (.val_inject_undef _)
  · generalize cfg.target.encode_val c _ = l
    induction l with
    | nil => exact .nil
    | cons x _ ih => exact .cons (memval_lessdef_refl x) ih

private theorem projected_lessdef {q : Quantity} {bytes bytes' : List Memval}
    (h : ListForall2 memval_lessdef bytes bytes') :
    proj_value q bytes = LCC.Vundef ∨ proj_value q bytes = proj_value q bytes' := by
  have hl := (val_inject_id _ _).mp (proj_value_inject _ q bytes bytes' h)
  generalize proj_value q bytes = a at hl ⊢
  generalize proj_value q bytes' = b at hl ⊢
  cases hl
  · exact .inr rfl
  · exact .inl rfl

theorem decode_val_lessdef (cfg : Config) (c : MemoryChunk) {bytes bytes' : List Memval}
    (h : ListForall2 memval_lessdef bytes bytes') :
    Lessdef (Val.fromTarget cfg (cfg.target.decode_val c bytes))
      (Val.fromTarget cfg (cfg.target.decode_val c bytes')) := by
  unfold Target.decode_val
  cases hd : proj_bytes bytes with
  | some bs =>
    rw [proj_bytes_inject _ _ _ h bs hd]
    exact .inr rfl
  | none =>
    cases hd' : proj_bytes bytes' with
    | some bs =>
      have un := proj_bytes_not_inject _ _ _ h hd (by rw [hd']; simp)
      left
      cases c <;> first
        | rfl
        | simp only [proj_value_undef _ _ un]; rfl
    | none =>
      cases c <;> try exact .inl rfl
      all_goals
        obtain h32|h32 := projected_lessdef (q := .Q32) h
        all_goals
          obtain h64|h64 := projected_lessdef (q := .Q64) h
          all_goals
            simp only [h32,h64]
            first | exact .inl rfl | exact .inr rfl

structure Extends (m tm : Mem) : Prop where
  bytes : Mem.«extends» m tm
  permissions : m.mem_access = tm.mem_access

theorem Extends.refl (m : Mem) : Extends m m := ⟨Mem.extends_refl _, rfl⟩

theorem Extends.valid (h : Extends m tm) : Mem.valid_pointer m = Mem.valid_pointer tm := by
  funext b ofs
  apply Bool.eq_iff_iff.mpr
  rw [Mem.valid_pointer_nonempty_perm,Mem.valid_pointer_nonempty_perm,Mem.perm,Mem.perm,h.permissions]

theorem Extends.alloc (h : Extends m tm) (a : Mem.alloc m lo hi = (m',b)) :
    ∃ tm', Mem.alloc tm lo hi = (tm',b) ∧ Extends m' tm' := by
  obtain ⟨tm',ta,ext⟩ := Mem.alloc_extends h.bytes a (Int.le_refl _) (Int.le_refl _)
  refine ⟨tm',ta,ext,?_⟩
  rw [Mem.alloc_access _ _ _ _ _ a,Mem.alloc_access _ _ _ _ _ ta,h.permissions,h.bytes.mext_next]

theorem Extends.free (h : Extends m tm) (f : Mem.free m b lo hi = some m') :
    ∃ tm', Mem.free tm b lo hi = some tm' ∧ Extends m' tm' := by
  obtain ⟨tm',tf,ext⟩ := Mem.free_parallel_extends h.bytes f
  refine ⟨tm',tf,ext,?_⟩
  rw [Mem.free_access _ _ _ _ _ f,Mem.free_access _ _ _ _ _ tf,h.permissions]

theorem Extends.load (h : Extends m tm) (ld : Memory.loadv cfg c m addr = some v) :
    ∃ tv, Memory.loadv cfg c tm addr = some tv ∧ Lessdef v tv := by
  cases addr <;> try contradiction
  next b ofs =>
    simp only [Memory.loadv,Memory.load] at ld ⊢
    split at ld <;> try contradiction
    next align =>
      obtain ⟨bs,load,res⟩ := Option.map_eq_some_iff.mp ld
      obtain ⟨tbs,tload,hl⟩ := Mem.loadbytes_extends h.bytes load
      rw [if_pos align,tload]
      subst v
      exact ⟨_,rfl,decode_val_lessdef cfg c hl⟩

theorem Extends.load_defined (h : Extends m tm)
    (ld : Memory.loadv cfg c m addr = some v) (defined : v ≠ Vundef) :
    Memory.loadv cfg c tm addr = some v := by
  obtain ⟨tv,tload,hl⟩ := h.load ld
  rw [hl.resolve_left defined]; exact tload

theorem Extends.store (h : Extends m tm) (st : Memory.storev cfg c m addr v = some m')
    (ld : Lessdef v v') :
    ∃ tm', Memory.storev cfg c tm addr v' = some tm' ∧ Extends m' tm' := by
  cases addr <;> try contradiction
  next b ofs =>
    change Memory.store cfg c m b (I32.unsigned ofs) v = some m' at st
    have access := Memory.store_access st
    unfold Memory.store at st
    split at st <;> try contradiction
    next align =>
      obtain ⟨tm',ts,ext⟩ := Mem.storebytes_extends h.bytes st (encode_val_lessdef cfg c ld)
      have tstore : Memory.store cfg c tm b (I32.unsigned ofs) v' = some tm' := by
        rw [Memory.store,if_pos align]; exact ts
      exact ⟨tm',tstore,ext,access.trans (h.permissions.trans (Memory.store_access tstore).symm)⟩

variable {sp : Val} {ty : Typ} {ofs : Ptrofs}

theorem Extends.load_stack (h : Extends m tm) (ld : Mach.load_stack cfg m sp ty ofs = some v) :
    ∃ tv, Mach.load_stack cfg tm sp ty ofs = some tv ∧ Lessdef v tv :=
  h.load (addr := Val.offset_ptr sp ofs) (c := chunk_of_type ty) (cfg := cfg) ld

theorem Extends.load_frame (h : Extends m tm)
    (ld : Mach.load_stack cfg m sp ty ofs = some v) (defd : v ≠ Vundef) :
    Mach.load_stack cfg tm sp ty ofs = some v :=
  h.load_defined (addr := Val.offset_ptr sp ofs) (c := chunk_of_type ty) (cfg := cfg) ld defd

theorem Extends.store_stack (h : Extends m tm) (st : Mach.store_stack cfg m sp ty ofs v = some m')
    (ld : Lessdef v v') : ∃ tm', Mach.store_stack cfg tm sp ty ofs v' = some tm' ∧ Extends m' tm' :=
  h.store (addr := Val.offset_ptr sp ofs) (c := chunk_of_type ty) (cfg := cfg) st ld

end LCC.ARM.Asmgen
