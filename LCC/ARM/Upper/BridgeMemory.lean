/- The memories and global environments of the passes above LTL, as those of
   the backend. Both have the same blocks, permissions and bytes. The backend
   uses LCC.Mem, whose fragments hold values with 64-bit offsets, so a
   fragment changes its representation, but never its value. -/
import LCC.ARM.Upper.Op
import LCC.ARM.Globalenvs

namespace LCC.ARM.Upper.Bridge

open MemoryChunk

variable [Conf]
set_option linter.unusedSectionVars false

/-! ## Values and bytes -/

/-- A value as it is stored in a fragment of LCC.Mem. -/
def value (v : Val) : LCC.Val := (ARM.Val.toTarget Conf.cfg v).toVal

theorem value_inj {v w : Val} : value v = value w ↔ v = w := by
  constructor
  · intro h
    have h := Target.Value.toVal_inj.mp h
    rw [← ARM.Val.from_to Conf.cfg v, ← ARM.Val.from_to Conf.cfg w, h]
  · exact congrArg _

theorem ofVal_value (v : Val) : Target.Value.ofVal Conf.cfg.target (value v) = ARM.Val.toTarget Conf.cfg v :=
  Target.Value.ofVal_toVal _

def cell : Memval → LCC.Memval
  | .Undef => .Undef
  | .Byte b => .Byte b
  | .Fragment v q n => .Fragment (value v) q n

theorem cells_bytes (bs : List LCC.Byte) : (inj_bytes bs).map cell = LCC.inj_bytes bs := by
  simp [inj_bytes, LCC.inj_bytes, cell]

theorem cells_value (q : Quantity) (v : Val) : (inj_value q v).map cell = LCC.inj_value q (value v) := by
  unfold inj_value LCC.inj_value
  induction size_quantity_nat q with
  | zero => rfl
  | succ n ih => simp only [inj_value_rec, LCC.inj_value_rec, List.map_cons, cell, ih]

theorem cells_undef (n : Nat) : (List.replicate n Memval.Undef).map cell = List.replicate n .Undef := by
  simp [cell]

theorem proj_bytes_cells (vs : List Memval) : LCC.proj_bytes (vs.map cell) = proj_bytes vs := by
  induction vs with
  | nil => rfl
  | cons a vs ih =>
    cases a <;> simp only [List.map_cons, cell, LCC.proj_bytes, proj_bytes, ih]
    cases proj_bytes vs <;> rfl

theorem check_value_cells (n : Nat) (v : Val) (q : Quantity) (vs : List Memval) :
    LCC.check_value n (value v) q (vs.map cell) = check_value n v q vs := by
  induction n generalizing vs with
  | zero => cases vs <;> rfl
  | succ n ih =>
    cases vs with
    | nil => rfl
    | cons a vs =>
      cases a <;> simp only [List.map_cons, cell, LCC.check_value, check_value, ih, value_inj]

theorem proj_value_cells (q : Quantity) (vs : List Memval) :
    LCC.proj_value q (vs.map cell) = value (proj_value q vs) := by
  cases vs with
  | nil => rfl
  | cons a vs =>
    cases a with
    | Fragment v q' n =>
      have h := check_value_cells (size_quantity_nat q) v q (.Fragment v q' n :: vs)
      simp only [List.map_cons, cell] at h
      simp only [List.map_cons, cell, LCC.proj_value, proj_value, h]
      split <;> rfl
    | _ => rfl

theorem encode_int_eq (n : Nat) (x : Int) : Conf.cfg.target.encode_int n x = encode_int n x := rfl

theorem decode_int_eq (bs : List LCC.Byte) : Conf.cfg.target.decode_int bs = decode_int bs := rfl

theorem encode_val_cells (c : MemoryChunk) (v : Val) :
    Conf.cfg.target.encode_val c (ARM.Val.toTarget Conf.cfg v) = (encode_val c v).map cell := by
  cases v <;> cases c <;>
    simp only [Target.encode_val, ARM.Val.toTarget, encode_val, cells_bytes, cells_value, cells_undef,
      encode_int_eq, ARM.Config.ptr64, Archi.ptr64, Bool.false_eq_true, if_false] <;> rfl

theorem load_result_value (c : MemoryChunk) (v : Val) :
    ARM.Val.fromTarget Conf.cfg (Conf.cfg.target.load_result c (.ofVal Conf.cfg.target (value v))) =
      Val.load_result c v := by
  rw [ofVal_value]
  exact ARM.Val.from_load_result Conf.cfg c v

theorem decode_val_cells (c : MemoryChunk) (vs : List Memval) :
    ARM.Val.fromTarget Conf.cfg (Conf.cfg.target.decode_val c (vs.map cell)) = decode_val c vs := by
  unfold Target.decode_val decode_val
  rw [proj_bytes_cells]
  cases proj_bytes vs with
  | some bs =>
    cases c <;> try rfl
    simp only [decode_int_eq]
    generalize I32.zero_ext 8 (I32.repr (decode_int bs)) = n
    simp only [LCC.Val.norm_bool, LCC.Val.is_bool, Val.norm_bool, Val.is_bool, LCC.Vtrue, LCC.Vfalse, Vtrue, Vfalse]
    split <;> split <;> simp_all <;> rfl
  | none =>
    cases c <;> simp only [proj_value_cells, load_result_value, ARM.Config.ptr64, Archi.ptr64, Bool.false_eq_true,
      if_false] <;> rfl

/-! ## Memories -/

theorem order {a b : Option Permission} (h : Mem.perm_order'' a b) : LCC.Mem.perm_order'' a b := by
  cases a <;> cases b <;> exact h

def mem (m : Mem) : LCC.Mem where
  mem_contents := PMap.map (ZMap.map cell) m.mem_contents
  mem_access := m.mem_access
  nextblock := m.nextblock
  access_max b ofs := order (m.access_max b ofs)
  nextblock_noaccess := m.nextblock_noaccess
  contents_default b := by
    rw [PMap.gmap]
    show cell _ = _
    rw [m.contents_default b]
    rfl

theorem perm_eq (m : Mem) (b : Block) (ofs : Int) (k : PermKind) (p : Permission) :
    LCC.Mem.perm (mem m) b ofs k p ↔ Mem.perm m b ofs k p := by
  unfold LCC.Mem.perm Mem.perm
  show LCC.Mem.perm_order' (PMap.get b m.mem_access ofs k) p ↔ _
  cases PMap.get b m.mem_access ofs k <;> exact Iff.rfl

theorem range_perm_eq (m : Mem) (b : Block) (lo hi : Int) (k : PermKind) (p : Permission) :
    LCC.Mem.range_perm (mem m) b lo hi k p ↔ Mem.range_perm m b lo hi k p :=
  forall_congr' fun _ => imp_congr_right fun _ => perm_eq ..

theorem valid_pointer_eq (m : Mem) : LCC.Mem.valid_pointer (mem m) = Mem.valid_pointer m := by
  funext b ofs
  exact decide_eq_decide.mpr (perm_eq ..)

theorem tree_set {A B : Type} (f : A → B) (i : Pos) (x : A) (m : PTree.t A) :
    PTree.map1 f (PTree.set i x m) = PTree.set i (f x) (PTree.map1 f m) := by
  apply PTree.extensionality
  intro j
  rw [PTree.gmap1, PTree.gsspec, PTree.gsspec, PTree.gmap1]
  split <;> rfl

theorem pmap_set {A B : Type} (f : A → B) (i : Pos) (x : A) (m : PMap.t A) :
    PMap.map f (PMap.set i x m) = PMap.set i (f x) (PMap.map f m) := by
  simp only [PMap.map, PMap.set, tree_set]

theorem zmap_set {A B : Type} (f : A → B) (i : Int) (x : A) (m : ZMap.t A) :
    ZMap.map f (ZMap.set i x m) = ZMap.set i (f x) (ZMap.map f m) := pmap_set ..

theorem contents_get (m : Mem) (b : Block) :
    PMap.get b (mem m).mem_contents = ZMap.map cell (PMap.get b m.mem_contents) := PMap.gmap ..

theorem getN_cells (n : Nat) (p : Int) (c : ZMap.t Memval) :
    LCC.Mem.getN n p (ZMap.map cell c) = (Mem.getN n p c).map cell := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => simp only [LCC.Mem.getN, Mem.getN, ZMap.gmap, ih, List.map_cons]

theorem setN_cells (vs : List Memval) (p : Int) (c : ZMap.t Memval) :
    LCC.Mem.setN (vs.map cell) p (ZMap.map cell c) = ZMap.map cell (Mem.setN vs p c) := by
  induction vs generalizing p c with
  | nil => rfl
  | cons a vs ih => simp only [List.map_cons, LCC.Mem.setN, Mem.setN, ← zmap_set, ih]

theorem loadbytes_eq (m : Mem) (b : Block) (ofs n : Int) :
    LCC.Mem.loadbytes (mem m) b ofs n = (Mem.loadbytes m b ofs n).map (List.map cell) := by
  unfold LCC.Mem.loadbytes Mem.loadbytes
  simp only [range_perm_eq, contents_get, getN_cells]
  split <;> rfl

theorem storebytes_eq (m : Mem) (b : Block) (ofs : Int) (vs : List Memval) :
    LCC.Mem.storebytes (mem m) b ofs (vs.map cell) = (Mem.storebytes m b ofs vs).map mem := by
  unfold LCC.Mem.storebytes Mem.storebytes
  simp only [range_perm_eq, List.length_map]
  split
  · refine congrArg some (LCC.Mem.mkmem_ext ?_ rfl rfl)
    simp only [contents_get, setN_cells]
    exact (pmap_set ..).symm
  · rfl

theorem alloc_eq (m : Mem) (lo hi : Int) :
    LCC.Mem.alloc (mem m) lo hi = (mem (Mem.alloc m lo hi).1, (Mem.alloc m lo hi).2) := by
  refine Prod.ext (LCC.Mem.mkmem_ext ?_ rfl rfl) rfl
  exact (pmap_set (ZMap.map cell) m.nextblock (ZMap.init .Undef) m.mem_contents).symm

theorem free_eq (m : Mem) (b : Block) (lo hi : Int) :
    LCC.Mem.free (mem m) b lo hi = (Mem.free m b lo hi).map mem := by
  unfold LCC.Mem.free Mem.free
  simp only [range_perm_eq]
  split <;> rfl

theorem drop_perm_eq (m : Mem) (b : Block) (lo hi : Int) (p : Permission) :
    LCC.Mem.drop_perm (mem m) b lo hi p = (Mem.drop_perm m b lo hi p).map mem := by
  unfold LCC.Mem.drop_perm Mem.drop_perm
  simp only [range_perm_eq]
  split <;> rfl

theorem align_chunk_eq (c : MemoryChunk) : Conf.cfg.target.align_chunk c = align_chunk c := by
  cases c <;> rfl

theorem load_eq (c : MemoryChunk) (m : Mem) (b : Block) (ofs : Int) :
    ARM.Memory.load Conf.cfg c (mem m) b ofs = Mem.load c m b ofs := by
  unfold ARM.Memory.load Mem.load Mem.valid_access
  rw [align_chunk_eq, loadbytes_eq]
  unfold Mem.loadbytes
  by_cases ha : align_chunk c ∣ ofs <;>
    by_cases hr : Mem.range_perm m b ofs (ofs + size_chunk c) .Cur .Readable <;>
    simp [ha, hr, decode_val_cells, size_chunk_nat]

theorem store_eq (c : MemoryChunk) (m : Mem) (b : Block) (ofs : Int) (v : Val) :
    ARM.Memory.store Conf.cfg c (mem m) b ofs v = (Mem.store c m b ofs v).map mem := by
  unfold ARM.Memory.store Mem.store Mem.valid_access
  rw [align_chunk_eq, encode_val_cells, storebytes_eq]
  unfold Mem.storebytes
  rw [encode_val_length, ← size_chunk_conv]
  by_cases ha : align_chunk c ∣ ofs <;>
    by_cases hr : Mem.range_perm m b ofs (ofs + size_chunk c) .Cur .Writable <;>
    simp [ha, hr]

/-- LCC.ARM allows an access that wraps around the end of the address space,
    which then fails for lack of permissions. -/
theorem loadv_mem {c : MemoryChunk} {m : Mem} {a v : Val} (h : Mem.loadv c m a = some v) :
    ARM.Memory.loadv Conf.cfg c (mem m) a = some v := by
  cases a <;> try contradiction
  rw [Mem.loadv] at h
  split at h <;> try contradiction
  exact (load_eq ..).trans h

theorem storev_mem {c : MemoryChunk} {m m' : Mem} {a v : Val} (h : Mem.storev c m a v = some m') :
    ARM.Memory.storev Conf.cfg c (mem m) a v = some (mem m') := by
  cases a <;> try contradiction
  rw [Mem.storev] at h
  split at h <;> try contradiction
  exact (store_eq ..).trans (by rw [h]; rfl)

theorem free_mem {m m' : Mem} {b : Block} {lo hi : Int} (h : Mem.free m b lo hi = some m') :
    LCC.Mem.free (mem m) b lo hi = some (mem m') := by rw [free_eq, h]; rfl

theorem alloc_mem {m m' : Mem} {b : Block} {lo hi : Int} (h : Mem.alloc m lo hi = (m', b)) :
    LCC.Mem.alloc (mem m) lo hi = (mem m', b) := by rw [alloc_eq, h]

/-! ## Global environments -/

section
variable {F : Type}

def env (ge : Genv.T F Unit) : ARM.Genv F := ⟨ge.genv_public, ge.genv_symb, ge.genv_defs, ge.genv_next⟩

theorem env_globals (l : List (Ident × Globdef F Unit)) (ge : Genv.T F Unit) :
    env (Genv.add_globals ge l) = l.foldl ARM.Genv.add_global (env ge) := by
  induction l generalizing ge with
  | nil => rfl
  | cons d l ih => exact ih (Genv.add_global ge d)

theorem globalenv_eq (p : Program F Unit) : env (Genv.globalenv p) = ARM.Genv.globalenv p := env_globals ..

theorem symbols_eq (ge : Genv.T F Unit) : (env ge).symbols = Genv.find_symbol ge := rfl

theorem find_funct_ptr_eq (ge : Genv.T F Unit) (b : Block) :
    (env ge).find_funct_ptr b = Genv.find_funct_ptr ge b := by
  unfold ARM.Genv.find_funct_ptr Genv.find_funct_ptr Genv.find_def
  show (match PTree.get b ge.genv_defs with | some (.Gfun f) => some f | _ => none) = _
  cases PTree.get b ge.genv_defs with
  | none => rfl
  | some d => cases d <;> rfl

theorem block_is_volatile_eq (ge : Genv.T F Unit) (b : Block) :
    (env ge).block_is_volatile b = Genv.block_is_volatile ge b := by
  unfold ARM.Genv.block_is_volatile Genv.block_is_volatile Genv.find_var_info Genv.find_def
  show (match PTree.get b ge.genv_defs with | some (.Gvar v) => v.gvar_volatile | _ => false) = _
  cases PTree.get b ge.genv_defs with
  | none => rfl
  | some d => cases d <;> rfl

/-! ## The initial memory -/

theorem store_zeros_eq (b : Block) (n : Nat) (m : Mem) (p : Int) :
    ARM.Genv.store_zeros Conf.cfg b (mem m) p n = (Genv.store_zeros m b p n).map mem := by
  induction n generalizing m p with
  | zero => rfl
  | succ n ih =>
    have e : Genv.store_zeros m b p (n + 1 : Nat) =
        (Mem.store .Mint8unsigned m b p Vzero).bind fun m' => Genv.store_zeros m' b (p + 1) n := rfl
    rw [e, ARM.Genv.store_zeros, store_eq]
    cases Mem.store .Mint8unsigned m b p Vzero with
    | none => rfl
    | some m' => exact ih m' (p + 1)

theorem store_init_data_eq (ge : Genv.T F Unit) (b : Block) (m : Mem) (p : Int) (i : InitData) :
    ARM.Genv.store_init_data Conf.cfg (Genv.find_symbol ge) b (mem m) p i =
      (Genv.store_init_data ge m b p i).map mem := by
  cases i with
  | Init_addrof s o =>
    show ((Genv.find_symbol ge s).bind _) = Option.map mem ((Genv.find_symbol ge s).bind _)
    cases Genv.find_symbol ge s with
    | none => rfl
    | some b' => exact store_eq ..
  | Init_space _ => rfl
  | _ => exact store_eq ..

theorem store_init_data_list_eq (ge : Genv.T F Unit) (b : Block) (il : List InitData) (m : Mem) (p : Int) :
    ARM.Genv.store_init_data_list Conf.cfg (Genv.find_symbol ge) b (mem m) p il =
      (Genv.store_init_data_list ge b m p il).map mem := by
  induction il generalizing m p with
  | nil => rfl
  | cons i il ih =>
    show (ARM.Genv.store_init_data ..).bind _ = Option.map mem ((Genv.store_init_data ..).bind _)
    rw [store_init_data_eq]
    cases Genv.store_init_data ge m b p i with
    | none => rfl
    | some m' => exact ih m' _

theorem alloc_global_eq (ge : Genv.T F Unit) (m : Mem) (d : Ident × Globdef F Unit) :
    ARM.Genv.alloc_global Conf.cfg (Genv.find_symbol ge) (mem m) d = (Genv.alloc_global ge m d).map mem := by
  obtain ⟨id, g⟩ := d
  cases g with
  | Gfun f =>
    show LCC.Mem.drop_perm (LCC.Mem.alloc (mem m) 0 1).1 (LCC.Mem.alloc (mem m) 0 1).2 0 1 .Nonempty = _
    rw [alloc_eq]
    exact drop_perm_eq ..
  | Gvar v =>
    have size : ARM.init_data_list_size v.gvar_init = init_data_list_size v.gvar_init := by
      induction v.gvar_init with
      | nil => rfl
      | cons i il ih => exact congrArg (init_data_size i + ·) ih
    simp only [ARM.Genv.alloc_global, Genv.alloc_global, alloc_eq, size, Option.bind_eq_bind, store_zeros_eq]
    have zeros : ∀ m b n, Genv.store_zeros m b 0 ((Int.toNat n : Nat) : Int) = Genv.store_zeros m b 0 n := by
      intro m b n
      unfold Genv.store_zeros
      rw [Int.toNat_natCast]
    rw [zeros]
    cases Genv.store_zeros (Mem.alloc m 0 (init_data_list_size v.gvar_init)).1
        (Mem.alloc m 0 (init_data_list_size v.gvar_init)).2 0 (init_data_list_size v.gvar_init) with
    | none => rfl
    | some m₁ =>
      simp only [Option.map_some, Option.bind_some, store_init_data_list_eq]
      cases Genv.store_init_data_list ge (Mem.alloc m 0 (init_data_list_size v.gvar_init)).2 m₁ 0 v.gvar_init with
      | none => rfl
      | some m₂ => exact drop_perm_eq ..

theorem alloc_globals_eq (ge : Genv.T F Unit) (l : List (Ident × Globdef F Unit)) (m : Mem) :
    l.foldlM (ARM.Genv.alloc_global Conf.cfg (Genv.find_symbol ge)) (mem m) =
      (Genv.alloc_globals ge m l).map mem := by
  induction l generalizing m with
  | nil => rfl
  | cons d l ih =>
    rw [List.foldlM_cons, alloc_global_eq]
    show _ = Option.map mem ((Genv.alloc_global ge m d).bind _)
    cases Genv.alloc_global ge m d with
    | none => rfl
    | some m' => exact ih m'

theorem init_mem_eq (p : Program F Unit) : ARM.Genv.init_mem Conf.cfg p = (Genv.init_mem p).map mem := by
  unfold ARM.Genv.init_mem Genv.init_mem
  rw [← globalenv_eq, symbols_eq]
  exact alloc_globals_eq _ _ Mem.empty

end

end LCC.ARM.Upper.Bridge
