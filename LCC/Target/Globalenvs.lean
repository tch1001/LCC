/-
  Global initialization specialized by target, for any AST program. Only
  symbol lookup, byte-wise zero fill and permission changes are shared.
-/
import LCC.Target.Memory
import LCC.Common.Globalenvs

namespace LCC.Target

universe u
variable {F V : Type u}

def initSize (t : Target) : InitData → Int
  | .Init_int8 _ => 1
  | .Init_int16 _ => 2
  | .Init_int32 _ | .Init_float32 _ => 4
  | .Init_int64 _ | .Init_float64 _ => 8
  | .Init_space n => max n 0
  | .Init_addrof .. => t.pointerBytes

def initListSize (t : Target) : List InitData → Int
  | [] => 0
  | i :: is => initSize t i + initListSize t is

theorem initListSize_nonneg (t : Target) (is : List InitData) : 0 ≤ initListSize t is := by
  induction is with
  | nil => exact Int.le_refl 0
  | cons i is ih =>
    exact Int.add_nonneg (by cases i <;> simp [initSize] <;> omega) ih

theorem initSize_built (i : InitData) : initSize built i = init_data_size i := by
  cases i <;> rfl

theorem initListSize_built (is : List InitData) :
    initListSize built is = init_data_list_size is := by
  induction is <;> simp_all [initListSize, init_data_list_size, initSize_built]

def initWrite (t : Target) (m : Mem) (b : Block) (p : Int) (c : MemoryChunk) (v : Value t) :
    Option Mem := (Memory.store ⟨m⟩ c b p v).map Memory.raw

theorem initWrite_built (m : Mem) (b : Block) (p : Int) (c : MemoryChunk) (v : Value built) :
    initWrite built m b p c v = Mem.store c m b p v.toVal :=
  Memory.store_built ⟨m⟩ c b p v

/-- A one-byte zero fill has the same alignment and encoding for every
    target, so initialization may share Genv.store_zeros. -/
theorem initWrite_zero (t : Target) (m : Mem) (b : Block) (p : Int) :
    initWrite t m b p .Mint8unsigned (.int I32.zero) =
      Mem.store .Mint8unsigned m b p Vzero := by
  apply Eq.trans _ (initWrite_built m b p .Mint8unsigned (.int I32.zero))
  have ha : t.align_chunk .Mint8unsigned = built.align_chunk .Mint8unsigned := by cases t <;> rfl
  have he : t.encode_val .Mint8unsigned (.int I32.zero) =
      built.encode_val .Mint8unsigned (.int I32.zero) := by
    simp only [encode_val, encode_int, rev_if_be]
    cases t.big_endian <;> rfl
  simp only [initWrite, Memory.store, ha, he]
  split <;> simp [Function.comp_def]

def storeInit (t : Target) (ge : Genv.T F V) (m : Mem) (b : Block) (p : Int) :
    InitData → Option Mem
  | .Init_int8 n => t.initWrite m b p .Mint8unsigned (.int n)
  | .Init_int16 n => t.initWrite m b p .Mint16unsigned (.int n)
  | .Init_int32 n => t.initWrite m b p .Mint32 (.int n)
  | .Init_int64 n => t.initWrite m b p .Mint64 (.long n)
  | .Init_float32 n => t.initWrite m b p .Mfloat32 (.single n)
  | .Init_float64 n => t.initWrite m b p .Mfloat64 (.float n)
  | .Init_space _ => some m
  | .Init_addrof sym ofs => do
    let block ← Genv.find_symbol ge sym
    let d := ofs.setWidth t.pointerBits
    if d.setWidth 64 = ofs then t.initWrite m b p t.Mptr (.ptr block d) else none

def storeInitList (t : Target) (ge : Genv.T F V) (b : Block) :
    Mem → Int → List InitData → Option Mem
  | m, _, [] => some m
  | m, p, i :: is => do
    let m' ← storeInit t ge m b p i
    storeInitList t ge b m' (p + t.initSize i) is

def allocGlobal (t : Target) (ge : Genv.T F V) (m : Mem) :
    Ident × Globdef F V → Option Mem
  | (_, .Gfun _) =>
    let (m₁,b) := Mem.alloc m 0 1
    Mem.drop_perm m₁ b 0 1 .Nonempty
  | (_, .Gvar v) => do
    let init := v.gvar_init
    let sz := t.initListSize init
    let (m₁,b) := Mem.alloc m 0 sz
    let m₂ ← Genv.store_zeros m₁ b 0 sz
    let m₃ ← t.storeInitList ge b m₂ 0 init
    Mem.drop_perm m₃ b 0 sz (Genv.perm_globvar v)

def allocGlobals (t : Target) (ge : Genv.T F V) :
    Mem → List (Ident × Globdef F V) → Option Mem
  | m, [] => some m
  | m, g :: gs => do
    let m' ← allocGlobal t ge m g
    allocGlobals t ge m' gs

def initMem (t : Target) (p : Program F V) : Option Mem :=
  t.allocGlobals (Genv.globalenv p) Mem.empty p.prog_defs

theorem storeInit_built (ge : Genv.T F V) (m : Mem) (b : Block) (p : Int) (i : InitData) :
    storeInit built ge m b p i = Genv.store_init_data ge m b p i := by
  cases i <;> simp only [storeInit, Genv.store_init_data, initWrite_built] <;> try rfl
  simp [built, pointerBits, ptr64, Mptr, Value.toVal, LCC.Mptr, Archi.ptr64]

theorem storeInitList_built (ge : Genv.T F V) (b : Block)
    (m : Mem) (p : Int) (is : List InitData) :
    storeInitList built ge b m p is = Genv.store_init_data_list ge b m p is := by
  induction is generalizing m p <;>
    simp_all only [storeInitList, Genv.store_init_data_list, storeInit_built, initSize_built]

theorem allocGlobal_built (ge : Genv.T F V) (m : Mem) (g : Ident × Globdef F V) :
    allocGlobal built ge m g = Genv.alloc_global ge m g := by
  obtain ⟨_, gd⟩ := g
  cases gd <;> simp only [allocGlobal, Genv.alloc_global, initListSize_built, storeInitList_built]

theorem allocGlobals_built (ge : Genv.T F V) (m : Mem) (gs : List (Ident × Globdef F V)) :
    allocGlobals built ge m gs = Genv.alloc_globals ge m gs := by
  induction gs generalizing m <;>
    simp_all only [allocGlobals, Genv.alloc_globals, allocGlobal_built]

theorem initMem_built (p : Program F V) : initMem built p = Genv.init_mem p :=
  allocGlobals_built _ _ _

variable {t : Target} {m m' : Mem} {b : Block} {p : Int}

/-- Address initializers cannot truncate the shared 64-bit syntax field.
    A successful write reads back as the original symbolic pointer. -/
theorem storeInit_addr (ge : Genv.T F V) {id : Ident} {ofs : LCC.Ptrofs}
    (h : t.storeInit ge m b p (.Init_addrof id ofs) = some m') :
    ∃ block, ∃ d : t.Ptrofs, Genv.find_symbol ge id = some block ∧ d.setWidth 64 = ofs ∧
      Memory.load (t := t) ⟨m'⟩ t.Mptr b p = some (.ptr block d) := by
  simp only [storeInit, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨block, hb, h⟩ := h
  split at h
  · rename_i hd
    obtain ⟨⟨m₁⟩, hw, rfl⟩ := Option.map_eq_some_iff.mp h
    refine ⟨block, _, hb, hd, ?_⟩
    rw [Memory.load_store_same hw]
    simp only [Mptr, load_result]
    cases t.ptr64 <;> simp
  · contradiction

theorem initWrite_nextblock {c : MemoryChunk} {v : Value t}
    (h : t.initWrite m b p c v = some m') : m'.nextblock = m.nextblock := by
  obtain ⟨⟨m₁⟩, hw, rfl⟩ := Option.map_eq_some_iff.mp h
  exact Mem.nextblock_storebytes _ _ _ _ _ (Memory.store_iff.mp hw).2

theorem storeInit_nextblock (ge : Genv.T F V) {i : InitData}
    (h : t.storeInit ge m b p i = some m') : m'.nextblock = m.nextblock := by
  cases i <;> simp only [storeInit] at h <;> try exact initWrite_nextblock h
  · cases h; rfl
  · obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    split at h <;> first | exact initWrite_nextblock h | contradiction

theorem storeInitList_nextblock (ge : Genv.T F V) {is : List InitData}
    (h : t.storeInitList ge b m p is = some m') : m'.nextblock = m.nextblock := by
  induction is generalizing m p with
  | nil => cases h; rfl
  | cons i is ih =>
    obtain ⟨_, hi, ht⟩ := Option.bind_eq_some_iff.mp h
    exact (ih ht).trans (storeInit_nextblock ge hi)

theorem allocGlobal_nextblock (ge : Genv.T F V) {g : Ident × Globdef F V}
    (h : t.allocGlobal ge m g = some m') : m'.nextblock = m.nextblock.succ := by
  obtain ⟨_, gd⟩ := g
  cases gd with
  | Gfun f =>
    simp only [allocGlobal] at h
    rw [Mem.nextblock_drop _ _ _ _ _ _ h]
    exact Mem.nextblock_alloc m 0 1 _ (Mem.alloc m 0 1).2 rfl
  | Gvar v =>
    simp only [allocGlobal, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨m₂, hz, m₃, hi, hd⟩ := h
    rw [Mem.nextblock_drop _ _ _ _ _ _ hd, storeInitList_nextblock ge hi,
        Genv.store_zeros_nextblock hz]
    exact Mem.nextblock_alloc m 0 _ _ (Mem.alloc m 0 (t.initListSize v.gvar_init)).2 rfl

theorem allocGlobals_nextblock (ge : Genv.T F V) {gs : List (Ident × Globdef F V)}
    (h : t.allocGlobals ge m gs = some m') :
    m'.nextblock = gs.foldl (fun next _ => next.succ) m.nextblock := by
  induction gs generalizing m with
  | nil => cases h; rfl
  | cons g gs ih =>
    obtain ⟨_, hg, ht⟩ := Option.bind_eq_some_iff.mp h
    rw [ih ht, allocGlobal_nextblock ge hg]
    rfl

theorem initMem_genv_next (program : Program F V) (h : t.initMem program = some m) :
    (Genv.globalenv program).genv_next = m.nextblock := by
  have hm := allocGlobals_nextblock (Genv.globalenv program) h
  rw [Mem.nextblock_empty] at hm
  exact (Genv.genv_next_add_globals program.prog_defs
    (Genv.empty_genv program.prog_public)).trans hm.symm

theorem find_symbol_not_fresh (program : Program F V) {id : Ident}
    (hi : t.initMem program = some m)
    (hs : Genv.find_symbol (Genv.globalenv program) id = some b) :
    Mem.valid_block m b := by
  unfold Mem.valid_block
  rw [← initMem_genv_next program hi]
  exact (Genv.globalenv program).genv_symb_range hs

theorem find_def_not_fresh (program : Program F V) {g : Globdef F V}
    (hi : t.initMem program = some m)
    (hs : Genv.find_def (Genv.globalenv program) b = some g) :
    Mem.valid_block m b := by
  unfold Mem.valid_block
  rw [← initMem_genv_next program hi]
  exact (Genv.globalenv program).genv_defs_range hs

end LCC.Target
