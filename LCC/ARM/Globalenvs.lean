/- ARM programs, symbol lookup and global memory initialization.
   See common/Globalenvs.v. -/
import LCC.ARM.Mach
import LCC.ARM.Memory

namespace LCC.ARM

def init_data_list_size (l : List InitData) : Int := (l.map init_data_size).sum

structure Genv (F : Type) where
  pub : List Ident
  names : PTree.t Block
  defs : PTree.t (Globdef F Unit)
  next : Block

namespace Genv

variable {F : Type}

def symbols (ge : Genv F) : Symbols := fun id => PTree.get id ge.names

def find_funct_ptr (ge : Genv F) (b : Block) : Option F :=
  match PTree.get b ge.defs with
  | some (.Gfun f) => some f
  | _ => none

def block_is_volatile (ge : Genv F) (b : Block) : Bool :=
  match PTree.get b ge.defs with
  | some (.Gvar v) => v.gvar_volatile
  | _ => false

def empty (pub : List Ident) : Genv F := ⟨pub, PTree.empty _, PTree.empty _, .xH⟩

def add_global (ge : Genv F) (p : Ident × Globdef F Unit) : Genv F :=
  ⟨ge.pub, PTree.set p.1 ge.next ge.names, PTree.set ge.next p.2 ge.defs, ge.next.succ⟩

def globalenv (p : Program F Unit) := p.prog_defs.foldl add_global (empty p.prog_public)

def store_zeros (cfg : Config) (b : Block) : Mem → Int → Nat → Option Mem
  | m, _, 0 => some m
  | m, ofs, n+1 => do
    let m' ← Memory.store cfg .Mint8unsigned m b ofs Vzero
    store_zeros cfg b m' (ofs+1) n

def store_init_data (cfg : Config) (syms : Symbols) (b : Block) (m : Mem)
    (ofs : Int) : InitData → Option Mem
  | .Init_int8 n => Memory.store cfg .Mint8unsigned m b ofs (.Vint n)
  | .Init_int16 n => Memory.store cfg .Mint16unsigned m b ofs (.Vint n)
  | .Init_int32 n => Memory.store cfg .Mint32 m b ofs (.Vint n)
  | .Init_int64 n => Memory.store cfg .Mint64 m b ofs (.Vlong n)
  | .Init_float32 n => Memory.store cfg .Mfloat32 m b ofs (.Vsingle n)
  | .Init_float64 n => Memory.store cfg .Mfloat64 m b ofs (.Vfloat n)
  | .Init_space _ => some m
  | .Init_addrof s o => do
    let b' ← syms s
    Memory.store cfg Mptr m b ofs (.Vptr b' o)

def store_init_data_list (cfg : Config) (syms : Symbols) (b : Block) :
    Mem → Int → List InitData → Option Mem
  | m, _, [] => some m
  | m, ofs, i :: il => do
    let m' ← store_init_data cfg syms b m ofs i
    store_init_data_list cfg syms b m' (ofs + init_data_size i) il

def perm_globvar (g : Globvar Unit) : Permission :=
  if g.gvar_volatile then .Nonempty else if g.gvar_readonly then .Readable else .Writable

def alloc_global (cfg : Config) (syms : Symbols) (m : Mem) (d : Ident × Globdef F Unit) :
    Option Mem :=
  match d.2 with
  | .Gfun _ =>
    let (m', b) := Mem.alloc m 0 1
    Mem.drop_perm m' b 0 1 .Nonempty
  | .Gvar g => do
    let sz := init_data_list_size g.gvar_init
    let (m1, b) := Mem.alloc m 0 sz
    let m2 ← store_zeros cfg b m1 0 sz.toNat
    let m3 ← store_init_data_list cfg syms b m2 0 g.gvar_init
    Mem.drop_perm m3 b 0 sz (perm_globvar g)

def init_mem (cfg : Config) (p : Program F Unit) : Option Mem :=
  p.prog_defs.foldlM (alloc_global cfg (globalenv p).symbols) Mem.empty

end Genv

/-- Common evaluation of builtin arguments for Mach and ARM assembly. -/
def eval_builtin_arg {A : Type} (cfg : Config) (ge : Symbols) (rs : A → Val)
    (sp : Val) (m : Mem) : BuiltinArg A → Option Val
  | .BA r => some (rs r)
  | .BA_int n => some (.Vint n)
  | .BA_long n => some (.Vlong n)
  | .BA_float n => some (.Vfloat n)
  | .BA_single n => some (.Vsingle n)
  | .BA_loadstack c ofs => Memory.loadv cfg c m (Val.offset_ptr sp ofs)
  | .BA_addrstack ofs => some (Val.offset_ptr sp ofs)
  | .BA_loadglobal c id ofs => Memory.loadv cfg c m (symbol_address ge id ofs)
  | .BA_addrglobal id ofs => some (symbol_address ge id ofs)
  | .BA_splitlong hi lo => do
    return Val.longofwords (← eval_builtin_arg cfg ge rs sp m hi) (← eval_builtin_arg cfg ge rs sp m lo)
  | .BA_addptr a b => do
    return Val.add (← eval_builtin_arg cfg ge rs sp m a) (← eval_builtin_arg cfg ge rs sp m b)

theorem eval_builtin_arg_map {A B : Type} (cfg : Config) (ge : Symbols) (rs : B → Val)
    (sp : Val) (m : Mem) (f : A → B) (arg : BuiltinArg A) :
    eval_builtin_arg cfg ge rs sp m (map_builtin_arg f arg) =
      eval_builtin_arg cfg ge (rs ∘ f) sp m arg := by
  induction arg <;> simp_all [map_builtin_arg, eval_builtin_arg]

end LCC.ARM
