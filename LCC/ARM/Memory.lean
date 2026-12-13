/- ARM byte memory. Reuse the permission and byte operations of LCC.Mem,
   with the target layer's layouts and value codec. -/
import LCC.ARM.Values
import LCC.Common.Memory
import LCC.Target.Layout
import LCC.Target.Memdata

namespace LCC.ARM

namespace Val

def toTarget (cfg : Config) : Val → Target.Value cfg.target
  | .Vundef => .undef
  | .Vint n => .int n
  | .Vlong n => .long n
  | .Vfloat f => .float f
  | .Vsingle f => .single f
  | .Vptr b o => .ptr b o

def fromTarget (cfg : Config) : Target.Value cfg.target → Val
  | .undef => .Vundef
  | .int n => .Vint n
  | .long n => .Vlong n
  | .float f => .Vfloat f
  | .single f => .Vsingle f
  | .ptr b o => .Vptr b o

theorem from_to (cfg : Config) (v : Val) : fromTarget cfg (toTarget cfg v) = v := by
  cases v <;> rfl

theorem to_from (cfg : Config) (v : Target.Value cfg.target) :
    toTarget cfg (fromTarget cfg v) = v := by cases v <;> rfl

theorem from_load_result (cfg : Config) (c : MemoryChunk) (v : Val) :
    fromTarget cfg (cfg.target.load_result c (toTarget cfg v)) = load_result c v := by
  cases v <;> cases c <;> try rfl
  case Vint.Mbool n =>
    simp [Target.load_result, toTarget, Target.Value.toVal, LCC.Val.load_result,
      LCC.Val.norm_bool, LCC.Val.is_bool, LCC.Vtrue, LCC.Vfalse,
      load_result, norm_bool, is_bool, Vtrue, Vfalse]
    split <;> rfl

end Val

theorem signature_agreement (cfg : Config) (sg : Signature) :
    cfg.target.proj_sig_args sg = proj_sig_args sg ∧ cfg.target.proj_sig_res sg = proj_sig_res sg := by
  have e : cfg.target.proj_xtype = proj_xtype := by funext t; cases t <;> rfl
  simp [Target.proj_sig_args, Target.proj_sig_res, e, proj_sig_args, proj_sig_res]

namespace Memory

def load (cfg : Config) (c : MemoryChunk) (m : Mem) (b : Block) (ofs : Int) : Option Val :=
  if cfg.target.align_chunk c ∣ ofs then
    (Mem.loadbytes m b ofs (size_chunk c)).map (fun bs => Val.fromTarget cfg (cfg.target.decode_val c bs))
  else none

def store (cfg : Config) (c : MemoryChunk) (m : Mem) (b : Block) (ofs : Int) (v : Val) :
    Option Mem :=
  if cfg.target.align_chunk c ∣ ofs then
    Mem.storebytes m b ofs (cfg.target.encode_val c (Val.toTarget cfg v))
  else none

def loadv (cfg : Config) (c : MemoryChunk) (m : Mem) (addr : Val) : Option Val :=
  match addr with
  | .Vptr b n => load cfg c m b (I32.unsigned n)
  | _ => none

def storev (cfg : Config) (c : MemoryChunk) (m : Mem) (addr v : Val) : Option Mem :=
  match addr with
  | .Vptr b n => store cfg c m b (I32.unsigned n) v
  | _ => none

theorem load_store_same {cfg : Config} {c : MemoryChunk} {m m' : Mem} {b : Block}
    {ofs : Int} {v : Val} (hs : store cfg c m b ofs v = some m') :
    load cfg c m' b ofs = some (Val.load_result c v) := by
  unfold store at hs
  split at hs
  next ha =>
    have hl := Mem.loadbytes_storebytes_same _ _ _ _ _ hs
    rw [Target.encode_val_length, ← size_chunk_conv] at hl
    simp [load, ha, hl, Target.decode_encode_val, Val.from_load_result]
  next => contradiction

theorem loadv_storev_same {cfg : Config} {c : MemoryChunk} {m m' : Mem} {addr v : Val}
    (hs : storev cfg c m addr v = some m') :
    loadv cfg c m' addr = some (Val.load_result c v) := by
  cases addr <;> try contradiction
  exact load_store_same hs

theorem load_store_other {cfg : Config} {c : MemoryChunk} {m m' : Mem} {b : Block}
    {ofs : Int} {v : Val} (hs : store cfg c m b ofs v = some m')
    (c' : MemoryChunk) (b' : Block) (ofs' : Int)
    (hd : b' ≠ b ∨ Intv.disjoint (ofs', ofs' + size_chunk c') (ofs, ofs + size_chunk c)) :
    load cfg c' m' b' ofs' = load cfg c' m b' ofs' := by
  unfold store at hs
  split at hs <;> try contradiction
  have hl := Mem.loadbytes_storebytes_disjoint _ _ _ _ _ hs b' ofs' (size_chunk c')
    (Int.le_of_lt (size_chunk_pos c')) (by rw [Target.encode_val_length, ← size_chunk_conv]; exact hd)
  simp only [load, hl]

theorem store_access {cfg : Config} {c : MemoryChunk} {m m' : Mem} {b : Block}
    {ofs : Int} {v : Val} (hs : store cfg c m b ofs v = some m') :
    m'.mem_access = m.mem_access := by
  unfold store at hs
  split at hs <;> try contradiction
  exact Mem.storebytes_access _ _ _ _ _ hs

theorem store_exists (cfg : Config) (c : MemoryChunk) (m : Mem) (b : Block)
    (ofs : Int) (v : Val)
    (h : Mem.range_perm m b ofs (ofs + size_chunk c) .Cur .Writable)
    (ha : cfg.target.align_chunk c ∣ ofs) : ∃ m', store cfg c m b ofs v = some m' := by
  rw [store, if_pos ha]
  apply Mem.range_perm_storebytes
  rw [Target.encode_val_length, ← size_chunk_conv]
  exact h

end Memory
end LCC.ARM
