/- Arithmetic and memory immediates from CompCert arm/Asmgen.v. -/
import LCC.ARM.Asm

namespace LCC.ARM.Asmgen

open Asm Instruction ShiftOp

def is_immed_arith_arm : Nat → Int32 → Bool
  | 0, _ => false
  | k+1, x => x == I32.and x 255 || is_immed_arith_arm k (I32.rol x 2)

def is_immed_arith_thumb : Nat → Int32 → Bool
  | 0, _ => true
  | k+1, x => x == I32.and x 255 ||
      (I32.and x 1 == 0 && is_immed_arith_thumb k (I32.shru x 1))

def is_immed_arith_thumb_special (x : Int32) : Bool :=
  let a := I32.and x 255
  let b := I32.shl a 8
  let c := I32.shl b 8
  let d := I32.shl c 8
  let ac := I32.or a c
  let bd := I32.or b d
  x == ac || x == bd || x == I32.or ac bd

def is_immed_arith (cfg : Config) (x : Int32) : Bool :=
  if cfg.thumb then is_immed_arith_thumb 24 x || is_immed_arith_thumb_special x
  else is_immed_arith_arm 16 x

def mk_immed_mem_word (cfg : Config) (x : Int32) : Int32 :=
  if I32.lt x 0 then I32.neg (I32.zero_ext (if cfg.thumb then 8 else 12) (I32.neg x))
  else I32.zero_ext 12 x

def mk_immed_mem_small (x : Int32) : Int32 :=
  if I32.lt x 0 then I32.neg (I32.zero_ext 8 (I32.neg x))
  else I32.zero_ext 8 x

def mk_immed_mem_float (x : Int32) : Int32 :=
  let x := I32.and x (I32.repr (-4))
  if I32.lt x 0 then I32.neg (I32.zero_ext 10 (I32.neg x))
  else I32.zero_ext 10 x

/-- Common decomposition loop, with a two-bit step and mask 3 in ARM
    mode or a one-bit step and mask 1 for Thumb2. -/
def decompose (stride mask : Int32) : Nat → Int32 → Int32 → List Int32
  | 0, n, _ => if n = 0 then [] else [n]
  | k+1, n, p =>
    if I32.and n (I32.shl mask p) = 0 then decompose stride mask k n (I32.add p stride)
    else
      let m := I32.shl 255 p
      I32.and n m :: decompose stride mask k (I32.and n (I32.not m)) (I32.add p stride)

def decompose_int_arm := decompose 2 3
def decompose_int_thumb := decompose 1 1

def decompose_int_base (cfg : Config) (n : Int32) :=
  if cfg.thumb then
    if is_immed_arith_thumb_special n then [n] else decompose_int_thumb 24 n 0
  else decompose_int_arm 12 n 0

def decompose_int (cfg : Config) (n : Int32) :=
  match decompose_int_base cfg n with
  | [] => [I32.zero]
  | l => l

def iterate_op (op1 op2 : ShiftOp → Instruction) (l : List Int32) (k : Code) : Code :=
  match l with
  | [] => op1 (SOimm 0) :: k
  | x :: xs => op1 (SOimm x) :: (xs.map fun i => op2 (SOimm i)) ++ k

def loadimm_word (r : Ireg) (n : Int32) (k : Code) : Code :=
  let hi := I32.shru n 16
  if hi = 0 then Pmovw r n :: k
  else Pmovw r (I32.zero_ext 16 n) :: Pmovt r hi :: k

def loadimm (cfg : Config) (r : Ireg) (n : Int32) (k : Code) : Code :=
  let d1 := decompose_int cfg n
  let d2 := decompose_int cfg (I32.not n)
  if d1.length ≤ 1 then Pmov r (SOimm n) :: k
  else if d2.length ≤ 1 then Pmvn r (SOimm (I32.not n)) :: k
  else if cfg.thumb2_support then loadimm_word r n k
  else if d1.length ≤ d2.length then iterate_op (Pmov r) (Porr r r) d1 k
  else iterate_op (Pmvn r) (Pbic r r) d2 k

def addimm (cfg : Config) (r1 r2 : Ireg) (n : Int32) (k : Code) : Code :=
  if I32.ltu (I32.repr (-256)) n then Psub r1 r2 (SOimm (I32.neg n)) :: k
  else
    let d1 := decompose_int cfg n
    let d2 := decompose_int cfg (I32.neg n)
    if d1.length ≤ d2.length then iterate_op (Padd r1 r2) (Padd r1 r1) d1 k
    else iterate_op (Psub r1 r2) (Psub r1 r1) d2 k

def rsubimm (cfg : Config) (r1 r2 : Ireg) (n : Int32) (k : Code) :=
  iterate_op (Prsb r1 r2) (Padd r1 r1) (decompose_int cfg n) k

def andimm (cfg : Config) (r1 r2 : Ireg) (n : Int32) (k : Code) :=
  if is_immed_arith cfg n then Pand r1 r2 (SOimm n) :: k
  else iterate_op (Pbic r1 r2) (Pbic r1 r1) (decompose_int cfg (I32.not n)) k

def orimm (cfg : Config) (r1 r2 : Ireg) (n : Int32) (k : Code) :=
  iterate_op (Porr r1 r2) (Porr r1 r1) (decompose_int cfg n) k

def xorimm (cfg : Config) (r1 r2 : Ireg) (n : Int32) (k : Code) :=
  iterate_op (Peor r1 r2) (Peor r1 r1) (decompose_int cfg n) k

end LCC.ARM.Asmgen
