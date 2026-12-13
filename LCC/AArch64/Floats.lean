/-
  Instantiate the arithmetic of lib/Floats.v with the AArch64 NaN policy.
  Finite rounding and payload normalization come from LCC's Flocq port.
-/
import LCC.AArch64.Archi
import LCC.Common.Values

namespace LCC.AArch64


namespace FP64

def sqrt := Target.fp64.sqrt Archi.arch
def add := Target.fp64.add Archi.arch
def sub := Target.fp64.sub Archi.arch
def mul := Target.fp64.mul Archi.arch
def div := Target.fp64.div Archi.arch
def fma := Target.fp64.fma Archi.arch

def lift (f : Float → Float → Float) : Val → Val → Val
  | .Vfloat x, .Vfloat y => .Vfloat (f x y)
  | _, _ => .Vundef

end FP64

namespace FP32

def sqrt := Target.fp32.sqrt Archi.arch
def add := Target.fp32.add Archi.arch
def sub := Target.fp32.sub Archi.arch
def mul := Target.fp32.mul Archi.arch
def div := Target.fp32.div Archi.arch
def fma := Target.fp32.fma Archi.arch

def lift (f : Float32' → Float32' → Float32') : Val → Val → Val
  | .Vsingle x, .Vsingle y => .Vsingle (f x y)
  | _, _ => .Vundef

end FP32

def singleoffloat : Val → Val
  | .Vfloat x => .Vsingle (Archi.arch.to_single x)
  | _ => .Vundef

def floatofsingle : Val → Val
  | .Vsingle x => .Vfloat (Archi.arch.of_single x)
  | _ => .Vundef

end LCC.AArch64
