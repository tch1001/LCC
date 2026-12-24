/- Events and traces (common/Events.v) with 32-bit offsets. -/
import LCC.ARM.Op
import LCC.Lib.Floats

namespace LCC.ARM

/-- `Events.eventval` -/
inductive Eventval : Type where
  | EVint (i : Int32)
  | EVlong (i : Int64)
  | EVfloat (f : Float)
  | EVsingle (f : Float32')
  | EVptr_global (id : Ident) (ofs : Ptrofs)
  deriving DecidableEq, Repr

/-- `Events.event`. -/
inductive Event : Type where
  | Event_syscall (name : String) (args : List Eventval) (result : Eventval)
  | Event_vload (chunk : MemoryChunk) (id : Ident) (ofs : Ptrofs) (result : Eventval)
  | Event_vstore (chunk : MemoryChunk) (id : Ident) (ofs : Ptrofs) (value : Eventval)
  | Event_annot (text : String) (args : List Eventval)
  deriving DecidableEq, Repr

/-- `Events.trace`. -/
abbrev Trace := List Event

end LCC.ARM
