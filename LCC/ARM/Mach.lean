/- CompCert backend/Mach.v syntax instantiated for ARM. This layer also
   specializes global relocations and builtin offsets to 32 bits. -/
import LCC.ARM.Stacklayout

namespace LCC.ARM

inductive InitData : Type where
  | Init_int8 : Int32 → InitData
  | Init_int16 : Int32 → InitData
  | Init_int32 : Int32 → InitData
  | Init_int64 : Int64 → InitData
  | Init_float32 : Float32' → InitData
  | Init_float64 : Float → InitData
  | Init_space : Int → InitData
  | Init_addrof : Ident → Ptrofs → InitData  -- address of symbol + offset
  deriving DecidableEq, Repr

/-- `AST.init_data_size`. -/
def init_data_size : InitData → Int
  | .Init_int8 _ => 1
  | .Init_int16 _ => 2
  | .Init_int32 _ => 4
  | .Init_int64 _ => 8
  | .Init_float32 _ => 4
  | .Init_float64 _ => 8
  | .Init_addrof _ _ => 4
  | .Init_space n => max n 0

structure Globvar (V : Type u) : Type u where
  mkglobvar ::
  /-- language-dependent info, e.g. a type -/
  gvar_info : V
  /-- initialization data -/
  gvar_init : List InitData
  /-- read-only variable? (const) -/
  gvar_readonly : Bool
  /-- volatile variable? -/
  gvar_volatile : Bool
  deriving Repr

/-- `AST.globdef`: a global definition is either a global function or a
    global variable. -/
inductive Globdef (F : Type u) (V : Type u) : Type u where
  | Gfun (f : F)
  | Gvar (v : Globvar V)
  deriving Repr

/-- `AST.program`: whole programs consist of global definitions, public
    names, and the name of the `main` entry point. -/
structure Program (F : Type u) (V : Type u) : Type u where
  mkprogram ::
  prog_defs : List (Ident × Globdef F V)
  prog_public : List Ident
  prog_main : Ident
  deriving Repr

def map_builtin_arg {A B : Type u} (f : A → B) :
    BuiltinArg A → BuiltinArg B
  | .BA x => .BA (f x)
  | .BA_int n => .BA_int n
  | .BA_long n => .BA_long n
  | .BA_float n => .BA_float n
  | .BA_single n => .BA_single n
  | .BA_loadstack chunk ofs => .BA_loadstack chunk ofs
  | .BA_addrstack ofs => .BA_addrstack ofs
  | .BA_loadglobal chunk id ofs => .BA_loadglobal chunk id ofs
  | .BA_addrglobal id ofs => .BA_addrglobal id ofs
  | .BA_splitlong hi lo =>
      .BA_splitlong (map_builtin_arg f hi) (map_builtin_arg f lo)
  | .BA_addptr a1 a2 =>
      .BA_addptr (map_builtin_arg f a1) (map_builtin_arg f a2)

namespace Mach

inductive Instruction where
  | Mgetstack : Ptrofs → Typ → Mreg → Instruction
  | Msetstack : Mreg → Ptrofs → Typ → Instruction
  | Mgetparam : Ptrofs → Typ → Mreg → Instruction
  | Mop : Operation → List Mreg → Mreg → Instruction
  | Mload : MemoryChunk → Addressing → List Mreg → Mreg → Instruction
  | Mstore : MemoryChunk → Addressing → List Mreg → Mreg → Instruction
  | Mcall : Signature → Sum Mreg Ident → Instruction
  | Mtailcall : Signature → Sum Mreg Ident → Instruction
  | Mbuiltin : ExternalFunction → List (BuiltinArg Mreg) → BuiltinRes Mreg → Instruction
  | Mlabel : Pos → Instruction
  | Mgoto : Pos → Instruction
  | Mcond : Condition → List Mreg → Pos → Instruction
  | Mjumptable : Mreg → List Pos → Instruction
  | Mreturn
  deriving Repr, DecidableEq

abbrev Code := List Instruction

structure Function where
  fn_sig : Signature
  fn_code : Code
  fn_stacksize : Int
  fn_link_ofs : Ptrofs
  fn_retaddr_ofs : Ptrofs
  deriving Repr, DecidableEq

abbrev Fundef := LCC.Fundef Function
abbrev Program := ARM.Program Fundef Unit

def funsig : Fundef → Signature
  | .Internal f => f.fn_sig
  | .External ef => ef_sig ef

end Mach
end LCC.ARM
