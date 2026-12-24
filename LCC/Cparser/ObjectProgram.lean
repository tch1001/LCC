/-
  Whole units over objects in memory. The objects with static storage get
  one block each, in the order of their definitions, then the string
  literals. They start as zero and are then set by their initializers,
  which are evaluated as assignments. The layout is one choice among many.
-/
import LCC.Cparser.ObjectRun

namespace LCC.Cparser.CSemantics.Objects

/-! ## String literals -/

mutual
def literals : C.exp → List C.constant
  | .mk (.EConst (.CStr s)) _ => [.CStr s]
  | .mk (.EUnop _ e) _ | .mk (.ECast _ e) _ => literals e
  | .mk (.EBinop _ a b _) _ => literals a ++ literals b
  | .mk (.EConditional a b c) _ => literals a ++ literals b ++ literals c
  | .mk (.ECall f as) _ => literals f ++ literalsList as
  | .mk (.ECompound _ i) _ => initLiterals i
  | _ => []

def literalsList : List C.exp → List C.constant
  | [] => []
  | e :: es => literals e ++ literalsList es

def initLiterals : C.init → List C.constant
  | .Init_single e => literals e
  | .Init_array is => initLiteralsList is
  | .Init_struct _ fs => fieldLiterals fs
  | .Init_union _ _ i => initLiterals i

def initLiteralsList : List C.init → List C.constant
  | [] => []
  | i :: is => initLiterals i ++ initLiteralsList is

def fieldLiterals : List (C.field × C.init) → List C.constant
  | [] => []
  | (_, i) :: fs => initLiterals i ++ fieldLiterals fs
end

mutual
def stmtLiterals : C.stmt → List C.constant
  | .mk (.Sdo e) _ | .mk (.Sreturn (some e)) _ => literals e
  | .mk (.Sdecl (.mk _ _ _ (some i))) _ => initLiterals i
  | .mk (.Sseq a b) _ => stmtLiterals a ++ stmtLiterals b
  | .mk (.Sif e a b) _ => literals e ++ stmtLiterals a ++ stmtLiterals b
  | .mk (.Swhile e b) _ | .mk (.Sdowhile b e) _ | .mk (.Sswitch e b) _ =>
      literals e ++ stmtLiterals b
  | .mk (.Sfor i a j b) _ => stmtLiterals i ++ literals a ++ stmtLiterals j ++ stmtLiterals b
  | .mk (.Slabeled _ s) _ => stmtLiterals s
  | .mk (.Sblock ss) _ => stmtLiteralsList ss
  | _ => []

def stmtLiteralsList : List C.stmt → List C.constant
  | [] => []
  | s :: ss => stmtLiterals s ++ stmtLiteralsList ss
end

/-! ## Objects with static storage -/

/-- A definition of the unit, or a function that it calls and does not define
    (see ObjectLink). -/
inductive Object where
  | function (f : C.fundef)
  | variable (id : C.ident) (t : C.typ) (i : Option C.init)
  | external (id : C.ident) (t : C.typ)

def Object.stamp : Object → Nat
  | .function f => f.fd_name.stamp
  | .variable id _ _ | .external id _ => id.stamp

/-- The definitions of a unit, with the tentative ones. Declarations without a
    definition get no object. -/
def definitions : C.program → Option (List Object)
  | [] => some []
  | ⟨.Gfundef f, _⟩ :: gs => do return .function f :: (← definitions gs)
  | ⟨.Gdecl (.mk _ _ (.TFun ..) none), _⟩ :: gs | ⟨.Gdecl (.mk .Storage_extern _ _ none), _⟩ :: gs =>
      definitions gs
  | ⟨.Gdecl (.mk sto id t i), _⟩ :: gs => do
      guard (sto == .Storage_default || sto == .Storage_static)
      return .variable id t i :: (← definitions gs)
  | ⟨.Gtypedef .., _⟩ :: gs | ⟨.Gcompositedecl .., _⟩ :: gs | ⟨.Gcompositedef .., _⟩ :: gs
  | ⟨.Genumdef .., _⟩ :: gs => definitions gs
  | _ => none

/-- A definition that is not tentative. -/
def Object.strong : Object → Bool
  | .variable _ _ none => false
  | _ => true

/-- A tentative definition is one only without another in the unit. C2C keeps
    the last one. -/
def unite (strong : List Nat) : List Object → List Object
  | [] => []
  | o :: os =>
      if !o.strong && (strong.contains o.stamp || (os.map Object.stamp).contains o.stamp) then unite strong os
      else o :: unite strong os

def objects (p : C.program) : Option (List Object) := do
  let os ← definitions p
  return unite ((os.filter Object.strong).map Object.stamp) os

theorem mem_unite {strong : List Nat} {o : Object} : ∀ {os : List Object}, o ∈ unite strong os → o ∈ os
  | [], h => h
  | x :: os, h => by
      unfold unite at h
      split at h
      · exact .tail _ (mem_unite h)
      · rcases List.mem_cons.mp h with rfl | h
        · exact .head _
        · exact .tail _ (mem_unite h)

def objectLiterals : Object → List C.constant
  | .function f => stmtLiterals f.fd_body
  | .variable _ _ i => (i.map initLiterals).getD []
  | .external .. => []

/-- The permissions of a definition after the initialization, as in
    `Genv.init_mem`, and its size. -/
def Object.extent (N : Names) : Object → Option (Int × Permission)
  | .function _ | .external .. => some (1, .Nonempty)
  | .variable _ t _ => do return (N.size (← N.type t), if N.const t then .Readable else .Writable)

/-- One zeroed block for each size. -/
def reserve : List Int → Mem → Option (List Block × Mem)
  | [], m => some ([], m)
  | n :: ns, m => do
      let r := Mem.alloc m 0 n
      let m ← Mem.storebytes r.1 r.2 0 (List.replicate n.toNat (.Byte 0))
      let (bs, m) ← reserve ns m
      return (r.2 :: bs, m)

def bytes : C.constant → Option (List Memval)
  | .CStr s => some ((s.toList.map fun c => .Byte (BitVec.ofNat 8 c.toNat)) ++ [.Byte 0])
  | _ => none

/-- Run the initializers. No function can be called here. -/
def setUp (N : Names) (Λ : Layout) : List Object → Mem → Option Mem
  | [], m => some m
  | .variable id t (some i) :: os, m => do
      let es ← steps N false (.mk (.EVar id) t) i
      let (_, m, _) ← perform ⟨N, Λ, fun _ _ _ _ => none, []⟩ es m
      setUp N Λ os m
  | _ :: os, m => setUp N Λ os m

/-- Give up the rights that a program does not have. -/
def protect : List (Block × (Int × Permission)) → Mem → Option Mem
  | [], m => some m
  | (b, (n, p)) :: bs, m => do protect bs (← Mem.drop_perm m b 0 n p)

/-- Where everything is, and the memory in which main starts. -/
structure Image where
  names : Names
  layout : Layout
  code : Block → Option C.fundef
  mem : Mem

def functionAt (bs : List (Block × Object)) (b : Block) : Option C.fundef :=
  match bs.lookup b with
  | some (.function f) => some f
  | _ => none

/-- The literals of a unit in a fixed order, which does not depend on the order
    in the text. -/
def distinct (cs : List C.constant) : List C.constant :=
  cs.eraseDups.mergeSort fun a b => (compare a b).isLE

/-- Blocks for the definitions and the string literals, and the memory
    after all initializers. -/
def place (N : Names) (os : List Object) : Option (List Block × Layout × Mem) := do
  guard (os.map Object.stamp).Nodup
  let cs := distinct (os.flatMap objectLiterals)
  let ts ← cs.mapM bytes
  let ps ← os.mapM (Object.extent N)
  let (bs, m) ← reserve (ps.map (·.1) ++ ts.map fun t => (t.length : Int)) Mem.empty
  let gs := bs.take os.length
  let ls := bs.drop os.length
  let m ← (ls.zip ts).foldlM (fun m x => Mem.storebytes m x.1 0 x.2) m
  let Λ : Layout := ⟨fun i => ((os.map Object.stamp).zip gs).lookup i, fun c => (cs.zip ls).lookup c⟩
  let m ← setUp N Λ os m
  let m ← protect (gs.zip ps ++ ls.zip (ts.map fun t => ((t.length : Int), .Readable))) m
  return (gs, Λ, m)

def image (p : C.program) (N : Names := {}) : Option Image := do
  let N ← names p N
  let os ← objects p
  let (gs, Λ, m) ← place N os
  return ⟨N, Λ, functionAt (gs.zip os), m⟩

def functions (p : C.program) : List C.fundef := p.filterMap fun g => match g.gdesc with
  | .Gfundef f => some f
  | _ => none

/-- The definitions of main. -/
def mains (p : C.program) : List C.fundef := (functions p).filter (·.fd_name.name == "main")

/-- The unique main is entered without arguments and returns an int. -/
def runMain (n : Nat) (I : Image) (f : C.fundef) : Option Int32 := do
  let (.Vint r, _) ← runFun I.names I.layout (call I.names I.layout I.code n) n f [] I.mem | none
  return r

def runProgram (n : Nat) (p : C.program) (N : Names := {}) : Option Int32 := do
  let I ← image p N
  let [f] := mains p | none
  runMain n I f

/-- The unit returns `r` with some budget. -/
def Returns (p : C.program) (r : Int32) (N : Names := {}) : Prop := ∃ n, runProgram n p N = some r

end LCC.Cparser.CSemantics.Objects
