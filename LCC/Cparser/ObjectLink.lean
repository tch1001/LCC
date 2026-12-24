/-
  Units that call functions which they do not define. What such a call does
  is a parameter of the semantics, a `Model`. A model may read and write the
  memory, and it reports events for what the outside sees. The result of a
  unit is the value of main and the trace of its events.
-/
import LCC.Cparser.ObjectProgram

namespace LCC.Cparser.CSemantics.Objects

/-! ## Calls -/

/-- What external functions do, by name and signature. No value means
    undefined behaviour. -/
abbrev Model := String → Signature → List Val → Mem → Option (Out Val)

/-- No external function has a meaning. -/
def Model.none : Model := fun _ _ _ _ => .none

inductive Callee where
  | defined (f : C.fundef)
  | external (name : String) (t : C.typ)

/-- `call` for units with external functions. The type at the call is again
    the one of the declaration. -/
def callWith (X : Model) (N : Names) (Λ : Layout) (code : Block → Option Callee) : Nat → Oracle
  | 0, _, _, _, _ => .none
  | n+1, b, t, vs, m => do
      match ← code b with
      | .defined f =>
          guard (funType N f == some t)
          runFun N Λ (callWith X N Λ code n) n f vs m
      | .external name u =>
          guard (N.type u == some t)
          let .Tfunction ts r cc := t | .none
          X name (Ctypes.signature_of_type ts r cc) vs m

/-- Without external functions this is `call`. -/
theorem callWith_defined (X : Model) (N : Names) (Λ : Layout) (code : Block → Option C.fundef) :
    ∀ n, callWith X N Λ (fun b => (code b).map .defined) n = call N Λ code n
  | 0 => rfl
  | n+1 => by
      funext b t vs m
      simp only [callWith, call, callWith_defined X N Λ code n]
      cases code b <;> rfl

/-! ## The functions that a unit needs -/

mutual
/-- The objects and functions in an expression, with their types there. -/
def mentions : C.exp → List (C.ident × C.typ)
  | .mk (.EVar id) t => [(id, t)]
  | .mk (.EUnop _ e) _ | .mk (.ECast _ e) _ => mentions e
  | .mk (.EBinop _ a b _) _ => mentions a ++ mentions b
  | .mk (.EConditional a b c) _ => mentions a ++ mentions b ++ mentions c
  | .mk (.ECall f as) _ => mentions f ++ mentionsList as
  | .mk (.ECompound _ i) _ => initMentions i
  | _ => []

def mentionsList : List C.exp → List (C.ident × C.typ)
  | [] => []
  | e :: es => mentions e ++ mentionsList es

def initMentions : C.init → List (C.ident × C.typ)
  | .Init_single e => mentions e
  | .Init_array is => initMentionsList is
  | .Init_struct _ fs => fieldMentions fs
  | .Init_union _ _ i => initMentions i

def initMentionsList : List C.init → List (C.ident × C.typ)
  | [] => []
  | i :: is => initMentions i ++ initMentionsList is

def fieldMentions : List (C.field × C.init) → List (C.ident × C.typ)
  | [] => []
  | (_, i) :: fs => initMentions i ++ fieldMentions fs
end

mutual
def stmtMentions : C.stmt → List (C.ident × C.typ)
  | .mk (.Sdo e) _ | .mk (.Sreturn (some e)) _ => mentions e
  | .mk (.Sdecl (.mk _ _ _ (some i))) _ => initMentions i
  | .mk (.Sseq a b) _ => stmtMentions a ++ stmtMentions b
  | .mk (.Sif e a b) _ => mentions e ++ stmtMentions a ++ stmtMentions b
  | .mk (.Swhile e b) _ | .mk (.Sdowhile b e) _ | .mk (.Sswitch e b) _ =>
      mentions e ++ stmtMentions b
  | .mk (.Sfor i a j b) _ => stmtMentions i ++ mentions a ++ stmtMentions j ++ stmtMentions b
  | .mk (.Slabeled _ s) _ => stmtMentions s
  | .mk (.Sblock ss) _ => stmtMentionsList ss
  | _ => []

def stmtMentionsList : List C.stmt → List (C.ident × C.typ)
  | [] => []
  | s :: ss => stmtMentions s ++ stmtMentionsList ss
end

def Object.mentions : Object → List (C.ident × C.typ)
  | .function f => stmtMentions f.fd_body
  | .variable _ _ i => (i.map initMentions).getD []
  | .external .. => []

/-- The imported functions with a stamp in `used`, except those in `seen`,
    each at its first declaration. -/
def imported (used seen : List Nat) : C.program → List Object
  | [] => []
  | ⟨.Gdecl (.mk _ id (.TFun r ps v a) none), _⟩ :: gs =>
      if used.contains id.stamp && !seen.contains id.stamp then
        .external id (.TFun r ps v a) :: imported used (id.stamp :: seen) gs
      else imported used seen gs
  | _ :: gs => imported used seen gs

/-- The functions that the compiler knows without a declaration, in a fixed
    order. -/
def builtinNames : List String :=
  ["__builtin_bswap", "__builtin_bswap16", "__builtin_bswap32", "__builtin_bswap64",
    "__builtin_clz", "__builtin_clzl", "__builtin_clzll",
    "__builtin_ctz", "__builtin_ctzl", "__builtin_ctzll",
    "__builtin_fabs", "__builtin_fabsf", "__builtin_fsqrt", "__builtin_sqrt",
    "__builtin_fmax", "__builtin_fmin", "__builtin_membar", "__builtin_expect"]

/-- Those of them that are in use, except the stamps in `seen`. -/
def builtins (used : List (C.ident × C.typ)) (seen : List Nat) : List Object :=
  builtinNames.filterMap fun x =>
    (used.find? fun (id, _) => id.name == x && !seen.contains id.stamp).map fun (id, t) =>
      .external id t

/-- The functions that the definitions `os` of `p` mention and do not
    define: first those with a declaration, then the builtin functions. The
    other declarations of a header have no object. -/
def externals (p : C.program) (os : List Object) : List Object :=
  let used := os.flatMap Object.mentions
  let xs := imported (used.map (·.1.stamp)) (os.map Object.stamp) p
  xs ++ builtins used ((os ++ xs).map Object.stamp)

/-! ## Units -/

/-- As `Image`, with the external functions. -/
structure Linked where
  names : Names
  layout : Layout
  code : Block → Option Callee
  mem : Mem

def calleeAt (bs : List (Block × Object)) (b : Block) : Option Callee :=
  match bs.lookup b with
  | some (.function f) => some (.defined f)
  | some (.external id t) => some (.external id.name t)
  | _ => none

/-- The external functions have the blocks after the definitions. -/
def link (p : C.program) (N : Names := {}) : Option Linked := do
  let N ← names p N
  let os ← objects p
  let os := os ++ externals p os
  let (gs, Λ, m) ← place N os
  return ⟨N, Λ, calleeAt (gs.zip os), m⟩

/-- The value of main and the events of its run. -/
def runLinkedMain (X : Model) (n : Nat) (I : Linked) (f : C.fundef) : Option (Int32 × Trace) := do
  let (.Vint r, _, L) ← runFun I.names I.layout (callWith X I.names I.layout I.code n) n f [] I.mem
    | none
  return (r, events L)

def runLinked (X : Model) (n : Nat) (p : C.program) (N : Names := {}) : Option (Int32 × Trace) := do
  let I ← link p N
  let [f] := mains p | none
  runLinkedMain X n I f

/-- With external functions that behave like `X`, the unit makes the events
    `t` and returns `r`. -/
def Behaves (X : Model) (p : C.program) (t : Trace) (r : Int32) (N : Names := {}) : Prop :=
  ∃ n, runLinked X n p N = some (r, t)

end LCC.Cparser.CSemantics.Objects
