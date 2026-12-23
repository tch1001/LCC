/-
  Source semantics of whole units with objects in memory: declarations at
  file scope, the objects with static storage, their initialization, and
  the exit value. A parameter `τ` numbers the structures and unions in the
  order of their definitions.

  Every object and function gets one block, in the order of the
  definitions, then every string literal. This is the layout of the typed
  semantics, which is one choice among many.
-/
import LCC.Cparser.ElabObjectRun
import LCC.Cparser.ObjectProgram

namespace LCC.Cparser.ElabProof.Objects

open CSemantics.Objects (Out reserve protect bytes)

/-! ## Declarations at file scope -/

/-- A definition of the unit. The scope is that of the initializer. -/
inductive Object where
  | function (d : Function)
  | variable (s : Symbol) (t : Ty) (const : Bool) (init : init_expression) (ρ : Scope)

def Object.symbol : Object → Symbol
  | .function d => .file d.name
  | .variable s _ _ _ _ => s

/-- What the text of a unit has defined so far. -/
structure Table where
  scope : Scope := {}
  defs : List Ctypes.composite_definition := []
  objects : List Object := []

/-- A repeated declaration of an object or function must have the same
    type. A repeated name of another kind is an error. -/
def Table.declare (T : Table) (x : String) (a : Meaning) : Option Table := do
  match T.scope.find x, a with
  | none, _ => return { T with scope := T.scope.enter x a }
  | some (.object t _), .object u _ => if t = u then return T else none
  | _, _ => none

def Table.define (T : Table) (o : Object) : Table := { T with objects := T.objects ++ [o] }

/-- The fields of a structure. Bit-fields, unnamed fields and definitions
    inside are not supported. -/
def fieldNames (ρ : Scope) (t : Ty) (c : Bool) :
    List (Option name × Option expression) → Option Ctypes.members
  | [] => some []
  | (some (.Name x d [] _), none) :: ns => do
      let (t, _) ← declared ρ none t c d
      return .Member_plain (field x) t :: (← fieldNames ρ t c ns)
  | _ => none

def fieldGroup (ρ : Scope) : field_group → Option Ctypes.members
  | .Field_group ss ns _ => do
      let s ← specifier ss
      guard (s.storage = .plain)
      let (t, c) ← s.type ρ
      fieldNames ρ t c ns
  | _ => none

/-- The constants of an enumeration, counted from `n`. -/
def enumerators (T : Table) (n : Int) :
    List ((String × Option expression) × loc) → Option Table
  | [] => some T
  | ((x, e), _) :: is => do
      let n ← match e with
        | none => some n
        | some e => integer (← constant T.scope e)
      enumerators (← T.declare x (.constant n)) (n + 1) is

/-- A specifier that defines a tag is replaced by one that names it. The
    name of an untagged structure is a number, which no identifier is. -/
def Table.tagged (τ : Nat → Ident) (T : Table) : spec_elem → Option (Table × spec_elem)
  | .SpecType (.Tstruct_union su x (some gs) []) => do
      let n := T.defs.length
      let x := x.getD (toString n)
      guard ((T.scope.tags.lookup x).isNone = true)
      let kind := match su with
        | .STRUCT => Ctypes.struct_or_union.Struct
        | .UNION => .Union
      let ρ := { T.scope with tags := (x, .composite kind (τ n)) :: T.scope.tags }
      let ms ← gs.mapM (fieldGroup ρ)
      return ({ T with scope := ρ, defs := T.defs ++ [.Composite (τ n) kind ms.flatten Ctypes.noattr] },
        .SpecType (.Tstruct_union su (some x) none []))
  | .SpecType (.Tenum x (some is) []) => do
      let T ← enumerators T 0 is
      match x with
      | none => return (T, .SpecType .Tint)
      | some x =>
          guard ((T.scope.tags.lookup x).isNone = true)
          return ({ T with scope := { T.scope with tags := (x, .enumeration) :: T.scope.tags } },
            .SpecType .Tint)
  | s => some (T, s)

def Table.specifiers (τ : Nat → Ident) (T : Table) :
    List spec_elem → Option (Table × List spec_elem)
  | [] => some (T, [])
  | s :: ss => do
      let (T, s) ← T.tagged τ s
      let (T, ss) ← T.specifiers τ ss
      return (T, s :: ss)

/-- One declared name. An object is defined unless it is extern. An
    initializer is evaluated in the scope of the new name. -/
def Table.name (s : Specifier) (T : Table) : init_name → Option Table
  | .Init_name (.Name x d [] _) i => do
      let (t, c) ← s.type T.scope
      let (t, c) ← declared T.scope (measure i) t c d
      let bare : Bool := match i with | .NO_INIT => true | _ => false
      if s.storage = .typedef then
        guard bare
        T.declare x (.alias t c)
      else
        let T ← T.declare x (.object t (.symbol (.file x)))
        if isFunction t || s.storage = .extern then
          guard bare
          return T
        else return T.define (.variable (.file x) t c i T.scope)
  | _ => none

/-- The parameters of the function that a declarator declares. -/
def definedParams : decl_type → Option (List parameter)
  | .PROTO .JUSTBASE (ps, false) => some ps
  | .PROTO d _ | .PTR _ d | .ARRAY d _ _ _ => definedParams d
  | _ => none

def enterParams (ρ : Scope) : List (Option String × Ty) → Option Scope
  | [] => some ρ
  | (some x, t) :: ps => enterParams ((ρ.enter x (.object t (.slot ρ.next))).past 1) ps
  | _ => none

/-- A static local object, as an object of the unit. -/
def staticObject (f : String) (l : Local) : Object :=
  .variable (.block f l.index) l.type l.const l.init l.scope

/-- The static objects of a function are defined before it. -/
def Table.item (τ : Nat → Ident) (T : Table) : definition → Option Table
  | .DECDEF (ss, ns) _ => do
      let (T, ss) ← T.specifiers τ ss
      ns.foldlM (Table.name (← specifier ss)) T
  | .FUNDEF ss (.Name f d [] _) [] body _ => do
      let s ← specifier ss
      guard (s.storage = .plain ∨ s.storage = .static)
      let (t, c) ← s.type T.scope
      let (.Tfunction ts r cc, _) ← declared T.scope none t c d | none
      let T ← T.declare f (.object (.Tfunction ts r cc) (.symbol (.file f)))
      let ps ← parameters T.scope (← definedParams d)
      let ρ ← enterParams { T.scope with owner := f, next := 0 } ps
      let ls ← nested ρ body
      let T := (ls.filter (·.static)).foldl (fun T l => T.define (staticObject f l)) T
      return T.define (.function ⟨f, r, ts, ρ, body⟩)
  | _ => none

/-! ## String literals -/

mutual
/-- The string literals of an expression that become objects. The operand
    of sizeof is not evaluated. -/
def literals : expression → List C.constant
  | .CONSTANT (.CONST_STRING .EncNone cs) => [text cs]
  | .UNARY _ a | .CAST _ (.SINGLE_INIT a) | .MEMBEROF a _ | .MEMBEROFPTR a _ => literals a
  | .BINARY _ a b | .INDEX a b => literals a ++ literals b
  | .QUESTION c a b => literals c ++ literals a ++ literals b
  | .CALL f as => literals f ++ literalsList as
  | _ => []
termination_by e => sizeOf e
decreasing_by all_goals (simp_wf <;> omega)

def literalsList : List expression → List C.constant
  | [] => []
  | e :: es => literals e ++ literalsList es
termination_by es => sizeOf es
decreasing_by all_goals (simp_wf <;> omega)
end

def Source.literals : Source → List C.constant
  | .expr e => Objects.literals e
  | _ => []

/-- A string that initializes an array of characters is no object. -/
def initLiterals (ce : Ctypes.composite_env) (fill : Bool) (t : Ty) (i : init_expression) :
    List C.constant :=
  match i with
  | .NO_INIT => []
  | i => ((plan ce fill t POfs.zero i).getD []).flatMap (·.source.literals)

def localLiterals (ce : Ctypes.composite_env) (ls : List Local) : List C.constant :=
  (ls.filter (!·.static)).flatMap fun l => initLiterals ce true l.type l.init

def optLiterals (e : Option expression) : List C.constant := (e.map literals).getD []

mutual
def stmtLiterals (ce : Ctypes.composite_env) (ρ : Scope) : statement → List C.constant
  | .COMPUTATION e _ | .RETURN (some e) _ => literals e
  | .LABEL _ s _ | .CASE _ s _ | .DEFAULT s _ => stmtLiterals ce ρ s
  | .If e a none _ => literals e ++ stmtLiterals ce ρ a
  | .If e a (some b) _ =>
      literals e ++ stmtLiterals ce ρ a ++ stmtLiterals ce (ρ.past (Scalars.size a)) b
  | .WHILE e b _ | .DOWHILE e b _ | .SWITCH e b _ => literals e ++ stmtLiterals ce ρ b
  | .FOR (some (.FC_DECL d)) a j b _ =>
      match introduce ρ d with
      | some (σ, ls) =>
          localLiterals ce ls ++ optLiterals a ++ optLiterals j ++ stmtLiterals ce σ b
      | none => []
  | .FOR (some (.FC_EXP i)) a j b _ =>
      literals i ++ optLiterals a ++ optLiterals j ++ stmtLiterals ce ρ b
  | .FOR none a j b _ => optLiterals a ++ optLiterals j ++ stmtLiterals ce ρ b
  | .BLOCK ss _ => listLiterals ce ρ ss
  | _ => []
termination_by s => sizeOf s
decreasing_by all_goals (simp_wf <;> omega)

def listLiterals (ce : Ctypes.composite_env) (ρ : Scope) : List statement → List C.constant
  | [] => []
  | .DEFINITION d :: ss =>
      match introduce ρ d with
      | some (σ, ls) => localLiterals ce ls ++ listLiterals ce σ ss
      | none => []
  | s :: ss => stmtLiterals ce ρ s ++ listLiterals ce (ρ.past (Scalars.size s)) ss
termination_by ss => sizeOf ss
decreasing_by all_goals (simp_wf <;> omega)
end

def Object.literals (ce : Ctypes.composite_env) : Object → List C.constant
  | .function d => stmtLiterals ce d.scope d.body
  | .variable _ t _ i _ => initLiterals ce false t i

/-! ## The initial memory -/

/-- The size of a definition and its permission during the execution. -/
def Object.extent (ce : Ctypes.composite_env) : Object → Int × Permission
  | .function _ => (1, .Nonempty)
  | .variable _ t c _ _ => (Ctypes.sizeof ce t, if c then .Readable else .Writable)

/-- Run the initializers. No function can be called here. -/
def setUp (Γ : Ctx) : List Object → Mem → Option Mem
  | [], m => some m
  | .variable _ _ _ .NO_INIT _ :: os, m => setUp Γ os m
  | .variable s t _ i ρ :: os, m => do
      let b ← Γ.symbol s
      let (_, m, _) ← assignAll Γ ρ b (← plan Γ.env false t POfs.zero i) m
      setUp Γ os m
  | .function _ :: os, m => setUp Γ os m

structure Image where
  env : Ctypes.composite_env
  symbol : Symbol → Option Block
  literal : C.constant → Option Block
  code : Block → Option Function
  mem : Mem

def functionAt (bs : List (Block × Object)) (b : Block) : Option Function :=
  match bs.lookup b with
  | some (.function d) => some d
  | _ => none

def Table.image (T : Table) : Option Image := do
  let ce ← ok (Ctypes.build_composite_env T.defs)
  let os := T.objects
  guard (os.map Object.symbol).Nodup
  let cs := (os.flatMap (Object.literals ce)).eraseDups
  let ts ← cs.mapM bytes
  let ps := os.map (Object.extent ce)
  let (bs, m) ← reserve (ps.map (·.1) ++ ts.map fun t => (t.length : Int)) Mem.empty
  let gs := bs.take os.length
  let ls := bs.drop os.length
  let m ← (ls.zip ts).foldlM (fun m x => Mem.storebytes m x.1 0 x.2) m
  let symbol := fun s => ((os.map Object.symbol).zip gs).lookup s
  let literal := fun c => (cs.zip ls).lookup c
  let m ← setUp ⟨ce, symbol, literal, fun _ _ _ _ => none, []⟩ os m
  let m ← protect (gs.zip ps ++ ls.zip (ts.map fun t => ((t.length : Int), .Readable))) m
  return ⟨ce, symbol, literal, functionAt (gs.zip os), m⟩

/-! ## Units -/

def functions (os : List Object) : List Function := os.filterMap fun
  | .function d => some d
  | _ => none

def table (τ : Nat → Ident) (src : List definition) : Option Table := src.foldlM (Table.item τ) {}

/-- The exit value of a unit. The unique main is entered without arguments
    and returns an int. -/
def evalProgram (τ : Nat → Ident) (n : Nat) (src : List definition) : Option Int32 := do
  let T ← table τ src
  let I ← T.image
  let [d] := (functions T.objects).filter (·.name == "main") | none
  let (.Vint r, _) ← runFunction I.env I.symbol I.literal
    (call I.env I.symbol I.literal I.code n) n d [] I.mem | none
  return r

end LCC.Cparser.ElabProof.Objects
