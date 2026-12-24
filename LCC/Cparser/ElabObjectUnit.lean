/-
  Source semantics of whole units with objects in memory: declarations at
  file scope, the objects with static storage, their initialization, and
  the exit value.

  Every object and function gets one block, in the order of the
  definitions, then every string literal. This is the layout of the typed
  semantics, which is one choice among many.
-/
import LCC.Cparser.ElabObjectRun
import LCC.Cparser.ObjectProgram

namespace LCC.Cparser.ElabProof.Objects

open CSemantics.Objects (Out Model reserve protect bytes distinct events builtinNames)
open Scalars (machineType)

/-! ## Declarations at file scope -/

/-- A definition of the unit, or a function that it uses without a
    definition. The scope is that of the initializer. -/
inductive Object where
  | function (d : Function)
  | variable (s : Symbol) (t : Ty) (c : Quals) (init : init_expression) (ρ : Scope)
  | external (x : String) (t : Ty)

def Object.symbol : Object → Symbol
  | .function d => .file d.name
  | .variable s _ _ _ _ => s
  | .external x _ => .file x

/-- The type of a builtin function. -/
def builtinType (x : String) : Option Ty :=
  let double : Ty := .Tfloat .F64 Ctypes.noattr
  let single : Ty := .Tfloat .F32 Ctypes.noattr
  let function (ts : List Ty) (t : Ty) : Option Ty := some (.Tfunction ts t cc_default)
  match x with
  | "__builtin_bswap" | "__builtin_bswap32" => function [machineType .IUInt] (machineType .IUInt)
  | "__builtin_bswap16" => function [machineType .IUShort] (machineType .IUShort)
  | "__builtin_bswap64" => function [machineType .IULongLong] (machineType .IULongLong)
  | "__builtin_clz" | "__builtin_ctz" => function [machineType .IUInt] int
  | "__builtin_clzl" | "__builtin_ctzl" => function [machineType .IULong] int
  | "__builtin_clzll" | "__builtin_ctzll" => function [machineType .IULongLong] int
  | "__builtin_fabs" | "__builtin_fsqrt" | "__builtin_sqrt" => function [double] double
  | "__builtin_fabsf" => function [single] single
  | "__builtin_fmax" | "__builtin_fmin" => function [double, double] double
  | "__builtin_expect" => function [machineType .ILong, machineType .ILong] (machineType .ILong)
  | "__builtin_membar" => function [] .Tvoid
  | _ => none

/-- The builtin functions are known at the start of every unit. -/
def builtinScope (temps : Bool := false) : Scope where
  temps
  names := builtinNames.filterMap fun x => do return (x, .object (← builtinType x) (.symbol (.file x)))

/-- What the text of a unit has defined so far. `defs` has the structures
    and unions, also those of blocks, `hidden` the names with internal
    linkage, and `prototypes` the declarations of functions. Those that are used
    without a definition are the `externals`, and so are the builtin
    functions in use. -/
structure Table where
  scope : Scope := builtinScope
  defs : Defs := []
  objects : List Object := []
  functions : Nat := 0
  hidden : List String := []
  prototypes : List (String × Ty) := []
  externals : List Object := []

def declaresFunction : decl_type → Bool
  | .PROTO .JUSTBASE _ | .PROTO_OLD .JUSTBASE _ => true
  | .PROTO d _ | .PROTO_OLD d _ | .PTR _ d | .ARRAY d _ _ _ => declaresFunction d
  | _ => false

/-- One declared name. An object is defined unless it is extern. An
    initializer is evaluated in the scope of the new name. The name of a
    typedef or prototype with a type outside the fragment is unknown. No
    object may be volatile, since its value is up to the environment. -/
def Table.name (s : Specifier) (T : Table) : init_name → Option Table
  | .Init_name (.Name x d as _) i => do
      let hidden := if s.storage = .static then x :: T.hidden else T.hidden
      match (do
        let (t, c) ← s.type T.scope
        let (t, c) ← T.scope.named (decide (s.storage = Storage.extern)) x t c d i
        return (← T.scope.aligned (s.aligns ++ (← alignings as)) t, c)) with
      | none =>
          guard (isBare i && (s.storage = .typedef || s.storage = .extern || declaresFunction d))
          return { T with scope := ← T.scope.declare x .unknown, hidden }
      | some (t, c) =>
        guard (!s.inline || isFunction t)
        if s.storage = .typedef then
          guard (isBare i)
          return { T with scope := ← T.scope.declare x (.alias t c (T.scope.values s.types)) }
        else
          guard (s.storage ∈ [.plain, .static, .extern])
          -- One name is not both an internal and an external object.
          guard (isFunction t || s.storage = .extern ||
            decide (s.storage = .static) == T.hidden.contains x || (T.scope.find x).isNone)
          let ρ ← T.scope.declare x (.object t (.symbol (.file x)))
          if isFunction t || s.storage = .extern then
            guard (isBare i)
            let prototypes := if isFunction t then T.prototypes ++ [(x, t)] else T.prototypes
            return { T with scope := ρ, hidden, prototypes }
          else
            guard (!c.volatile)
            return { T with
              scope := ρ, hidden, objects := T.objects ++ [.variable (.file x) t c i ρ] }

/-- The parameters of the function that a declarator declares. -/
def definedParams : decl_type → Option (List parameter)
  | .PROTO .JUSTBASE (ps, false) => some ps
  | .PROTO d _ | .PTR _ d | .ARRAY d _ _ _ => definedParams d
  | _ => none

/-! An old-style definition `f(x, y) char x; int *y; { ... }` is read as
`f(int #x, int *y) { char x = #x; { ... } }`, since the caller promotes the
arguments. The new names are no identifiers. -/

/-- The specifiers and the declarator of the parameter `x`. -/
def oldParam (x : String) : List definition → Option (List spec_elem × decl_type)
  | [] => none
  | .DECDEF (ss, ns) _ :: ds =>
      match ns.findSome? fun
          | .Init_name (.Name y d [] _) .NO_INIT => if y = x then some d else none
          | _ => none with
      | some d => some (ss, d)
      | none => oldParam x ds
  | _ => none

/-- The new parameters, and the declarations of the old ones. -/
def modernParams (ρ : Scope) (ds : List definition) (l : loc) :
    List String → Option (List parameter × List statement)
  | [] => some ([], [])
  | x :: xs => do
      let (ss, d) ← oldParam x ds
      let (t, c) ← plainType ρ true ss
      let (t, _) ← declared ρ none t c d
      let (ps, bs) ← modernParams ρ ds l xs
      match widened t with
      | none => return (.PARAM ss (some x) d [] l :: ps, bs)
      | some w =>
          let y := "#" ++ x
          return (.PARAM [.SpecType w] (some y) .JUSTBASE [] l :: ps,
            .DEFINITION (.DECDEF (ss, [.Init_name (.Name x d [] l) (.SINGLE_INIT (.VARIABLE y))]) l) ::
              bs)

/-- The declarator and body of a definition with a prototype. -/
def modern (ρ : Scope) (ds : List definition) (body : statement) (l : loc) :
    decl_type → Option (decl_type × statement)
  | .PROTO_OLD .JUSTBASE [] => do
      guard ds.isEmpty
      return (.PROTO .JUSTBASE ([.PARAM [.SpecType .Tvoid] none .JUSTBASE [] l], false), body)
  | .PROTO_OLD .JUSTBASE xs => do
      let (ps, bs) ← modernParams ρ ds l xs
      return (.PROTO .JUSTBASE (ps, false), if bs.isEmpty then body else .BLOCK (bs ++ [body]) l)
  | .PROTO d ps => do let (d, b) ← modern ρ ds body l d; return (.PROTO d ps, b)
  | .PTR cs d => do let (d, b) ← modern ρ ds body l d; return (.PTR cs d, b)
  | .ARRAY d cs s n => do let (d, b) ← modern ρ ds body l d; return (.ARRAY d cs s n, b)
  | .JUSTBASE => if ds.isEmpty then some (.JUSTBASE, body) else none
  | _ => none

/-- A function starts with a declaration of `__func__`, an array with its name
    (6.4.2.2). -/
def opened (f : String) (l : loc) : statement → statement
  | .BLOCK ss l' =>
      let i := .SINGLE_INIT (.CONSTANT (.CONST_STRING .EncNone (f.toList.map Char.toNat)))
      .BLOCK (.DEFINITION (.DECDEF ([.SpecStorage .STATIC, .SpecCV .CV_CONST, .SpecType .Tchar],
        [.Init_name (.Name "__func__" (.ARRAY .JUSTBASE [] false none) [] l) i]) l) :: ss) l'
  | s => s

def enterParams (ρ : Scope) : List (Option String × Ty) → Option Scope
  | [] => some ρ
  | (some x, t) :: ps => enterParams ((ρ.enter x (.object t (.slot ρ.next))).past 1) ps
  | _ => none

/-- What a declaration in the function `f` adds to the unit: an object for a
    static variable, or the definition of a structure. -/
def Local.object (f : String) (l : Local) : Option Object :=
  match l.life with
  | .static => some (.variable (.block f l.index) l.type l.quals l.init l.scope)
  | _ => none

def Local.definition (l : Local) : Option Ctypes.composite_definition :=
  match l.life with
  | .tag d => some d
  | _ => none

def Local.imported (l : Local) : Option (String × Ty) :=
  match l.life with
  | .imported x => some (x, l.type)
  | _ => none

/-- The parameters of a function of the type `t`, and the type of its result
    if that is a structure. -/
def hiddenParam (t : Ty) (ps : List (Option String × Ty)) : Option Ty × List (Option String × Ty) :=
  match CSemantics.Objects.Temp.result t with
  | some s => (some s, (some "#", .Tpointer s Ctypes.noattr) :: ps)
  | none => (none, ps)

/-- The static objects of a function are defined before it. An inline
    function with external linkage is called through its definition in the
    unit, which 6.7.4 allows for every call in the unit. The standard also
    asks for an external definition somewhere in the program, of which a
    unit knows nothing. CompCert C has only this definition. -/
def Table.item (T : Table) : definition → Option Table
  | .DECDEF (ss, ns) _ => do
      let (ρ, ds, ss) ← defineSpecifiers T.scope ss
      ns.foldlM (Table.name (← specifier ss)) { T with scope := ρ, defs := T.defs ++ ds }
  | .FUNDEF ss (.Name f d as _) old body l => do
      guard (as.all isHint)
      let (ρ, ds, ss) ← defineSpecifiers T.scope ss
      let s ← specifier ss
      guard (s.aligns.isEmpty && s.storage ∈ [.plain, .static, .extern])
      let hidden := if s.storage = .static then f :: T.hidden else T.hidden
      let (t, c) ← s.type ρ
      let (d, body) ← modern ρ old (opened f l body) l d
      let (.Tfunction ts r cc, _) ← declared ρ none t c d | none
      let ρ ← ρ.declare f (.object (.Tfunction ts r cc) (.symbol (.file f)))
      let (out, ps) := hiddenParam (.Tfunction ts r cc) (← parameters ρ (← definedParams d))
      guard (cc = { cc_default with cc_structret := out.isSome })
      let σ ← enterParams { ρ with owner := f, part := T.functions + 1, next := 0, out } ps
      let ls ← nested σ body
      return {
        scope := ρ
        defs := T.defs ++ ds ++ ls.filterMap Local.definition
        objects := T.objects ++ ls.filterMap (Local.object f) ++ [.function ⟨f, r, ts, σ, body⟩]
        functions := T.functions + 1
        hidden
        prototypes := T.prototypes ++ ls.filterMap Local.imported }
  | .STATIC_ASSERT e .. => do guard (asserted T.scope e); return T
  | _ => none

/-! ## Tentative definitions -/

/-- A definition that is not tentative (6.9.2). -/
def Object.strong : Object → Bool
  | .variable _ _ _ .NO_INIT _ => false
  | _ => true

/-- A tentative definition counts only if the unit has no other definition of
    the object, and no later tentative one. -/
def unite (strong : List Symbol) : List Object → List Object
  | [] => []
  | o :: os =>
      if !o.strong && (strong.contains o.symbol || (os.map Object.symbol).contains o.symbol) then unite strong os
      else o :: unite strong os

def Table.unite (T : Table) : Table :=
  { T with objects := Objects.unite ((T.objects.filter Object.strong).map Object.symbol) T.objects }

/-! ## Unused definitions

An object with internal linkage that nothing uses gets no place, and
neither does a structure that nothing mentions. No execution can tell. -/

/-- Something that the text of a definition uses. -/
inductive Use where
  | object (s : Symbol)
  | tag (i : Ident)
  deriving DecidableEq

mutual
def typeUses : Ty → List Use
  | .Tpointer t _ | .Tarray t _ _ => typeUses t
  | .Tfunction ts t _ => typesUses ts ++ typeUses t
  | .Tstruct i _ | .Tunion i _ => [.tag i]
  | _ => []

def typesUses : List Ty → List Use
  | [] => []
  | t :: ts => typeUses t ++ typesUses ts
end

def maybeUses (t : Option Ty) : List Use := (t.map typeUses).getD []

mutual
/-- The operand of sizeof is not evaluated. Only its type counts. -/
def uses (ρ : Scope) : expression → List Use
  | .VARIABLE x =>
      match ρ.find x with
      | some (.object t (.symbol s)) => .object s :: typeUses t
      | some (.object t _) => typeUses t
      | _ => []
  | .EXPR_SIZEOF a => maybeUses (typeOf ρ.env ρ a)
  | .TYPE_SIZEOF n | .ALIGNOF n => maybeUses (typeName ρ n)
  | .CAST n (.SINGLE_INIT a) => maybeUses (typeName ρ n) ++ uses ρ a
  | .CAST n (.COMPOUND_INIT is) =>
      maybeUses (typeOf ρ.env ρ (.CAST n (.COMPOUND_INIT is))) ++ itemUses ρ is
  | .UNARY _ a | .MEMBEROF a _ | .MEMBEROFPTR a _ => uses ρ a
  | .BINARY _ a b | .INDEX a b => uses ρ a ++ uses ρ b
  | .QUESTION c a b => uses ρ c ++ uses ρ a ++ uses ρ b
  | .CALL f as => uses ρ f ++ usesList ρ as
  | .GENERIC a as =>
      match _h : selection ρ.env ρ a as with
      | some e => uses ρ e
      | none => []
  | _ => []
termination_by e => sizeOf e
decreasing_by all_goals (try have := selection_size _h); (simp_wf <;> omega)

def usesList (ρ : Scope) : List expression → List Use
  | [] => []
  | e :: es => uses ρ e ++ usesList ρ es
termination_by es => sizeOf es
decreasing_by all_goals (simp_wf <;> omega)

def initUses (ρ : Scope) : init_expression → List Use
  | .NO_INIT => []
  | .SINGLE_INIT e => uses ρ e
  | .COMPOUND_INIT is => itemUses ρ is
termination_by i => sizeOf i
decreasing_by all_goals (simp_wf <;> omega)

def itemUses (ρ : Scope) : Items → List Use
  | [] => []
  | (_, i) :: is => initUses ρ i ++ itemUses ρ is
termination_by is => sizeOf is
decreasing_by all_goals (simp_wf <;> omega)
end

def localUses (ls : List Local) : List Use :=
  (automatic ls).flatMap fun l => typeUses l.type ++ initUses l.scope l.init

def optUses (ρ : Scope) (e : Option expression) : List Use := (e.map (uses ρ)).getD []

mutual
def stmtUses (ρ : Scope) : statement → List Use
  | .COMPUTATION e _ | .RETURN (some e) _ => uses ρ e
  | .LABEL _ s _ | .CASE _ s _ | .DEFAULT s _ => stmtUses ρ s
  | .If e a none _ => uses ρ e ++ stmtUses ρ a
  | .If e a (some b) _ => uses ρ e ++ stmtUses ρ a ++ stmtUses (ρ.past (extent a)) b
  | .WHILE e b _ | .DOWHILE e b _ | .SWITCH e b _ => uses ρ e ++ stmtUses ρ b
  | .FOR (some (.FC_DECL d)) a j b _ =>
      match introduce ρ d with
      | some (σ, ls) => localUses ls ++ optUses σ a ++ optUses σ j ++ stmtUses σ b
      | none => []
  | .FOR (some (.FC_EXP i)) a j b _ => uses ρ i ++ optUses ρ a ++ optUses ρ j ++ stmtUses ρ b
  | .FOR none a j b _ => optUses ρ a ++ optUses ρ j ++ stmtUses ρ b
  | .BLOCK ss _ => listUses ρ ss
  | _ => []
termination_by s => sizeOf s
decreasing_by all_goals (simp_wf <;> omega)

def listUses (ρ : Scope) : List statement → List Use
  | [] => []
  | .DEFINITION d :: ss =>
      match introduce ρ d with
      | some (σ, ls) => localUses ls ++ listUses σ ss
      | none => []
  | s :: ss => stmtUses ρ s ++ listUses (ρ.past (extent s)) ss
termination_by ss => sizeOf ss
decreasing_by all_goals (simp_wf <;> omega)
end

def Object.uses : Object → List Use
  | .function d => typeUses d.type ++ stmtUses d.scope d.body
  | .variable _ t _ i ρ => typeUses t ++ initUses ρ i
  | .external _ t => typeUses t

def definitionId : Ctypes.composite_definition → Ident
  | .Composite i _ _ _ => i

def definitionUses : Ctypes.composite_definition → List Use
  | .Composite _ _ ms _ => ms.flatMap fun m => typeUses (Ctypes.type_member m)

/-- What can be reached in `n` steps. -/
def reach (next : Use → List Use) : Nat → List Use → List Use
  | 0, us => us
  | n+1, us =>
      let more := ((us.flatMap next).eraseDups).filter (!us.contains ·)
      if more.isEmpty then us else reach next n (us ++ more)

/-- An object with external linkage is always used. -/
def Table.used (T : Table) : List Use :=
  let edges := T.objects.map (fun o => (Use.object o.symbol, o.uses)) ++
    T.defs.map fun d => (.tag (definitionId d), definitionUses d)
  let roots := T.objects.filterMap fun o => match o.symbol with
    | .file x => if T.hidden.contains x then none else some (.object o.symbol)
    | _ => none
  reach (fun u => (edges.lookup u).getD []) (edges.length + 1) roots

/-- The first declaration of each name. -/
def firsts (seen : List String) : List (String × Ty) → List (String × Ty)
  | [] => []
  | (x, t) :: ds => if seen.contains x then firsts seen ds else (x, t) :: firsts (x :: seen) ds

def Table.prune (T : Table) : Table :=
  let us := T.used
  let defined := T.objects.filterMap fun o => match o.symbol with
    | .file x => some x
    | _ => none
  { T with
    objects := T.objects.filter fun o => us.contains (.object o.symbol)
    externals := ((firsts defined T.prototypes).filterMap fun (x, t) =>
        if us.contains (.object (.file x)) then some (.external x t) else none) ++
      builtinNames.filterMap fun x =>
        if us.contains (.object (.file x)) && !defined.contains x &&
          !(T.prototypes.lookup x).isSome then (builtinType x).map (.external x) else none
    defs := T.defs.filter fun d => us.contains (.tag (definitionId d)) }

/-! ## String literals -/

mutual
/-- The string literals of an expression that become objects. The operand
    of sizeof is not evaluated. -/
def literals (ce : Ctypes.composite_env) (ρ : Scope) : expression → List C.constant
  | .CONSTANT (.CONST_STRING .EncNone cs) => [text cs]
  | .UNARY _ a | .CAST _ (.SINGLE_INIT a) | .MEMBEROF a _ | .MEMBEROFPTR a _ => literals ce ρ a
  | .CAST n (.COMPOUND_INIT is) =>
      match typeOf ce ρ (.CAST n (.COMPOUND_INIT is)) with
      | some t => initLiterals ce ρ true t (.COMPOUND_INIT is)
      | none => []
  | .BINARY _ a b | .INDEX a b => literals ce ρ a ++ literals ce ρ b
  | .QUESTION c a b => literals ce ρ c ++ literals ce ρ a ++ literals ce ρ b
  | .CALL f as => literals ce ρ f ++ literalsList ce ρ as
  | .GENERIC a as =>
      match _h : selection ce ρ a as with
      | some e => literals ce ρ e
      | none => []
  | _ => []
termination_by e => (sizeOf e, 0)
decreasing_by all_goals (try have := selection_size _h); (simp_wf <;> omega)

def literalsList (ce : Ctypes.composite_env) (ρ : Scope) : List expression → List C.constant
  | [] => []
  | e :: es => literals ce ρ e ++ literalsList ce ρ es
termination_by es => (sizeOf es, 0)
decreasing_by all_goals (simp_wf <;> omega)

/-- Those of an initializer, in the order of the parts. A string that
    initializes an array of characters is no object. -/
def initLiterals (ce : Ctypes.composite_env) (ρ : Scope) (fill : Bool) (t : Ty)
    (i : init_expression) : List C.constant :=
  match h : plan ρ ce fill t {} i with
  | some ss => stepLiterals ce ρ i ss (plan_within h)
  | none => []
termination_by (sizeOf i, ((plan ρ ce fill t {} i).getD []).length + 1)
decreasing_by simp_wf; simp [h, Prod.lex_def]

def stepLiterals (ce : Ctypes.composite_env) (ρ : Scope) (i : init_expression) (ss : List Step)
    (within : ∀ s ∈ ss, s.Within (sizeOf i)) : List C.constant :=
  match ss with
  | [] => []
  | s :: ss =>
      (match _h : s.source with
        | .expr e => literals ce ρ e
        | _ => []) ++ stepLiterals ce ρ i ss (fun s hs => within s (List.mem_cons_of_mem _ hs))
termination_by (sizeOf i, ss.length)
decreasing_by
  · have := within s List.mem_cons_self _ _h
    simp_wf; omega
  · simp_wf; omega
end

def localLiterals (ce : Ctypes.composite_env) (ls : List Local) : List C.constant :=
  (automatic ls).flatMap fun l => initLiterals ce l.scope true l.type l.init

def optLiterals (ce : Ctypes.composite_env) (ρ : Scope) (e : Option expression) : List C.constant :=
  (e.map (literals ce ρ)).getD []

mutual
def stmtLiterals (ce : Ctypes.composite_env) (ρ : Scope) : statement → List C.constant
  | .COMPUTATION e _ | .RETURN (some e) _ => literals ce ρ e
  | .LABEL _ s _ | .CASE _ s _ | .DEFAULT s _ => stmtLiterals ce ρ s
  | .If e a none _ => literals ce ρ e ++ stmtLiterals ce ρ a
  | .If e a (some b) _ =>
      literals ce ρ e ++ stmtLiterals ce ρ a ++ stmtLiterals ce (ρ.past (extent a)) b
  | .WHILE e b _ | .DOWHILE e b _ | .SWITCH e b _ => literals ce ρ e ++ stmtLiterals ce ρ b
  | .FOR (some (.FC_DECL d)) a j b _ =>
      match introduce ρ d with
      | some (σ, ls) =>
          localLiterals ce ls ++ optLiterals ce σ a ++ optLiterals ce σ j ++ stmtLiterals ce σ b
      | none => []
  | .FOR (some (.FC_EXP i)) a j b _ =>
      literals ce ρ i ++ optLiterals ce ρ a ++ optLiterals ce ρ j ++ stmtLiterals ce ρ b
  | .FOR none a j b _ => optLiterals ce ρ a ++ optLiterals ce ρ j ++ stmtLiterals ce ρ b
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
  | s :: ss => stmtLiterals ce ρ s ++ listLiterals ce (ρ.past (extent s)) ss
termination_by ss => sizeOf ss
decreasing_by all_goals (simp_wf <;> omega)
end

def Object.literals (ce : Ctypes.composite_env) : Object → List C.constant
  | .function d => stmtLiterals ce d.scope d.body
  | .variable _ t _ i ρ => initLiterals ce ρ false t i
  | .external .. => []

/-! ## The initial memory -/

/-- The size of a definition and its permission during the execution. -/
def Object.extent (ce : Ctypes.composite_env) : Object → Int × Permission
  | .function _ | .external .. => (1, .Nonempty)
  | .variable _ t c _ _ => (Ctypes.sizeof ce t, if c.const then .Readable else .Writable)

/-- Run the initializers. No function can be called here. -/
def setUp (Γ : Ctx) : List Object → Mem → Option Mem
  | [], m => some m
  | .variable _ _ _ .NO_INIT _ :: os, m => setUp Γ os m
  | .variable s t _ i ρ :: os, m => do
      let b ← Γ.symbol s
      let (_, m, _) ← assignAll Γ ρ b (← plan ρ Γ.env false t {} i) m
      setUp Γ os m
  | .function _ :: os, m | .external .. :: os, m => setUp Γ os m

structure Image where
  env : Ctypes.composite_env
  symbol : Symbol → Option Block
  literal : C.constant → Option Block
  code : Block → Option Callee
  mem : Mem

def calleeAt (bs : List (Block × Object)) (b : Block) : Option Callee :=
  match bs.lookup b with
  | some (.function d) => some (.defined d)
  | some (.external x t) => some (.external x t)
  | _ => none

/-- The objects `os` get their blocks in this order. -/
def Table.image (T : Table) (os : List Object) : Option Image := do
  let ce ← ok (Ctypes.build_composite_env T.defs)
  guard (os.map Object.symbol).Nodup
  let cs := distinct (os.flatMap (Object.literals ce))
  let ts ← cs.mapM bytes
  let ps := os.map (Object.extent ce)
  let (bs, m) ← reserve (ps.map (·.1) ++ ts.map fun t => (t.length : Int)) Mem.empty
  let gs := bs.take os.length
  let ls := bs.drop os.length
  let m ← (ls.zip ts).foldlM (fun m x => Mem.storebytes m x.1 0 x.2) m
  let symbol := fun s => ((os.map Object.symbol).zip gs).lookup s
  let literal := fun c => (cs.zip ls).lookup c
  let m ← setUp ⟨ce, symbol, literal, fun _ _ _ _ => none, [], false⟩ os m
  let m ← protect (gs.zip ps ++ ls.zip (ts.map fun t => ((t.length : Int), .Readable))) m
  return ⟨ce, symbol, literal, calleeAt (gs.zip os), m⟩

/-! ## Units -/

def functions (os : List Object) : List Function := os.filterMap fun
  | .function d => some d
  | _ => none

/-- With `temps`, functions can return structures. -/
def table (src : List definition) (temps : Bool := false) : Option Table := do
  return (← src.foldlM Table.item { scope := builtinScope temps }).unite.prune

/-- The unique main is entered without arguments. -/
def Table.start (X : Model) (n : Nat) (T : Table) (os : List Object) : Option (Out Val) := do
  let I ← T.image os
  let [d] := (Objects.functions T.objects).filter (·.name == "main") | none
  runFunction I.env I.symbol I.literal (call X I.env I.symbol I.literal I.code n) n d [] I.mem

/-- The exit value of a unit on its own. A call of an external function has
    no value. -/
def evalProgram (n : Nat) (src : List definition) (temps : Bool := false) : Option Int32 := do
  let T ← table src temps
  let (.Vint r, _) ← T.start .none n T.objects | none
  return r

/-- The exit value of a unit and its events, if external functions behave
    like `X`. They have blocks after the definitions. -/
def behave (X : Model) (n : Nat) (src : List definition) (temps : Bool := false) :
    Option (Int32 × Trace) := do
  let T ← table src temps
  let (.Vint r, _, L) ← T.start X n (T.objects ++ T.externals) | none
  return (r, events L)

end LCC.Cparser.ElabProof.Objects
