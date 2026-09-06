/-
  LCC — Lean C Compiler
  Port of backend/IRC.ml / IRC.mli (OCaml, unverified in CompCert too):
  Iterated Register Coalescing, George and Appel's graph colouring
  algorithm, as used by the register allocator.

  Modelling of OCaml mutability:
  - `node` and `move` records with mutable fields live in
    `graph.nodes : Array Node` and `graph.moves : Array Move`; a node is
    referred to by its index (`NodeId`), which is also its `ident`, and a
    move by its index (`MoveId`).  Physical equality (`==`/`!=`) on records
    becomes index equality.
  - The imperative doubly-linked lists (`DLinkNode`, `DLinkMove`) are kept
    as such: every list is a sentinel entry in the same array, and the
    `nprev`/`nnext` (`mprev`/`mnext`) fields are indices.  Index 0 is the
    `dummy` node/move.  Insertion is at the head and `pick` takes the head,
    so worklists behave as LIFO stacks exactly like the OCaml, which keeps
    the heuristics (and hence the produced allocation) as close as possible
    to CompCert's.
  - `varTable` is a `Std.HashMap var NodeId`, `adjSet` a
    `Std.HashSet (Nat × Nat)`, `start_points` an `Array Nat`.
  - Everything runs in `IRCM := StateM graph`; `coloring` returns a pure
    `var → loc` closure over the final graph.
  - `raise Exit` in the coalescing criteria becomes early `return`.
  - `Hashtbl.iter` in `initialNodePartition` (unspecified order) is
    iteration over `nodes` in creation order.
  - `CPragmas.reserved_registers` does not exist in LCC: `remove_reserved`
    is the identity.  The "spilling unspillable" `printf` warning is dropped.
  - Spill costs are `Float`s as in OCaml (`infinity` for unspillable).
-/
import LCC.Backend.XTL
import LCC.X86.Conventions1

namespace LCC
namespace IRC

open XTL

/-- `IRC.var_stats`. -/
structure var_stats : Type where
  /-- estimated cost of a spill -/
  cost : Int
  /-- number of uses and defs -/
  usedefs : Int
  deriving Repr, Inhabited

/-- `IRC.nodestate`: the possible states for nodes. -/
inductive nodestate : Type where
  | Colored
  | Initial
  | SimplifyWorklist
  | FreezeWorklist
  | SpillWorklist
  | CoalescedNodes
  | SelectStack
  deriving DecidableEq, Repr, Inhabited

/-- `IRC.movestate`: the possible states for moves. -/
inductive movestate : Type where
  | CoalescedMoves
  | ConstrainedMoves
  | FrozenMoves
  | WorklistMoves
  | ActiveMoves
  deriving DecidableEq, Repr, Inhabited

abbrev NodeId := Nat
abbrev MoveId := Nat

/-- `IRC.node`: a node of the interference graph (i.e. a variable). -/
structure Node : Type where
  /-- unique identifier (= index in `graph.nodes`) -/
  ident : Nat
  typ : Typ
  /-- the XTL variable it comes from -/
  var : var
  /-- identifier of register class -/
  regclass : Nat
  /-- number of defs and uses -/
  accesses : Int
  /-- estimated cost of spilling -/
  spillcost : _root_.Float
  /-- all nodes it interferes with -/
  adjlist : List NodeId
  /-- number of adjacent nodes -/
  degree : Int
  /-- list of moves it is involved in -/
  movelist : List MoveId
  /-- extra interferences (see the note on precolored nodes) -/
  extra_adj : List NodeId
  /-- extra preferences -/
  extra_pref : List MoveId
  /-- `some n` if coalesced with `n` -/
  alias : Option NodeId
  /-- chosen color -/
  color : Option loc
  /-- in which set of nodes it is -/
  nstate : nodestate
  nprev : NodeId
  nnext : NodeId

/-- `IRC.move`: a wish to be put in the same location. -/
structure Move : Type where
  src : NodeId
  dst : NodeId
  mstate : movestate
  mprev : MoveId
  mnext : MoveId
  deriving Repr, Inhabited

/-- `DLinkNode.make`-style empty node (also `DLinkNode.dummy`). -/
def emptyNode (state : nodestate) (self : NodeId) : Node :=
  { ident := 0, typ := .Tint, var := .V .xH .Tint, regclass := 0,
    adjlist := [], degree := 0, accesses := 0, spillcost := 0.0,
    movelist := [], extra_adj := [], extra_pref := [],
    alias := none, color := none,
    nstate := state, nprev := self, nnext := self }

instance : Inhabited Node := ⟨emptyNode .Colored 0⟩

/-- `DLinkMove.make`-style empty move (also `DLinkMove.dummy`). -/
def emptyMove (state : movestate) (self : MoveId) : Move :=
  { src := 0, dst := 0, mstate := state, mprev := self, mnext := self }

/-! Note on "precolored" nodes and how they are handled:

The register allocator can express interferences and preferences between
any two values of type `var`: either pseudoregisters, to be colored by IRC,
or fixed, "precolored" locations.

I and P between two pseudoregisters are recorded in the graph that IRC
modifies, via the `adjlist` and `movelist` fields.

I and P between a pseudoregister and a machine register are also
recorded in the IRC graph, but only in the `adjlist` and `movelist`
fields of the pseudoregister.  This is the special case described
in George and Appel's papers.

I and P between a pseudoregister and a stack slot
are omitted from the IRC graph, as they contribute nothing to the
simplification and coalescing process.  We record them in the
`extra_adj` and `extra_pref` fields, where they can be honored
after IRC elimination, when assigning a stack slot to a spilled variable. -/

/-- `IRC.graph`: the global state of the algorithm. -/
structure graph : Type where
  /- Machine registers available for allocation -/
  preferred_registers : Array (Array mreg)
  remaining_registers : Array (Array mreg)
  num_available_registers : Array Int
  start_points : Array Nat
  allocatable_registers : List mreg
  /- Costs for pseudo-registers -/
  stats_of_reg : reg → var_stats
  /- Mapping from XTL variables to nodes -/
  varTable : Std.HashMap var NodeId
  /- The adjacency set -/
  adjSet : Std.HashSet (Nat × Nat)
  /- Node and move storage (see header) -/
  nodes : Array Node
  moves : Array Move
  /- Low-degree, non-move-related nodes -/
  simplifyWorklist : NodeId
  /- Low-degree, move-related nodes -/
  freezeWorklist : NodeId
  /- High-degree nodes -/
  spillWorklist : NodeId
  /- Nodes that have been coalesced -/
  coalescedNodes : NodeId
  /- Moves that have been coalesced -/
  coalescedMoves : MoveId
  /- Moves whose source and destination interfere -/
  constrainedMoves : MoveId
  /- Moves that will no longer be considered for coalescing -/
  frozenMoves : MoveId
  /- Moves enabled for possible coalescing -/
  worklistMoves : MoveId
  /- Moves not yet ready for coalescing -/
  activeMoves : MoveId

abbrev IRCM := StateM graph

/-- `DLinkNode.dummy` / `DLinkMove.dummy` live at index 0. -/
def dummyNode : NodeId := 0
def dummyMove : MoveId := 0

/-! ## Elementary accessors -/

def getNode (i : NodeId) : IRCM Node := do
  return (← get).nodes.getD i default

def modifyNode (i : NodeId) (f : Node → Node) : IRCM Unit :=
  modify fun g =>
    if h : i < g.nodes.size then { g with nodes := g.nodes.set i (f g.nodes[i]) } else g

def getMove (i : MoveId) : IRCM Move := do
  return (← get).moves.getD i default

def modifyMove (i : MoveId) (f : Move → Move) : IRCM Unit :=
  modify fun g =>
    if h : i < g.moves.size then { g with moves := g.moves.set i (f g.moves[i]) } else g

def numAvail (regclass : Nat) : IRCM Int := do
  return (← get).num_available_registers.getD regclass 0

/-! ## Doubly-linked lists of nodes (`IRC.DLinkNode`) -/

namespace DLinkNode

/-- `DLinkNode.make`: allocate a sentinel for the given state. -/
def make (state : nodestate) : IRCM NodeId :=
  modifyGet fun g =>
    let i := g.nodes.size
    (i, { g with nodes := g.nodes.push (emptyNode state i) })

/-- `DLinkNode.notempty`. -/
def notempty (dl : NodeId) : IRCM Bool := do
  return (← getNode dl).nnext != dl

/-- `DLinkNode.insert`. -/
def insert (n dl : NodeId) : IRCM Unit := do
  let D ← getNode dl
  let nx := D.nnext
  modifyNode n fun N => { N with nstate := D.nstate, nnext := nx, nprev := dl }
  modifyNode nx fun X => { X with nprev := n }
  modifyNode dl fun D => { D with nnext := n }

/-- `DLinkNode.remove`. -/
def remove (n _dl : NodeId) : IRCM Unit := do
  let N ← getNode n
  modifyNode N.nnext fun X => { X with nprev := N.nprev }
  modifyNode N.nprev fun P => { P with nnext := N.nnext }

/-- `DLinkNode.move`. -/
def move (n dl1 dl2 : NodeId) : IRCM Unit := do
  remove n dl1; insert n dl2

/-- `DLinkNode.pick`. -/
def pick (dl : NodeId) : IRCM NodeId := do
  let n := (← getNode dl).nnext
  remove n dl
  return n

/-- The elements of the list, head first (the order of `iter`/`fold`).

    The explicit fuel is one larger than the node store, which is enough for
    every well-formed sentinel list and also gives malformed state a total
    fallback instead of relying on a partial recursive definition. -/
def toList (dl : NodeId) : IRCM (List NodeId) := do
  let fuel := (← get).nodes.size + 1
  let rec go (fuel : Nat) (n : NodeId) (acc : List NodeId) : IRCM (List NodeId) := do
    match fuel with
    | 0 => return acc.reverse
    | fuel + 1 =>
        if n == dl then return acc.reverse
        else go fuel (← getNode n).nnext (n :: acc)
  go fuel (← getNode dl).nnext []

/-- `DLinkNode.fold`. -/
def fold (f : NodeId → α → IRCM α) (dl : NodeId) (accu : α) : IRCM α := do
  (← toList dl).foldlM (fun a n => f n a) accu

end DLinkNode

/-! ## Doubly-linked lists of moves (`IRC.DLinkMove`) -/

namespace DLinkMove

/-- `DLinkMove.make`. -/
def make (state : movestate) : IRCM MoveId :=
  modifyGet fun g =>
    let i := g.moves.size
    (i, { g with moves := g.moves.push (emptyMove state i) })

/-- `DLinkMove.notempty`. -/
def notempty (dl : MoveId) : IRCM Bool := do
  return (← getMove dl).mnext != dl

/-- `DLinkMove.insert`. -/
def insert (m dl : MoveId) : IRCM Unit := do
  let D ← getMove dl
  let nx := D.mnext
  modifyMove m fun M => { M with mstate := D.mstate, mnext := nx, mprev := dl }
  modifyMove nx fun X => { X with mprev := m }
  modifyMove dl fun D => { D with mnext := m }

/-- `DLinkMove.remove`. -/
def remove (m _dl : MoveId) : IRCM Unit := do
  let M ← getMove m
  modifyMove M.mnext fun X => { X with mprev := M.mprev }
  modifyMove M.mprev fun P => { P with mnext := M.mnext }

/-- `DLinkMove.move`. -/
def move (m dl1 dl2 : MoveId) : IRCM Unit := do
  remove m dl1; insert m dl2

/-- `DLinkMove.pick`. -/
def pick (dl : MoveId) : IRCM MoveId := do
  let m := (← getMove dl).mnext
  remove m dl
  return m

end DLinkMove

/-! ## Register classes and reserved registers

  We have two main register classes:
    0 for integer registers
    1 for floating-point registers
  plus a third pseudo-class 2 that has no registers and forces
  stack allocation.  XTL variables are mapped to classes 0 and 1
  according to their types.  A variable can be forced into class 2
  by giving it a negative spill cost. -/

/-- `IRC.class_of_type`. -/
def class_of_type : Typ → Nat
  | .Tint | .Tlong => 0
  | .Tfloat | .Tsingle => 1
  | .Tany32 => 0
  | .Tany64 => if Archi.ptr64 then 0 else 1

/-- `IRC.class_of_reg`. -/
def class_of_reg (r : mreg) : Nat :=
  if is_float_reg r then 1 else 0

/-- `IRC.class_of_loc`. -/
def class_of_loc : loc → Nat
  | .R r => class_of_reg r
  | .S _ _ ty => class_of_type ty

/-- `IRC.no_spill_class`. -/
def no_spill_class : Nat := 2

/-- `IRC.remove_reserved`: LCC has no `CPragmas.reserved_registers`. -/
def remove_reserved (l : List mreg) : List mreg := l

/-- OCaml `max_int` (63-bit). -/
def max_int : Int := 4611686018427387903

/-- OCaml `infinity`. -/
def infinity : _root_.Float := 1.0 / 0.0

/-! ## Initialize and return an empty graph -/

/-- `IRC.init`.  The five node sentinels and the six move sentinels are
    allocated at fixed indices (dummy first). -/
def init (costs : reg → var_stats) : graph :=
  let aregs := allocatable_registers ()
  let int_preferred_regs := remove_reserved aregs.preferred_int_regs
  let float_preferred_regs := remove_reserved aregs.preferred_float_regs
  let int_remaining_regs := remove_reserved aregs.remaining_int_regs
  let float_remaining_regs := remove_reserved aregs.remaining_float_regs
  let nodes : Array Node :=
    #[emptyNode .Colored 0,            -- dummy
      emptyNode .SimplifyWorklist 1,
      emptyNode .FreezeWorklist 2,
      emptyNode .SpillWorklist 3,
      emptyNode .CoalescedNodes 4]
  let moves : Array Move :=
    #[emptyMove .CoalescedMoves 0,     -- dummy
      emptyMove .CoalescedMoves 1,
      emptyMove .ConstrainedMoves 2,
      emptyMove .FrozenMoves 3,
      emptyMove .WorklistMoves 4,
      emptyMove .ActiveMoves 5]
  { preferred_registers :=
      #[int_preferred_regs.toArray, float_preferred_regs.toArray, #[]],
    remaining_registers :=
      #[int_remaining_regs.toArray, float_remaining_regs.toArray, #[]],
    num_available_registers :=
      #[int_preferred_regs.length + int_remaining_regs.length,
        float_preferred_regs.length + float_remaining_regs.length,
        0],
    start_points := #[0, 0, 0],
    allocatable_registers :=
      int_preferred_regs ++ int_remaining_regs ++
      float_preferred_regs ++ float_remaining_regs,
    stats_of_reg := costs,
    varTable := {},
    adjSet := {},
    nodes := nodes,
    moves := moves,
    simplifyWorklist := 1,
    freezeWorklist := 2,
    spillWorklist := 3,
    coalescedNodes := 4,
    coalescedMoves := 1,
    constrainedMoves := 2,
    frozenMoves := 3,
    worklistMoves := 4,
    activeMoves := 5 }

/-! ## Create nodes corresponding to XTL variables -/

/-- `IRC.weightedSpillCost`. -/
def weightedSpillCost (st : var_stats) : _root_.Float :=
  if st.cost < max_int then _root_.Float.ofInt st.cost else infinity

/-- Allocate a node; returns its index (= `ident`). -/
def pushNode (mk : Nat → Node) : IRCM NodeId :=
  modifyGet fun g =>
    let i := g.nodes.size
    (i, { g with nodes := g.nodes.push (mk i) })

/-- `IRC.newNodeOfReg`. -/
def newNodeOfReg (r : reg) (ty : Typ) : IRCM NodeId := do
  let st := (← get).stats_of_reg r
  pushNode fun i =>
    { ident := i, typ := ty,
      var := .V r ty,
      regclass := if st.cost ≥ 0 then class_of_type ty else no_spill_class,
      accesses := st.usedefs,
      spillcost := weightedSpillCost st,
      adjlist := [],
      degree := if st.cost ≥ 0 then 0 else 1,
      movelist := [], extra_adj := [], extra_pref := [],
      alias := none,
      color := none,
      nstate := .Initial,
      nprev := dummyNode, nnext := dummyNode }

/-- `IRC.newNodeOfLoc`. -/
def newNodeOfLoc (l : loc) : IRCM NodeId := do
  let ty := Loc.type l
  pushNode fun i =>
    { ident := i, typ := ty,
      var := .L l, regclass := class_of_loc l,
      accesses := 0, spillcost := 0.0,
      adjlist := [], degree := 0, movelist := [], extra_adj := [], extra_pref := [],
      alias := none,
      color := some l,
      nstate := .Colored,
      nprev := dummyNode, nnext := dummyNode }

/-- `IRC.nodeOfVar`. -/
def nodeOfVar (v : var) : IRCM NodeId := do
  match (← get).varTable.get? v with
  | some n => return n
  | none =>
      let n ← match v with
        | .V r ty => newNodeOfReg r ty
        | .L l => newNodeOfLoc l
      modify fun g => { g with varTable := g.varTable.insert v n }
      return n

/-! ## Interferences -/

def adjKey (i1 i2 : Nat) : Nat × Nat := if i1 < i2 then (i1, i2) else (i2, i1)

/-- `IRC.interfere`: determine if two nodes interfere. -/
def interfere (n1 n2 : NodeId) : IRCM Bool := do
  return (← get).adjSet.contains (adjKey n1 n2)

/-- `IRC.recordInterf`. -/
def recordInterf (n1 n2 : NodeId) : IRCM Unit := do
  let N1 ← getNode n1
  let N2 ← getNode n2
  match N2.color with
  | none | some (.R _) =>
      if N1.regclass == N2.regclass then
        modifyNode n1 fun n => { n with adjlist := n2 :: n.adjlist, degree := 1 + n.degree }
      else
        modifyNode n1 fun n => { n with extra_adj := n2 :: n.extra_adj }
  | some (.S _ _ _) =>
      modifyNode n1 fun n => { n with extra_adj := n2 :: n.extra_adj }

/-- `IRC.addEdge`: add an edge to the graph. -/
def addEdge (n1 n2 : NodeId) : IRCM Unit := do
  if n1 == n2 then return   -- `assert (n1 != n2)`
  if !(← interfere n1 n2) then
    modify fun g => { g with adjSet := g.adjSet.insert (adjKey n1 n2) }
    if (← getNode n1).nstate != .Colored then recordInterf n1 n2
    if (← getNode n2).nstate != .Colored then recordInterf n2 n1

/-! ## Move preferences -/

def pushMove (m : Move) : IRCM MoveId :=
  modifyGet fun g => (g.moves.size, { g with moves := g.moves.push m })

/-- `IRC.recordMove`. -/
def recordMove (n1 n2 : NodeId) : IRCM Unit := do
  let m ← pushMove { src := n1, dst := n2, mstate := .WorklistMoves,
                     mnext := dummyMove, mprev := dummyMove }
  modifyNode n1 fun n => { n with movelist := m :: n.movelist }
  modifyNode n2 fun n => { n with movelist := m :: n.movelist }
  DLinkMove.insert m (← get).worklistMoves

/-- `IRC.recordExtraPref`. -/
def recordExtraPref (n1 n2 : NodeId) : IRCM Unit := do
  let m ← pushMove { src := n1, dst := n2, mstate := .FrozenMoves,
                     mnext := dummyMove, mprev := dummyMove }
  modifyNode n1 fun n => { n with extra_pref := m :: n.extra_pref }

/-- `IRC.recordExtraPref2`. -/
def recordExtraPref2 (n1 n2 : NodeId) : IRCM Unit := do
  let m ← pushMove { src := n1, dst := n2, mstate := .FrozenMoves,
                     mnext := dummyMove, mprev := dummyMove }
  modifyNode n1 fun n => { n with extra_pref := m :: n.extra_pref }
  modifyNode n2 fun n => { n with extra_pref := m :: n.extra_pref }

/-- `IRC.addMovePref`. -/
def addMovePref (n1 n2 : NodeId) : IRCM Unit := do
  let N1 ← getNode n1
  let N2 ← getNode n2
  let allocatable := (← get).allocatable_registers
  match N1.color, N2.color with
  | none, none =>
      if N1.regclass == N2.regclass then recordMove n1 n2 else recordExtraPref2 n1 n2
  | some (.R mr1), none =>
      if allocatable.contains mr1 then recordMove n1 n2
  | none, some (.R mr2) =>
      if allocatable.contains mr2 then recordMove n1 n2
  | some (.S _ _ _), none => recordExtraPref n2 n1
  | none, some (.S _ _ _) => recordExtraPref n1 n2
  | _, _ => pure ()

/-! ## Adjacency and moves of a node -/

/-- `IRC.iterAdjacent`: apply `f` to the relevant adjacent nodes of a node.
    The adjacency list is snapshotted (it is an immutable list in OCaml
    too); node states are read at visit time. -/
def iterAdjacent (f : NodeId → IRCM Unit) (n : NodeId) : IRCM Unit := do
  for a in (← getNode n).adjlist do
    match (← getNode a).nstate with
    | .SelectStack | .CoalescedNodes => pure ()
    | _ => f a

/-- Read-only variant of `iterAdjacent`: the relevant adjacent nodes. -/
def adjacent (n : NodeId) : IRCM (List NodeId) := do
  (← getNode n).adjlist.filterM fun a => do
    match (← getNode a).nstate with
    | .SelectStack | .CoalescedNodes => return false
    | _ => return true

/-- `IRC.moveIsActiveOrWorklist`. -/
def moveIsActiveOrWorklist (m : MoveId) : IRCM Bool := do
  match (← getMove m).mstate with
  | .ActiveMoves | .WorklistMoves => return true
  | _ => return false

/-- `IRC.nodeMoves`: the moves affecting a node. -/
def nodeMoves (n : NodeId) : IRCM (List MoveId) := do
  (← getNode n).movelist.filterM moveIsActiveOrWorklist

/-- `IRC.moveRelated`. -/
def moveRelated (n : NodeId) : IRCM Bool := do
  (← getNode n).movelist.anyM moveIsActiveOrWorklist

/-! ## Initial partition of nodes into spill / freeze / simplify -/

/-- `IRC.initialNodePartition`. -/
def initialNodePartition : IRCM Unit := do
  let part_node (n : NodeId) : IRCM Unit := do
    let N ← getNode n
    match N.nstate with
    | .Initial =>
        let k ← numAvail N.regclass
        let g ← get
        if N.degree ≥ k then
          DLinkNode.insert n g.spillWorklist
        else if ← moveRelated n then
          DLinkNode.insert n g.freezeWorklist
        else
          DLinkNode.insert n g.simplifyWorklist
    | _ => pure ()   -- Colored: nothing; others: `assert false`
  let ids := (← get).varTable.fold (fun acc _ n => n :: acc) []
  for n in ids.mergeSort (fun a b => a ≤ b) do
    part_node n

/-! ## Simplification -/

/-- `IRC.enableMoves`: enable moves that have become low-degree related. -/
def enableMoves (n : NodeId) : IRCM Unit := do
  for m in ← nodeMoves n do
    if (← getMove m).mstate == .ActiveMoves then
      let g ← get
      DLinkMove.move m g.activeMoves g.worklistMoves

/-- `IRC.decrementDegree`: simulate the removal of a node from the graph. -/
def decrementDegree (n : NodeId) : IRCM Unit := do
  let N ← getNode n
  let k ← numAvail N.regclass
  let d := N.degree
  modifyNode n fun N => { N with degree := d - 1 }
  if d == k then
    enableMoves n
    iterAdjacent enableMoves n
    let g ← get
    if ← moveRelated n then
      DLinkNode.move n g.spillWorklist g.freezeWorklist
    else
      DLinkNode.move n g.spillWorklist g.simplifyWorklist

/-- `IRC.combineEdge`: simulate the effect of combining nodes `n1` and `n3`
    on `n2`, where `n2` is a node adjacent to `n3`. -/
def combineEdge (n1 n2 : NodeId) : IRCM Unit := do
  if n1 == n2 then return   -- `assert (n1 != n2)`
  if ← interfere n1 n2 then
    -- The two edges n2--n3 and n2--n1 become one, so degree of n2 decreases
    decrementDegree n2
  else
    -- Add new edge
    modify fun g => { g with adjSet := g.adjSet.insert (adjKey n1 n2) }
    if (← getNode n1).nstate != .Colored then
      modifyNode n1 fun N => { N with adjlist := n2 :: N.adjlist, degree := 1 + N.degree }
    if (← getNode n2).nstate != .Colored then
      -- n2's degree stays the same because the old edge n2--n3 disappears
      -- and becomes the new edge n2--n1
      modifyNode n2 fun N => { N with adjlist := n1 :: N.adjlist }

/-- `IRC.simplify`: simplification of a low-degree node. -/
def simplify : IRCM NodeId := do
  let n ← DLinkNode.pick (← get).simplifyWorklist
  modifyNode n fun N => { N with nstate := .SelectStack }
  iterAdjacent decrementDegree n
  return n

/-! ## Coalescing -/

/-- `IRC.canCoalesceBriggs`: Briggs's conservative coalescing criterion.
    In the terminology of Hailperin, "Comparing Conservative Coalescing
    Criteria", TOPLAS 27(3) 2005, this is the full Briggs criterion,
    slightly more powerful than the one in George and Appel's paper. -/
def canCoalesceBriggs (u v : NodeId) : IRCM Bool := do
  let k ← numAvail (← getNode u).regclass
  let mut seen : Std.HashSet Nat := {}
  let mut c : Int := 0
  for (other, m) in [(v, u), (u, v)] do
    for n in ← adjacent m do
      if !seen.contains n then
        seen := seen.insert n
        let N ← getNode n
        -- if n interferes with both u and v, its degree will decrease by one
        -- after coalescing
        let degree_after_coalescing ←
          if ← interfere n other then pure (N.degree - 1) else pure N.degree
        if degree_after_coalescing ≥ k || N.nstate == .Colored then
          c := c + 1
          if c ≥ k then return false
  return true

/-- `IRC.canCoalesceGeorge`: George's conservative coalescing criterion:
    all high-degree neighbors of `v` are neighbors of `u`. -/
def canCoalesceGeorge (u v : NodeId) : IRCM Bool := do
  let U ← getNode u
  let k ← numAvail U.regclass
  for t in ← adjacent v do
    let T ← getNode t
    if T.nstate == .Colored then
      if U.nstate == .Colored || (← interfere t u) then pure () else return false
    else
      if T.degree < k || (← interfere t u) then pure () else return false
  return true

/-- `IRC.thresholdGeorge`. -/
def thresholdGeorge : Int := 3

/-- `IRC.canCoalesce`: the combined coalescing criterion.  `u` can be
    precolored, but `v` is not.  If `u` is precolored, use George's
    criterion; otherwise Briggs's, falling back to George's restricted to
    a node with few uses (Hailperin's "weakly safe" coalescing). -/
def canCoalesce (u v : NodeId) : IRCM Bool := do
  let U ← getNode u
  let V ← getNode v
  if U.nstate == .Colored then
    canCoalesceGeorge u v
  else if ← canCoalesceBriggs u v then
    return true
  else
    return (U.spillcost < infinity && V.spillcost < infinity &&
      ((V.accesses ≤ thresholdGeorge && (← canCoalesceGeorge u v))
       || (U.accesses ≤ thresholdGeorge && (← canCoalesceGeorge v u))))

/-- `IRC.addWorkList`: update worklists after a move was processed. -/
def addWorkList (u : NodeId) : IRCM Unit := do
  let U ← getNode u
  if U.nstate != .Colored
     && U.degree < (← numAvail U.regclass)
     && !(← moveRelated u) then
    let g ← get
    DLinkNode.move u g.freezeWorklist g.simplifyWorklist

/-- `IRC.getAlias`: the canonical representative of a possibly coalesced node.
    The node-store bound covers the acyclic alias chains created by `combine`;
    the fallback makes malformed or cyclic state total. -/
def getAlias (n : NodeId) : IRCM NodeId := do
  let fuel := (← get).nodes.size + 1
  let rec go (fuel : Nat) (n : NodeId) : IRCM NodeId := do
    match fuel with
    | 0 => return n
    | fuel + 1 =>
        match (← getNode n).alias with
        | none => return n
        | some n' => go fuel n'
  go fuel n

/-- Pure `getAlias` over a finished graph. -/
def getAliasPure (g : graph) (n : NodeId) : NodeId :=
  let rec go (fuel : Nat) (n : NodeId) : NodeId :=
    match fuel with
    | 0 => n
    | fuel + 1 =>
        match (g.nodes.getD n default).alias with
        | none => n
        | some n' => go fuel n'
  go (g.nodes.size + 1) n

/-- `IRC.combine`: combine two nodes. -/
def combine (u v : NodeId) : IRCM Unit := do
  let g ← get
  if (← getNode v).nstate == .FreezeWorklist then
    DLinkNode.move v g.freezeWorklist g.coalescedNodes
  else
    DLinkNode.move v g.spillWorklist g.coalescedNodes
  modifyNode v fun N => { N with alias := some u }
  -- Precolored nodes often have big movelists, and if one of [u] and [v]
  -- is precolored, it is [u].  So, append [v.movelist] to [u.movelist]
  -- instead of the other way around.
  let V ← getNode v
  modifyNode u fun U =>
    { U with movelist := V.movelist.reverse ++ U.movelist,
             spillcost := U.spillcost + V.spillcost }
  iterAdjacent (combineEdge u) v   -- original code using [decrementDegree] is buggy
  if (← getNode u).nstate != .Colored then
    let V ← getNode v
    modifyNode u fun U =>
      { U with extra_adj := V.extra_adj.reverse ++ U.extra_adj,
               extra_pref := V.extra_pref.reverse ++ U.extra_pref }
  enableMoves v                    -- added as per Appel's book erratum
  let U ← getNode u
  if U.degree ≥ (← numAvail U.regclass) && U.nstate == .FreezeWorklist then
    let g ← get
    DLinkNode.move u g.freezeWorklist g.spillWorklist

/-- `IRC.coalesce`: attempt coalescing. -/
def coalesce : IRCM Unit := do
  let g ← get
  let m ← DLinkMove.pick g.worklistMoves
  let M ← getMove m
  let x ← getAlias M.src
  let y ← getAlias M.dst
  let (u, v) := if (← getNode y).nstate == .Colored then (y, x) else (x, y)
  if u == v then
    DLinkMove.insert m g.coalescedMoves
    addWorkList u
  else if (← getNode v).nstate == .Colored || (← interfere u v) then
    DLinkMove.insert m g.constrainedMoves
    addWorkList u
    addWorkList v
  else if ← canCoalesce u v then
    DLinkMove.insert m g.coalescedMoves
    combine u v
    addWorkList u
  else
    DLinkMove.insert m g.activeMoves

/-! ## Freezing -/

/-- `IRC.freezeMoves`: freeze moves associated with node `u`. -/
def freezeMoves (u : NodeId) : IRCM Unit := do
  let u' ← getAlias u
  let freeze (m : MoveId) : IRCM Unit := do
    let M ← getMove m
    let y ← getAlias M.src
    let v ← if y == u' then getAlias M.dst else pure y
    let g ← get
    DLinkMove.move m g.activeMoves g.frozenMoves
    let V ← getNode v
    if !(← moveRelated v)
       && V.degree < (← numAvail V.regclass)
       && V.nstate != .Colored then
      DLinkNode.move v g.freezeWorklist g.simplifyWorklist
  for m in ← nodeMoves u do
    freeze m

/-- `IRC.freeze`: pick a move and freeze it. -/
def freeze : IRCM Unit := do
  let g ← get
  let u ← DLinkNode.pick g.freezeWorklist
  DLinkNode.insert u g.simplifyWorklist
  freezeMoves u

/-! ## Spilling -/

/-- `IRC.selectSpill`: spill a node.  Uses spill cost function h_0 from
    Bernstein et al 1989 (`spillcost / degree²`), manually inlined. -/
def selectSpill : IRCM NodeId := do
  let g ← get
  -- Find a spillable node of minimal cost
  let (n, _cost) ← DLinkNode.fold
    (fun n (best : NodeId × _root_.Float) => do
      let N ← getNode n
      let deg := _root_.Float.ofInt N.degree
      let deg2 := deg * deg
      -- if n.spillcost /. deg2 <= best_cost
      if N.spillcost ≤ best.2 * deg2
      then return (n, N.spillcost / deg2)
      else return best)
    g.spillWorklist (dummyNode, infinity)
  -- `assert (n != DLinkNode.dummy)`: fall back to the head of the list so
  -- that the iteration always makes progress.
  let n ← if n == dummyNode then pure (← getNode g.spillWorklist).nnext else pure n
  DLinkNode.remove n g.spillWorklist
  freezeMoves n
  modifyNode n fun N => { N with nstate := .SelectStack }
  iterAdjacent decrementDegree n
  return n

/-- `IRC.nodeOrder`: produce the order of nodes that we'll use for coloring. -/
def nodeOrder (stack : List NodeId) : IRCM (List NodeId) := do
  let g ← get
  -- Every normal iteration consumes a worklist node or move.  The product
  -- bound also leaves ample room for the intermediate moves between those
  -- consumptions while making malformed cyclic list state total.
  let fuel := (g.nodes.size + 1) * (g.moves.size + 1)
  let rec go (fuel : Nat) (stack : List NodeId) : IRCM (List NodeId) := do
    match fuel with
    | 0 => return stack
    | fuel + 1 =>
        let g ← get
        if ← DLinkNode.notempty g.simplifyWorklist then
          let n ← simplify
          go fuel (n :: stack)
        else if ← DLinkMove.notempty g.worklistMoves then
          coalesce
          go fuel stack
        else if ← DLinkNode.notempty g.freezeWorklist then
          freeze
          go fuel stack
        else if ← DLinkNode.notempty g.spillWorklist then
          let n ← selectSpill
          go fuel (n :: stack)
        else
          return stack
  go fuel stack

/-! ## Assigning colors

  Assign a color (i.e. a hardware register or a stack location) to a node.
  The color is chosen among the colors that are not assigned to nodes with
  which this node interferes.  The choice is guided by the following
  heuristics: consider first the preferred hardware registers of the
  correct type; second the remaining registers; third, a stack location.
  Non-preferred registers and stack locations are "expensive" resources,
  so we try to minimize their number by picking the smallest available
  one.  In contrast, preferred registers are "free", so we pick an
  available one pseudo-randomly. -/

/-- `IRC.Regset`. -/
abbrev Regset := Std.HashSet mreg

/-- `IRC.find_reg`. -/
def find_reg (conflicts : Regset) (regclass : Nat) : IRCM (Option loc) := do
  let g ← get
  let find (avail : Array mreg) (curr last : Nat) : Option loc := Id.run do
    let mut i := curr
    while i < last do
      match avail[i]? with
      | some r =>
          if !conflicts.contains r then return some (.R r)
      | none => pure ()
      i := i + 1
    return none
  let preferred_reg := g.preferred_registers.getD regclass #[]
  let remaining_reg := g.remaining_registers.getD regclass #[]
  let start := g.start_points.getD regclass 0
  let newStart : Nat := if start + 1 < preferred_reg.size then start + 1 else 0
  let bump : IRCM Unit :=
    modify fun g => { g with start_points := g.start_points.setIfInBounds regclass newStart }
  match find preferred_reg start preferred_reg.size with
  | some l => bump; return some l
  | none =>
      match find preferred_reg 0 start with
      | some l => bump; return some l
      | none => return find remaining_reg 0 remaining_reg.size

/-- `IRC.reuse_slot`: aggressive coalescing of stack slots.  When assigning
    a slot, try first the slots assigned to the pseudoregs for which we
    have a preference, provided no conflict occurs. -/
def reuse_slot (conflicts : List loc) (n : NodeId) : List MoveId → IRCM (Option loc)
  | [] => return none
  | mv :: rem => do
      let attempt_reuse (n' : NodeId) : IRCM (Option loc) := do
        match (← getNode n').color with
        | some (.S .Local ofs ty) =>
            let l : loc := .S .Local ofs ty
            if conflicts.all fun l' => decide (Loc.diff l l') then return some l
            else reuse_slot conflicts n rem
        | _ => reuse_slot conflicts n rem
      let M ← getMove mv
      let src ← getAlias M.src
      let dst ← getAlias M.dst
      if n == src then attempt_reuse dst
      else if n == dst then attempt_reuse src
      else reuse_slot conflicts n rem   -- should not happen?

/-- `IRC.compare_slots`, as a `≤` test for the stable sort. -/
def slot_le : loc → loc → Bool
  | .S _ ofs1 _, .S _ ofs2 _ => ofs1 ≤ ofs2
  | _, _ => true

/-- `IRC.align` (`b` is a power of 2). -/
def align (a b : Int) : Int := ((a + b - 1) / b) * b

/-- `IRC.find_slot`: if no reuse possible, assign lowest nonconflicting
    stack slot. -/
def find_slot (conflicts : List loc) (typ : Typ) : loc :=
  let sz := slot_typesize typ
  let al := typealign typ
  let rec find (curr : Int) : List loc → loc
    | [] => .S .Local curr typ
    | .S .Local ofs typ' :: l =>
        if curr + sz ≤ ofs then
          .S .Local curr typ
        else
          let sz' := slot_typesize typ'
          let ofs' := align (ofs + sz') al
          find (if ofs' ≤ curr then curr else ofs') l
    | _ :: l => find curr l
  find 0 (conflicts.mergeSort slot_le)

/-- `IRC.record_reg_conflict`. -/
def record_reg_conflict (cnf : Regset) (n : NodeId) : IRCM Regset := do
  match (← getNode (← getAlias n)).color with
  | some (.R r) => return cnf.insert r
  | _ => return cnf

/-- `IRC.record_slot_conflict`. -/
def record_slot_conflict (cnf : List loc) (n : NodeId) : IRCM (List loc) := do
  match (← getNode (← getAlias n)).color with
  | some (.S sl ofs ty) => return .S sl ofs ty :: cnf
  | _ => return cnf

/-- `IRC.assign_color`: assign a location, the best we can. -/
def assign_color (n : NodeId) : IRCM Unit := do
  let N ← getNode n
  let reg_conflicts ← N.adjlist.foldlM record_reg_conflict {}
  -- First, try to assign a register
  match ← find_reg reg_conflicts N.regclass with
  | some l => modifyNode n fun N => { N with color := some l }
  | none =>
      -- Add extra conflicts for nonallocatable and preallocated stack slots
      let slot_conflicts ← N.extra_adj.foldlM record_slot_conflict
        (← N.adjlist.foldlM record_slot_conflict [])
      -- Second, try to coalesce stack slots
      match ← reuse_slot slot_conflicts n (N.extra_pref ++ N.movelist) with
      | some l => modifyNode n fun N => { N with color := some l }
      | none =>
          -- Last, pick a Local stack slot
          modifyNode n fun N => { N with color := some (find_slot slot_conflicts N.typ) }

/-- `IRC.location_of_var`: extract the location of a variable. -/
def location_of_var (g : graph) (v : var) : loc :=
  match v with
  | .L l => l
  | .V _ ty =>
      match g.varTable.get? v with
      | some n =>
          match (g.nodes.getD (getAliasPure g n) default).color with
          | some l => l
          | none => .R dummy_int_reg   -- `assert false`
      | none =>
          match class_of_type ty with
          | 0 => .R dummy_int_reg
          | _ => .R dummy_float_reg

/-! ## The exported interface -/

/-- `IRC.add_interf`. -/
def add_interf (v1 v2 : var) : IRCM Unit := do
  let n1 ← nodeOfVar v1
  let n2 ← nodeOfVar v2
  addEdge n1 n2

/-- `IRC.add_pref`. -/
def add_pref (v1 v2 : var) : IRCM Unit := do
  let n1 ← nodeOfVar v1
  let n2 ← nodeOfVar v2
  addMovePref n1 n2

/-- `IRC.coloring`: color the graph; return a total function var → loc. -/
def coloring : IRCM (var → loc) := do
  initialNodePartition
  for n in ← nodeOrder [] do
    assign_color n
  let g ← get
  return location_of_var g

end IRC
end LCC
