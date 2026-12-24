/- A loaded program and its entry state, whatever files it came from, and
   the correspondence with the startup state of the expanded Asm semantics. -/
import LCC.X86.Binary.Calls.Walk
import LCC.X86.Binary.Calls.Contents

namespace LCC.Binary.Calls

open Asm AsmexpandProof

abbrev Separate (a n b k : Nat) : Prop := a + n ≤ b ∨ b + k ≤ a

/-- A variable of the program, with its initializer. -/
structure Var.Holds (v : Var) (p : Asm.program) : Prop where
  symbol : Genv.find_symbol (Genv.globalenv p) v.id = some v.block
  info : ∃ g, Genv.find_var_info (Genv.globalenv p) v.block = some g ∧ g.gvar_volatile = false ∧
    g.gvar_init = v.init

/-- Functions and variables of a program at their link-time addresses, with
    a certificate for each function. A program may have more variables, but
    then no certificate refers to them. -/
structure Linked (p : Asm.program) (T : List Fn) (V : List Var) : Prop where
  function : ∀ f ∈ T, ∃ fn, Genv.find_symbol (Genv.globalenv p) f.id = some f.block ∧
    Genv.find_funct_ptr (Genv.globalenv p) f.block = some (.Internal fn) ∧ fn.fn_code = f.code
  «variable» : ∀ v ∈ V, v.Holds p
  /-- Addresses in initializers are link-time addresses of symbols. -/
  filled : ∀ v ∈ V, contents (named T V) v.init = some v.pieces
  distinct : (T.map Fn.block).Nodup
  packed : ∀ f ∈ T, ∀ f' ∈ T, f.block = f'.block ∨ Separate f.addr f.body.length f'.addr f'.body.length
  single : ∀ v ∈ V, ∀ v' ∈ V, v.block = v'.block ∨ Separate v.addr v.size v'.addr v'.size ∨
    v.shared = true ∧ v'.shared = true ∧ v.meets v' = true
  frozen : ∀ v ∈ V, v.shared = true → ∀ g, Genv.find_var_info (Genv.globalenv p) v.block = some g → g.gvar_readonly = true
  names : (V.map Var.block).Nodup
  constant : ∀ f ∈ T, ∀ x ∈ f.texts, ∀ v ∈ V, Separate x.1 x.2.length v.addr v.size
  /-- Two pooled constants are the same or have no common address, and none
      meets a function. -/
  pooled : ∀ f ∈ T, ∀ x ∈ f.pool, (∀ g ∈ T, Separate x.1 x.2.length g.addr g.body.length) ∧
    ∀ g ∈ T, ∀ y ∈ g.pool, x = y ∨ Separate x.1 x.2.length y.1 y.2.length
  sound : ∀ f ∈ T, f.Sound T V
  lengths : ∀ f ∈ T, f.lines.length < 2^64
  /-- Registers hold no pointer at the start except RSP. -/
  main : ∃ f ∈ T, f.id = p.prog_main ∧ f.args = 0 ∧ rsp ∉ f.given ∧ f.brief = [] ∧ f.wide = []
  /-- Link-time addresses leave room for a stack above them. -/
  bounded : ∀ f ∈ T, ∀ x ∈ f.texts, x.1 + x.2.length ≤ 2^45
  extent : ∀ v ∈ V, v.addr + v.size ≤ 2^45
  /-- No variable is at the null address. -/
  positive : ∀ v ∈ V, 0 < v.addr
  imports : ∀ f ∈ T, ∀ x ∈ f.imports, Genv.find_symbol (Genv.globalenv p) x.id = some x.block ∧
    Genv.find_funct_ptr (Genv.globalenv p) x.block = some (.External x.ef)
  /-- One address for each external function, outside of the program's code. -/
  gates : ∀ f ∈ T, ∀ x ∈ f.imports, x.addr ≤ 2^45 ∧
    (∀ g ∈ T, x.addr < g.addr ∨ g.addr + g.body.length ≤ x.addr) ∧
    ∀ g ∈ T, ∀ y ∈ g.imports, x.block = y.block → x = y
  /-- Functions with code in the image have the right one, away from the
      entries of the others. -/
  helpers : ∀ f ∈ T, ∀ x ∈ f.imports, match x.helper with
    | some k => k.Sound f x
    | none => ∀ g ∈ T, ∀ c ∈ g.pool, x.addr < c.1 ∨ c.1 + c.2.length ≤ x.addr
  /-- Machine instructions of a function are in its body. -/
  inside : ∀ f ∈ T, ∀ l ∈ f.lines, ∀ n ∈ l.emits, n < f.body.length
  /-- No function is at the null address. -/
  ground : ∀ f ∈ T, 0 < f.addr ∧ 2 ≤ f.body.length

/-- What the machine provides at the first instruction of main. All other
    registers, all flags and all other memory are arbitrary. `depth` bytes
    below the return slot are ordinary writable stack. -/
structure Entry (p : Asm.program) (T : List Fn) (V : List Var) (bias depth : Nat) (s : State) : Prop where
  rip : ∀ f ∈ T, f.id = p.prog_main → s.rip = BitVec.ofNat 64 (bias + f.addr)
  code : ∀ f ∈ T, ∀ x ∈ f.texts, Machine.Holds s.mem (bias + x.1) x.2
  data : ∀ v ∈ V, Machine.Holds s.mem (bias + v.addr) (v.load bias)
  /-- Code which contains link-time addresses is where it was linked. -/
  still : ∀ f ∈ T, f.fixed = true → bias = 0
  range : ∀ f ∈ T, ∀ x ∈ f.texts, bias + x.1 + x.2.length ≤ 2^64
  extent : ∀ v ∈ V, bias + v.addr + v.size < 2^64
  /-- The stack region neither wraps nor meets the code or the data. -/
  room : depth < (s.regs rsp).toNat
  high : (s.regs rsp).toNat + 8 < 2^64
  apart : ∀ f ∈ T, ∀ x ∈ f.texts, Separate ((s.regs rsp).toNat - depth) depth (bias + x.1) x.2.length
  clear : ∀ v ∈ V, Separate ((s.regs rsp).toNat - depth) (depth + 8) (bias + v.addr) v.size

/-- The variables at their loaded addresses. -/
def placed (V : List Var) (bias : Nat) (b : LCC.Block) : Option (Nat × Nat) :=
  (V.find? fun v => decide (v.block = b)).map fun v => (bias + v.addr,v.size)

/-- The functions at their loaded addresses. -/
def entries (T : List Fn) (bias : Nat) (b : LCC.Block) : Option Nat :=
  (T.find? fun f => decide (f.block = b)).map fun f => bias + f.addr

/-- The interpretation of Asm memory for one caller. -/
def world (T : List Fn) (V : List Var) (b : LCC.Block) (bias top depth : Nat) (full : Bool := false) : World :=
  ⟨placed V bias,b,top,depth,entries T bias,full,joined V⟩

def env (T : List Fn) (V : List Var) (b : LCC.Block) (bias depth : Nat) (s : State) (full : Bool := false) : Env :=
  ⟨world T V b bias (s.regs rsp).toNat depth full,T,V,bias,s⟩

/-- With blocks which come into use later, at the given places. -/
def Env.with (E : Env) (heap : LCC.Block → Option (Nat × Nat)) : Env :=
  { E with w := { E.w with place := fun b => (E.w.place b).or (heap b) } }

@[simp] theorem Env.with_none (E : Env) : E.with (fun _ => none) = E := by
  unfold Env.with
  simp only [Option.or_none]

/-- The places are apart from the program and the stack region, but not from
    each other. The blocks are newer than that of the stack. -/
structure Env.Room (E : Env) (heap : LCC.Block → Option (Nat × Nat)) : Prop where
  new : ∀ b x, heap b = some x → Pos.lt E.w.stk b
  range : ∀ b a n, heap b = some (a,n) → 0 < a ∧ a + n < 2^64
  apart : ∀ b a n, heap b = some (a,n) → a + n ≤ E.w.top - E.w.depth ∨ E.w.top + 8 ≤ a
  constant : ∀ f ∈ E.table, ∀ x ∈ f.texts, ∀ i < x.2.length, ∀ b a n, heap b = some (a,n) →
    E.bias + x.1 + i < a ∨ a + n ≤ E.bias + x.1 + i

theorem Env.Room.none (E : Env) : E.Room fun _ => none := ⟨nofun,nofun,nofun,nofun⟩

theorem or_inv {α : Type} {x y : Option α} {z} (h : x.or y = some z) : x = some z ∨ x = none ∧ y = some z := by
  cases x with
  | none => exact .inr ⟨rfl,h⟩
  | some => exact .inl h

/-- The table has all variables of the program, except those which it only
    declares. These have no contents. -/
def Whole (p : Asm.program) (V : List Var) : Prop :=
  ∀ b g, Genv.find_var_info (Genv.globalenv p) b = some g → (∃ v ∈ V, v.block = b) ∨ g.gvar_init = []

/-- Every block of a global environment has a definition. -/
theorem every_block {p : Asm.program} {b : LCC.Block} (h : Pos.lt b (Genv.globalenv p).genv_next) :
    ∃ d, Genv.find_def (Genv.globalenv p) b = some d := by
  have key : ∀ (ds : List (Ident × Globdef Asm.fundef Unit)) (ge : genv),
      (∀ b, Pos.lt b ge.genv_next → ∃ d, Genv.find_def ge b = some d) →
      ∀ b, Pos.lt b (Genv.add_globals ge ds).genv_next → ∃ d, Genv.find_def (Genv.add_globals ge ds) b = some d := by
    intro ds
    induction ds with
    | nil => exact fun _ h => h
    | cons d ds ih =>
      refine fun ge h => ih (Genv.add_global ge d) fun b hb => ?_
      change ∃ x, PTree.get b (PTree.set ge.genv_next d.2 ge.genv_defs) = some x
      rw [PTree.gsspec]
      split
      · exact ⟨_,rfl⟩
      · next hn => exact h b ((Pos.lt_succ_inv hb).resolve_right hn)
  exact key _ _ (fun b hb => absurd hb (by change ¬ b.toNat < 1; have := b.toNat_pos; omega)) b h

/-- With distinct names every definition belongs to its symbol. -/
theorem symbol_of {p : Asm.program} (names : (p.prog_defs.map Prod.fst).Nodup) {b : LCC.Block} {d}
    (h : Genv.find_def (Genv.globalenv p) b = some d) :
    ∃ id, (id,d) ∈ p.prog_defs ∧ Genv.find_symbol (Genv.globalenv p) id = some b := by
  have key : ∀ (ds : List (Ident × Globdef Asm.fundef Unit)) (ge : genv), (ds.map Prod.fst).Nodup →
      Genv.find_def (Genv.add_globals ge ds) b = some d →
      Genv.find_def ge b = some d ∨ ∃ id, (id,d) ∈ ds ∧ Genv.find_symbol (Genv.add_globals ge ds) id = some b := by
    intro ds
    induction ds with
    | nil => exact fun _ _ h => .inl h
    | cons x ds ih =>
      intro ge hn h
      rw [List.map_cons, List.nodup_cons] at hn
      rcases ih (Genv.add_global ge x) hn.2 h with h | ⟨id,hm,hs⟩
      · change PTree.get b (PTree.set ge.genv_next x.2 ge.genv_defs) = some d at h
        rw [PTree.gsspec] at h
        split at h
        · next hb =>
          cases h
          refine .inr ⟨x.1,.head _,?_⟩
          have keep : ∀ (ds : List (Ident × Globdef Asm.fundef Unit)) (ge : genv), x.1 ∉ ds.map Prod.fst →
              Genv.find_symbol (Genv.add_globals ge ds) x.1 = Genv.find_symbol ge x.1 := by
            intro ds
            induction ds with
            | nil => exact fun _ _ => rfl
            | cons y ds ih =>
              intro ge hy
              rw [List.map_cons, List.mem_cons, not_or] at hy
              refine (ih (Genv.add_global ge y) hy.2).trans ?_
              change PTree.get x.1 (PTree.set y.1 _ _) = _
              rw [PTree.gso _ _ _ _ hy.1]
              rfl
          refine (keep ds (Genv.add_global ge x) hn.1).trans ?_
          change PTree.get x.1 (PTree.set x.1 _ _) = _
          rw [PTree.gss, hb]
        · exact .inl h
      · exact .inr ⟨id,.tail _ hm,hs⟩
  rcases key _ _ names h with h | h
  · exact absurd h (by simp [Genv.find_def, Genv.empty_genv])
  · exact h

theorem placed_inv {V bias b a n} (h : placed V bias b = some (a,n)) :
    ∃ v ∈ V, v.block = b ∧ a = bias + v.addr ∧ n = v.size := by
  obtain ⟨v,hv,he⟩ := Option.map_eq_some_iff.mp h
  have hb : decide (v.block = b) = true := List.find?_some (p := fun v : Var => decide (v.block = b)) hv
  cases he
  exact ⟨v,List.mem_of_find?_eq_some hv,of_decide_eq_true hb,rfl,rfl⟩

theorem nodup_map {α β : Type} {g : α → β} {T : List α} (h : (T.map g).Nodup) :
    ∀ f ∈ T, ∀ f' ∈ T, g f = g f' → f = f' := by
  induction T with
  | nil => exact fun _ hf => nomatch hf
  | cons x T ih =>
    rw [List.map_cons, List.nodup_cons] at h
    intro f hf f' hf' e
    rcases List.mem_cons.mp hf with h1 | h1 <;> rcases List.mem_cons.mp hf' with h2 | h2
    · rw [h1, h2]
    · refine (h.1 ?_).elim
      rw [← h1, e]
      exact List.mem_map_of_mem h2
    · refine (h.1 ?_).elim
      rw [← h2, ← e]
      exact List.mem_map_of_mem h1
    · exact ih h.2 f h1 f' h2 e

theorem placed_eq {V : List Var} (h : (V.map Var.block).Nodup) {bias v} (hv : v ∈ V) :
    placed V bias v.block = some (bias + v.addr,v.size) := by
  unfold placed
  have hp : decide (v.block = v.block) = true := decide_eq_true rfl
  cases hg : V.find? fun g => decide (g.block = v.block) with
  | none => exact absurd hp (List.find?_eq_none.mp hg v hv)
  | some g =>
    have hb : decide (g.block = v.block) = true :=
      List.find?_some (p := fun g : Var => decide (g.block = v.block)) hg
    rw [nodup_map h g (List.mem_of_find?_eq_some hg) v hv (of_decide_eq_true hb)]
    rfl

theorem joined_of {V : List Var} {v : Var} (hv : v ∈ V) (h : v.shared = true) : joined V v.block = true :=
  List.any_eq_true.mpr ⟨v,hv,by rw [h, Bool.and_true]; exact decide_eq_true rfl⟩

theorem entries_inv {T bias b a} (h : entries T bias b = some a) :
    ∃ f ∈ T, f.block = b ∧ a = bias + f.addr := by
  obtain ⟨f,hf,he⟩ := Option.map_eq_some_iff.mp h
  have hb : decide (f.block = b) = true := List.find?_some (p := fun f : Fn => decide (f.block = b)) hf
  cases he
  exact ⟨f,List.mem_of_find?_eq_some hf,of_decide_eq_true hb,rfl⟩

theorem entries_eq {T : List Fn} (h : (T.map Fn.block).Nodup) {bias f} (hf : f ∈ T) :
    entries T bias f.block = some (bias + f.addr) := by
  unfold entries
  have hp : decide (f.block = f.block) = true := decide_eq_true rfl
  cases hg : T.find? fun g => decide (g.block = f.block) with
  | none => exact absurd hp (List.find?_eq_none.mp hg f hf)
  | some g =>
    have hb : decide (g.block = f.block) = true :=
      List.find?_some (p := fun g : Fn => decide (g.block = f.block)) hg
    rw [nodup_map h g (List.mem_of_find?_eq_some hg) f hf (of_decide_eq_true hb)]
    rfl

theorem not_function {p : Asm.program} {b : LCC.Block} {f g}
    (hf : Genv.find_funct_ptr (Genv.globalenv p) b = some f)
    (hg : Genv.find_var_info (Genv.globalenv p) b = some g) : False := by
  have h1 := Genv.find_funct_ptr_iff.mp hf
  rw [Genv.find_var_info_iff.mp hg] at h1
  exact nomatch h1

theorem Linked.good {p : Asm.program} {T V} (h : Linked p T V) {bias depth s}
    (entry : Entry p T V bias depth s) (limit : (depth : Int) ≤ outer) {b : LCC.Block}
    (fresh : ∀ f ∈ T, Pos.lt f.block b) (new : ∀ v ∈ V, Pos.lt v.block b)
    (old : ∀ {id b'}, Genv.find_symbol (Genv.globalenv p) id = some b' → Pos.lt b' b) {full heap}
    (room : (env T V b bias depth s full).Room heap) :
    ((env T V b bias depth s full).with heap).Good (Genv.globalenv p) := by
  have older : ∀ {b'}, Pos.lt b' b → heap b' = none := by
    intro b' hb
    cases hp : heap b' with
    | none => rfl
    | some x => exact (Pos.lt_irrefl _ (Pos.lt_trans hb (room.new _ _ hp))).elim
  have self : heap b = none := by
    cases hp : heap b with
    | none => rfl
    | some x => exact (Pos.lt_irrefl _ (room.new _ _ hp)).elim
  have none_of : ∀ {b'}, (∀ v ∈ V, v.block ≠ b') → placed V bias b' = none := by
    intro b' hb
    cases hp : placed V bias b' with
    | none => rfl
    | some x =>
      obtain ⟨v,hv,hb',_⟩ := placed_inv (a := x.1) (n := x.2) hp
      exact absurd hb' (hb v hv)
  constructor
  · refine ⟨entry.room,limit,entry.high,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · change (placed V bias b).or (heap b) = _
      rw [none_of fun v hv e => Pos.lt_irrefl _ (e ▸ new v hv), self]
      rfl
    · change entries T bias b = none
      cases he : entries T bias b with
      | none => rfl
      | some a =>
        obtain ⟨f,hf,hb,_⟩ := entries_inv he
        exact absurd (hb ▸ fresh f hf) (Pos.lt_irrefl _)
    · intro b' a n hp
      rcases or_inv hp with hp | ⟨_,hp⟩
      · obtain ⟨v,hv,_,rfl,rfl⟩ := placed_inv hp
        exact ⟨Nat.lt_of_lt_of_le (h.positive v hv) (Nat.le_add_left _ _),entry.extent v hv⟩
      · exact room.range _ _ _ hp
    · intro b' a n hp
      rcases or_inv hp with hp | ⟨_,hp⟩
      rotate_left
      · exact room.apart _ _ _ hp
      obtain ⟨v,hv,_,rfl,rfl⟩ := placed_inv hp
      have := entry.clear v hv
      have := entry.room
      change _ ≤ (s.regs rsp).toNat - depth ∨ (s.regs rsp).toNat + 8 ≤ _
      omega
    · refine List.any_eq_false.mpr fun v hv => ?_
      show ¬ (decide (v.block = b) && v.shared) = true
      rw [decide_eq_false fun e => Pos.lt_irrefl _ (e ▸ new v hv)]
      exact Bool.false_ne_true
    · intro b' a he
      obtain ⟨f,hf,_,rfl⟩ := entries_inv he
      have := h.ground f hf
      have := entry.range f hf (f.addr,f.body) (.head _)
      dsimp only at this
      omega
    · intro b₁ b₂ a₁ a₂ h1 h2 hb
      obtain ⟨f,hf,rfl,rfl⟩ := entries_inv h1
      obtain ⟨g,hg,rfl,rfl⟩ := entries_inv h2
      have := h.ground f hf
      have := h.ground g hg
      have := (h.packed f hf g hg).resolve_left hb
      unfold Separate at this
      omega
    · intro b' a b₂ a' n he hp
      obtain ⟨f,hf,rfl,rfl⟩ := entries_inv he
      have := h.ground f hf
      rcases or_inv hp with hp | ⟨_,hp⟩
      · obtain ⟨v,hv,_,rfl,rfl⟩ := placed_inv hp
        have := h.constant f hf (f.addr,f.body) (.head _) v hv
        unfold Separate at this
        dsimp only at this
        omega
      · have := room.constant f hf (f.addr,f.body) (.head _) 0 (by dsimp only; omega) _ _ _ hp
        change bias + f.addr + 0 < a' ∨ a' + n ≤ bias + f.addr + 0 at this
        omega
  · exact h.sound
  · exact h.function
  · exact nodup_map h.distinct
  · intro f hf
    unfold World.origin
    rw [if_neg (show ¬ f.block = ((env T V b bias depth s full).with heap).w.stk from fun e : f.block = b =>
      Pos.lt_irrefl _ (e ▸ fresh f hf))]
    obtain ⟨fn,_,hfn,_⟩ := h.function f hf
    rw [show ((env T V b bias depth s full).with heap).w.place f.block = (placed V bias f.block).or (heap f.block) from rfl,
      older (fresh f hf), none_of fun v hv e => ?_]
    · rfl
    · obtain ⟨g,hg,_⟩ := (h.variable v hv).info
      rw [e] at hg
      exact not_function hfn hg
  · exact fun f hf => entries_eq h.distinct hf
  · exact entry.still
  · exact fun v hv => ⟨(h.variable v hv).symbol,by
      change (placed V bias v.block).or _ = _
      rw [placed_eq h.names hv]
      rfl⟩
  · intro id b' hs hv
    unfold World.origin
    rw [if_neg (show ¬ b' = ((env T V b bias depth s full).with heap).w.stk from fun e : b' = b =>
      Pos.lt_irrefl _ (e ▸ old hs))]
    rw [show ((env T V b bias depth s full).with heap).w.place b' = (placed V bias b').or (heap b') from rfl,
      older (old hs), none_of fun v hm e => ?_]
    · rfl
    · exact hv v hm ((Genv.globalenv p).genv_vars_inj ((h.variable v hm).symbol) (e ▸ hs))
  · exact fun _ => rfl
  · exact entry.code
  · exact entry.range
  · intro f hf x hx
    have := entry.apart f hf x hx
    have := entry.room
    change bias + x.1 + x.2.length ≤ (s.regs rsp).toNat - depth ∨ (s.regs rsp).toNat ≤ bias + x.1
    omega
  · intro f hf x hx i hi b' a n hp
    rcases or_inv hp with hp | ⟨_,hp⟩
    rotate_left
    · exact room.constant f hf x hx i hi _ _ _ hp
    obtain ⟨v,hv,rfl,rfl,rfl⟩ := placed_inv hp
    have := h.constant f hf x hx v hv
    change bias + x.1 + i < _ ∨ _ ≤ bias + x.1 + i
    omega
  · exact h.imports

theorem outer_slot : POfs.repr (stackSize - 8) = ofs 0 := rfl

theorem start_inv {p : Asm.program} {st : Asm.State} (h : start p = some st) :
    ∃ m₀ m₁ b m, Genv.init_mem p = some m₀ ∧ Mem.alloc m₀ 0 stackSize = (m₁,b) ∧
      Mem.storev Mptr m₁ (.Vptr b (ofs 0)) Vnullptr = some m ∧
      st = .State (entryRegs p (.Vptr b (ofs 0)) .Vundef) m := by
  cases hm : Genv.init_mem p with
  | none => simp [start, hm] at h
  | some m₀ =>
    rcases ha : Mem.alloc m₀ 0 stackSize with ⟨m₁,b⟩
    simp only [start, hm, ha, Option.bind_eq_bind, Option.bind_some, outer_slot] at h
    cases hs : Mem.storev Mptr m₁ (.Vptr b (ofs 0)) Vnullptr with
    | none => simp [hs] at h
    | some m =>
      simp only [hs, Option.bind_some, pure, Option.some.injEq] at h
      exact ⟨m₀,m₁,b,m,rfl,ha,hs,h.symm⟩

theorem fresh_block {p : Asm.program} {m₀ m₁ b b'} {d} (hm : Genv.init_mem p = some m₀)
    (ha : Mem.alloc m₀ 0 stackSize = (m₁,b)) (h : Genv.find_def (Genv.globalenv p) b' = some d) :
    Pos.lt b' b := by
  have hv := Genv.find_def_not_fresh p hm h
  rw [Mem.alloc_result _ _ _ _ _ ha]
  exact hv

private theorem sentinel_load {m m' : LCC.Mem} {b : LCC.Block} {o : Ptrofs}
    (h : Mem.storev Mptr m (.Vptr b o) Vnullptr = some m') :
    Mem.loadv Mptr m' (.Vptr b o) = some Vnullptr := by
  have hs := Mem.storev_store _ _ _ _ _ _ h
  have hl := Mem.load_store_same _ _ _ _ _ _ hs
  have hr : Val.load_result Mptr Vnullptr = Vnullptr := rfl
  rw [hr] at hl
  simp only [Mem.storev] at h
  simp only [Mem.loadv]
  split at h
  · next hb =>
    have hb' : POfs.unsigned o + size_chunk Mptr ≤ I64.modulus := hb
    rw [if_pos hb']
    exact hl
  · exact nomatch h

/-- The startup states correspond, whatever registers, flags and stack
    contents the machine caller supplies, and wherever blocks will be which
    do not exist yet. -/
theorem Linked.begins_with {p : Asm.program} {T V} (h : Linked p T V) {bias depth s}
    (entry : Entry p T V bias depth s) (limit : (depth : Int) ≤ outer) {st}
    (hs : start p = some st) {full : Bool} (whole : full = true → Whole p V) :
    ∃ b, (∃ m, st = .State (entryRegs p (.Vptr b (ofs 0)) .Vundef) m ∧ b.succ = m.nextblock ∧
        ∀ b' o k q, Mem.perm m b' o k q → 0 ≤ o) ∧ (∀ f ∈ T, Pos.lt f.block b) ∧ (∀ v ∈ V, Pos.lt v.block b) ∧
      ∀ heap, (env T V b bias depth s full).Room heap →
        ((env T V b bias depth s full).with heap).Good (Genv.globalenv p) ∧
          Match ((env T V b bias depth s full).with heap) st s := by
  obtain ⟨m₀,m₁,b,m,hm,ha,hst,rfl⟩ := start_inv hs
  have fresh : ∀ f ∈ T, Pos.lt f.block b := fun f hf => by
    obtain ⟨fn,_,hfn,_⟩ := h.function f hf
    exact fresh_block hm ha (Genv.find_funct_ptr_iff.mp hfn)
  have new : ∀ v ∈ V, Pos.lt v.block b := fun v hv => by
    obtain ⟨g,hg,_⟩ := (h.variable v hv).info
    exact fresh_block hm ha (Genv.find_var_info_iff.mp hg)
  refine ⟨b,⟨m,rfl,?_,?_⟩,fresh,new,fun heap room => ?_⟩
  · rw [Mem.nextblock_store _ _ _ _ _ _ (Mem.storev_store _ _ _ _ _ _ hst), Mem.nextblock_alloc _ _ _ _ _ ha,
      Mem.alloc_result _ _ _ _ _ ha]
  · intro b' o k q hq
    unfold Mem.perm at hq
    rw [(storev_inv hst).2.2.2] at hq
    by_cases hb : b' = b
    · subst hb
      exact (Mem.perm_alloc_3 _ _ _ _ _ ha o k q hq).1
    · have hq := Mem.perm_alloc_4 _ _ _ _ _ ha b' o k q hq hb
      obtain ⟨d,hd⟩ := every_block ((Genv.init_mem_valid_block_iff p hm b').mp (Mem.perm_valid_block _ _ _ _ _ hq))
      cases d with
      | Gfun f =>
        have := (Genv.init_mem_characterization_2 p (Genv.find_funct_ptr_iff.mpr hd) hm).2 o k q hq
        exact Int.le_of_eq this.1.symm
      | Gvar g => exact ((Genv.init_mem_characterization p (Genv.find_var_info_iff.mpr hd) hm).2.1 o k q hq).1
  have old : ∀ {id b'}, Genv.find_symbol (Genv.globalenv p) id = some b' → Pos.lt b' b := fun hs => by
    rw [Mem.alloc_result _ _ _ _ _ ha, ← Genv.init_mem_genv_next p hm]
    exact (Genv.globalenv p).genv_symb_range hs
  have good := h.good entry limit fresh new old room
  refine ⟨good,?_⟩
  obtain ⟨f,hf,hid,hargs,hgiven,hbrief,hwide⟩ := h.main
  obtain ⟨fn,hsym,_,_⟩ := h.function f hf
  rw [hid] at hsym
  obtain ⟨_,_,old,hacc⟩ := storev_inv hst
  have hz : POfs.unsigned (ofs 0) = outer - 0 := ofs_unsigned (by decide) (by decide)
  have blank : ∀ o, o < outer → cell m b o = .Undef := by
    intro o ho
    rw [old b o (.inr (.inl (by omega)))]
    unfold cell
    rw [Mem.alloc_contents _ _ _ _ _ ha, Mem.alloc_result _ _ _ _ _ ha, PMap.gss]
    rfl
  -- Blocks of variables are as `init_mem` left them.
  have same : ∀ b' o, b' ≠ b → cell m b' o = cell m₀ b' o := by
    intro b' o hb
    rw [old b' o (.inl hb)]
    unfold cell
    rw [Mem.alloc_contents _ _ _ _ _ ha, PMap.gso _ _ _ _ (by rwa [← Mem.alloc_result _ _ _ _ _ ha])]
  have access : ∀ b' o k q, b' ≠ b → Mem.perm m b' o k q → Mem.perm m₀ b' o k q := by
    intro b' o k q hb hq
    unfold Mem.perm at hq
    rw [hacc] at hq
    exact Mem.perm_alloc_4 _ _ _ _ _ ha b' o k q hq hb
  have next : m.nextblock = b.succ := by
    rw [Mem.nextblock_store _ _ _ _ _ _ (Mem.storev_store _ _ _ _ _ _ hst), Mem.nextblock_alloc _ _ _ _ _ ha,
      Mem.alloc_result _ _ _ _ _ ha]
  have unused : ∀ {b' x o k q}, heap b' = some x → ¬ Mem.perm m b' o k q := by
    intro b' x o k q hp hq
    have h1 := room.new _ _ hp
    have h2 : Pos.lt b' m.nextblock := Mem.perm_valid_block _ _ _ _ _ hq
    rw [next] at h2
    rcases Pos.lt_succ_inv h2 with h2 | h2
    · exact Pos.lt_irrefl _ (Pos.lt_trans h1 h2)
    · exact Pos.lt_irrefl _ (h2 ▸ h1)
  have filled : ∀ b' a n, placed V bias b' = some (a,n) → b' ≠ b ∧
      (∀ o k q, Mem.perm m b' o k q → 0 ≤ o ∧ o < n) ∧
      ∀ i : Nat, i < n → CleanCell ((env T V b bias depth s full).with heap).w (cell m b' i) (s.mem (a + i)) := by
    intro b' a n hp
    obtain ⟨v,hv,rfl,rfl,rfl⟩ := placed_inv hp
    obtain ⟨g,hg,hvol,hinit⟩ := (h.variable v hv).info
    have hc := h.filled v hv
    rw [← hinit] at hc
    obtain ⟨h1,h2⟩ := contents_memory (fun id a o hn => named_clean good (named_sound hn) o) hg hm hvol hc
    change (∀ o k q, Mem.perm m₀ v.block o k q → 0 ≤ o ∧ o < (v.load bias).length) at h1
    rw [v.load_length] at h1
    have hb : v.block ≠ b := fun e => Pos.lt_irrefl _ (e ▸ new v hv)
    refine ⟨hb,fun o k q hq => h1 o k q (access _ o k q hb hq),fun i hi => ?_⟩
    rw [same _ _ hb]
    refine h2 i _ ?_
    have hlen : i < (v.load bias).length := by rw [v.load_length]; exact hi
    have hget := fetch_get (m := s.mem) (p := bias + v.addr) hlen
    have := entry.data v hv
    unfold Machine.Holds at this
    rwa [this] at hget
  refine Facts.flow (f := f) (k := 0) (pc := 0) (A := .entry f.given f.brief f.wide) (e := 0)
    (cs := bank (entryRegs p (.Vptr b (ofs 0)) .Vundef) s) ?_ (.none hwide) (h.sound f hf).entry
  have undef : ∀ r, r ≠ .RSP → entryRegs p (.Vptr b (ofs 0)) .Vundef (.IR r) = .Vundef := by
    intro r hr
    simp [entryRegs, Pregmap.set, Pregmap.init, hr]
  constructor
  · exact hf
  · change Genv.symbol_address _ _ _ = _
    unfold Genv.symbol_address
    rw [hsym]
    rfl
  · rfl
  · change s.rip = BitVec.ofInt 64 _
    rw [entry.rip f hf hid]
    change _ = BitVec.ofInt 64 (((bias : Nat) : Int) + (f.addr : Nat) + 0)
    rw [Int.add_zero, ← Int.natCast_add, BitVec.ofInt_natCast]
  · intro r
    by_cases hr : r = .RSP
    · subst hr
      refine Rel.stack.mpr ?_
      rw [slot_ofs, Int.sub_zero, BitVec.ofInt_natCast]
      exact (BitVec.ofNat_toNat .. |>.trans (BitVec.setWidth_eq _)).symm
    · rw [undef r hr]
      trivial
  · exact nofun
  · intro r
    rw [show entryRegs p (.Vptr b (ofs 0)) .Vundef (.FR r) = .Vundef by simp [entryRegs, Pregmap.set, Pregmap.init]]
    trivial
  · constructor
    · intro b' o q hq live
      unfold World.addr at hq
      split at hq
      · next hb =>
        split at hq
        · next ho =>
          change b' = b at hb
          rw [hb, blank o ho.2]
          trivial
        · exact nomatch hq
      · next hb =>
        obtain ⟨a,n,hp,lo,hi,rfl⟩ := World.data_some hq
        rcases or_inv hp with hp | ⟨_,hp⟩
        rotate_left
        · exact (unused hp (live hb)).elim
        have hcell := (filled b' a n hp).2.2 o.toNat (by omega)
        rw [show (o.toNat : Int) = o by omega] at hcell
        exact hcell.cell
    · intro o ho
      have : (0 : Int) ≤ (depth : Int) := Int.natCast_nonneg _
      exact blank o (Int.lt_of_lt_of_le ho (Int.sub_le_self _ this))
  · intro o k q hq
    unfold Mem.perm at hq
    rw [hacc] at hq
    exact Mem.perm_alloc_3 _ _ _ _ _ ha o k q hq
  · constructor
    · intro b' a n hp o k q hq
      rcases or_inv hp with hp | ⟨_,hp⟩
      · exact ((filled b' a n hp).2.1 o k q hq).2
      · exact (unused hp hq).elim
    · intro b' a n hp i hq
      rcases or_inv hp with hp | ⟨_,hp⟩
      · have := ((filled b' a n hp).2.1 _ _ _ hq).2
        exact (filled b' a n hp).2.2 i (by omega)
      · exact (unused hp hq).elim
    · intro b1 b2 a n a' n' o o' hp hp' hb hj lo lo' hq hq'
      rcases or_inv hp with hp | ⟨_,hp⟩
      rotate_left
      · exact (unused hp hq).elim
      rcases or_inv hp' with hp' | ⟨_,hp'⟩
      rotate_left
      · exact (unused hp' hq').elim
      have := (filled _ _ _ hp).2.1 _ _ _ hq
      have := (filled _ _ _ hp').2.1 _ _ _ hq'
      obtain ⟨v,hv,rfl,rfl,rfl⟩ := placed_inv hp
      obtain ⟨v',hv',rfl,rfl,rfl⟩ := placed_inv hp'
      rcases h.single v hv v' hv' with e | e | ⟨e,e',_⟩
      · exact absurd e hb
      · omega
      · rcases hj with hj | hj
        · exact absurd (joined_of hv e) (by rw [show joined V v.block = false from hj]; decide)
        · exact absurd (joined_of hv' e') (by rw [show joined V v'.block = false from hj]; decide)
    · intro b' hc o k q hq
      obtain ⟨a,he⟩ := Option.isSome_iff_exists.mp hc
      obtain ⟨g,hg,rfl,_⟩ := entries_inv he
      obtain ⟨_,_,hfn,_⟩ := h.function g hg
      exact ((Genv.init_mem_characterization_2 p hfn hm).2 o k q (access _ o k q (fun e => Pos.lt_irrefl _ (e ▸ fresh g hg)) hq))
    · intro hf b' hp hb o k q hq
      have hq := access _ o k q hb hq
      have hv := (Genv.init_mem_valid_block_iff p hm b').mp (Mem.perm_valid_block _ _ _ _ _ hq)
      obtain ⟨d,hd⟩ := every_block hv
      cases d with
      | Gfun f => exact ((Genv.init_mem_characterization_2 p (Genv.find_funct_ptr_iff.mpr hd) hm).2 o k q hq).2
      | Gvar g =>
        rcases whole hf b' g (Genv.find_var_info_iff.mpr hd) with ⟨v,hv,hb'⟩ | none
        rotate_left
        · have := ((Genv.init_mem_characterization p (Genv.find_var_info_iff.mpr hd) hm).2.1 o k q hq)
          rw [none] at this
          exact absurd this.2.1 (Int.not_lt.mpr this.1)
        have : (placed V bias b').or (heap b') = none := hp
        rw [← hb', placed_eq h.names hv] at this
        exact nomatch this
    · intro b' hj o k hq
      obtain ⟨v,hv,hs⟩ := List.any_eq_true.mp hj
      have hs := Bool.and_eq_true_iff.mp hs
      obtain rfl := of_decide_eq_true hs.1
      replace hs := hs.2
      obtain ⟨g,hg,hvol,_⟩ := (h.variable v hv).info
      have := ((Genv.init_mem_characterization p hg hm).2.1 o k _ (access _ o k _ (fun e => Pos.lt_irrefl _ (e ▸ new v hv)) hq)).2.2
      unfold Genv.perm_globvar at this
      rw [hvol, h.frozen v hv hs g hg] at this
      exact nomatch this
    · intro b' a n hp o lo hq
      rcases or_inv hp with hp | ⟨_,hp⟩
      · have := ((filled b' a n hp).2.1 _ _ _ hq).1
        omega
      · exact (unused hp hq).elim
    · intro b' h1 h2
      change Pos.lt b b' at h1
      rw [next] at h2
      rcases Pos.lt_succ_inv h2 with h2 | h2
      · exact (Pos.lt_irrefl _ (Pos.lt_trans h1 h2)).elim
      · exact (Pos.lt_irrefl _ (h2 ▸ h1)).elim
  · exact fun _ _ _ => rfl
  · rw [hargs]
    exact .base (sentinel_load hst)
  · exact Nat.zero_le _
  · exact ⟨nofun,nofun,nofun,nofun⟩
  · exact ⟨fun _ _ => rfl,fun _ _ => rfl⟩
  · exact nofun
  · exact nofun
  · intro r hr
    rw [undef r fun e => hgiven (by rw [e] at hr; exact hr)]
    trivial
  · intro r hr
    rw [show (Abs.entry f.given f.brief f.wide).short = f.brief from rfl, hbrief] at hr
    exact nomatch hr

theorem Linked.begins {p : Asm.program} {T V} (h : Linked p T V) {bias depth s}
    (entry : Entry p T V bias depth s) (limit : (depth : Int) ≤ outer) {st}
    (hs : start p = some st) {full : Bool} (whole : full = true → Whole p V) :
    ∃ b, (env T V b bias depth s full).Good (Genv.globalenv p) ∧ Match (env T V b bias depth s full) st s := by
  obtain ⟨b,_,_,_,h⟩ := h.begins_with entry limit hs whole
  have := h _ (.none _)
  rw [Env.with_none] at this
  exact ⟨b,this⟩

end LCC.Binary.Calls
