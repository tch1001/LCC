/- Conditions on the run of the expanded Asm at guarded lines. A static
   certificate cannot know where a pointer to a local variable points. The
   run has to show, before each such line, that an access stays in the data
   of an active function or in a global variable, and that compared
   addresses are in such places. These are conditions on Asm states alone;
   the evaluator below decides them during one execution. -/
import LCC.X86.Binary.Calls.Static
import LCC.X86.AsmexpandProof.Machine

namespace LCC.Binary.Calls

open Asm AsmexpandProof

/-- The function and line at the program counter. -/
def site (T : List Fn) : Asm.State → Option (Fn × Nat)
  | .State rs _ =>
    match rs .PC with
    | .Vptr b o => (T.find? fun f => decide (f.block = b)).map fun f => (f,o.toNat)
    | _ => none

/-- The data of some active function lies between two offsets of the stack
    block, seen from a function with these facts whose RSP is at offset o.
    Callers are found through the return addresses in Asm memory. -/
inductive Active (T : List Fn) (m : LCC.Mem) (b : LCC.Block) : Abs → Int → Int → Int → Prop
  | here {A o} : Active T m b A o (o + A.area.1) (o + A.area.2)
  | up {A o} {f : Fn} {k : Nat} {l B lo hi} (member : f ∈ T) (line : f.lines[k]? = some l)
      (abs : l.abs = some B) (bound : k < 2^64)
      (ret : Mem.loadv Mptr m (.Vptr b (BitVec.ofInt 64 (o + A.frame))) = some (.Vptr f.block (BitVec.ofNat 64 k)))
      (rest : Active T m b B (o + A.frame + 8) lo hi) : Active T m b A o lo hi

/-- The value is no address, or one in a variable. -/
def Tame (V : List Var) : Val → Prop
  | .Vptr b _ => ∃ x ∈ V, x.block = b
  | _ => True

/-- n bytes to load, in a variable or in the stack. -/
def Readable (V : List Var) (rs : regset) (n : Nat) : Val → Prop
  | .Vptr b o => (∃ x ∈ V, x.block = b) ∨
      (∃ p, rs (.IR .RSP) = .Vptr b p) ∧ POfs.unsigned o + n ≤ outer
  | _ => False

/-- n bytes to overwrite, in a variable or in the data of an active
    function. Variables never hold an address in the stack. -/
def Writable (T : List Fn) (V : List Var) (rs : regset) (m : LCC.Mem) (A : Abs) (ch : MemoryChunk) (v : Val) :
    Val → Prop
  | .Vptr b o => ((∃ x ∈ V, x.block = b) ∧ (small ch = true ∨ Tame V v)) ∨
      ∃ p lo hi, rs (.IR .RSP) = .Vptr b p ∧ Active T m b A (POfs.unsigned p) lo hi ∧
        lo ≤ POfs.unsigned o ∧ POfs.unsigned o + width ch ≤ hi
  | _ => False

/-- An operand to compare: no address, or one in a variable or in an active
    part of the stack. -/
def Comparable (V : List Var) (rs : regset) : Val → Prop
  | .Vptr b o => (∃ x ∈ V, x.block = b) ∨
      ∃ p, rs (.IR .RSP) = .Vptr b p ∧ POfs.unsigned p ≤ POfs.unsigned o ∧ POfs.unsigned o ≤ outer
  | _ => True

/-- Addresses in two constants which may share bytes are not compared. -/
def Parted (V : List Var) : Val → Val → Prop
  | .Vptr b _, .Vptr b' _ => b = b' ∨ joined V b = false ∨ joined V b' = false
  | _, _ => True

/-- The first instruction of a function whose requirements are met. -/
def Callable (T : List Fn) (args : Nat) (A : Abs) (v : Val) : Prop :=
  ∃ g ∈ T, v = .Vptr g.block POfs.zero ∧ g.args ≤ args ∧ Meets g A

/-- No part of an address in the stack. -/
def TameCell (V : List Var) : Memval → Prop
  | .Fragment v _ _ => Tame V v
  | _ => True

/-- The n bytes at `src`, with these cells, may be copied to `dst`. They are
    in a variable or in an active part of the stack. A variable never gets a
    part of an address in the stack. -/
def Movable (T : List Fn) (V : List Var) (rs : regset) (m : LCC.Mem) (A : Abs) (n : Nat) (cells : List Memval) :
    Val → Val → Prop
  | .Vptr sb so, .Vptr db d =>
      ((∃ x ∈ V, x.block = sb) ∨
        ∃ p, rs (.IR .RSP) = .Vptr sb p ∧ POfs.unsigned p ≤ POfs.unsigned so ∧ POfs.unsigned so + n ≤ outer) ∧
      (((∃ x ∈ V, x.block = db) ∧ ((∃ x ∈ V, x.block = sb) ∨ ∀ c ∈ cells, TameCell V c)) ∨
        ∃ p lo hi, rs (.IR .RSP) = .Vptr db p ∧ Active T m db A (POfs.unsigned p) lo hi ∧
          lo ≤ POfs.unsigned d ∧ POfs.unsigned d + n ≤ hi)
  | _, _ => False

/-- The condition on all elements of a string move, each in the memory after
    those before it. -/
def Copied (T : List Fn) (V : List Var) (rs : regset) (A : Abs) (n : Nat) : Nat → Val → Val → LCC.Mem → Prop
  | count+1, .Vptr sb so, .Vptr db d, m => ∀ cells m', Mem.loadbytes m sb (POfs.unsigned so) n = some cells →
      Mem.storebytes m db (POfs.unsigned d) cells = some m' →
      Movable T V rs m A n cells (.Vptr sb so) (.Vptr db d) ∧
        Copied T V rs A n count (.Vptr sb (POfs.add so (POfs.repr n))) (.Vptr db (POfs.add d (POfs.repr n))) m'
  | _, _, _, _ => True

/-- How many elements are moved. -/
def elements (rs : regset) (rep : Bool) : Nat :=
  if rep then match rs (.IR .RCX) with
    | .Vint n => n.toNat
    | _ => 0
  else 1

/-- The condition of one guarded line. -/
def Fair (T : List Fn) (V : List Var) (ge : genv) (rs : regset) (m : LCC.Mem) (A : Abs) (i : Asm.Instruction) : Prop :=
  match access i with
  | some (.load _ ch,a) => Readable V rs (width ch) (eval_addrmode64 ge a rs)
  | some (.store r ch,a) => Writable T V rs m A ch (rs (.IR r)) (eval_addrmode64 ge a rs)
  | none => (∀ r ∈ scalars i, Comparable V rs (rs (.IR r))) ∧
      (∀ x ∈ indirect i, Callable T (if x.2 then 0 else A.frame) A (rs (.IR x.1))) ∧
      (∀ a b, i = .Pcmpq_rr a b → Parted V (rs (.IR a)) (rs (.IR b))) ∧
      (∀ rep n, strings i = some (rep,n) →
        Copied T V rs A n.bytes (elements rs rep) (rs (.IR .RSI)) (rs (.IR .RDI)) m) ∧
      ∀ load r ch a, accessV i = some (load,r,ch,a) →
        if load then Readable V rs (width ch) (eval_addrmode64 ge a rs)
        else Writable T V rs m A ch (rs (.FR r)) (eval_addrmode64 ge a rs)

/-- If the next line is guarded, its condition holds. -/
def Guard (T : List Fn) (V : List Var) (ge : genv) : Asm.State → Prop
  | .State rs m => ∀ f k l A, site T (.State rs m) = some (f,k) → f.lines[k]? = some l → l.guard = true →
      l.abs = some A → Fair T V ge rs m A l.instr

/-- A table without guarded lines. -/
def closed (T : List Fn) : Bool := T.all fun f => f.lines.all fun l => !l.guard

theorem closed_guard {T V ge} (h : closed T = true) (st : Asm.State) : Guard T V ge st := by
  cases st with
  | State rs m =>
  intro f k l A hs hl hg
  unfold site at hs
  dsimp only at hs
  split at hs <;> try contradiction
  obtain ⟨g,hg',he⟩ := Option.map_eq_some_iff.mp hs
  cases he
  have := List.all_eq_true.mp (List.all_eq_true.mp h f (List.mem_of_find?_eq_some hg')) l
    (List.mem_of_getElem? hl)
  rw [hg] at this
  exact nomatch this

/-! ## Evaluation -/

/-- Facts of the caller, found through a return address. -/
def caller (T : List Fn) : Val → Option Abs
  | .Vptr c k =>
    match T.find? fun f => decide (f.block = c) with
    | some f => (f.lines[k.toNat]?).bind Line.abs
    | none => none
  | _ => none

/-- One step of the search for the function whose data has the n bytes at x. -/
def ascend (T : List Fn) (m : LCC.Mem) (b : LCC.Block) (x : Int) (n : Nat) (A : Abs) (o : Int) : Option (Option Abs) :=
  if o + A.area.1 ≤ x ∧ x + n ≤ o + A.area.2 then some none else
  if x < o + A.frame then none else
    ((Mem.loadv Mptr m (.Vptr b (BitVec.ofInt 64 (o + A.frame)))).bind (caller T)).map some

/-- Search the active functions, innermost first. -/
def walk (T : List Fn) (m : LCC.Mem) (b : LCC.Block) (x : Int) (n : Nat) : Nat → Abs → Int → Bool
  | 0, _, _ => false
  | fuel+1, A, o =>
    match ascend T m b x n A o with
    | some none => true
    | some (some B) => walk T m b x n fuel B (o + A.frame + 8)
    | none => false

theorem ascend_here {T : List Fn} {m : LCC.Mem} {b : LCC.Block} {x : Int} {n : Nat} {A : Abs} {o : Int}
    (h : ascend T m b x n A o = some none) : o + A.area.1 ≤ x ∧ x + n ≤ o + A.area.2 := by
  by_cases hc : o + A.area.1 ≤ x ∧ x + n ≤ o + A.area.2
  · exact hc
  · unfold ascend at h
    rw [if_neg hc] at h
    split at h
    · cases h
    · obtain ⟨_,_,he⟩ := Option.map_eq_some_iff.mp h
      cases he

theorem ascend_up {T : List Fn} {m : LCC.Mem} {b : LCC.Block} {x : Int} {n : Nat} {A B : Abs} {o : Int}
    (h : ascend T m b x n A o = some (some B)) : ∃ v,
      Mem.loadv Mptr m (.Vptr b (BitVec.ofInt 64 (o + A.frame))) = some v ∧ caller T v = some B := by
  unfold ascend at h
  split at h
  · cases h
  · split at h
    · cases h
    · obtain ⟨_,hc,he⟩ := Option.map_eq_some_iff.mp h
      cases he
      exact Option.bind_eq_some_iff.mp hc

theorem caller_inv {T : List Fn} {v : Val} {B : Abs} (h : caller T v = some B) :
    ∃ f ∈ T, ∃ k l, k < 2^64 ∧ v = .Vptr f.block (BitVec.ofNat 64 k) ∧ f.lines[k]? = some l ∧ l.abs = some B := by
  cases v with
  | Vptr c k =>
    unfold caller at h
    dsimp only at h
    split at h
    · next f hf =>
      obtain ⟨l,hl,hB⟩ := Option.bind_eq_some_iff.mp h
      have hb : decide (f.block = c) = true := List.find?_some (p := fun f : Fn => decide (f.block = c)) hf
      refine ⟨f,List.mem_of_find?_eq_some hf,k.toNat,l,k.isLt,?_,hl,hB⟩
      rw [of_decide_eq_true hb, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    · cases h
  | _ => cases h

theorem walk_sound {T : List Fn} {m : LCC.Mem} {b : LCC.Block} {x : Int} {n fuel : Nat} {A : Abs} {o : Int}
    (h : walk T m b x n fuel A o = true) : ∃ lo hi, Active T m b A o lo hi ∧ lo ≤ x ∧ x + n ≤ hi := by
  induction fuel generalizing A o with
  | zero => cases h
  | succ fuel ih =>
    rw [walk] at h
    split at h
    · next hs => exact ⟨o + A.area.1,o + A.area.2,.here,ascend_here hs⟩
    · next B hs =>
      obtain ⟨v,hret,hc⟩ := ascend_up hs
      obtain ⟨f,hf,k,l,hk,rfl,hl,hB⟩ := caller_inv hc
      obtain ⟨lo,hi,ha,hx⟩ := ih h
      exact ⟨lo,hi,.up hf hl hB hk hret ha,hx⟩
    · cases h

def global (V : List Var) (b : LCC.Block) : Bool := V.any fun x => decide (x.block = b)

theorem global_sound {V b} (h : global V b = true) : ∃ x ∈ V, x.block = b := by
  obtain ⟨x,hx,h⟩ := List.any_eq_true.mp h
  exact ⟨x,hx,of_decide_eq_true h⟩

def tame (V : List Var) : Val → Bool
  | .Vptr b _ => global V b
  | _ => true

theorem tame_sound {V v} (h : tame V v = true) : Tame V v := by
  cases v with
  | Vptr b o => exact global_sound h
  | _ => trivial

def readable (V : List Var) (sp : Val) (n : Nat) : Val → Bool
  | .Vptr b o => global V b ||
      match sp with
      | .Vptr b' _ => decide (b' = b ∧ POfs.unsigned o + n ≤ outer)
      | _ => false
  | _ => false

theorem readable_sound {V} {rs : regset} {n v} (h : readable V (rs (.IR .RSP)) n v = true) : Readable V rs n v := by
  cases v with
  | Vptr b o =>
    rcases Bool.or_eq_true_iff.mp h with h | h
    · exact .inl (global_sound h)
    · split at h <;> try contradiction
      next hs =>
      obtain ⟨rfl,hx⟩ := of_decide_eq_true h
      exact .inr ⟨⟨_,hs⟩,hx⟩
  | _ => exact nomatch h

def writable (T : List Fn) (V : List Var) (sp : Val) (m : LCC.Mem) (A : Abs) (ch : MemoryChunk) (v : Val) : Val → Bool
  | .Vptr b o => (global V b && (small ch || tame V v)) ||
      match sp with
      | .Vptr b' p => decide (b' = b) && walk T m b (POfs.unsigned o) (width ch) 1048576 A (POfs.unsigned p)
      | _ => false
  | _ => false

theorem writable_sound {T V} {rs : regset} {m A ch v a} (h : writable T V (rs (.IR .RSP)) m A ch v a = true) :
    Writable T V rs m A ch v a := by
  cases a with
  | Vptr b o =>
    rcases Bool.or_eq_true_iff.mp h with h | h
    · obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp h
      exact .inl ⟨global_sound h1,(Bool.or_eq_true_iff.mp h2).imp_right tame_sound⟩
    · split at h <;> try contradiction
      next hs =>
      obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp h
      obtain rfl := of_decide_eq_true h1
      obtain ⟨lo,hi,ha,hx⟩ := walk_sound h2
      exact .inr ⟨_,lo,hi,hs,ha,hx⟩
  | _ => exact nomatch h

def comparable (V : List Var) (sp : Val) : Val → Bool
  | .Vptr b o => global V b ||
      match sp with
      | .Vptr b' p => decide (b' = b ∧ POfs.unsigned p ≤ POfs.unsigned o ∧ POfs.unsigned o ≤ outer)
      | _ => false
  | _ => true

theorem comparable_sound {V} {rs : regset} {v} (h : comparable V (rs (.IR .RSP)) v = true) : Comparable V rs v := by
  cases v with
  | Vptr b o =>
    rcases Bool.or_eq_true_iff.mp h with h | h
    · exact .inl (global_sound h)
    · split at h <;> try contradiction
      next hs =>
      obtain ⟨rfl,hx⟩ := of_decide_eq_true h
      exact .inr ⟨_,hs,hx⟩
  | _ => trivial

def parted (V : List Var) : Val → Val → Bool
  | .Vptr b _, .Vptr b' _ => decide (b = b') || !joined V b || !joined V b'
  | _, _ => true

theorem parted_sound {V v u} (h : parted V v u = true) : Parted V v u := by
  unfold parted at h
  unfold Parted
  split at h
  · simpa [or_assoc] using h
  · trivial

def callable (T : List Fn) (args : Nat) (A : Abs) : Val → Bool
  | .Vptr b o =>
    match T.find? fun g => decide (g.block = b) with
    | some g => decide (o = POfs.zero ∧ g.args ≤ args ∧ Meets g A)
    | none => false
  | _ => false

theorem callable_sound {T args A v} (h : callable T args A v = true) : Callable T args A v := by
  cases v with
  | Vptr b o =>
    unfold callable at h
    dsimp only at h
    split at h <;> try contradiction
    next g hg =>
    have hb := List.find?_some (p := fun g : Fn => decide (g.block = b)) hg
    obtain ⟨h1,h2⟩ := of_decide_eq_true h
    exact ⟨g,List.mem_of_find?_eq_some hg,by rw [of_decide_eq_true hb, h1],h2⟩
  | _ => exact nomatch h

def tameCell (V : List Var) : Memval → Bool
  | .Fragment v _ _ => tame V v
  | _ => true

theorem tameCell_sound {V c} (h : tameCell V c = true) : TameCell V c := by
  cases c with
  | Fragment v => exact tame_sound h
  | _ => trivial

def movable (T : List Fn) (V : List Var) (sp : Val) (m : LCC.Mem) (A : Abs) (n : Nat) (cells : List Memval) :
    Val → Val → Bool
  | .Vptr sb so, .Vptr db d =>
    (global V sb || match sp with
      | .Vptr b p => decide (b = sb ∧ POfs.unsigned p ≤ POfs.unsigned so ∧ POfs.unsigned so + n ≤ outer)
      | _ => false) &&
    ((global V db && (global V sb || cells.all (tameCell V))) || match sp with
      | .Vptr b p => decide (b = db) && walk T m db (POfs.unsigned d) n 1048576 A (POfs.unsigned p)
      | _ => false)
  | _, _ => false

theorem movable_sound {T V} {rs : regset} {m A n cells u v} (h : movable T V (rs (.IR .RSP)) m A n cells u v = true) :
    Movable T V rs m A n cells u v := by
  cases u with
  | Vptr sb so =>
    cases v with
    | Vptr db d =>
      obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp h
      constructor
      · rcases Bool.or_eq_true_iff.mp h1 with h | h
        · exact .inl (global_sound h)
        · split at h <;> try contradiction
          next hs =>
          obtain ⟨rfl,h'⟩ := of_decide_eq_true h
          exact .inr ⟨_,hs,h'⟩
      · rcases Bool.or_eq_true_iff.mp h2 with h | h
        · obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp h
          exact .inl ⟨global_sound h1,(Bool.or_eq_true_iff.mp h2).imp global_sound
            fun h c hc => tameCell_sound (List.all_eq_true.mp h c hc)⟩
        · split at h <;> try contradiction
          next hs =>
          obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp h
          obtain rfl := of_decide_eq_true h1
          obtain ⟨lo,hi,ha,hx⟩ := walk_sound h2
          exact .inr ⟨_,lo,hi,hs,ha,hx⟩
    | _ => exact nomatch h
  | _ => exact nomatch h

def copied (T : List Fn) (V : List Var) (sp : Val) (A : Abs) (n : Nat) : Nat → Val → Val → LCC.Mem → Bool
  | count+1, .Vptr sb so, .Vptr db d, m =>
    match Mem.loadbytes m sb (POfs.unsigned so) n with
    | some cells =>
      match Mem.storebytes m db (POfs.unsigned d) cells with
      | some m' => movable T V sp m A n cells (.Vptr sb so) (.Vptr db d) &&
          copied T V sp A n count (.Vptr sb (POfs.add so (POfs.repr n))) (.Vptr db (POfs.add d (POfs.repr n))) m'
      | none => true
    | none => true
  | _, _, _, _ => true

theorem copied_sound {T V} {rs : regset} {A n count u v m}
    (h : copied T V (rs (.IR .RSP)) A n count u v m = true) : Copied T V rs A n count u v m := by
  induction count generalizing u v m with
  | zero => trivial
  | succ count ih =>
    cases u with
    | Vptr sb so =>
      cases v with
      | Vptr db d =>
        intro cells m' hl hs
        unfold copied at h
        rw [hl] at h
        dsimp only at h
        rw [hs] at h
        obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp h
        exact ⟨movable_sound h1,ih h2⟩
      | _ => trivial
    | _ => trivial

def fair (T : List Fn) (V : List Var) (ge : genv) (rs : regset) (m : LCC.Mem) (A : Abs) (i : Asm.Instruction) : Bool :=
  match access i with
  | some (.load _ ch,a) => readable V (rs (.IR .RSP)) (width ch) (eval_addrmode64 ge a rs)
  | some (.store r ch,a) => writable T V (rs (.IR .RSP)) m A ch (rs (.IR r)) (eval_addrmode64 ge a rs)
  | none => (scalars i).all (fun r => comparable V (rs (.IR .RSP)) (rs (.IR r))) &&
      (match indirect i with
      | some (r,b) => callable T (if b then 0 else A.frame) A (rs (.IR r))
      | none => true) &&
      (match i with
      | .Pcmpq_rr a b => parted V (rs (.IR a)) (rs (.IR b))
      | _ => true) &&
      (match strings i with
      | some (rep,n) => copied T V (rs (.IR .RSP)) A n.bytes (elements rs rep) (rs (.IR .RSI)) (rs (.IR .RDI)) m
      | none => true) &&
      match accessV i with
      | some (true,_,ch,a) => readable V (rs (.IR .RSP)) (width ch) (eval_addrmode64 ge a rs)
      | some (false,r,ch,a) => writable T V (rs (.IR .RSP)) m A ch (rs (.FR r)) (eval_addrmode64 ge a rs)
      | none => true

theorem fair_sound {T V ge rs m A i} (h : fair T V ge rs m A i = true) : Fair T V ge rs m A i := by
  unfold fair at h
  unfold Fair
  split at h
  · exact readable_sound h
  · exact writable_sound h
  · obtain ⟨h1,h4⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨h1,h5⟩ := Bool.and_eq_true_iff.mp h1
    obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp h1
    obtain ⟨h1,h3⟩ := Bool.and_eq_true_iff.mp h1
    refine ⟨fun r hr => comparable_sound (List.all_eq_true.mp h1 r hr),fun x hx => ?_,fun a b e => ?_,
      fun rep n e => ?_,fun load r ch a e => ?_⟩
    · rw [Option.mem_def.mp hx] at h3
      exact callable_sound h3
    · subst e
      exact parted_sound h2
    · rw [e] at h5
      exact copied_sound h5
    · rw [e] at h4
      cases load
      · exact writable_sound h4
      · exact readable_sound h4

/-- Decide the condition at one state. -/
def guarded (T : List Fn) (V : List Var) (ge : genv) : Asm.State → Bool
  | .State rs m =>
    match site T (.State rs m) with
    | some (f,k) =>
      match f.lines[k]? with
      | some ⟨i,some A,_,_,true⟩ => fair T V ge rs m A i
      | _ => true
    | none => true

theorem guarded_sound {T V ge st} (h : guarded T V ge st = true) : Guard T V ge st := by
  cases st with
  | State rs m =>
  intro f k l A hs hl hg hA
  obtain ⟨i,a,p,es,g⟩ := l
  cases hg
  cases hA
  unfold guarded at h
  dsimp only at h
  rw [hs] at h
  dsimp only at h
  rw [hl] at h
  exact fair_sound h

end LCC.Binary.Calls
