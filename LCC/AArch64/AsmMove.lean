/- Register and PC semantics of the move-wide and OR-immediate instructions. -/
import LCC.AArch64.Asm

namespace LCC.AArch64.Asm

def Isize.width : Isize → Nat
  | .W => 32
  | .X => 64

def Isize.value : (sz : Isize) → BitVec sz.width → Val
  | .W, x => .Vint x
  | .X, x => .Vlong x

def insert16 {w : Nat} (x : BitVec w) (f : BitVec 16) (p : Nat) : BitVec w :=
  let mask := ((BitVec.allOnes 16).setWidth w) <<< p
  (x &&& ~~~mask) ||| ((f.setWidth w) <<< p)

def insert_in_reg : Isize → Val → BitVec 16 → Nat → Val
  | .W, .Vint x, f, p => .Vint (insert16 x f p)
  | .X, .Vlong x, f, p => .Vlong (insert16 x f p)
  | _, _, _, _ => .Vundef

def write (rs : Regset) (dst : Preg) (v : Val) := nextinstr (set rs dst v)

/-- The exact subset used to materialize integer constants. An unhandled
    instruction returns none for dispatch to other instruction families. -/
def exec_move (i : Instruction) (rs : Regset) : Option Regset :=
  match i with
  | .Pmovz sz rd f p => some (write rs (.IR rd) (sz.value (f.setWidth sz.width <<< p)))
  | .Pmovn sz rd f p => some (write rs (.IR rd) (sz.value (~~~(f.setWidth sz.width <<< p))))
  | .Pmovk sz rd f p => some (write rs (.IR rd) (insert_in_reg sz (rs (.IR rd)) f p))
  | .Porrimm .W rd r1 n => some (write rs (.IR rd) (Val.or (ir0w rs r1) (.Vint (I32.repr n))))
  | .Porrimm .X rd r1 n => some (write rs (.IR rd) (Val.orl (ir0x rs r1) (.Vlong (I64.repr n))))
  | _ => none

/-- Consume an instruction prefix with the actual program-counter updates. -/
inductive Executes (exec : Instruction → Regset → Option Regset) :
    Code → Regset → Code → Regset → Prop where
  | done (k rs) : Executes exec k rs k rs
  | step {i c k rs rs' rs''} (h : exec i rs = some rs') (tail : Executes exec c rs' k rs'') :
      Executes exec (i :: c) rs k rs''

structure Effect (rs : Regset) (rd : Ireg) (v : Val) (rs' : Regset) : Prop where
  result : rs' (.IR rd) = v
  preserved : ∀ p, p ≠ .PC → p ≠ .IR rd → rs' p = rs p

theorem write_effect (rs : Regset) (rd : Ireg) (v : Val) :
    Effect rs rd v (write rs (.IR rd) v) := by
  constructor
  · simp [write, nextinstr, set]
  · intro p hne hne'
    simp [write, nextinstr, set, hne, hne']

theorem Effect.trans {rs t u : Regset} {rd : Ireg} {x y : Val}
    (h : Effect rs rd x t) (h' : Effect t rd y u) : Effect rs rd y u :=
  ⟨h'.result, fun p a b => (h'.preserved p a b).trans (h.preserved p a b)⟩

end LCC.AArch64.Asm
