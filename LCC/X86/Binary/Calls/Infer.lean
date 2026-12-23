/- Propose the certificate of a function by forward data flow. Nothing
   here is trusted: the result is checked line by line afterwards. -/
import LCC.X86.Binary.Calls.Static

namespace LCC.Binary.Calls

open Asm

def Abs.join (A B : Abs) : Abs where
  frame := A.frame
  saved := A.saved.filter (· ∈ B.saved)
  kept := A.kept.filter (· ∈ B.kept)
  link := A.link && B.link
  slot := if A.slot = B.slot then A.slot else none
  plain := A.plain.filter (· ∈ B.plain)

/-- Facts passed to each successor, by instruction index. -/
def flow (code : Asm.code) (k : Nat) (A : Abs) (i : Asm.Instruction) : List (Nat × Abs) :=
  let next (B : Abs) := [(k+1,B)]
  let goto (l : label) := ((label_pos l 0 code).map fun t => (t.toNat,A)).toList
  match control i with
  | some (.enter n) => next { A with frame := n.toNat }
  | some (.leave _) => next { A with frame := 0, saved := [], slot := none }
  | some (.jump l) => goto l
  | some (.branch _ l) => goto l ++ next A
  | some (.call ..) => next A.called
  | some _ => []
  | none =>
    match access i with
    | some (.load d ch,.Addrmode (some b) none (.inl o)) =>
      next (A.loaded ch d (if b = .RSP then some o.toNat else none))
    | some (.store r ch,.Addrmode _ _ (.inl o)) => next (A.stored ch r o.toNat)
    | some _ => []
    | none =>
      match lower i with
      | some ops => next (A.after i ops)
      | none => []

/-- One pass over the code. The flag records a change. -/
def sweep (code : Asm.code) (facts : Array (Option Abs)) : Array (Option Abs) × Bool :=
  code.zipIdx.foldl (fun (st : Array (Option Abs) × Bool) ik =>
    match st.1[ik.2]? with
    | some (some A) => (flow code ik.2 A ik.1).foldl (fun st kB =>
        match st.1[kB.1]? with
        | some none => (st.1.setIfInBounds kB.1 (some kB.2),true)
        | some (some B) =>
          let C := B.join kB.2
          if C = B then st else (st.1.setIfInBounds kB.1 (some C),true)
        | none => st) st
    | _ => st) (facts,false)

def settleFacts (code : Asm.code) : Nat → Array (Option Abs) → Array (Option Abs)
  | 0, facts => facts
  | fuel+1, facts =>
    match sweep code facts with
    | (facts,true) => settleFacts code fuel facts
    | (facts,false) => facts

def infer (code : Asm.code) : List (Option Abs) :=
  (settleFacts code (code.length + 32)
    ((Array.replicate code.length none).setIfInBounds 0 (some .entry))).toList

/-- Bytes of stack arguments read through the back link. -/
def argumentBytes (code : Asm.code) : Nat :=
  code.foldl (fun n i =>
    match access i with
    | some (.load _ ch,.Addrmode (some .RAX) none (.inl o)) => max n (o.toNat + width ch)
    | _ => n) 0

end LCC.Binary.Calls
