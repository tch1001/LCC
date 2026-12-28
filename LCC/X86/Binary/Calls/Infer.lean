/- Propose the certificates of all functions by forward data flow in each
   function and a fixed point over the promises between them. Nothing here
   is trusted: the result is checked line by line afterwards. -/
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
  clean := A.clean.filter (· ∈ B.clean)
  spill := A.spill.filter (· ∈ B.spill)
  area := A.area
  short := A.short.filter (· ∈ B.short)
  stale := A.stale || B.stale
  wide := A.wide.filterMap fun x => (B.wide.find? fun y => decide (y.1 = x.1)).map fun y => (x.1,min x.2 y.2)

/-- The data of a frame whose address may be taken: from the least offset of
    an address computed from RSP, other than the back link, to the end. -/
def area (code : Asm.code) (frame : Nat) : Nat × Nat :=
  let taken := code.filterMap fun
    | .Pleaq _ (.Addrmode b x (.inl d)) =>
      if b = some .RSP ∧ ¬ (x = none ∧ d = frame + 8) then some d.toNat else none
    | _ => none
  match taken with
  | [] => (0,0)
  | d :: ds => (ds.foldl min d,frame)

/-- Whether the compared addresses are not known to be clean, or may be
    constants which share bytes. -/
def unsettled (joins : Bool) (A : Abs) (i : Asm.Instruction) : Bool :=
  (sources i).any (fun r => decide (num r ∉ A.clean ∧ num r ∉ A.plain)) ||
    match i with
    | .Pcmpq_rr a b => joins && decide (num a ∉ A.plain ∧ num b ∉ A.plain)
    | _ => false

/-- Truncation of the index of a jump table, whose upper half is not known to
    be zero. The run decides. -/
def narrows (facts : Option Abs) (i : Asm.Instruction) (next : Option Asm.Instruction) : Bool :=
  match facts, i, next with
  | some A, .Pmovls_rr d, some (.Pjmptbl r _) => decide (d = r ∧ num d ∉ A.short)
  | _, _, _ => false

/-- Whether a line is accepted only under a condition on the run. `joins`
    says that some constants share bytes. -/
def needs (joins : Bool) (facts : Option Abs) (i : Asm.Instruction) : Bool :=
  match facts, access i with
  | none, _ => false
  | some A, none => (indirect i).isSome || (strings i).isSome || 
      ((scalars i).any (fun r => decide (num r ∉ A.plain)) && unsettled joins A i) ||
    match accessV i with
    | some (load,_,ch,.Addrmode _ _ (.inr _)) => !load && !small ch
    | some (load,_,ch,.Addrmode b x (.inl o)) =>
      !(decide (b = some .RSP ∧ x = none ∧ 0 ≤ o) || decide (b = some .RAX ∧ x = none ∧ A.link = true ∧ load = true) ||
        (load || small ch) && ((parts (.Addrmode b x (.inl o))).all fun r => decide (num r ∈ A.clean)) ||
        decide (A.Aimed (width ch) (.Addrmode b x (.inl o))))
    | none => false
  | some _, some (_,.Addrmode _ _ (.inr _)) => false
  | some A, some (x,.Addrmode b none (.inl o)) =>
    !(decide (b = some .RSP ∧ 0 ≤ o) || decide (b = some .RAX ∧ A.link = true) || direct A x b.toList ||
      decide (A.Aimed (width (chunk x)) (.Addrmode b none (.inl o))))
  | some A, some (x,a) => !direct A x (parts a)
where
  chunk : Access → MemoryChunk
    | .load _ ch | .store _ ch => ch
  direct (A : Abs) (x : Access) (rs : List Ireg) : Bool :=
    rs.all (fun r => decide (num r ∈ A.clean)) &&
      match x with
      | .load .. => true
      | .store r ch => small ch || decide (num r ∈ A.clean)

/-- The same for a copy of bytes by two lines. -/
def needsPair (facts : Option Abs) (i i' : Asm.Instruction) : Bool :=
  match facts, AsmexpandProof.Raw.pair i i' with
  | some A, some (_,a,b,n) => !decide (A.Sourced n a ∧ A.Targeted n a b)
  | _, _ => false

/-- What callers guarantee to a function, and what it guarantees to them. -/
structure Promise where
  id : Ident
  given : List Reg
  brief : List Reg
  result : Yield
  /-- An external function or variable. -/
  outside : Bool := false
  /-- Registers which hold addresses of data of active frames, with the
      number of bytes from there to the end of the data. -/
  wide : List (Reg × Nat) := []
  deriving DecidableEq

/-- The size of a range about which nothing is known yet. No frame is so
    large. -/
def unbounded : Nat := 2^32

def promised (P : List Promise) (id : Ident) : Yield :=
  match P.find? fun p => decide (p.id = id) with
  | some p => p.result
  | none => .outside

/-- What every function of the program guarantees. -/
def shared (P : List Promise) : Yield := ⟨P.all fun p => p.outside || p.result.clean,P.all fun p => p.outside || p.result.short⟩

/-- Facts passed to each successor, by instruction index. -/
def flow (P : List Promise) (marks : Nat → Bool) (code : Asm.code) (k : Nat) (A : Abs) (i : Asm.Instruction) : List (Nat × Abs) :=
  let tidy (B : Abs) := { B with
    plain := B.plain.eraseDups
    clean := B.clean.eraseDups
    short := B.short.eraseDups
    spill := B.spill.filter fun o => decide (o + 8 ≤ B.area.1 ∨ B.area.2 ≤ o)
    wide := (B.wide.map Prod.fst).eraseDups.filterMap fun r => B.wide.find? fun x => decide (x.1 = r) }
  let next (B : Abs) := [(k+1,tidy B)]
  if marks k then
    match (code[k+1]?).bind (AsmexpandProof.Raw.pair i) with
    | some (r,a,b,w) => ((Size.of w).map fun n => (k+2,tidy (A.through r n a b))).toList
    | none => []
  else
  let goto (l : label) := ((label_pos l 0 code).map fun t => (t.toNat,A)).toList
  match control i with
  | some (.enter n) => next { A with
      frame := n.toNat, area := area code n.toNat, stale := false, wide := A.wide.filter (·.1 ≠ rsp) }
  | some (.leave _) => next A.released
  | some (.jump l) => goto l
  | some (.branch _ l) => goto l ++ next A
  | some (.call id _) => next (A.called (promised P id))
  | some (.callAny _ _) => next (A.called (shared P))
  | some _ => []
  | none =>
    match access i with
    | some (.load d ch,.Addrmode (some .RSP) none (.inl o)) => next (A.loaded ch d (some o.toNat))
    | some (.store r ch,.Addrmode (some .RSP) none (.inl o)) => next (A.stored ch r o.toNat)
    | some (.load d ch,a) =>
      match a with
      | .Addrmode _ _ (.inr _) => next (A.fetched ch d)
      | a => next (if (parts a).all fun r => decide (num r ∈ A.clean) then A.fetched ch d else A.loaded ch d none)
    | some (.store ..,_) => next A.fresh
    | none =>
      match i with
      | .Pleaq d (.Addrmode none none (.inr _)) => next (A.located d)
      | .Pmovls_rr d =>
        next (({ A with short := (if narrows (some A) i code[k+1]? then [num d] else []) ++ A.short } : Abs).after i [])
      | .Pmov_rs d id =>
        next (if P.any fun p => decide (p.id = id) && p.outside then A.loaded .Mint64 d none else A.fetched .Mint64 d)
      | .Pjmptbl _ tbl => tbl.flatMap fun l => ((label_pos l 0 code).map fun t => (t.toNat,A.tabled)).toList
      | .Prep_movsl => next (A.moved true)
      | .Pmovsw | .Pmovsb => next (A.moved false)
      | _ =>
        match accessV i with
        | some (false,_,ch,.Addrmode (some .RSP) none (.inl o)) => next (A.spilled ch o.toNat)
        | some _ => next A.fresh
        | none =>
          match lower i with
          | some ops => next (A.after i ops)
          | none => if (pooled i).isSome then next A else []

abbrev FactTable := Array (Option Abs)

/-- One pass over the code. The flag records a change. -/
def sweep (P : List Promise) (marks : Nat → Bool) (code : Asm.code) (facts : FactTable) : FactTable × Bool :=
  code.zipIdx.foldl (fun (st : FactTable × Bool) ik =>
    match st.1[ik.2]? with
    | some (some A) => (flow P marks code ik.2 A ik.1).foldl (fun st kB =>
        match st.1[kB.1]? with
        | some none => (st.1.setIfInBounds kB.1 (some kB.2),true)
        | some (some B) =>
          let C := B.join kB.2
          if C = B then st else (st.1.setIfInBounds kB.1 (some C),true)
        | none => st) st
    | _ => st) (facts,false)

def settleFacts (P : List Promise) (marks : Nat → Bool) (code : Asm.code) : Nat → FactTable → FactTable
  | 0, facts => facts
  | fuel+1, facts =>
    match sweep P marks code facts with
    | (facts,true) => settleFacts P marks code fuel facts
    | (facts,false) => facts

def infer (P : List Promise) (marks : Nat → Bool) (given brief : List Reg) (code : Asm.code)
    (wide : List (Reg × Nat) := []) : List (Option Abs) :=
  (settleFacts P marks code (code.length + 32)
    ((Array.replicate code.length none).setIfInBounds 0 (some (.entry given brief wide)))).toList

inductive Goal where
  | function (id : Ident) | any | caller
  deriving DecidableEq

/-- The facts at each transfer to another function, and at each return. -/
def leaves (code : Asm.code) (facts : List (Option Abs)) : List (Goal × Bool × Abs) :=
  (code.zip facts).filterMap fun
    | (.Pcall_s id _,some A) => some (.function id,false,A)
    | (.Pjmp_s id _,some A) => some (.function id,true,A)
    | (.Pcall_r _ _,some A) => some (.any,false,A)
    | (.Pjmp_r _ _,some A) => some (.any,true,A)
    | (.Pret,some A) => some (.caller,true,A)
    | _ => none

/-- Remove what some call or return does not support. An indirect call may
    reach every function in `taken`. -/
def weaken (main : Ident) (taken : List Ident) (P : List Promise) (all : List (Ident × List (Goal × Bool × Abs))) : List Promise :=
  P.map fun p => if p.outside then p else {
    id := p.id
    given := p.given.filter fun r => all.all fun g => g.2.all fun x =>
      !(decide (x.1 = .function p.id) || decide (x.1 = .any ∧ p.id ∈ taken)) || r ∈ x.2.2.clean
    brief := if p.id = main then [] else p.brief.filter fun r => all.all fun g => g.2.all fun x =>
      !(decide (x.1 = .function p.id) || decide (x.1 = .any ∧ p.id ∈ taken)) || r ∈ x.2.2.short
    wide := if p.id = main then [] else p.wide.filterMap fun r =>
      let least := all.foldl (fun n g => g.2.foldl (fun n x =>
        if decide (x.1 = .function p.id) || decide (x.1 = .any ∧ p.id ∈ taken) then
          match x.2.2.wide.find? fun y => decide (y.1 = r.1) with
          | some y => min n y.2
          | none => 0
        else n) n) r.2
      -- A range which shrinks a second time is given up, so that the
      -- number of rounds stays bounded.
      if least = 0 ∨ (least < r.2 ∧ r.2 ≠ unbounded) then none else some (r.1,least)
    result :=
      let holds (kind : Yield → Bool) (facts : Abs → List Reg) := kind p.result && all.all fun g =>
        g.1 ≠ p.id || g.2.all fun x => !x.2.1 ||
          match x.1 with
          | .function id => kind (promised P id)
          | .any => kind (shared P)
          | .caller => (0 : Reg) ∈ facts x.2.2
      ⟨holds Yield.clean Abs.clean,holds Yield.short Abs.short⟩ }

def fixpoint (marks : Ident → Nat → Bool) (main : Ident) (taken : List Ident) (codes : List (Ident × Asm.code)) : Nat → List Promise → List Promise
  | 0, P => P
  | fuel+1, P =>
    let P' := weaken main taken P (codes.map fun c =>
      let (given,brief,wide) := match P.find? fun p => decide (p.id = c.1) with
        | some p => (p.given,p.brief,p.wide)
        | none => ([],[],[])
      (c.1,leaves c.2 (infer P (marks c.1) given brief c.2 wide)))
    if P' = P then P else fixpoint marks main taken codes fuel P'

/-- Bytes of stack arguments read through the back link. -/
def argumentBytes (code : Asm.code) (facts : List (Option Abs)) : Nat :=
  let read (i : Asm.Instruction) : Option (MemoryChunk × Addrmode) :=
    match access i with
    | some (.load _ ch,a) => some (ch,a)
    | some _ => none
    | none => (accessV i).bind fun x => if x.1 then some x.2.2 else none
  (code.zip facts).foldl (fun n i =>
    match read i.1, i.2 with
    | some (ch,.Addrmode (some .RAX) none (.inl o)), some A =>
      if A.link then max n (o.toNat + width ch) else n
    | _, _ => n) 0

/-- The proposal for one function. -/
structure Proposal where
  id : Ident
  given : List Reg
  brief : List Reg
  result : Yield
  facts : List (Option Abs)
  wide : List (Reg × Nat) := []

/-- The code of all internal functions. -/
def codes (p : Asm.program) : List (Ident × Asm.code) :=
  p.prog_defs.filterMap fun d => match d.2 with
    | .Gfun (.Internal fn) => some (d.1,fn.fn_code)
    | _ => none

/-- Symbols whose address an initializer contains. -/
def exported (p : Asm.program) : List Ident :=
  p.prog_defs.flatMap fun d => match d.2 with
    | .Gvar v => v.gvar_init.filterMap fun
      | .Init_addrof id _ => some id
      | _ => none
    | _ => []

/-- Symbols whose address the program uses other than in a direct call. -/
def taken (p : Asm.program) : List Ident :=
  exported p ++ (codes p).flatMap fun c => c.2.filterMap fun
    | .Pmov_rs _ id => some id
    | .Pleaq _ (.Addrmode _ _ (.inr (id,_))) => some id
    | _ => none

/-- External functions, which may return an address in the stack, and
    variables which the program only declares. -/
def outsiders (p : Asm.program) : List Promise :=
  p.prog_defs.filterMap fun d => match d.2 with
    | .Gfun (.External (.EF_external _ sg)) =>
      some ⟨d.1,[],[],if sg.sig_res = .Xptr then {} else .outside,true,[]⟩
    | .Gvar g => if g.gvar_init.isEmpty then some ⟨d.1,[],[],{},true,[]⟩ else none
    | _ => none

def proposals (p : Asm.program) (marks : Ident → Nat → Bool := fun _ _ => false) : List Proposal :=
  let codes := codes p
  let all : List Reg := (List.finRange 16).filter (· ≠ rsp)
  let P := fixpoint marks p.prog_main (taken p) codes (64 * codes.length + 1)
    (outsiders p ++ codes.map fun c => ⟨c.1,all,all,⟨true,true⟩,false,all.map fun r => (r,unbounded)⟩)
  (P.filter (!·.outside)).map fun p => ⟨p.id,p.given,p.brief,p.result,
    match codes.find? fun c => decide (c.1 = p.id) with
    | some c => infer P (marks p.id) p.given p.brief c.2 p.wide
    | none => [],p.wide⟩

end LCC.Binary.Calls
