/- Expansion of ARM builtins into instructions with a semantics.

   `Asmexpand` turns builtins into the instructions that CompCert prints.
   Four kinds of them have no meaning in terms of the values of this model:

   * A block copy loads and stores words that may be partly undefined.
     `Pcopy` and `Pcopy_p` are a load and a store that move bytes.
   * A volatile access is an event. It stays a builtin whose address is in a
     register.
   * Thumb-2 has no `rsc`. CompCert uses `mvn` and `adc`, and relies on
     `mvn` to preserve the carry. The model of `mvn` forgets the flags.
   * Counting zeros, accesses in reversed byte order and barriers have no
     semantics in CompCert. They stay calls of external functions.

   The expansion here uses the instructions with a semantics. `render`
   replaces them by the text, and expansion is accepted only if the result
   is the output of `Asmexpand`. That `render` keeps the meaning of these
   instructions is an assumption about the processor, like the printer. -/
import LCC.ARM.Asmexpand
import LCC.ARM.Builtins

namespace LCC.ARM.Inline
open Asm Asmexpand Instruction Ireg ShiftOp Preg

/-! ## Builtins with a known meaning -/

/-- The two registers of a 64-bit result are different. -/
def arith : standard_builtin → List Arg → Result → Option Code
  | .BI_addl, [.BA_splitlong (.BA (.IR h)) (.BA (.IR l)),.BA_splitlong (.BA (.IR k)) (.BA (.IR m))],
      .BR_splitlong (.BR (.IR a)) (.BR (.IR b)) =>
    if a = b then none else
      some (withLow (b == h || b == k) b fun r => [Padds r l (SOreg m),Padc a h (SOreg k)])
  | .BI_subl, [.BA_splitlong (.BA (.IR h)) (.BA (.IR l)),.BA_splitlong (.BA (.IR k)) (.BA (.IR m))],
      .BR_splitlong (.BR (.IR a)) (.BR (.IR b)) =>
    if a = b then none else
      some (withLow (b == h || b == k) b fun r => [Psubs r l (SOreg m),Psbc a h (SOreg k)])
  | .BI_negl, [.BA_splitlong (.BA (.IR h)) (.BA (.IR l))],
      .BR_splitlong (.BR (.IR a)) (.BR (.IR b)) =>
    if a = b then none else
      some (withLow (b == h) b fun r => [Prsbs r l (SOimm 0),Prsc a h (SOimm 0)])
  | .BI_mull, [.BA (.IR x),.BA (.IR y)], .BR_splitlong (.BR (.IR a)) (.BR (.IR b)) =>
    if a = b then none else some [Pumull b a x y]
  | .BI_i16_bswap, [.BA (.IR x)], .BR (.IR y) => some [Prev y x,Pmov y (SOlsr y 16)]
  | .BI_i32_bswap, [.BA (.IR x)], .BR (.IR y) => some [Prev y x]
  | .BI_i64_bswap, [.BA_splitlong (.BA (.IR h)) (.BA (.IR l))],
      .BR_splitlong (.BR (.IR a)) (.BR (.IR b)) =>
    if a = b then none else some (withLow (b == l) b fun r => [Prev r h,Prev a l])
  | .BI_fsqrt, [.BA (.FR x)], .BR (.FR y) => some [Pfsqrt y x]
  | .BI_unreachable, [], _ => some []
  | _, _, _ => none

/-! ## Builtins without a meaning in CompCert -/

/-- `Asmexpand` has code for the builtin. The label is one that it can use. -/
def externalCode (cfg : Config) (lbl : Pos) (name : String) (args : List Arg) (res : Result) : Res Code :=
  if external name then inlineBuiltin cfg signature_main 0 lbl name args res
  else .error (msg ("ARM builtin outside of the verified expansion: " ++ name))

/-! ## Block copies -/

def smallCopy (al : Nat) (src dst : Ireg) (a b : Int32) (n : Nat) : Code :=
  if h : n ≥ 8 ∧ al ≥ 4 then Pcopy 8 src a dst b :: smallCopy al src dst (a+8) (b+8) (n-8)
  else if h : n ≥ 4 ∧ al ≥ 4 then Pcopy 4 src a dst b :: smallCopy al src dst (a+4) (b+4) (n-4)
  else if h : n ≥ 2 ∧ al ≥ 2 then Pcopy 2 src a dst b :: smallCopy al src dst (a+2) (b+2) (n-2)
  else if h : n ≥ 1 then Pcopy 1 src a dst b :: smallCopy al src dst (a+1) (b+1) (n-1)
  else []
termination_by n

def copyWidth (al : Int) : Nat := if al ≥ 4 then 4 else if al = 2 then 2 else 1

def largeCopy (cfg : Config) (lbl : Pos) (sz al : Int) (src dst : Ireg) : Code :=
  Asmgen.loadimm cfg IR14 (I32.repr (sz / copyWidth al))
    [Plabel lbl,Pcopy_p (copyWidth al) src dst,Pbne lbl]

def memcpy (cfg : Config) (lbl : Pos) (sz al : Int) (dst src : Arg) : Res Code := do
  if sz < 0 ∨ sz > I32.max_unsigned ∨ al ∉ ([1,2,4,8] : List Int) ∨ sz % al ≠ 0 then
    .error (msg "ARM memcpy size or alignment")
  else
    let s := if dst = .BA (.IR IR2) then IR3 else IR2
    if sz ≤ 32 then
      let d := if src = .BA (.IR IR3) then IR2 else IR3
      let (a,rs,os) ← smallArg cfg sz s src
      let (b,rd,od) ← smallArg cfg sz d dst
      return a ++ b ++ smallCopy al.toNat rs rd os od sz.toNat
    else
      let d := if s = IR2 then IR3 else IR2
      let a ← largeArg cfg s src
      let b ← largeArg cfg d dst
      return a ++ b ++ largeCopy cfg lbl sz al s d

/-! ## Instructions -/

/-- The address of a volatile access. -/
def access (base : Ireg) (ofs : Int32) : Arg :=
  if ofs = 0 then .BA (.IR base) else .BA_addptr (.BA (.IR base)) (.BA_int ofs)

def inline (cfg : Config) (lbl : Pos) (ef : ExternalFunction) (args : List Arg) (res : Result) : Res Code :=
  match ef, args with
  | .EF_annot .., _ | .EF_debug .., _ | .EF_inline_asm .., _ => .ok [Pbuiltin ef args res]
  | .EF_builtin name sg, _ =>
    match Builtins.known name sg with
    | some b =>
      match arith b args res with
      | some c => .ok c
      | none => .error (msg "malformed ARM builtin")
    | none => do
      let _ ← externalCode cfg lbl name args res
      return [Pbuiltin ef args res,Plabel lbl]
  | .EF_vload c, [addr] => do
    let (init,base,ofs) ← memAddress cfg c addr
    return init ++ [Pbuiltin (.EF_vload c) [access base ofs] res]
  | .EF_vstore c, [addr,src] => do
    let (init,base,ofs) ← memAddress cfg c addr
    return init ++ [Pbuiltin (.EF_vstore c) [access base ofs,src] res]
  | .EF_memcpy sz al, [dst,src] => memcpy cfg lbl sz al dst src
  | .EF_annot_val kind text ty, [arg] =>
    let annot := Pbuiltin (.EF_annot kind text [ty]) [arg] .BR_none
    match arg, res with
    | .BA (.IR a), .BR (.IR b) => .ok (annot :: if a = b then [] else [Pmov b (SOreg a)])
    | .BA (.FR a), .BR (.FR b) => .ok (annot :: if a = b then [] else [Pfcpyd b a])
    | _, _ => .error (msg "malformed ARM annotation")
  | _, _ => .error (msg "unexpected ARM builtin")

def lower (cfg : Config) (sg : Signature) (lbl : Pos) : Instruction → Res Code
  | .Pbuiltin ef args res => inline cfg lbl ef args res
  | i => expand_instruction cfg sg 0 lbl i

/-- The labels that a loop can use are those of `Asmexpand`. -/
def lower_code (cfg : Config) (sg : Signature) : Code → Pos → Res Code
  | [], _ => .ok []
  | i :: code, lbl => do
    let a ← lower cfg sg lbl i
    let k ← lower_code cfg sg code lbl.succ.succ
    return a ++ k

def lower_function (cfg : Config) (f : Asm.Function) : Res Asm.Function := do
  let body ← lower_code cfg f.fn_sig f.fn_code (fresh f.fn_code)
  return ⟨f.fn_sig,fixup_arguments cfg .incoming f.fn_sig ++ body⟩

/-! ## Rendering -/

def copyText (w : Nat) (s : Ireg) (a : Int32) (d : Ireg) (b : Int32) : Code :=
  match w with
  | 8 => [Pfldd .FR7 s a,Pfstd .FR7 d b]
  | 4 => [Pldr IR14 s (SOimm a),Pstr IR14 d (SOimm b)]
  | 2 => [Pldrh IR14 s (SOimm a),Pstrh IR14 d (SOimm b)]
  | _ => [Pldrb IR14 s (SOimm a),Pstrb IR14 d (SOimm b)]

def copyPostText (w : Nat) (s d : Ireg) : Code :=
  let (load,store) := match w with
    | 4 => (Pldr_p IR12 s (SOimm 4),Pstr_p IR12 d (SOimm 4))
    | 2 => (Pldrh_p IR12 s (SOimm 2),Pstrh_p IR12 d (SOimm 2))
    | _ => (Pldrb_p IR12 s (SOimm 1),Pstrb_p IR12 d (SOimm 1))
  [load,Psubs IR14 IR14 (SOimm 1),store]

def found : Res Code → Code
  | .ok c => c
  | .error _ => []

/-- The text of an instruction. -/
def render (cfg : Config) : Instruction → Code
  | .Pcopy w s a d b => copyText w s a d b
  | .Pcopy_p w s d => copyPostText w s d
  | .Prsc r a (SOimm n) =>
    if cfg.thumb ∧ n = 0 then [Pmvn r (SOreg a),Padc r r (SOimm 0)] else [Prsc r a (SOimm n)]
  | .Pbuiltin (.EF_vload c) [.BA (.IR b)] res => found (vload cfg c b 0 res)
  | .Pbuiltin (.EF_vload c) [.BA_addptr (.BA (.IR b)) (.BA_int o)] res => found (vload cfg c b o res)
  | .Pbuiltin (.EF_vstore c) [.BA (.IR b),src] _ => found (vstore cfg c b 0 src)
  | .Pbuiltin (.EF_vstore c) [.BA_addptr (.BA (.IR b)) (.BA_int o),src] _ => found (vstore cfg c b o src)
  | i => [i]

def renderCode (cfg : Config) : Code → Code
  | .Pbuiltin (.EF_builtin name _) args res :: .Plabel lbl :: k =>
    found (externalCode cfg lbl name args res) ++ renderCode cfg k
  | i :: k => render cfg i ++ renderCode cfg k
  | [] => []

def renderFunction (cfg : Config) (f : Asm.Function) : Asm.Function := ⟨f.fn_sig,renderCode cfg f.fn_code⟩

def renderDef (cfg : Config) : Ident × Globdef Asm.Fundef Unit → Ident × Globdef Asm.Fundef Unit
  | (id,.Gfun (.Internal f)) => (id,.Gfun (.Internal (renderFunction cfg f)))
  | d => d

/-- The program that is printed. -/
def renderProgram (cfg : Config) (p : Asm.Program) : Asm.Program :=
  ⟨p.prog_defs.map (renderDef cfg),p.prog_public,p.prog_main⟩

end LCC.ARM.Inline
