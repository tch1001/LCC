/- Inline ARM builtins from arm/Asmexpand.ml. -/
import LCC.ARM.ExpandMemory

namespace LCC.ARM.Asmexpand
open Asm Instruction Ireg ShiftOp

/-- Before allocating a variadic frame we push the four core argument
    registers. Negative base-ABI word indices address their saved copies. -/
def nextArg : List Typ → Int → Int
  | [], n => 4 * (n + 4)
  | t :: ts, n => nextArg ts (placeSF false t ⟨0,0,n⟩).2.ofs

def vaStart (cfg : Config) (sg : Signature) (stack : Int32) (r : Ireg) : Res Code :=
  if sg.sig_cc.cc_vararg.isNone then .error (msg "va_start in fixed ARM function")
  else
    let n := I32.repr (nextArg (proj_sig_args sg) (-4))
    .ok (addImmediate cfg IR14 IR13 (n+stack) ++ [Pstr IR14 r (SOimm 0)])

def withLow (conflict : Bool) (lo : Ireg) (emit : Ireg → Code) : Code :=
  if conflict then emit IR14 ++ [Pmov lo (SOreg IR14)] else emit lo

def countZeros (src dst : Ireg) (width : Int32) : Code :=
  [Psub IR14 src (SOimm 1), Pmvn dst (SOreg src), Pand dst IR14 (SOreg dst),
   Pclz dst dst, Prsb dst dst (SOimm width)]

set_option maxHeartbeats 800000 in
def inlineBuiltin (cfg : Config) (sg : Signature) (stack : Int32) (lbl : Pos)
    (name : String) (args : List Arg) (res : Result) : Res Code :=
  match name, args, res with
  | "__builtin_bswap64", [.BA_splitlong (.BA (.IR h)) (.BA (.IR l))],
      .BR_splitlong (.BR (.IR a)) (.BR (.IR b)) =>
    .ok (withLow (b == l) b fun r => [Prev r h, Prev a l])
  | "__builtin_bswap", [.BA (.IR x)], .BR (.IR y)
  | "__builtin_bswap32", [.BA (.IR x)], .BR (.IR y) => .ok [Prev y x]
  -- CompCert prints `rev16`. That is wrong for arguments of 2^16 and more, which
  -- its semantics takes modulo 2^16; nothing in Mach excludes them.
  | "__builtin_bswap16", [.BA (.IR x)], .BR (.IR y) => .ok [Prev y x, Pmov y (SOlsr y 16)]
  | "__builtin_clz", [.BA (.IR x)], .BR (.IR y)
  | "__builtin_clzl", [.BA (.IR x)], .BR (.IR y) => .ok [Pclz y x]
  | "__builtin_clzll", [.BA_splitlong (.BA (.IR h)) (.BA (.IR l))], .BR (.IR y) =>
    .ok [Pclz IR14 l, Pcmp h (SOimm 0), Pmovite .TCeq IR14 (SOreg IR14) (SOimm 0),
      Pclz y h, Padd y y (SOreg IR14)]
  | "__builtin_ctz", [.BA (.IR x)], .BR (.IR y)
  | "__builtin_ctzl", [.BA (.IR x)], .BR (.IR y) => .ok (countZeros x y 32)
  | "__builtin_ctzll", [.BA_splitlong (.BA (.IR h)) (.BA (.IR l))], .BR (.IR y) =>
    .ok ([Pcmp l (SOimm 0), Pbne lbl] ++ countZeros h y 64 ++ [Pb lbl.succ, Plabel lbl] ++
         countZeros l y 32 ++ [Plabel lbl.succ])
  | "__builtin_fsqrt", [.BA (.FR x)], .BR (.FR y)
  | "__builtin_sqrt", [.BA (.FR x)], .BR (.FR y) => .ok [Pfsqrt y x]
  | "__builtin_negl", [.BA_splitlong (.BA (.IR h)) (.BA (.IR l))],
      .BR_splitlong (.BR (.IR a)) (.BR (.IR b)) =>
    .ok (withLow (b == h) b fun r =>
      Prsbs r l (SOimm 0) :: if cfg.thumb then [Pmvn a (SOreg h), Padc a a (SOimm 0)]
        else [Prsc a h (SOimm 0)])
  | "__builtin_addl", [.BA_splitlong (.BA (.IR h)) (.BA (.IR l)),
                        .BA_splitlong (.BA (.IR k)) (.BA (.IR m))],
      .BR_splitlong (.BR (.IR a)) (.BR (.IR b)) =>
    .ok (withLow (b == h || b == k) b fun r => [Padds r l (SOreg m), Padc a h (SOreg k)])
  | "__builtin_subl", [.BA_splitlong (.BA (.IR h)) (.BA (.IR l)),
                        .BA_splitlong (.BA (.IR k)) (.BA (.IR m))],
      .BR_splitlong (.BR (.IR a)) (.BR (.IR b)) =>
    .ok (withLow (b == h || b == k) b fun r => [Psubs r l (SOreg m), Psbc a h (SOreg k)])
  | "__builtin_mull", [.BA (.IR x),.BA (.IR y)],
      .BR_splitlong (.BR (.IR hi)) (.BR (.IR lo)) => .ok [Pumull lo hi x y]
  | "__builtin_read16_reversed", [.BA (.IR a)], .BR (.IR r) =>
    .ok [Pldrh r a (SOimm 0), Prev16 r r]
  | "__builtin_read32_reversed", [.BA (.IR a)], .BR (.IR r) =>
    .ok [Pldr r a (SOimm 0), Prev r r]
  | "__builtin_write16_reversed", [.BA (.IR a),.BA (.IR r)], _ =>
    .ok [Prev16 IR14 r, Pstrh IR14 a (SOimm 0)]
  | "__builtin_write32_reversed", [.BA (.IR a),.BA (.IR r)], _ =>
    .ok [Prev IR14 r, Pstr IR14 a (SOimm 0)]
  | "__builtin_membar", [], _ | "__builtin_unreachable", [], _ => .ok []
  | "__builtin_dmb", [], _ => .ok [Pdmb]
  | "__builtin_dsb", [], _ => .ok [Pdsb]
  | "__builtin_isb", [], _ => .ok [Pisb]
  | "__builtin_va_start", [.BA (.IR r)], _ => vaStart cfg sg stack r
  | "__builtin_nop", [], _ => .ok [Pnop]
  | _, _, _ => .error (msg ("unrecognized or malformed ARM builtin " ++ name))

/-- Builtins without a meaning in CompCert, which are external functions for
    the semantics. `va_start` is not here: it depends on the frame of its
    function. -/
def external (name : String) : Bool :=
  ["__builtin_clz","__builtin_clzl","__builtin_clzll","__builtin_ctz","__builtin_ctzl","__builtin_ctzll",
   "__builtin_read16_reversed","__builtin_read32_reversed","__builtin_write16_reversed",
   "__builtin_write32_reversed","__builtin_membar","__builtin_dmb","__builtin_dsb","__builtin_isb",
   "__builtin_nop"].contains name

def expandBuiltin (cfg : Config) (sg : Signature) (stack : Int32) (lbl : Pos)
    (ef : ExternalFunction) (args : List Arg) (res : Result) : Res Code :=
  match ef, args with
  | .EF_builtin name _, _ => inlineBuiltin cfg sg stack lbl name args res
  | .EF_vload c, [addr] => do
    let (init,base,ofs) ← memAddress cfg c addr
    return init ++ (← vload cfg c base ofs res)
  | .EF_vstore c, [addr,src] => do
    let (init,base,ofs) ← memAddress cfg c addr
    return init ++ (← vstore cfg c base ofs src)
  | .EF_memcpy sz al, [dst,src] => memcpy cfg lbl sz al dst src
  | .EF_annot_val kind text ty, [arg] =>
    let annot := Pbuiltin (.EF_annot kind text [ty]) [arg] .BR_none
    match arg, res with
    | .BA (.IR a), .BR (.IR b) =>
      .ok (annot :: if a = b then [] else [Pmov b (SOreg a)])
    | .BA (.FR a), .BR (.FR b) =>
      .ok (annot :: if a = b then [] else [Pfcpyd b a])
    | _, _ => .error (msg "malformed ARM annotation")
  | .EF_annot .., _ | .EF_debug .., _ | .EF_inline_asm .., _ => .ok [Pbuiltin ef args res]
  | _, _ => .error (msg "unexpected ARM builtin")

end LCC.ARM.Asmexpand
