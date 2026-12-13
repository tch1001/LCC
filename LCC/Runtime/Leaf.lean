/-
  Small x86-64 decoder and executable semantics for the conversion leaves.
  All instruction fetches and RIP-relative data reads use the candidate image.
  Unsupported encodings and missing bytes make validation fail.
-/
import LCC.Runtime.Conversions
import LCC.X86.Asm

namespace LCC.Runtime.X86

open Asm

/-- A slice starting at the helper symbol and the loaded image's read-only
    data view. Addresses in the latter are virtual addresses, after linking.
    A reader must supply exactly the eight bytes starting at the address,
    or no bytes when the range is inaccessible. -/
structure Image where
  base : Int
  text : List Nat
  read8 : Int → List Nat

def little (a b c d : Nat) : Int := a + 256 * (b + 256 * (c + 256 * (d : Int)))

def Image.load64 (im : Image) (next : Nat) (a b c d : Nat) : Option Int64 := do
  let delta := I32.signed (I32.repr (little a b c d))
  let data := im.read8 (im.base + next + delta)
  guard (data.all (· < 256))
  let [b0,b1,b2,b3,b4,b5,b6,b7] := data | none
  return I64.repr (little b0 b1 b2 b3 + 4294967296 * little b4 b5 b6 b7)

inductive LeafOp where
  | testDi | js (forward : Nat) | pxor
  | movDiAx | shrAx | andDi | orDiAx
  | cvt (single fromAx : Bool) | add (single : Bool)
  | ucomisd (bits : Int64) | jnb (forward : Nat)
  | cvttsd | subsd (bits : Int64) | addq (n : Int64)
  | ret
  deriving DecidableEq

abbrev Fetch := Nat → Option (LeafOp × Nat)

/-- Constrained register forms only. A positive rel8 is accepted for the
    two forward branches, a signed disp32 for the three data references. -/
def Image.fetch (im : Image) : Fetch := fun pc =>
  match im.text.drop pc with
  | 0x48::0x85::0xff::_ => some (.testDi, pc+3)
  | 0x78::n::_ => if n < 128 then some (.js n, pc+2) else none
  | 0x66::0x0f::0xef::0xc0::_ => some (.pxor, pc+4)
  | 0x48::0x89::0xf8::_ => some (.movDiAx, pc+3)
  | 0x48::0xd1::0xe8::_ => some (.shrAx, pc+3)
  | 0x48::0x83::0xe7::0x01::_ => some (.andDi, pc+4)
  | 0x48::0x09::0xf8::_ => some (.orDiAx, pc+3)
  | 0xf2::0x48::0x0f::0x2a::0xc7::_ => some (.cvt false false, pc+5)
  | 0xf2::0x48::0x0f::0x2a::0xc0::_ => some (.cvt false true, pc+5)
  | 0xf3::0x48::0x0f::0x2a::0xc7::_ => some (.cvt true false, pc+5)
  | 0xf3::0x48::0x0f::0x2a::0xc0::_ => some (.cvt true true, pc+5)
  | 0xf2::0x0f::0x58::0xc0::_ => some (.add false, pc+4)
  | 0xf3::0x0f::0x58::0xc0::_ => some (.add true, pc+4)
  | 0x66::0x0f::0x2e::0x05::a::b::c::d::_ =>
      (im.load64 (pc+8) a b c d).map fun v => (.ucomisd v, pc+8)
  | 0x73::n::_ => if n < 128 then some (.jnb n, pc+2) else none
  | 0xf2::0x48::0x0f::0x2c::0xc0::_ => some (.cvttsd, pc+5)
  | 0xf2::0x0f::0x5c::0x05::a::b::c::d::_ =>
      (im.load64 (pc+8) a b c d).map fun v => (.subsd v, pc+8)
  | 0x48::0x03::0x05::a::b::c::d::_ =>
      (im.load64 (pc+7) a b c d).map fun v => (.addq v, pc+7)
  | 0xc3::_ => some (.ret, pc+1)
  | _ => none

/-- Registers the leaves read or write. Only SF and CF are consumed by
    branches and flags are dead on return. The traced XMM value is scalar. -/
structure Scratch where
  di : Val
  ax : Val
  xmm : Val
  sf : Option Bool := none
  cf : Option Bool := none

def scratch (r : regset) : Scratch :=
  ⟨r (.IR .RDI), r (.IR .RAX), r (.FR .XMM0), none, none⟩

inductive Action where
  | stop (result : Scratch)
  | go (pc : Nat) (s : Scratch)

def advance (op : LeafOp) (next : Nat) (s : Scratch) : Option Action := do
    match op with
    | .testDi =>
        let .Vlong x := s.di | none
        return .go next { s with sf := some x.msb, cf := some false }
    | .js n =>
        let sf ← s.sf
        return .go (if sf then next+n else next) s
    | .pxor => return .go next { s with xmm := .Vfloat Float.zero }
    | .movDiAx => return .go next { s with ax := s.di }
    | .shrAx => return .go next { s with ax := Val.shrlu s.ax (.Vint I32.one), sf := none, cf := none }
    | .andDi => return .go next { s with di := Val.andl s.di (.Vlong I64.one), sf := none, cf := none }
    | .orDiAx => return .go next { s with ax := Val.orl s.ax s.di, sf := none, cf := none }
    | .cvt single fromAx =>
        let src := if fromAx then s.ax else s.di
        let v ← if single then Val.singleoflong src else Val.floatoflong src
        return .go next { s with xmm := v }
    | .add single =>
        let v := if single then Val.addfs s.xmm s.xmm else Val.addf s.xmm s.xmm
        return .go next { s with xmm := v }
    | .ucomisd bits =>
        let .Vfloat x := s.xmm | none
        return .go next { s with cf := some (!Float.cmp .Cge x (Float.of_bits bits)), sf := some false }
    | .jnb n =>
        let cf ← s.cf
        return .go (if cf then next else next+n) s
    | .cvttsd =>
        let v ← Val.longoffloat s.xmm
        return .go next { s with ax := v }
    | .subsd bits => return .go next { s with xmm := Val.subf s.xmm (.Vfloat (Float.of_bits bits)) }
    | .addq n => return .go next { s with ax := Val.addl s.ax (.Vlong n), sf := none, cf := none }
    | .ret => return .stop s

/-- The bounded interpreter runs a helper up to its first RET. The caller
    handles RET, either using the abstract RA or a physical stack slot. -/
def run : Nat → Fetch → Nat → Scratch → Option Scratch
  | 0, _, _, _ => none
  | fuel+1, f, pc, s =>
    match f pc with
    | none => none
    | some (op, next) =>
      match advance op next s with
      | none => none
      | some (.stop result) => some result
      | some (.go target state) => run fuel f target state

private theorem unroll {f : Fetch} {pc : Nat} {op : LeafOp} {next : Nat}
    (h : f pc = some (op,next)) (s : Scratch) (fuel : Nat) :
    run (fuel+1) f pc s =
      match advance op next s with
      | none => none
      | some (.stop result) => some result
      | some (.go target state) => run fuel f target state := by
  rw [run, h]

inductive Conversion where
  | utod | utof | dtou
  deriving DecidableEq

/-- Required instruction boundaries. Even the untaken branch is checked.
    Resolving a RIP-relative operand is part of fetch, before validation. -/
def fromUnsigned (single : Bool) : List (Nat × LeafOp × Nat) :=
  [(0,.testDi,3), (3,.js 10,5), (5,.pxor,9), (9,.cvt single false,14),
   (14,.ret,15), (15,.movDiAx,18), (18,.shrAx,21), (21,.andDi,25),
   (25,.orDiAx,28), (28,.pxor,32), (32,.cvt single true,37),
   (37,.add single,41), (41,.ret,42)]

def toUnsigned : List (Nat × LeafOp × Nat) :=
  [(0,.ucomisd (I64.repr 0x43e0000000000000),8), (8,.jnb 6,10),
   (10,.cvttsd,15), (15,.ret,16), (16,.subsd (I64.repr 0x43e0000000000000),24),
   (24,.cvttsd,29), (29,.addq intBias,36), (36,.ret,37)]

def Conversion.schedule : Conversion → List (Nat × LeafOp × Nat)
  | .utod => fromUnsigned false
  | .utof => fromUnsigned true
  | .dtou => toUnsigned

def check (k : Conversion) (im : Image) : Bool :=
  im.text.all (· < 256) && k.schedule.all fun p => decide (im.fetch p.1 = some p.2)

private theorem shr_one (x : Int64) :
    Val.shrlu (.Vlong x) (.Vint I32.one) = .Vlong (I64.shru x I64.one) := rfl

/-- Running the bytes, not the validation schedule, computes the correct
    floating-point result. Ten is the exact length of the high branch. -/
theorem run_from_unsigned (im : Image) (s : Scratch) (x : Int64) (small : Bool)
    (h : check (if small then .utof else .utod) im = true)
    (hdi : s.di = .Vlong x) :
    ∃ out, run 10 im.fetch 0 s = some out ∧
      out.xmm = (if small then .Vsingle (utof x) else .Vfloat (utod x)) := by
  have hs : (if small then Conversion.utof else Conversion.utod).schedule = fromUnsigned small := by
    cases small <;> rfl
  simp only [check, hs, Bool.and_eq_true, fromUnsigned, List.all_cons, List.all_nil,
    decide_eq_true_eq, and_true] at h
  obtain ⟨_, h0,h3,h5,h9,h14,h15,h18,h21,h25,h28,h32,h37,h41⟩ := h
  cases hx : x.msb <;> cases small <;>
    simp only [advance, unroll h0, unroll h3, unroll h5, unroll h9, unroll h14, unroll h15,
      unroll h18, unroll h21, unroll h25, unroll h28, unroll h32, unroll h37, unroll h41,
      hdi, hx, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Bool.false_eq_true, if_false, if_true,
      Nat.reduceAdd, Val.singleoflong, Val.floatoflong, Val.addfs, Val.addf,
      shr_one, Val.andl, Val.orl, utof, utod, highBit, halfOdd] <;> exact ⟨_,rfl,rfl⟩

theorem run_to_unsigned (im : Image) (s : Scratch) (x : Float) (n : Int64)
    (h : check .dtou im = true) (hx : s.xmm = .Vfloat x)
    (hn : dtou x = some n) :
    ∃ out, run 10 im.fetch 0 s = some out ∧ out.ax = .Vlong n := by
  simp only [check, Conversion.schedule, toUnsigned, Bool.and_eq_true, List.all_cons,
    List.all_nil, decide_eq_true_eq, and_true] at h
  obtain ⟨_,h0,h8,h10,h15,h16,h24,h29,h36⟩ := h
  unfold dtou at hn
  unfold floatBias at hn
  split at hn
  · rename_i hb
    obtain ⟨z,hz,rfl⟩ := Option.map_eq_some_iff.mp hn
    simp only [advance, unroll h0, unroll h8, unroll h16, unroll h24, unroll h29, unroll h36,
      hx, hb, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
      Bool.not_true, Bool.false_eq_true, if_false, Nat.reduceAdd, Val.subf, Val.longoffloat,
      hz, Option.map_some, Val.addl]
    exact ⟨_,rfl,rfl⟩
  · rename_i hb
    simp only [Bool.not_eq_true] at hb
    simp only [advance, unroll h0, unroll h8, unroll h10, unroll h15, hx, hb,
      Option.bind_eq_bind, Option.bind_some, Option.pure_def,
      Bool.not_false, if_true, Val.longoffloat, hn, Option.map_some]
    exact ⟨_,rfl,rfl⟩

end LCC.Runtime.X86
