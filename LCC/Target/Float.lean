/-
  CompCert 3.17 architecture-specific NaN policies, instantiated with the
  same Flocq arithmetic and bit representations as LCC.Lib.Floats.
-/
import LCC.Target.Spec
import LCC.Lib.Floats

namespace LCC.Target

open Flocq BinaryFloat

abbrev Payload := Bool × Pos

private def defaultSign : Target → Bool
  | .x86_32 _ | .x86_64 _ => true
  | _ => false

private def defaultPayload (t : Target) (bit : Nat) : Payload :=
  (t.defaultSign, Pos.iterXO bit .xH)

def default_nan_64 (t : Target) : Payload := t.defaultPayload 51
def default_nan_32 (t : Target) : Payload := t.defaultPayload 22

def signaling (bit : Nat) (n : Payload) : Bool := !n.2.toNat.testBit bit

/-- ARM examines all payloads for signaling NaNs before taking the first
    quiet one. RISC-V discards sign and payload for arithmetic. -/
def choose_nan (t : Target) (bit : Nat) (ns : List Payload) : Payload :=
  let d := t.defaultPayload bit
  let first := match ns with | [] => d | n :: _ => n
  match t with
  | .arm .. | .aarch64 _ => (ns.find? (signaling bit)).getD first
  | .rv32 | .rv64 => d
  | .powerpc .. | .x86_32 _ | .x86_64 _ => first

def choose_nan_64 (t : Target) := t.choose_nan 51
def choose_nan_32 (t : Target) := t.choose_nan 22

theorem choose_nan_idem (t : Target) (bit : Nat) (n : Payload) :
    t.choose_nan bit [n, n] = t.choose_nan bit [n] := by
  cases t <;> first | rfl | cases h : signaling bit n <;> simp [choose_nan, h]

theorem choose_nan_64_idem (t : Target) (n : Payload) :
    t.choose_nan_64 [n, n] = t.choose_nan_64 [n] := choose_nan_idem ..

theorem choose_nan_32_idem (t : Target) (n : Payload) :
    t.choose_nan_32 [n, n] = t.choose_nan_32 [n] := choose_nan_idem ..

/-- The first signaling payload has priority over any number of quiet ones. -/
theorem choose_signaling (t : Target)
    (h : (∃ m e a, t = .arm m e a) ∨ (∃ s, t = .aarch64 s))
    (bit : Nat) (pre post : List Payload) (n : Payload)
    (hp : ∀ x ∈ pre, signaling bit x = false) (hn : signaling bit n = true) :
    t.choose_nan bit (pre ++ n :: post) = n := by
  have hs : (pre ++ n :: post).find? (signaling bit) = some n := by
    induction pre with
    | nil => simp [hn]
    | cons a as ih =>
      simp [hp a (by simp), ih (fun x hx => hp x (by simp [hx]))]
  rcases h with ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ <;> simp [choose_nan, hs]

def fma_order (t : Target) {α : Type} (x y z : α) : α × α × α :=
  match t with
  | .arm .. | .aarch64 _ => (z, x, y)
  | .powerpc .. => (x, z, y)
  | .x86_32 _ | .x86_64 _ | .rv32 | .rv64 => (x, y, z)

def fma_invalid_mul_is_nan : Target → Bool
  | .arm .. | .aarch64 _ => true
  | _ => false

def float_of_single_preserves_sNaN : Target → Bool
  | .powerpc .. => true
  | _ => false

def float_conversion_default_nan : Target → Bool
  | .rv32 | .rv64 => true
  | _ => false

/-- The two IEEE formats differ only in payload packing and quiet bit.
    The callbacks use the existing proved-valid quiet-NaN constructors. -/
structure Format (p e : Nat) where
  bit : Nat
  cons : BinaryFloat p e → List Payload → List Payload
  quiet : Payload → {x : BinaryFloat p e // x.is_nan = true}

def fp64 : Format 53 1024 := ⟨51, Float.cons_pl, quiet_nan_64⟩
def fp32 : Format 24 128 := ⟨22, Float32'.cons_pl, quiet_nan_32⟩

namespace Format
variable {p e : Nat} (f : Format p e) (t : Target)

def unop_nan (x : BinaryFloat p e) := f.quiet (t.choose_nan f.bit (f.cons x []))
def binop_nan (x y : BinaryFloat p e) :=
  f.quiet (t.choose_nan f.bit (f.cons x (f.cons y [])))

def fma_nan_1 (x y z : BinaryFloat p e) :=
  let (a, b, c) := t.fma_order x y z
  f.quiet (t.choose_nan f.bit (f.cons a (f.cons b (f.cons c []))))

def fma_nan (x y z : BinaryFloat p e) :=
  match x, y with
  | .B754_infinity _, .B754_zero _ | .B754_zero _, .B754_infinity _ =>
    if t.fma_invalid_mul_is_nan then
      f.quiet (t.choose_nan f.bit (t.defaultPayload f.bit :: f.cons z []))
    else f.fma_nan_1 t x y z
  | _, _ => f.fma_nan_1 t x y z

def sqrt := Bsqrt (f.unop_nan t) .mode_NE
def add := Bplus (f.binop_nan t) .mode_NE
def sub := Bminus (f.binop_nan t) .mode_NE
def mul := Bmult (f.binop_nan t) .mode_NE
def div := Bdiv (f.binop_nan t) .mode_NE
def fma := Bfma (f.fma_nan t) .mode_NE

end Format

private def nan64 (t : Target) : {x : Float // x.is_nan = true} :=
  ⟨.B754_nan t.defaultSign (Pos.iterXO 51 .xH) (by decide), rfl⟩

private def nan32 (t : Target) : {x : Float32' // x.is_nan = true} :=
  ⟨.B754_nan t.defaultSign (Pos.iterXO 22 .xH) (by decide), rfl⟩

def of_single_nan (t : Target) (f : Float32') : {x : Float // x.is_nan = true} :=
  match f with
  | .B754_nan s p h =>
    if t.float_conversion_default_nan then t.nan64
    else if t.float_of_single_preserves_sNaN then Float.expand_nan s p h
    else quiet_nan_64 (s, Float.expand_nan_payload p)
  | _ => t.nan64

def to_single_nan (t : Target) (f : Float) : {x : Float32' // x.is_nan = true} :=
  match f with
  | .B754_nan s p _ =>
    if t.float_conversion_default_nan then t.nan32
    else quiet_nan_32 (s, Float.reduce_nan_payload p)
  | _ => t.nan32

def of_single (t : Target) : Float32' → Float := Bconv t.of_single_nan .mode_NE
def to_single (t : Target) : Float → Float32' := Bconv t.to_single_nan .mode_NE

/-- Cross-target agreement is exact on every non-NaN result, including
    the sign of zero, and preserves whether the result is NaN. -/
def SameResult {p e : Nat} (x y : BinaryFloat p e) : Prop :=
  x = y ∨ x.is_nan = true ∧ y.is_nan = true

private theorem same_materialization {p e : Nat}
    (a b : {x : BinaryFloat p e // x.is_nan = true}) (x : SpecFloat) :
    SameResult (SF2B a x) (SF2B b x) := by
  cases x <;> simp [SameResult, SF2B, is_nan_build_nan]
  split <;> simp [is_nan_build_nan]

theorem arithmetic_agreement {p e : Nat} (f : Format p e) (t u : Target)
    (x y z : BinaryFloat p e) :
    SameResult (f.sqrt t x) (f.sqrt u x) ∧
    SameResult (f.add t x y) (f.add u x y) ∧
    SameResult (f.sub t x y) (f.sub u x y) ∧
    SameResult (f.mul t x y) (f.mul u x y) ∧
    SameResult (f.div t x y) (f.div u x y) ∧
    SameResult (f.fma t x y z) (f.fma u x y z) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply same_materialization

theorem conversion_agreement (t u : Target) (x : Float) (y : Float32') :
    SameResult (t.to_single x) (u.to_single x) ∧
    SameResult (t.of_single y) (u.of_single y) := by
  constructor
  · cases x <;> simp [SameResult, to_single, Bconv, is_nan_build_nan]
  · cases y <;> simp [SameResult, of_single, Bconv, is_nan_build_nan]

/-- General specialization facts about the actual LCC floating functions. -/
theorem built_fp64 :
    fp64.sqrt built = Float.sqrt ∧ fp64.add built = Float.add ∧
    fp64.sub built = Float.sub ∧ fp64.mul built = Float.mul ∧
    fp64.div built = Float.div ∧ fp64.fma built = Float.fma ∧
    built.of_single = Float.of_single ∧ built.to_single = Float.to_single := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · have hf : fp64.fma_nan built = Float.fma_nan := by
      funext x y z
      cases x <;> cases y <;> rfl
    unfold Format.fma Float.fma
    rw [hf]
  · have h : built.of_single_nan = Float.of_single_nan := by funext x; cases x <;> rfl
    unfold of_single Float.of_single
    rw [h]
  · have h : built.to_single_nan = Float.to_single_nan := by funext x; cases x <;> rfl
    unfold to_single Float.to_single
    rw [h]

theorem built_fp32 :
    fp32.sqrt built = Float32'.sqrt ∧ fp32.add built = Float32'.add ∧
    fp32.sub built = Float32'.sub ∧ fp32.mul built = Float32'.mul ∧
    fp32.div built = Float32'.div ∧ fp32.fma built = Float32'.fma := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
  have hf : fp32.fma_nan built = Float32'.fma_nan := by
    funext x y z
    cases x <;> cases y <;> rfl
  unfold Format.fma Float32'.fma
  rw [hf]

end LCC.Target
