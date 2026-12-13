/-
  Event representations with the target's pointer type. Only public
  symbols may identify a pointer in a trace. The offset must be lossless.
-/
import LCC.Target.ExternalMemory

namespace LCC.Target.EventValues

open ExternalMemory

inductive Represents (t : Target) (ge : Senv.T) : Eventval → Typ → Val → Prop where
  | int (n : Int32) : Represents t ge (.EVint n) .Tint (Vint n)
  | long (n : Int64) : Represents t ge (.EVlong n) .Tlong (Vlong n)
  | single (n : Float32') : Represents t ge (.EVsingle n) .Tsingle (Vsingle n)
  | float (n : Float) : Represents t ge (.EVfloat n) .Tfloat (Vfloat n)
  | ptr (id : Ident) (b : Block) (d : LCC.Ptrofs)
      (hp : ge.public_symbol id = true)
      (hf : ge.find_symbol id = some b)
      (hd : Fits t d) :
      Represents t ge (.EVptr_global id d) t.Tptr (Vptr b d)

def encode (t : Target) (ge : Senv.T) (ty : Typ) : Val → Option Eventval
  | Vint n => if ty = .Tint then some (.EVint n) else none
  | Vlong n => if ty = .Tlong then some (.EVlong n) else none
  | Vsingle n => if ty = .Tsingle then some (.EVsingle n) else none
  | Vfloat n => if ty = .Tfloat then some (.EVfloat n) else none
  | Vptr b d => do
    let id ← ge.invert_symbol b
    if ty = t.Tptr ∧ ge.public_symbol id = true ∧ Fits t d
      then some (.EVptr_global id d) else none
  | Vundef => none

def decode (t : Target) (ge : Senv.T) (ty : Typ) : Eventval → Option Val
  | .EVint n => if ty = .Tint then some (Vint n) else none
  | .EVlong n => if ty = .Tlong then some (Vlong n) else none
  | .EVsingle n => if ty = .Tsingle then some (Vsingle n) else none
  | .EVfloat n => if ty = .Tfloat then some (Vfloat n) else none
  | .EVptr_global id d =>
    if ty = t.Tptr ∧ ge.public_symbol id = true ∧ Fits t d
      then (ge.find_symbol id).map (fun b => Vptr b d) else none

variable {t : Target} {ge : Senv.T} {ty : Typ} {v : Val} {ev : Eventval}

theorem encode_iff : encode t ge ty v = some ev ↔ Represents t ge ev ty v := by
  constructor
  · intro h
    cases v <;> simp only [encode] at h
    case Vundef => contradiction
    case Vptr b d =>
      obtain ⟨id, hi, he⟩ := Option.bind_eq_some_iff.mp h
      split at he
      · rename_i ok
        obtain ⟨rfl, hp, hd⟩ := ok
        cases he
        exact .ptr id b d hp (ge.invert_find_symbol hi) hd
      · contradiction
    all_goals split at h <;> cases h <;> subst ty <;> constructor
  · intro h
    cases h with
    | ptr id b d hp hf hd => simp [encode, ge.find_invert_symbol hf, hp, hd]
    | _ => simp [encode]

theorem decode_iff : decode t ge ty ev = some v ↔ Represents t ge ev ty v := by
  constructor
  · intro h
    cases ev <;> simp only [decode] at h
    case EVptr_global id d =>
      split at h
      · rename_i ok
        obtain ⟨rfl, hp, hd⟩ := ok
        obtain ⟨b, hf, rfl⟩ := Option.map_eq_some_iff.mp h
        exact .ptr id b d hp hf hd
      · contradiction
    all_goals split at h <;> cases h <;> subst ty <;> constructor
  · intro h
    cases h with
    | ptr id b d hp hf hd => simp [decode, hf, hp, hd]
    | _ => simp [decode]

theorem encode_decode : encode t ge ty v = some ev ↔ decode t ge ty ev = some v :=
  encode_iff.trans decode_iff.symm

theorem represents_built : Represents built ge ev ty v ↔ EventvalMatch ge ev ty v := by
  constructor
  · intro h
    cases h with
    | ptr id b d hp hf _ => exact .ev_match_ptr id b d hp hf
    | _ => constructor
  · intro h
    cases h with
    | ev_match_ptr id b d hp hf => exact .ptr id b d hp hf (fits_built _)
    | _ => constructor

theorem encode_built :
    encode built ge ty v = some ev ↔ EventvalMatch ge ev ty v :=
  encode_iff.trans represents_built

theorem decode_built :
    decode built ge ty ev = some v ↔ EventvalMatch ge ev ty v :=
  decode_iff.trans represents_built

def encodeArgs (t : Target) (ge : Senv.T) : List Typ → List Val → Option (List Eventval)
  | [], [] => some []
  | ty :: ts, v :: vs => do
    let ev ← encode t ge ty v
    let rest ← encodeArgs t ge ts vs
    some (ev :: rest)
  | _, _ => none

theorem encodeArgs_built (ge : Senv.T) (ts : List Typ) (vs : List Val) (es : List Eventval) :
    encodeArgs built ge ts vs = some es ↔ EventvalListMatch ge es ts vs := by
  induction ts generalizing vs es with
  | nil =>
    cases vs with
    | nil =>
      constructor
      · intro h; cases h; constructor
      · intro h; cases h; rfl
    | cons => constructor <;> intro h <;> cases h
  | cons ty ts ih =>
    cases vs with
    | nil => constructor <;> intro h <;> cases h
    | cons v vs =>
      simp only [encodeArgs, Option.bind_eq_bind, Option.bind_eq_some_iff, encode_built, ih]
      constructor
      · rintro ⟨ev, he, es, hs, h⟩
        cases h
        exact .evl_match_cons he hs
      · intro h
        cases h with
        | evl_match_cons he hs => exact ⟨_, he, _, hs, rfl⟩

end LCC.Target.EventValues
