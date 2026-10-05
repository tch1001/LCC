/-
  LCC — Lean C Compiler
  Port of `backend/Json.ml` (OCaml, unverified serialization glue).

  The source writes directly to a formatter and keeps a mutable identifier
  counter.  This port makes the formatting functions pure and exposes the
  counter through a small StateM API.
-/
import LCC.Common.AST
import LCC.Lib.Floats
import LCC.Backend.PrintAsmaux

namespace LCC
namespace Json

/-- Print a JSON string.  This follows CompCert's source helper literally and
    intentionally does not add escaping. -/
def pp_jstring (s : String) : String := "\"" ++ s ++ "\""

def pp_jbool (b : Bool) : String := if b then "true" else "false"

def pp_jint (i : Int) : String := toString i

def pp_jint32 (i : Int32) : String := PrintAsmaux.coqint i

def pp_jint64 (i : Int64) : String := PrintAsmaux.coqint64 i

def pp_jopt {A : Type} (pp : A → String) : Option A → String
  | none => "null"
  | some x => pp x

def pp_jobject_start : String := "\n{"

def pp_jobject_end : String := "}"

def pp_jmember {A : Type} (first : Bool) (name : String)
    (pp : A → String) (value : A) : String :=
  (if first then "" else ",") ++ " " ++ pp_jstring name ++ " :" ++ pp value ++ "\n"

def pp_jsingle_object {A : Type} (name : String) (pp : A → String) (value : A) : String :=
  pp_jobject_start ++ pp_jmember true name pp value ++ pp_jobject_end

def pp_jarray {A : Type} (pp : A → String) (values : List A) : String :=
  "[" ++ String.intercalate ", " (values.map pp) ++ "]"

/-- Effectful counterpart of `pp_jarray`.  OCaml printer callbacks can update
    the generated-identifier counter while array elements are emitted; `mapM`
    preserves the source's left-to-right element order. -/
def pp_jarrayM {m : Type → Type} [Monad m] {A : Type} (pp : A → m String)
    (values : List A) : m String := do
  let rendered ← values.mapM pp
  return "[" ++ String.intercalate ", " rendered ++ "]"

/-! ## CompCert number and atom helpers -/

def pp_int (i : Int32) : String := pp_jint32 i

def pp_int64 (i : Int64) : String := pp_jint64 i

def pp_float32 (f : Float32') : String := pp_jint32 (Float32'.to_bits f)

def pp_float64 (f : Float) : String := pp_jint64 (Float.to_bits f)

def pp_z (z : Int) : String := pp_jint z

def pp_atom (atom : Ident → String) (id : Ident) : String :=
  pp_jstring (atom id)

def pp_atom_constant (atom : Ident → String) (id : Ident) : String :=
  pp_jsingle_object "Atom" (pp_atom atom) id

def pp_int_constant (i : Int32) : String :=
  pp_jsingle_object "Integer" pp_int i

def pp_float64_constant (f : Float) : String :=
  pp_jsingle_object "Float" pp_float64 f

def pp_float32_constant (f : Float32') : String :=
  pp_jsingle_object "Float" pp_float32 f

/-! ## The source module's generated integer constants -/

abbrev IdState := StateM Nat

def next_id : IdState Nat :=
  modifyGet fun n => (n, n + 1)

def reset_id : IdState Unit := set 0

def pp_id_const : IdState String := do
  let i ← next_id
  return pp_jsingle_object "Integer" pp_jint i

def run (action : IdState A) (initial : Nat := 0) : A × Nat :=
  action initial

/-! ## Focused contract checks -/

-- `Json.ml` writes string contents verbatim, including JSON metacharacters.
#guard pp_jstring "a\"b\\c\n" = "\"a\"b\\c\n\""

-- ARM and PowerPC argument arrays allocate `Id` values while traversing them.
#guard run (pp_jarrayM (fun (_ : Unit) => pp_id_const) [(), ()]) =
  ("[\n{ \"Integer\" :0\n}, \n{ \"Integer\" :1\n}]", 2)

end Json
end LCC
